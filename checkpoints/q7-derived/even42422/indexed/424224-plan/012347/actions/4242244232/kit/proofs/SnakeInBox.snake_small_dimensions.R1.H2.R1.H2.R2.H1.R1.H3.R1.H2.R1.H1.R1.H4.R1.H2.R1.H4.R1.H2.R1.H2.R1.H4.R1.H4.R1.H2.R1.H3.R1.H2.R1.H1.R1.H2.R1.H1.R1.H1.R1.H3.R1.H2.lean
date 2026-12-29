import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26313 : Store4 := (node (node (node (node (node (node (lf 69253) (lf 15419383005238) (lf 69253) (lf 69253)) (node (lf 30781297317) (lf 7473266202549292) (lf 30781297317) (lf 30781297317)) (node (lf 105037) (lf 13076581085204) (lf 105037) (lf 105037)) (lf 66969319)) (node (node (lf 22722978441) (lf 8949356815739920) (lf 22722978441) (lf 22722978441)) (node (lf 25412586125) (lf 28507678796) (lf 25412586125) (lf 25412586125)) (node (lf 45639) (lf 31182082086) (lf 45639) (lf 45639)) (lf 33484826840)) (node (node (lf 9575649051678728) (lf 8739900922829848) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8470687283) (lf 32807643192) (lf 8470687283) (lf 8470687283)) (lf 128667) (lf 208167)) (node (node (lf 21649239689) (lf 6415946446563358) (lf 21649239689) (lf 21649239689)) (node (lf 50163359) (lf 31712139276) (lf 50163359) (lf 50163359)) (lf 64342693) (lf 202101))) (node (node (node (lf 5509637) (lf 55674452) (lf 5509637) (lf 5509637)) (node (lf 12529537205382) (lf 52465710) (lf 12529537205382) (lf 12529537205382)) (node (lf 16247378252940) (lf 44646442) (lf 16247378252940) (lf 16247378252940)) (lf 65924851)) (node (node (lf 53287563) (lf 12527360030744) (lf 53287563) (lf 53287563)) (node (lf 10633247847107598) (lf 15343269451784) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 114327) (lf 12942099642410) (lf 114327) (lf 114327)) (lf 17556546632894)) (node (node (lf 7400970914441363) (lf 12392068042780) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255315481) (lf 22315813896) (lf 16255315481) (lf 16255315481)) (lf 115423) (lf 203069)) (node (node (lf 79507) (lf 30106239006) (lf 79507) (lf 79507)) (node (lf 5840188786643076100) (lf 13078212672526) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 12674634408839240) (lf 13422884311056))) (node (node (node (lf 43330181) (lf 15412515321872) (lf 43330181) (lf 43330181)) (node (lf 22726658697) (lf 26890768436) (lf 22726658697) (lf 22726658697)) (node (lf 8389164117101710) (lf 32791128120) (lf 8389164117101710) (lf 8389164117101710)) (lf 17075377129684)) (node (node (lf 27552717445) (lf 7470652178059288) (lf 27552717445) (lf 27552717445)) (node (lf 15718443571) (lf 16797521733652) (lf 15718443571) (lf 15718443571)) (node (lf 59093717) (lf 31187849276) (lf 59093717) (lf 59093717)) (lf 206095)) (node (node (lf 12389946041476) (lf 15417615608860) (lf 12389946041476) (lf 12389946041476)) (node (lf 65895083) (lf 11014211902476) (lf 65895083) (lf 65895083)) (lf 120549) (lf 216397)) (node (node (lf 21650812559) (lf 7472853348814888) (lf 21650812559) (lf 21650812559)) (node (lf 52792967) (lf 11291507836948) (lf 52792967) (lf 52792967)) (lf 61182633) (lf 17480959458328))) (node (node (node (lf 52252295) (lf 6415394811697168) (lf 52252295) (lf 52252295)) (node (lf 88621) (lf 30112530486) (lf 88621) (lf 88621)) (node (lf 124627) (lf 31986867236) (lf 124627) (lf 124627)) (lf 66973415)) (node (node (lf 21378702983) (lf 7471476811786264) (lf 21378702983) (lf 21378702983)) (node (lf 15717386773) (lf 58549298) (lf 15717386773) (lf 15717386773)) (node (lf 63051) (lf 25253935160) (lf 63051) (lf 63051)) (lf 220445)) (node (node (lf 48049811) (lf 66649116) (lf 48049811) (lf 48049811)) (node (lf 21723555584028) (lf 16239308101644) (lf 21723555584028) (lf 21723555584028)) (lf 27576901) (lf 215393)) (node (node (lf 59064985) (lf 45112364) (lf 59064985) (lf 59064985)) (node (lf 31325523593) (lf 22855832596) (lf 31325523593) (lf 31325523593)) (lf 8812479994762410) (lf 15419379335208)))) (node (node (node (node (lf 99973) (lf 14045667956808) (lf 99973) (lf 99973)) (node (lf 6345029317903492) (lf 7895890987624492) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 14649952781) (lf 16787446984724) (lf 14649952781) (lf 14649952781)) (lf 62773993)) (node (node (lf 5921439234722948) (lf 26881331216) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16243074880676) (lf 28508203086) (lf 16243074880676) (lf 16243074880676)) (node (lf 60951) (lf 12941562771494) (lf 60951) (lf 60951)) (lf 66975475)) (node (node (lf 19499129481) (lf 28494047256) (lf 19499129481) (lf 19499129481)) (node (lf 25683650215) (lf 6905775927597064) (lf 25683650215) (lf 25683650215)) (lf 25475613) (lf 207147)) (node (node (lf 29167530633) (lf 8949221255833630) (lf 29167530633) (lf 29167530633)) (node (lf 49903776) (lf 8597237677450252) (lf 49903776) (lf 49903776)) (lf 27577895) (lf 203659))) (node (node (node (lf 9705989) (lf 65111672) (lf 9705989) (lf 9705989)) (node (lf 15829951136902) (lf 17070110579758) (lf 15829951136902) (lf 15829951136902)) (node (lf 14919441935) (lf 81976) (lf 14919441935) (lf 14919441935)) (lf 16271067733)) (node (node (lf 44906123) (lf 5921852599843864) (lf 44906123) (lf 44906123)) (node (lf 10774258872239122) (lf 15347297047564) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 8670640303869078) (lf 26353371186) (lf 8670640303869078) (lf 8670640303869078)) (lf 203659)) (node (node (lf 11416121877) (lf 14179318126620) (lf 11416121877) (lf 11416121877)) (node (lf 16255308313) (lf 23926432776) (lf 16255308313) (lf 16255308313)) (lf 115297) (lf 222127)) (node (node (lf 9996488740972556) (lf 23129511976) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 30789702341) (lf 6626088460504078) (lf 30789702341) (lf 30789702341)) (lf 12674634408824872) (lf 15419373043728))) (node (node (node (lf 3936775) (lf 6062589015505936) (lf 3936775) (lf 3936775)) (node (lf 22726396040) (lf 27696077876) (lf 22726396040) (lf 22726396040)) (node (lf 13040393801) (lf 16798732839016) (lf 13040393801) (lf 13040393801)) (lf 16868812368052)) (node (node (lf 7189451020506244) (lf 7189452077160472) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 7126927893) (lf 58540088) (lf 7126927893) (lf 7126927893)) (node (lf 59093705) (lf 31725246526) (lf 59093705) (lf 59093705)) (lf 198933)) (node (node (lf 14592727393412) (lf 14045636759580) (lf 14592727393412) (lf 14592727393412)) (node (lf 50157211) (lf 6273007517968396) (lf 50157211) (lf 50157211)) (lf 120551) (lf 221519)) (node (node (lf 7821947101064334) (lf 27424495656) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 102985) (lf 12940775290900) (lf 102985) (lf 102985)) (lf 29153899) (lf 28496930844))) (node (node (node (lf 9808650761) (lf 8737563386861584) (lf 9808650761) (lf 9808650761)) (node (lf 8199099917) (lf 27432884296) (lf 8199099917) (lf 8199099917)) (node (lf 6128983214411523140) (lf 8597240898675748) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 127609)) (node (node (lf 10877042234502) (lf 7049401782529048) (lf 10877042234502) (lf 10877042234502)) (node (lf 24340417173) (lf 55412804) (lf 24340417173) (lf 24340417173)) (node (lf 113363) (lf 8386962519522364) (lf 113363) (lf 113363)) (lf 217375)) (node (node (lf 6414433838244998) (lf 7892865451577374) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 49638061) (lf 8385169370662924) (lf 49638061) (lf 49638061)) (lf 28625445) (lf 199017)) (node (node (lf 20003) (lf 7260510700989484) (lf 20003) (lf 20003)) (node (lf 14870436743304) (lf 25271760916) (lf 14870436743304) (lf 14870436743304)) (lf 25028545517612) (lf 45172268)))) (node (node (node (node (lf 75403) (lf 52528712) (lf 75403) (lf 75403)) (node (lf 8034429470852228) (lf 33331146796) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 31863445133) (lf 8598475701782548) (lf 31863445133) (lf 31863445133)) (lf 122092)) (node (node (lf 7048439728771718) (lf 27418204176) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468059687) (lf 8741145926484052) (lf 8468059687) (lf 8468059687)) (node (lf 111303) (lf 25277528106) (lf 111303) (lf 111303)) (lf 128747)) (node (node (lf 19498866824) (lf 8952244107526168) (lf 19498866824) (lf 19498866824)) (node (lf 16930540709014) (lf 19899885576) (lf 16930540709014) (lf 16930540709014)) (lf 59095765) (lf 212277)) (node (node (lf 14863981684872) (lf 26885001246) (lf 14863981684872) (lf 14863981684872)) (node (lf 97440) (lf 6909074999375884) (lf 97440) (lf 97440)) (lf 61198023) (lf 201607))) (node (node (node (lf 18106885) (lf 5569595485728784) (lf 18106885) (lf 18106885)) (node (lf 14103629349) (lf 17072526508078) (lf 14103629349) (lf 14103629349)) (node (lf 6020685853485730830) (lf 82000) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 13096641922902068)) (node (node (lf 6047408653) (lf 7047752515075096) (lf 6047408653) (lf 6047408653)) (node (lf 63793843) (lf 15972885909516) (lf 63793843) (lf 63793843)) (node (lf 31765077) (lf 49313848) (lf 31765077) (lf 31765077)) (lf 222127)) (node (node (lf 4974933053048890372) (lf 27400363036) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 50166451) (lf 26342361096) (lf 50166451) (lf 50166451)) (lf 15491736383648) (lf 204101)) (node (node (lf 5119330265992800268) (lf 17477328722984) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 7473132551373956) (lf 25270188046) (lf 7473132551373956) (lf 7473132551373956)) (lf 61197993) (lf 26212317208))) (node (node (node (lf 37556871) (lf 8736601314180112) (lf 37556871) (lf 37556871)) (node (lf 31182899336) (lf 33333243956) (lf 31182899336) (lf 31182899336)) (node (lf 10891858449) (lf 22860026916) (lf 10891858449) (lf 10891858449)) (lf 31780407)) (node (node (lf 73231) (lf 8737564460603416) (lf 73231) (lf 73231)) (node (lf 8202250773) (lf 15348377084964) (lf 8202250773) (lf 8202250773)) (node (lf 56988313) (lf 32811051116) (lf 56988313) (lf 56988313)) (lf 213273)) (node (node (lf 14430743) (lf 17069842143260) (lf 14430743) (lf 14430743)) (node (lf 17205419926682) (lf 8384069859026956) (lf 17205419926682) (lf 17205419926682)) (lf 124651) (lf 214357)) (node (node (lf 7824008685366414) (lf 8951009304419368) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132549) (lf 22050523156) (lf 14114132549) (lf 14114132549)) (lf 65919723) (lf 99868))) (node (node (node (lf 4758337232222555140) (lf 15412515331088) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14645746213) (lf 7895894745720904) (lf 14645746213) (lf 14645746213)) (node (lf 32940337813) (lf 16789594468388) (lf 32940337813) (lf 32940337813)) (lf 16271069753)) (node (node (lf 14177456430726) (lf 7895063669542936) (lf 14177456430726) (lf 14177456430726)) (node (lf 32932981413) (lf 61974124) (lf 32932981413) (lf 32932981413)) (lf 114379) (lf 202021)) (node (node (lf 9855475836790792) (lf 6415396690745374) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17062194719) (lf 22853735436) (lf 17062194719) (lf 17062194719)) (lf 62247653) (lf 209257)) (node (node (lf 85667) (lf 7261747651579948) (lf 85667) (lf 85667)) (node (lf 15971962423432) (lf 31714236436) (lf 15971962423432) (lf 15971962423432)) (lf 62245549) (lf 26894700590)))) (node (node (node (node (lf 99987) (lf 53577292) (lf 99987) (lf 99987)) (node (lf 5299825134215644166) (lf 17066620905518) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31867640461) (lf 22053679140) (lf 31867640461) (lf 31867640461)) (lf 30729779)) (node (node (lf 11279883) (lf 30102568976) (lf 11279883) (lf 11279883)) (node (lf 14910510607) (lf 33344778336) (lf 14910510607) (lf 14910510607)) (node (lf 126675) (lf 31183130666) (lf 126675) (lf 126675)) (lf 6885977045520137278)) (node (node (lf 13380115) (lf 12528165338140) (lf 13380115) (lf 13380115)) (node (lf 7664855577) (lf 22047377416) (lf 7664855577) (lf 7664855577)) (lf 49759) (lf 205113)) (node (node (lf 8141339) (lf 8739901728136222) (lf 8141339) (lf 8141339)) (node (lf 102083) (lf 8600948529221644) (lf 102083) (lf 102083)) (lf 64868007) (lf 215423))) (node (node (node (lf 51712645) (lf 20438855696) (lf 51712645) (lf 51712645)) (node (lf 7661177353) (lf 66649134) (lf 7661177353) (lf 7661177353)) (node (lf 16385086166214) (lf 64045172) (lf 16385086166214) (lf 16385086166214)) (lf 33484557013)) (node (node (lf 4829408839209325572) (lf 8736602387921944) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 92725) (lf 16797519636492) (lf 92725) (lf 92725)) (node (lf 25473561) (lf 61921336) (lf 25473561) (lf 25473561)) (lf 208137)) (node (node (lf 24333593221) (lf 23580) (lf 24333593221) (lf 24333593221)) (node (lf 49637035) (lf 12937530994696) (lf 49637035) (lf 49637035)) (lf 54885) (lf 213321)) (node (node (lf 10069198377858070) (lf 7049403930012712) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 101959) (lf 12938341545998) (lf 101959) (lf 101959)) (lf 61196969) (lf 26212326424))) (node (node (node (lf 39657095) (lf 7470651104317456) (lf 39657095) (lf 39657095)) (node (lf 45438603) (lf 27428165686) (lf 45438603) (lf 45438603)) (node (lf 11828556983210000) (lf 25544391716) (lf 11828556983210000) (lf 11828556983210000)) (lf 65400551)) (node (node (lf 10615537167) (lf 39869464) (lf 10615537167) (lf 10615537167)) (node (lf 15718443541) (lf 58543142) (lf 15718443541) (lf 15718443541)) (node (lf 47643) (lf 16791473516594) (lf 47643) (lf 47643)) (lf 220441)) (node (node (lf 41759383) (lf 17483234322460) (lf 41759383) (lf 41759383)) (node (lf 96829) (lf 12253578421260) (lf 96829) (lf 96829)) (lf 124579) (lf 214359)) (node (node (lf 30241275537) (lf 33330098216) (lf 30241275537) (lf 30241275537)) (node (lf 14114132489) (lf 6696320571557908) (lf 14114132489) (lf 14114132489)) (lf 62772939) (lf 42810398))) (node (node (node (lf 22722974343) (lf 7893688206256144) (lf 22722974343) (lf 22722974343)) (node (lf 31855040165) (lf 34143796296) (lf 31855040165) (lf 31855040165)) (node (lf 7755433910044820) (lf 6626366559638566) (lf 7755433910044820) (lf 7755433910044820)) (lf 33485089513)) (node (node (lf 10876100109) (lf 7895338547451928) (lf 10876100109) (lf 10876100109)) (node (lf 16792832795812) (lf 64077428) (lf 16792832795812) (lf 16792832795812)) (lf 128723) (lf 197927)) (node (node (lf 9857679021583368) (lf 8948671500015646) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 130751) (lf 25538100236) (lf 130751) (lf 130751)) (lf 64346853) (lf 205711)) (node (node (lf 5262036981152760836) (lf 7473128763594796) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 53843595) (lf 6626913899537428) (lf 53843595) (lf 53843595)) (lf 17074789935) (lf 99886))))) (node (node (node (node (node (lf 71301) (lf 47793718) (lf 71301) (lf 71301)) (node (lf 24337795717) (lf 7895478670761004) (lf 24337795717) (lf 24337795717)) (node (lf 14651005509) (lf 15962810118164) (lf 14651005509) (lf 14651005509)) (lf 62770895)) (node (node (lf 27017945737) (lf 7191375148781584) (lf 27017945737) (lf 27017945737)) (node (lf 31859235493) (lf 30118297676) (lf 31859235493) (lf 31859235493)) (node (lf 61017) (lf 15965226037286) (lf 61017) (lf 61017)) (lf 17144231350488)) (node (node (lf 18702439554060) (lf 27688737816) (lf 18702439554060) (lf 18702439554060)) (node (lf 7664854567) (lf 18826139656) (lf 7664854567) (lf 7664854567)) (lf 8811378329097370) (lf 197931)) (node (node (lf 21649238665) (lf 7190002638284830) (lf 21649238665) (lf 21649238665)) (node (lf 66944695) (lf 31980575756) (lf 66944695) (lf 66944695)) (lf 60132005) (lf 205173))) (node (node (node (lf 9703941) (lf 58803808) (lf 9703941) (lf 9703941)) (node (lf 15829951401634) (lf 14595931543598) (lf 15829951401634) (lf 15829951401634)) (node (lf 16247378249868) (lf 12942120613930) (lf 16247378249868) (lf 16247378249868)) (lf 64874163)) (node (node (lf 40705675) (lf 14039194286104) (lf 40705675) (lf 40705675)) (node (lf 91699) (lf 58527752) (lf 91699) (lf 91699)) (node (lf 126663) (lf 8386822664648746) (lf 126663) (lf 126663)) (lf 33354337)) (node (node (lf 76309) (lf 44060700) (lf 76309) (lf 76309)) (node (lf 7664325145) (lf 6626087655197704) (lf 7664325145) (lf 7664325145)) (lf 114383) (lf 205117)) (node (node (lf 79499) (lf 8952244912832542) (lf 79499) (lf 79499)) (node (lf 5840189336398889988) (lf 16376747580430) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 12674634408839208) (lf 26210229264))) (node (node (node (lf 51718789) (lf 17061789054992) (lf 51718789) (lf 51718789)) (node (lf 31317118629) (lf 8950598598168628) (lf 31317118629) (lf 31317118629)) (node (lf 10892384841) (lf 16243071440956) (lf 10892384841) (lf 10892384841)) (lf 17075377129652)) (node (node (lf 27560059533) (lf 7892864646271000) (lf 27560059533) (lf 27560059533)) (node (lf 8201201189) (lf 29973626916) (lf 8201201189) (lf 8201201189)) (node (lf 56994505) (lf 31724722236) (lf 56994505) (lf 56994505)) (lf 211217)) (node (node (lf 14588969297028) (lf 17066889341980) (lf 14588969297028) (lf 14588969297028)) (node (lf 50161323) (lf 19095624716) (lf 50161323) (lf 50161323)) (lf 124645) (lf 210255)) (node (node (lf 25677872783) (lf 7895065817026600) (lf 25677872783) (lf 25677872783)) (node (lf 60661447) (lf 42018836) (lf 60661447) (lf 60661447)) (lf 33481396905) (lf 26213891100))) (node (node (node (lf 70153) (lf 7048713514014736) (lf 70153) (lf 70153)) (node (lf 8199099941) (lf 8952248134058038) (lf 8199099941) (lf 8199099941)) (node (lf 108179) (lf 32792176676) (lf 108179) (lf 108179)) (lf 66973367)) (node (node (lf 27821153927) (lf 7893689279997976) (lf 27821153927) (lf 27821153927)) (node (lf 5552520258781464596) (lf 114232) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 38427) (lf 15968178829368) (lf 38427) (lf 38427)) (lf 210207)) (node (node (lf 41758343) (lf 11566090571806) (lf 41758343) (lf 41758343)) (node (lf 96949) (lf 22048425996) (lf 96949) (lf 96949)) (lf 27576869) (lf 217441)) (node (node (lf 59064977) (lf 17477865593900) (lf 59064977) (lf 59064977)) (node (lf 31325522569) (lf 8315214016566292) (lf 31325522569) (lf 31325522569)) (lf 121453) (lf 44123688)))) (node (node (node (node (lf 71303) (lf 14183106911304) (lf 71303) (lf 71303)) (node (lf 8034429471640226) (lf 8740315924047916) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5984586550283113540) (lf 8597925945964564) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 62511336)) (node (node (lf 7047339141565572) (lf 8950593766330384) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16241060825228) (lf 30118821966) (lf 16241060825228) (lf 16241060825228)) (node (lf 6165082517612825622) (lf 8386822127777830) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66975467)) (node (node (lf 21647138445) (lf 8951419473799192) (lf 21647138445) (lf 21647138445)) (node (lf 24608853655) (lf 9639001331720) (lf 24608853655) (lf 24608853655)) (lf 24422989) (lf 216367)) (node (node (lf 11015690987656) (lf 24469072926) (lf 11015690987656) (lf 11015690987656)) (node (lf 97468) (lf 12938067865612) (lf 97468) (lf 97468)) (lf 29150759) (lf 214393))) (node (node (node (lf 18094597) (lf 66668158) (lf 18094597) (lf 18094597)) (node (lf 86569) (lf 54041646) (lf 86569) (lf 86569)) (node (lf 6020685853485732934) (lf 49365052) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16271059509)) (node (node (lf 53302923) (lf 6062590089247768) (lf 53302923) (lf 53302923)) (node (lf 48065203) (lf 55384076) (lf 48065203) (lf 48065203)) (node (lf 111193) (lf 31185227826) (lf 111193) (lf 111193)) (lf 205711)) (node (node (lf 11422413333) (lf 17065547159580) (lf 11422413333) (lf 11422413333)) (node (lf 10981448363298840) (lf 35680264) (lf 10981448363298840) (lf 10981448363298840)) (lf 12391577405141072) (lf 198981)) (node (node (lf 9998687764228108) (lf 12529507523624) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 30791801541) (lf 6696457205206030) (lf 30791801541) (lf 30791801541)) (lf 12674634408300584) (lf 42803216))) (node (node (node (lf 10228231) (lf 10877016751120) (lf 10228231) (lf 10228231)) (node (lf 31182900388) (lf 28501387316) (lf 31182900388) (lf 31182900388)) (node (lf 10892382737) (lf 22323153956) (lf 10892382737) (lf 10892382737)) (lf 17075373451444)) (node (node (lf 14041896524426) (lf 7259820821862424) (lf 14041896524426) (lf 14041896524426)) (node (lf 15717393957) (lf 15347303339044) (lf 15717393957) (lf 15717393957)) (node (lf 65389273) (lf 32798992446) (lf 65389273) (lf 65389273)) (lf 205077)) (node (node (lf 14592728181380) (lf 15420031537180) (lf 14592728181380) (lf 14592728181380)) (node (lf 65896107) (lf 10189287729164) (lf 65896107) (lf 65896107)) (lf 124647) (lf 201041)) (node (node (lf 7824008820896918) (lf 8950871865464872) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 10890808901) (lf 13078214245396) (lf 10890808901) (lf 10890808901)) (lf 28628523) (lf 28505319452))) (node (node (node (lf 9808654857) (lf 23123220496) (lf 9808654857) (lf 9808654857)) (node (lf 14645746219) (lf 7895482428857416) (lf 14645746219) (lf 14645746219)) (node (lf 6128138514200037396) (lf 12941289091108) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 31780469)) (node (node (lf 7258857692533894) (lf 7190139271932952) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32930883237) (lf 58558532) (lf 32930883237) (lf 32930883237)) (node (lf 113355) (lf 8176268602279996) (lf 113355) (lf 113355)) (lf 218399)) (node (node (lf 78361) (lf 22590017566) (lf 78361) (lf 78361)) (node (lf 97855) (lf 8596275604768780) (lf 97855) (lf 97855)) (lf 30722629) (lf 201065)) (node (node (lf 22051) (lf 7471616935095340) (lf 22051) (lf 22051)) (node (lf 15969948371080) (lf 25540197396) (lf 15969948371080) (lf 15969948371080)) (lf 62248653) (lf 51206188)))) (node (node (node (node (lf 83595) (lf 17481633430600) (lf 83595) (lf 83595)) (node (lf 85543) (lf 34136456236) (lf 85543) (lf 85543)) (node (lf 31867640517) (lf 8601224480872468) (lf 31867640517) (lf 31867640517)) (lf 122088)) (node (node (lf 7048439728771716) (lf 8739899849088016) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6319525391) (lf 30120394836) (lf 6319525391) (lf 6319525391)) (node (lf 126681) (lf 25545964586) (lf 126681) (lf 126681)) (lf 130687)) (node (node (lf 21512920204) (lf 33325903896) (lf 21512920204) (lf 21512920204)) (node (lf 16929599868054) (lf 10188750858248) (lf 16929599868054) (lf 16929599868054)) (lf 59095757) (lf 210231)) (node (node (lf 14864921996424) (lf 8950595645378590) (lf 14864921996424) (lf 14864921996424)) (node (lf 96416) (lf 8597924872222732) (lf 96416) (lf 96416)) (lf 61197991) (lf 213919))) (node (node (node (lf 37032581) (lf 7188076613873680) (lf 37032581) (lf 37032581)) (node (lf 7661178377) (lf 58769454) (lf 7661178377) (lf 7661178377)) (node (lf 6020685853350202382) (lf 60899432) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33484564181)) (node (node (lf 10342375949) (lf 7188490004479000) (lf 10342375949) (lf 10342375949)) (node (lf 32662447763) (lf 16247763818508) (lf 32662447763) (lf 32662447763)) (node (lf 23374361) (lf 49839160) (lf 23374361) (lf 23374361)) (lf 198921)) (node (node (lf 24333593235) (lf 27669322780) (lf 24333593235) (lf 24333593235)) (node (lf 50166443) (lf 35692552) (lf 50166443) (lf 50166443)) (lf 30257297568) (lf 206149)) (node (node (lf 9998691925764108) (lf 7893691427481640) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8036082504795268) (lf 37265422) (lf 8036082504795268) (lf 8036082504795268)) (lf 33481412265) (lf 11222520970264))) (node (node (node (lf 39654023) (lf 21244165136) (lf 39654023) (lf 39654023)) (node (lf 87595) (lf 34138553396) (lf 87595) (lf 87595)) (node (lf 13040392721) (lf 23933772836) (lf 13040392721) (lf 13040392721)) (lf 33353271)) (node (node (lf 6316368399) (lf 23125317656) (lf 6316368399) (lf 6316368399)) (node (lf 15719494197) (lf 29973573668) (lf 15719494197) (lf 15719494197)) (node (lf 65385113) (lf 32811575406) (lf 65385113) (lf 65385113)) (lf 214297)) (node (node (lf 14433815) (lf 53516316) (lf 14433815) (lf 14433815)) (node (lf 17205419922586) (lf 8595176093132812) (lf 17205419922586) (lf 17205419922586)) (lf 120515) (lf 217429)) (node (node (lf 21650813585) (lf 28498241576) (lf 21650813585) (lf 21650813585)) (node (lf 10890807817) (lf 6274108103346196) (lf 10890807817) (lf 10890807817)) (lf 62248651) (lf 34142485532))) (node (node (node (lf 4758337233296296964) (lf 17061789064208) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14641547789) (lf 28506630216) (lf 14641547789) (lf 14641547789)) (node (lf 32941386389) (lf 8175715625236516) (lf 32941386389) (lf 32941386389)) (lf 31773241)) (node (node (lf 14177456166022) (lf 8739488605966360) (lf 14177456166022) (lf 14177456166022)) (node (lf 32932981397) (lf 61980268) (lf 32932981397) (lf 32932981397)) (lf 128735) (lf 204069)) (node (node (lf 9857674860046344) (lf 7259821627168798) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17062190623) (lf 23927481356) (lf 17062190623) (lf 17062190623)) (lf 64344805) (lf 199021)) (node (node (lf 87715) (lf 7895066353897516) (lf 87715) (lf 87715)) (node (lf 20748875) (lf 31982672916) (lf 20748875) (lf 20748875)) (lf 62233261) (lf 27431573550)))) (node (node (node (node (lf 6836920372497540) (lf 17482178690124) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5299825683971458054) (lf 47212590) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16247378252996) (lf 16789606033444) (lf 16247378252996) (lf 16247378252996)) (lf 64875251)) (node (node (lf 37558923) (lf 8952243033784336) (lf 37558923) (lf 37558923)) (node (lf 14914706983) (lf 8953903038656608) (lf 14914706983) (lf 14914706983)) (node (lf 108183) (lf 31720003626) (lf 108183) (lf 108183)) (lf 17557085609182)) (node (node (lf 39660179) (lf 17063668104220) (lf 39660179) (lf 39660179)) (node (lf 16255315509) (lf 11288262494216) (lf 16255315509) (lf 16255315509)) (lf 48719) (lf 208185)) (node (node (lf 41760403) (lf 27690310686) (lf 41760403) (lf 41760403)) (node (lf 104131) (lf 19901458446) (lf 104131) (lf 104131)) (lf 60657319) (lf 217471))) (node (node (node (lf 39131781) (lf 11839088900112) (lf 39131781) (lf 39131781)) (node (lf 14107824677) (lf 7471618008837172) (lf 14107824677) (lf 14107824677)) (node (lf 15283559959694) (lf 23932727346) (lf 15283559959694) (lf 15283559959694)) (lf 33484556981)) (node (node (lf 4830535838627795972) (lf 21246262296) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8202250803) (lf 58530830) (lf 8202250803) (lf 8202250803)) (node (lf 31765065) (lf 64022584) (lf 31765065) (lf 31765065)) (lf 203021)) (node (node (lf 28628560517) (lf 34124356636) (lf 28628560517) (lf 28628560517)) (node (lf 49637019) (lf 15961199505416) (lf 49637019) (lf 49637019)) (lf 54887) (lf 214345)) (node (node (lf 10069198377858062) (lf 7893828866436136) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 20746823) (lf 8386818906552334) (lf 20746823) (lf 20746823)) (lf 33481411241) (lf 15419375140888))) (node (node (node (lf 43851399) (lf 7892863572529168) (lf 43851399) (lf 43851399)) (node (lf 61692587) (lf 27696602166) (lf 61692587) (lf 61692587)) (node (lf 43603) (lf 43032612) (lf 43603) (lf 43603)) (lf 65400503)) (node (node (lf 4866635141830415366) (lf 7049264343574552) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8201194005) (lf 55399466) (lf 8201194005) (lf 8201194005)) (node (lf 42571) (lf 8597929972496434) (lf 42571) (lf 42571)) (lf 211229)) (node (node (lf 40185479) (lf 58769436) (lf 40185479) (lf 40185479)) (node (lf 8201198109) (lf 21511565324) (lf 8201198109) (lf 8201198109)) (lf 8530729332999330) (lf 207763)) (node (node (lf 59064991) (lf 34135407656) (lf 59064991) (lf 59064991)) (node (lf 5912387943877872708) (lf 8385170444404756) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 62772907) (lf 51199006))) (node (node (node (lf 27017941639) (lf 24196966416) (lf 27017941639) (lf 27017941639)) (node (lf 25412589197) (lf 7895482965728332) (lf 25412589197) (lf 25412589197)) (node (lf 8600134121530516) (lf 43544614) (lf 8600134121530516) (lf 8600134121530516)) (lf 33484559065)) (node (node (lf 10876100105) (lf 8739763483875352) (lf 10876100105) (lf 10876100105)) (node (lf 16792832795796) (lf 29977243698) (lf 16792832795796) (lf 16792832795796)) (lf 108187) (lf 200999)) (node (node (lf 9857679021582344) (lf 15414394379294) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50163359) (lf 26343409676) (lf 50163359) (lf 50163359)) (lf 62245573) (lf 209263)) (node (node (lf 5263726381306497570) (lf 8739766168229932) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 61710027) (lf 8315763772384276) (lf 61710027) (lf 61710027)) (lf 12886153764588590) (lf 34142485550))))) (node (node (node (node (node (lf 75397) (lf 51211318) (lf 75397) (lf 75397)) (node (lf 30783394469) (lf 8739903607184428) (lf 30783394469) (lf 30783394469)) (node (lf 10891856397) (lf 16237689073684) (lf 10891856397) (lf 10891856397)) (lf 66969295)) (node (node (lf 27022140041) (lf 7472850127589392) (lf 27022140041) (lf 27022140041)) (node (lf 31855037069) (lf 33339535436) (lf 31855037069) (lf 31855037069)) (node (lf 45591) (lf 6697972254930982) (lf 45591) (lf 45591)) (lf 33484820696)) (node (node (lf 18702439554056) (lf 7895888303269912) (lf 18702439554056) (lf 18702439554056)) (node (lf 5588619561984091158) (lf 9638995040264) (lf 5588619561984091158) (lf 5588619561984091158)) (lf 25475669) (lf 199979)) (node (node (lf 29167530645) (lf 8738115021727774) (lf 29167530645) (lf 29167530645)) (node (lf 66944671) (lf 32785885196) (lf 66944671) (lf 66944671)) (lf 118375) (lf 207221))) (node (node (node (lf 18092549) (lf 58820192) (lf 18092549) (lf 18092549)) (node (lf 15828072088710) (lf 17069842143278) (lf 15828072088710) (lf 15828072088710)) (node (lf 14919441991) (lf 16240655521834) (lf 14919441991) (lf 14919441991)) (lf 8813030826419378)) (node (node (lf 44899979) (lf 39860248) (lf 44899979) (lf 44899979)) (node (lf 10774259140945442) (lf 15343538936844) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 102039) (lf 46690354) (lf 102039) (lf 102039)) (lf 100724832)) (node (node (lf 3898878469) (lf 12530044393500) (lf 3898878469) (lf 3898878469)) (node (lf 16255314473) (lf 8174200038640648) (lf 16255314473) (lf 16255314473)) (lf 130783) (lf 207165)) (node (node (lf 8194897421) (lf 33327476766) (lf 8194897421) (lf 8194897421)) (node (lf 5840189336935760900) (lf 22048950286) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 12673603213496360) (lf 13770105589776))) (node (node (node (lf 51726981) (lf 37763088) (lf 51726981) (lf 51726981)) (node (lf 31317118601) (lf 7473129837336628) (lf 31317118601) (lf 31317118601)) (node (lf 13040393805) (lf 16792827258940) (lf 13040393805) (lf 13040393805)) (lf 17075377121460)) (node (node (lf 11839114384516) (lf 8737289582694424) (lf 11839114384516) (lf 11839114384516)) (node (lf 8201201173) (lf 114336) (lf 8201201173) (lf 8201201173)) (node (lf 65385173) (lf 31993158716) (lf 65385173) (lf 65385173)) (lf 216337)) (node (node (lf 14592728181394) (lf 47737884) (lf 14592728181394) (lf 14592728181394)) (node (lf 50161307) (lf 9776977157132) (lf 50161307) (lf 50161307)) (lf 117443) (lf 215375)) (node (node (lf 25677346447) (lf 26887622696) (lf 25677346447) (lf 25677346447)) (node (lf 54365831) (lf 12253580518420) (lf 54365831) (lf 54365831)) (lf 8741766846058664) (lf 51141660))) (node (node (node (lf 5509489161) (lf 7259819748120592) (lf 5509489161) (lf 5509489161)) (node (lf 6051088909) (lf 33333768246) (lf 6051088909) (lf 6051088909)) (node (lf 109141) (lf 12254093272100) (lf 109141) (lf 109141)) (lf 64868023)) (node (node (lf 27824824975) (lf 8738114216421400) (lf 27824824975) (lf 27824824975)) (node (lf 25414690469) (lf 55408700) (lf 25414690469) (lf 25414690469)) (node (lf 63003) (lf 16792815695928) (lf 63003) (lf 63003)) (lf 213279)) (node (node (lf 48053911) (lf 6415121812836382) (lf 48053911) (lf 48053911)) (node (lf 96941) (lf 6274107029604364) (lf 96941) (lf 96941)) (lf 30726757) (lf 220075)) (node (node (lf 15414813339792) (lf 24204306476) (lf 15414813339792) (lf 15414813339792)) (node (lf 31329718921) (lf 23929578516) (lf 31329718921) (lf 31329718921)) (lf 25028547102764) (lf 51204136)))) (node (node (node (node (lf 75399) (lf 14595423774792) (lf 75399) (lf 75399)) (node (lf 8033879178167428) (lf 28499290156) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5984022775292528652) (lf 13488902670356) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62511336)) (node (node (lf 7048438653193348) (lf 7895337473710096) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16243074880652) (lf 33340059726) (lf 16243074880652) (lf 16243074880652)) (node (lf 111315) (lf 23935345706) (lf 111315) (lf 111315)) (lf 130811)) (node (node (lf 21647138441) (lf 8741137873420312) (lf 21647138441) (lf 21647138441)) (node (lf 13081309170838) (lf 19094576136) (lf 13081309170838) (lf 13081309170838)) (lf 24422941) (lf 197939)) (node (node (lf 7610840062175368) (lf 8949358694788126) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 49903776) (lf 15961736376332) (lf 49903776) (lf 49903776)) (lf 62771943) (lf 215971))) (node (node (node (lf 9710085) (lf 66684542) (lf 9710085) (lf 9710085)) (node (lf 7661178405) (lf 17070915889198) (lf 7661178405) (lf 7661178405)) (node (lf 6020121941324106766) (lf 49889342) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 13096848487663668)) (node (node (lf 7118946179815563) (lf 10878090492952) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32662973107) (lf 58529804) (lf 32662973107) (lf 32662973107)) (node (lf 25473621) (lf 31722100786) (lf 25473621) (lf 25473621)) (lf 207763)) (node (node (lf 11422415381) (lf 45111324) (lf 11422415381) (lf 11422415381)) (node (lf 10985778093516840) (lf 25268615176) (lf 10985778093516840) (lf 10985778093516840)) (lf 30257297624) (lf 200005)) (node (node (lf 9998691925767188) (lf 15415736556584) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 28642216581) (lf 22854259726) (lf 28642216581) (lf 28642216581)) (lf 65393383) (lf 51191824))) (node (node (node (lf 10231303) (lf 6414432739015696) (lf 10231303) (lf 10231303)) (node (lf 15965644998792) (lf 8951423231895604) (lf 15965644998792) (lf 15965644998792)) (node (lf 13040393745) (lf 8174203796737060) (lf 13040393745) (lf 13040393745)) (lf 126583)) (node (node (lf 14041895736452) (lf 7470927055968280) (lf 14041895736452) (lf 14041895736452)) (node (lf 15717393941) (lf 55396388) (lf 15717393941) (lf 15717393941)) (node (lf 59093657) (lf 31726819396) (lf 59093657) (lf 59093657)) (lf 206101)) (node (node (lf 77335) (lf 52465692) (lf 77335) (lf 77335)) (node (lf 13081980261530) (lf 6624851241478156) (lf 13081980261530) (lf 13081980261530)) (lf 118467) (lf 211285)) (node (node (lf 7824008820896910) (lf 7895478133890088) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 9816541705) (lf 13490531108884) (lf 9816541705) (lf 9816541705)) (lf 29152811) (lf 30115938332))) (node (node (node (lf 4757210232804084740) (lf 8948669620967440) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14641550861) (lf 8739907365280840) (lf 14641550861) (lf 14641550861)) (node (lf 6128983214411523092) (lf 13078728568868) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 31779433)) (node (node (lf 14175577117830) (lf 24467500056) (lf 14175577117830) (lf 14175577117830)) (node (lf 32930883221) (lf 114256) (lf 32930883221) (lf 32930883221)) (node (lf 128733) (lf 15968178839612) (lf 128733) (lf 128733)) (lf 220447)) (node (node (lf 7656975881) (lf 8948396622106654) (lf 7656975881) (lf 7656975881)) (node (lf 8470158879) (lf 22316862476) (lf 8470158879) (lf 8470158879)) (lf 30722597) (lf 204137)) (node (node (lf 26147) (lf 24472742956) (lf 26147) (lf 26147)) (node (lf 8177644761352328) (lf 26345506836) (lf 8177644761352328) (lf 8177644761352328)) (lf 62248621) (lf 26219669550)))) (node (node (node (node (lf 99979) (lf 17481641819208) (lf 99979) (lf 99979)) (node (lf 7394316839) (lf 12531118139438) (lf 7394316839) (lf 7394316839)) (node (lf 29715958413) (lf 43073572) (lf 29715958413) (lf 29715958413)) (lf 121064)) (node (node (lf 3938827) (lf 27686640656) (lf 3938827) (lf 3938827)) (node (lf 14910510631) (lf 33341632596) (lf 14910510631) (lf 14910510631)) (node (lf 111255) (lf 26351274026) (lf 111255) (lf 111255)) (lf 33353279)) (node (node (lf 21512920200) (lf 8953893374980120) (lf 21512920200) (lf 21512920200)) (node (lf 16930540702870) (lf 42012680) (lf 16930540702870) (lf 16930540702870)) (lf 58043085) (lf 214327)) (node (node (lf 14864921995400) (lf 8739764289181726) (lf 14864921995400) (lf 14864921995400)) (node (lf 35395) (lf 13487828928524) (lf 35395) (lf 35395)) (lf 62770887) (lf 210303))) (node (node (node (lf 39129733) (lf 7469551592681488) (lf 39129733) (lf 39129733)) (node (lf 14107824679) (lf 17484844941358) (lf 14107824679) (lf 14107824679)) (node (lf 32132404879) (lf 61948012) (lf 32132404879) (lf 32132404879)) (lf 33484564149)) (node (node (lf 10346570253) (lf 7258858749180952) (lf 10346570253) (lf 10346570253)) (node (lf 63794867) (lf 16385202773004) (lf 63794867) (lf 63794867)) (node (lf 25473609) (lf 41016) (lf 25473609) (lf 25473609)) (lf 201993)) (node (node (lf 28628560531) (lf 30089960476) (lf 28628560531) (lf 28628560531)) (node (lf 50166427) (lf 31174217736) (lf 50166427) (lf 50166427)) (lf 30257295520) (lf 209221)) (node (node (lf 81439) (lf 8738116363905064) (lf 81439) (lf 81439)) (node (lf 8036632260609156) (lf 31712663566) (lf 8036632260609156) (lf 8036632260609156)) (lf 65393381) (lf 13421544225816))) (node (node (node (lf 43848327) (lf 8947707548285968) (lf 43848327) (lf 43848327)) (node (lf 5372023466279846922) (lf 8739492632498230) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 13040390673) (lf 43020324) (lf 13040390673) (lf 13040390673)) (lf 65400563)) (node (node (lf 10611335695) (lf 12527360039960) (lf 10611335695) (lf 10611335695)) (node (lf 7664323093) (lf 16247770109988) (lf 7664323093) (lf 7664323093)) (node (lf 8741146621743256) (lf 12943168139314) (lf 8741146621743256) (lf 8741146621743256)) (lf 217369)) (node (node (lf 14429703) (lf 54041628) (lf 14429703) (lf 14429703)) (node (lf 17205148865690) (lf 11703822603276) (lf 17205148865690) (lf 17205148865690)) (lf 120483) (lf 221525)) (node (node (lf 42286745) (lf 30108860456) (lf 42286745) (lf 42286745)) (node (lf 11964549641) (lf 11289873106964) (lf 11964549641) (lf 11964549641)) (lf 62248619) (lf 13770109259806))) (node (node (node (lf 20573393543) (lf 37772304) (lf 20573393543) (lf 20573393543)) (node (lf 14645746189) (lf 30117249096) (lf 14645746189) (lf 14645746189)) (node (lf 32939281045) (lf 8597928093448228) (lf 32939281045) (lf 32939281045)) (lf 31765049)) (node (node (lf 74257) (lf 26883428376) (lf 74257) (lf 74257)) (node (lf 32930876053) (lf 62504558) (lf 32930876053) (lf 32930876053)) (lf 114331) (lf 207141)) (node (node (lf 9857679021583380) (lf 8737565265909790) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 97975) (lf 36728844) (lf 97975) (lf 97975)) (lf 61196997) (lf 203117)) (node (node (lf 91811) (lf 8739491290320940) (lf 91811) (lf 91811)) (node (lf 54368971) (lf 32787982356) (lf 54368971) (lf 54368971)) (lf 16317982808236) (lf 30115938350)))) (node (node (node (node (lf 68101) (lf 54101582) (lf 68101) (lf 68101)) (node (lf 24606232199) (lf 17478939338798) (lf 24606232199) (lf 24606232199)) (node (lf 15145852569740) (lf 43597862) (lf 15145852569740) (lf 15145852569740)) (lf 65923827)) (node (node (lf 40704651) (lf 33323806736) (lf 40704651) (lf 40704651)) (node (lf 14910508559) (lf 34150087776) (lf 14910508559) (lf 14910508559)) (node (lf 114375) (lf 32793749546) (lf 114375) (lf 114375)) (lf 17557085600958)) (node (node (lf 40708755) (lf 41434140) (lf 40708755) (lf 40708755)) (node (lf 7664849433) (lf 6625950216243208) (lf 7664849433) (lf 7664849433)) (lf 65119) (lf 198973)) (node (node (lf 41760395) (lf 28495620126) (lf 41760395) (lf 41760395)) (node (lf 100933) (lf 8595176361568270) (lf 100933) (lf 100933)) (lf 8671741968485542) (lf 201089))) (node (node (node (lf 43326085) (lf 19339425808) (lf 43326085) (lf 43326085)) (node (lf 14103628297) (lf 24474840116) (lf 14103628297) (lf 14103628297)) (node (lf 16385086166158) (lf 25274906680) (lf 16385086166158) (lf 16385086166158)) (lf 33484548789)) (node (node (lf 27552717451) (lf 8947708622027800) (lf 27552717451) (lf 27552717451)) (node (lf 7664330277) (lf 55388180) (lf 7664330277) (lf 7664330277)) (node (lf 23368217) (lf 26355992636) (lf 23368217) (lf 23368217)) (lf 206093)) (node (node (lf 28635902613) (lf 12531118139420) (lf 28635902613) (lf 28635902613)) (node (lf 65895091) (lf 6909074462504968) (lf 65895091) (lf 65895091)) (lf 58983) (lf 216393)) (node (node (lf 10069198377856014) (lf 24471694376) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 54366919) (lf 8598062579612686) (lf 54366919) (lf 54366919)) (lf 65393353) (lf 42807320))) (node (node (node (lf 52240007) (lf 22586347536) (lf 52240007) (lf 52240007)) (node (lf 61691531) (lf 28501911606) (lf 61691531) (lf 61691531)) (node (lf 109267) (lf 31181557796) (lf 109267) (lf 109267)) (lf 66973427)) (node (node (lf 21378702987) (lf 7190001832978456) (lf 21378702987) (lf 21378702987)) (node (lf 15719492133) (lf 58545194) (lf 15719492133) (lf 15719492133)) (node (lf 63059) (lf 8601228507404338) (lf 63059) (lf 63059)) (lf 212253)) (node (node (lf 48050839) (lf 17484844941340) (lf 48050839) (lf 48050839)) (node (lf 21723555584028) (lf 12940773193740) (lf 21723555584028) (lf 21723555584028)) (lf 28627557) (lf 211297)) (node (node (lf 42283665) (lf 12530044394540) (lf 42283665) (lf 42283665)) (node (lf 5911824443228325896) (lf 8596276678510612) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 65918635) (lf 17480961031198))) (node (node (node (lf 20573393541) (lf 7893825645210640) (lf 20573393541) (lf 20573393541)) (node (lf 31859235499) (lf 8739907902151756) (lf 31859235499) (lf 31859235499)) (node (lf 8599858840176788) (lf 25276479526) (lf 8599858840176788) (lf 8599858840176788)) (lf 17144231350488)) (node (node (lf 10876099081) (lf 27420301336) (lf 10876099081) (lf 10876099081)) (node (lf 16792832788628) (lf 16247773780018) (lf 16792832788628) (lf 16792832788628)) (lf 128715) (lf 202023)) (node (node (lf 21649239701) (lf 17063668112414) (lf 21649239701) (lf 21649239701)) (node (lf 66944695) (lf 36741132) (lf 66944695) (lf 66944695)) (lf 62245541) (lf 218023)) (node (node (lf 5263725831013024772) (lf 27425544236) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 54367883) (lf 8597238751192084) (lf 54367883) (lf 54367883)) (lf 66969323) (lf 47269428))))) (node (node (node (node (node (lf 83589) (lf 17480967322678) (lf 83589) (lf 83589)) (node (lf 24338844293) (lf 27693980716) (lf 24338844293) (lf 24338844293)) (node (lf 14651005453) (lf 16375128551444) (lf 14651005453) (lf 14651005453)) (lf 17486886587598)) (node (node (lf 27022144137) (lf 8739487532224528) (lf 27022144137) (lf 27022144137)) (node (lf 12942525941900) (lf 34144844876) (lf 12942525941900) (lf 12942525941900)) (node (lf 36375) (lf 6909078489036838) (lf 36375) (lf 36375)) (lf 33484296408)) (node (node (lf 18702439553032) (lf 8740313239693336) (lf 18702439553032) (lf 18702439553032)) (node (lf 5588619561984085014) (lf 6624300948789256) (lf 5588619561984085014) (lf 5588619561984085014)) (lf 25475661) (lf 203051)) (node (node (lf 29165431433) (lf 24200636446) (lf 29165431433) (lf 29165431433)) (node (lf 50166433) (lf 12250872046604) (lf 50166433) (lf 50166433)) (lf 29151847) (lf 209269))) (node (node (node (lf 5511685) (lf 17484863044704) (lf 5511685) (lf 5511685)) (node (lf 8104935117636742) (lf 53516334) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10892381711) (lf 46743602) (lf 10892381711) (lf 10892381711)) (lf 125557)) (node (node (lf 53288587) (lf 17475181230104) (lf 53288587) (lf 53288587)) (node (lf 5516420680164066322) (lf 15346491738124) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126615) (lf 25279625266) (lf 126615) (lf 126615)) (lf 199555)) (node (node (lf 7121154581) (lf 14041878648860) (lf 7121154581) (lf 7121154581)) (node (lf 16255314457) (lf 22852686856) (lf 16255314457) (lf 16255314457)) (lf 114335) (lf 209815)) (node (node (lf 8194894349) (lf 34132786206) (lf 8194894349) (lf 8194894349)) (node (lf 28642218693) (lf 22317386766) (lf 28642218693) (lf 28642218693)) (lf 6489412817325690920) (lf 14044983498768))) (node (node (node (lf 69127) (lf 17474107488272) (lf 69127) (lf 69127)) (node (lf 31317117577) (lf 27427641396) (lf 31317117577) (lf 31317117577)) (node (lf 10892384785) (lf 16380778830910) (lf 10892384785) (lf 10892384785)) (lf 8742593090398388)) (node (node (lf 14038137640068) (lf 22588444696) (lf 14038137640068) (lf 14038137640068)) (node (lf 15719492147) (lf 29977296946) (lf 15719492147) (lf 15719492147)) (node (lf 56994457) (lf 32798468156) (lf 56994457) (lf 56994457)) (lf 220433)) (node (node (lf 7471476828873860) (lf 17479207775260) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 65896115) (lf 19900934156) (lf 65896115) (lf 65896115)) (lf 117411) (lf 216399)) (node (node (lf 25677344399) (lf 8950596987555880) (lf 25677344399) (lf 25677344399)) (node (lf 8106588688450694) (lf 21513662484) (lf 8106588688450694) (lf 8106588688450694)) (lf 120427) (lf 26894700572))) (node (node (node (lf 9804456457) (lf 7893138450438160) (lf 9804456457) (lf 9804456457)) (node (lf 14641550885) (lf 34139077686) (lf 14641550885) (lf 14641550885)) (node (lf 15725791765) (lf 6626916047021092) (lf 15725791765) (lf 15725791765)) (lf 8953906156129462)) (node (node (lf 27824823943) (lf 24199063576) (lf 27824823943) (lf 27824823943)) (node (lf 32932981427) (lf 58554428) (lf 32932981427) (lf 32932981427)) (node (lf 114397) (lf 16799258171448) (lf 114397) (lf 114397)) (lf 215327)) (node (node (lf 48049799) (lf 7048440515153950) (lf 48049799) (lf 48049799)) (node (lf 49638061) (lf 11288799365132) (lf 49638061) (lf 49638061)) (lf 28625477) (lf 221537)) (node (node (lf 18979) (lf 7049404466883628) (lf 18979) (lf 18979)) (node (lf 15971962424516) (lf 38826004) (lf 15971962424516) (lf 15971962424516)) (lf 12814616116631596) (lf 15419380383788)))) (node (node (node (node (lf 99975) (lf 15420057501768) (lf 99975) (lf 99975)) (node (lf 8034428933981316) (lf 30109909036) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 31863445189) (lf 8176263233570836) (lf 31863445189) (lf 31863445189)) (lf 62511336)) (node (node (lf 7048439726935172) (lf 8739762410133520) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16243074877580) (lf 34145369166) (lf 16243074877580) (lf 16243074877580)) (node (lf 114393) (lf 44593194) (lf 114393) (lf 114393)) (lf 128755)) (node (node (lf 21647137417) (lf 30104666136) (lf 21647137417) (lf 21647137417)) (node (lf 16930540709030) (lf 11015016163336) (lf 16930540709030) (lf 16930540709030)) (lf 24418845) (lf 199987)) (node (node (lf 14864921996436) (lf 8739489411272734) (lf 14864921996436) (lf 14864921996436)) (node (lf 49903776) (lf 16786373242892) (lf 49903776) (lf 49903776)) (lf 64869095) (lf 199555))) (node (node (node (lf 18098693) (lf 10464695169040) (lf 18098693) (lf 18098693)) (node (lf 5513169417) (lf 55617582) (lf 5513169417) (lf 5513169417)) (node (lf 6020685853485732878) (lf 51462212) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 6705586425683814452)) (node (node (lf 72205) (lf 6344065068055576) (lf 72205) (lf 72205)) (node (lf 47539859) (lf 29967294476) (lf 47539859) (lf 47539859)) (node (lf 23374409) (lf 32795846706) (lf 23374409) (lf 23374409)) (lf 209815)) (node (node (lf 4974933052512019460) (lf 26862443548) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 10985778092986392) (lf 25537051656) (lf 10985778092986392) (lf 10985778092986392)) (lf 15491736383648) (lf 202053)) (node (node (lf 9998691925767180) (lf 44063784) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8036632798268098) (lf 6626363338413070) (lf 8036632798268098) (lf 8036632798268098)) (lf 61198025) (lf 17480957361168))) (node (node (node (lf 18619911) (lf 7892176377756688) (lf 18619911) (lf 18619911)) (node (lf 31182900360) (lf 30112006196) (lf 31182900360) (lf 31182900360)) (node (lf 13040392777) (lf 8596416264948772) (lf 13040392777) (lf 13040392777)) (lf 33354359)) (node (node (lf 14041896524420) (lf 7893139524179992) (lf 14041896524420) (lf 14041896524420)) (node (lf 8202250789) (lf 58542116) (lf 8202250789) (lf 8202250789)) (node (lf 65385161) (lf 31736256616) (lf 65385161) (lf 65385161)) (lf 211225)) (node (node (lf 8139287) (lf 15420568410140) (lf 8139287) (lf 8139287)) (node (lf 17205419926698) (lf 6695219986180108) (lf 17205419926698) (lf 17205419926698)) (lf 118435) (lf 212309)) (node (node (lf 7824008820894862) (lf 27692932136) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 10890808841) (lf 16789066016788) (lf 10890808841) (lf 10890808841)) (lf 62773995) (lf 83484))) (node (node (node (lf 4758336132710927364) (lf 12526286298128) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8199096845) (lf 27701320776) (lf 8199096845) (lf 8199096845)) (node (lf 32940337861) (lf 15964957601828) (lf 32940337861) (lf 32940337861)) (lf 31779385)) (node (node (lf 14177456430730) (lf 7472851201331224) (lf 14177456430730) (lf 14177456430730)) (node (lf 25414683285) (lf 60931688) (lf 25414683285) (lf 25414683285)) (node (lf 113307) (lf 16380497272892) (lf 113307) (lf 113307)) (lf 198949)) (node (node (lf 7656974857) (lf 11840968480798) (lf 7656974857) (lf 7656974857)) (node (lf 17062194735) (lf 6626088192068620) (lf 17062194735) (lf 17062194735)) (lf 26511909) (lf 207209)) (node (node (lf 84643) (lf 8949360573836332) (lf 84643) (lf 84643)) (node (lf 15971962424456) (lf 31177363476) (lf 15971962424456) (lf 15971962424456)) (lf 62245581) (lf 26220194862)))) (node (node (node (node (lf 83603) (lf 14183643782220) (lf 83603) (lf 83603)) (node (lf 7394315783) (lf 14592710305838) (lf 7394315783) (lf 7394315783)) (node (lf 31863442061) (lf 12254120535076) (lf 31863442061) (lf 31863442061)) (lf 124531)) (node (node (lf 11278859) (lf 28491950096) (lf 11278859) (lf 11278859)) (node (lf 14914706987) (lf 34146942036) (lf 14914706987) (lf 14914706987)) (node (lf 108231) (lf 44605482) (lf 108231) (lf 108231)) (lf 33349183)) (node (node (lf 21512919176) (lf 34131213336) (lf 21512919176) (lf 21512919176)) (node (lf 7664855593) (lf 21510529032) (lf 7664855593) (lf 7664855593)) (lf 30122813644) (lf 219447)) (node (node (lf 79387) (lf 27421874206) (lf 79387) (lf 79387)) (node (lf 101059) (lf 16374054821900) (lf 101059) (lf 101059)) (lf 62770855) (lf 211867))) (node (node (node (lf 43324037) (lf 8736188997316624) (lf 43324037) (lf 43324037)) (node (lf 14103629321) (lf 65073198) (lf 14103629321) (lf 14103629321)) (node (lf 32132402831) (lf 62472302) (lf 32132402831) (lf 32132402831)) (lf 32947153589)) (node (node (lf 10346576397) (lf 7469964983286808) (lf 10346576397) (lf 10346576397)) (node (lf 8527149196461202) (lf 16795909023756) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 31769177) (lf 60870712) (lf 31769177) (lf 31769177)) (lf 206089)) (node (node (lf 28635900563) (lf 33317477404) (lf 28635900563) (lf 28635900563)) (node (lf 65896125) (lf 31711090696) (lf 65896125) (lf 65896125)) (lf 52837) (lf 211273)) (node (node (lf 10069194215795726) (lf 24203257896) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8036632797480068) (lf 19079917582) (lf 8036632797480068) (lf 8036632797480068)) (lf 61197001) (lf 13422886408216))) (node (node (node (lf 52236935) (lf 7189176125509648) (lf 52236935) (lf 52236935)) (node (lf 10492233332311050) (lf 26891292726) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11827525788405776) (lf 25275955236) (lf 11827525788405776) (lf 11827525788405776)) (lf 66974455)) (node (node (lf 10615529999) (lf 14588952206360) (lf 10615529999) (lf 10615529999)) (node (lf 15718443557) (lf 16797525927972) (lf 15718443557) (lf 15718443557)) (node (lf 47691) (lf 16241715605554) (lf 47691) (lf 47691)) (lf 218393)) (node (node (lf 40185491) (lf 55617564) (lf 40185491) (lf 40185491)) (node (lf 17205417301146) (lf 42014732) (lf 17205417301146) (lf 17205417301146)) (lf 124611) (lf 210263)) (node (node (lf 42286737) (lf 8952246255009832) (lf 42286737) (lf 42286737)) (node (lf 14112033289) (lf 6625951826855956) (lf 14112033289) (lf 14112033289)) (lf 65920747) (lf 14594742986782))) (node (node (node (lf 22720877191) (lf 17474107497488) (lf 22720877191) (lf 22720877191)) (node (lf 23264578189) (lf 33338486856) (lf 23264578189) (lf 23264578189)) (node (lf 8600134121530564) (lf 22860551206) (lf 8600134121530564) (lf 8600134121530564)) (lf 6777679273082794040)) (node (node (lf 2285640201) (lf 8950594840072216) (lf 2285640201) (lf 2285640201)) (node (lf 12943601780884) (lf 64071284) (lf 12943601780884) (lf 12943601780884)) (lf 108235) (lf 208165)) (node (node (lf 5047131659050690568) (lf 23126890526) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 97951) (lf 25269663756) (lf 97951) (lf 97951)) (lf 61196965) (lf 204141)) (node (node (lf 7125357093) (lf 26888671276) (lf 7125357093) (lf 7125357093)) (node (lf 61709003) (lf 12251945788436) (lf 61709003) (lf 61709003)) (lf 122479) (lf 83502)))) (node (node (node (node (lf 3412485) (lf 55658068) (lf 3412485) (lf 3412485)) (node (lf 31052354215) (lf 47737902) (lf 31052354215) (lf 31052354215)) (node (lf 16245364197516) (lf 22322114598) (lf 16245364197516) (lf 16245364197516)) (lf 64349875)) (node (node (lf 44898955) (lf 34129116176) (lf 44898955) (lf 44898955)) (node (lf 10629947297647630) (lf 34156379256) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 126687) (lf 6697972791801898) (lf 126687) (lf 126687)) (lf 17557083503806)) (node (node (lf 47000211) (lf 17475986537500) (lf 47000211) (lf 47000211)) (node (lf 16255315497) (lf 8174062599686152) (lf 16255315497) (lf 16255315497)) (lf 48671) (lf 199997)) (node (node (lf 81563) (lf 8741138678726686) (lf 81563) (lf 81563)) (node (lf 11428729413) (lf 42015758) (lf 11428729413) (lf 11428729413)) (lf 119401) (lf 13420736819216))) (node (node (node (lf 51714693) (lf 12526286288912) (lf 51714693) (lf 51714693)) (node (lf 14107824649) (lf 8949361647578164) (lf 14107824649) (lf 14107824649)) (node (lf 16385086164110) (lf 31180509240) (lf 16385086164110) (lf 16385086164110)) (lf 32943483573)) (node (node (lf 27560057483) (lf 6415121007530008) (lf 27560057483) (lf 27560057483)) (node (lf 7664330261) (lf 58533908) (lf 7664330261) (lf 7664330261)) (node (lf 31765017) (lf 49324092) (lf 31765017) (lf 31765017)) (lf 200975)) (node (node (lf 28635900549) (lf 47212572) (lf 28635900549) (lf 28635900549)) (node (lf 49632923) (lf 8175711867140104) (lf 49632923) (lf 49632923)) (lf 118501) (lf 212301)) (node (node (lf 5155429569463331854) (lf 8949360036965416) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 60658375) (lf 16374323257358) (lf 60658375) (lf 60658375)) (lf 65393321) (lf 51195928))) (node (node (node (lf 43855495) (lf 11839089432592) (lf 43855495) (lf 43855495)) (node (lf 16103487915146) (lf 8951423500331062) (lf 16103487915146) (lf 16103487915146)) (node (lf 108227) (lf 31718430756) (lf 108227) (lf 108227)) (lf 64874167)) (node (node (lf 27821153931) (lf 7260370577680408) (lf 27821153931) (lf 27821153931)) (node (lf 15719492117) (lf 16247771682858) (lf 15719492117) (lf 15719492117)) (node (lf 42523) (lf 13494268229688) (lf 42523) (lf 42523)) (lf 215325)) (node (node (lf 41758355) (lf 65073180) (lf 41758355) (lf 41758355)) (node (lf 42428819500) (lf 21511577612) (lf 42428819500) (lf 42428819500)) (lf 30724709) (lf 213345)) (node (node (lf 30241272465) (lf 14179318127660) (lf 30241272465) (lf 30241272465)) (node (lf 5912387943877872648) (lf 22318959636) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 61707947) (lf 13770111881256))) (node (node (node (lf 22720877189) (lf 24465402896) (lf 22720877189) (lf 22720877189)) (node (lf 31855040141) (lf 27702369356) (lf 31855040141) (lf 31855040141)) (node (lf 8600133718083732) (lf 43556902) (lf 8600133718083732) (lf 8600133718083732)) (lf 33484826856)) (node (node (lf 18693983049736) (lf 7895475986406424) (lf 18693983049736) (lf 18693983049736)) (node (lf 93751) (lf 16797529598002) (lf 93751) (lf 93751)) (lf 104091) (lf 204071)) (node (node (lf 20574972553) (lf 41442334) (lf 20574972553) (lf 20574972553)) (node (lf 66944671) (lf 31175266316) (lf 66944671) (lf 66944671)) (lf 64342725) (lf 200053)) (node (node (lf 24338846373) (lf 8950872402335788) (lf 24338846373) (lf 24338846373)) (node (lf 8247326714725514) (lf 12939141607444) (lf 8247326714725514) (lf 8247326714725514)) (lf 62772943) (lf 51210292))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b699f10c6c77a6e14107268810608b822a04d819a01f80761f4894a0c64f2f05996d9363ce523634e873cb8e850bdc3e66b442e30bd890a0b85c331b79c21241c90a241860d70bc8b6258825a3158a1a23648ef22e88ed70ac16622382056c6c8ba6c65c2724a894e3404cfb32c8b5a33e5bf32599bf1683d90211f9a0d708c42a1834e173be8e15707c2520d648f722e88f509fc27e09b8035706ca4e0b2833e0e85c171fa8a056c5c25a2868c566cf461f1ba8a426c5461b186894e1875c1328682520a79b51703c9da27786a16d7ca4e6d74a632908a616dfc9de2739b7d702ca422995c0703e80ea00d5c0322d873e2344e273cb8e25298c99a2984eaf3cb8eae2455bff32e8cc22ad5bfb29089922964f373cd8e8f3be8e8d6fdc0ce0bc560b05980ce5825bf309482e96fbc6fe2938d1a6f48d3923dc27a23d5beb2308a056f9d9ee00d5be332d8d016f7c0ce0b95bdb2bb841567eca4e67e5bd725a88aa2955bd324f894e67ec6ee67e5b0322e9b01376ce523765bcf373860a38acf1a38a5bcb3b08da73c68da56f1ccb232a8ab53c0cf123c05b873028871371ca4a1bf83962808d39345db863714d133458d122ad5bc301d828200881996efc5326625bbb07288756edc8ba28a88f56ecc8ba23d48ef1d388ed6ebc8ba23b5bab0d69ba736e8da16e8c3320a79b320dc412768182e9048c12200081256cdcb6a6cd5b9f31a8c762ad5b9b0949b3f22d9b3d6e5c5561a65b9315586a16e3cbfa3008ab56e2c9a60c75b873cb8eb96e0ca4e1bd9b7f0b283953b2c9a63b25b5325988b66d45b7b32d9b772678b7a3424f2b3cb8f296dccb7a30a5b6f07b83556daccb60b29b6715586216d8c6ee1c65b5f1c082ca67e5b5b2de8c251c1c7066c55b571de87dd3a7ce9e39ccf2639c4ea33c68ea1173c5ce1885b5323682ea6d3ce9e3c98da16d2cd1a32b9b4729286f234e5b433a78f263725b3f2369b3b3a88f1a36f83596cdccae2928b5a2ad8d162fe8d353b2c2ba0c74dd73b28dd536ecf2636e5b330d69b2f3718f2e36d5a832909a816caccae6c9cc7a6c8c98a3405b1f25c8a550fec0620fe5b1b28a874e23c5a8704f9a852cdcb362cc89516c5cd1a3318d396c4cae22fa5b0f01d819936bceca36b5afb04f81896b8c99e3405a972c99ae1067caf22fa419706580060674f1f2698321382cb2e2ed9a961144df32e6853204c84a929cc09a14983ce29c843229b8a760fd9afa6c14a730f38df237d8f1e3c88dde38283f629c9b056c2c1d202c895169bc9222499a6d391cef23915b0704c852612a5b0328888f56bfc99e2e18d056bece063774e673ad8e656bdc82220c8a056bcc23e6bbc0760a05aeb2c78ab51e0c78200d5a4f1ca88ce1d14adb0f38ada16e83f52f2cb922f24f0f2f68ab5357c0866934d0f3578f0d33fccfe2498d0d6b9c3460d080356b8c0b61145adf3838b2a69f5adb2ed8c1d6b5c3421a8454b0f48606152438f0e381d16b4cbaa12f5acf3c09acb3c48ee93c2cefe3c88ed51dbc72e20b876d1d2c72a2b588ce1d24e1b0f780821778421207c8262078a0536ccf1e3864d633588db1356cd5a3c25ac71cb876d354ccde3164bd33978d523ba8bd13c1ce623bc8f0538ece3a1af5ac32bb8c29395caee2be8c29355cbaa2fa4d4f08c8c320f68e563988d4e3558e1a3658f061538c5e190825d6afc3de01e85021045abb02d84496adc48630a5ab33c78df137ec3de0228b061074b2b3548df902ec73202e886e2ca878d6abcba22e98a056aac3de2c08c3e108800a15b5aa737d9aa33c88e0938ece0638e5a9f1cb808a2c18765366c72e0228b061da4d5b3568d99381cf1e3814e1f3c88e1d6a6cdf23538ed22d15a9700584bd211c92a18a483f21189d620f4d7b3ad8d796a4cd766a3cf123975a8b0f7808a2c18419378cf123785a872ed84bd6a0ca222608a5d69fc3d6026852610c5a7b3cb8dc5078c9163738f1a3ac41df07780160784c8f30f85d6323565f5939642148965d69dcb2e69ccb9e3035a6f2908d3627e887139ecefa39e5a6b29089922975a6729089962985a2b2909a29689ca466895a6357595d22544bbb2ee84bd697c9522818c422ad8d163335a5b1aa9a573488d1e2ad5a530ce80351f8c77e1e084511f5c7e224887d5693c72e23a8afe1db5a4b2ec8bae2815a472688321456d15a06b91692d5cf263a74b532d58a6e2d45a4328688d60d59a3f3a88f1a36f5a3b28483562959a3736e8f263af481b1f98819688c9922909a222758a5968cc27a0c85a2f291877a68ac7ea21d5a271de887d688c77a2908875687cd1a34f5a1b2889339685ca422898a59684c7ea20d5a0f590965611a9669682c2f2681cdc63cb8d9d3a5c9a60c9432b2ef8a050c5c32a24a831522cc7a61d088b21a7ce5a3c88e951a6c69e2808699680cb962f259ff0af83360e859fb0cf839567dc94624987db04387d967cc2a60dc59ef04e814228159eb2aa8a820208421679c23e15b59e30f383f9) (ReplayFast.packedGroup 6 0x78cc94e0e85e2f1b69e2b0698379789c92a24986ea6d95b530a7825618c82ea6d48d9e26c9a7a67c5e2301e8421787caf2786cb9e2ad5e1734686a1762c1aa762885d784cb86342541306a836d467d19e4668972504519f259895a4675e0f39a8ded782caf61d95e071cf825a3bf5e032669a1577fc33267c5dfb0cc8371763cdb669e8e86763836d77dca963215df32bf875d77bcc3a3215deb04d8189779c2ba0c95de31de8871777c3320d65ddb03c82b63c75dd7253831d774c9fe2105dcf01f9dcb2bf876972dc77672d5dc72699dc32df8d0976fc76a2bd884176ec0b61145d5b1dd9d5976dcd162955db3040831576bccae34d5dab0408325769c56a3124b772dd8ab5768cb066b15a470439a45767c94e0c95d9b0ac8325764dd922365d972359d932d58ebe2955d8f2438859762c9c60db5d8702a8495760c99229a5d7f36e8355699ca266995bcb6f29cad75ec2a21909bf175dc07e1d95d730a781aa0b99d1f3699d1d75bc94e0e55d6b2df8cfd759c77606a9d667475cd773588d9759ce521ef5d630288115757c29e756c1aa3c95d571c29d45754c116753c01a0a05d4b31e8d01751cd1a34e5d433a38dd170dcc4e70d5d3f20d807e1da5d3b01d8189156ccbe1568c4974dcab674cc7f62ff887174bc33e0e85d2b01a8115749c0220a05d232a58c81747cdce3a28f25746dbfe34d5d171ce883d21ada4a21a87fd744c7f220e5d0f0a886420bc5d0b01c8761741caf23415d031fb8a050b3c13606642c30b382c173fc9962965cfb0a783320db4e8317884a1215cf3621548171cf88d62058e823a947b7285873e1ed88d573dc2be00d5cf337b8eb22d15bd72bf876538dcb563948da623682e6313890e6f54d0f316865a3438e35325c7ea21c4c8b3258a863225cef2658a6973ac9c62165ce70af82413a7ce9e1ee5ce32cb845170cca1e0949bf21cf9c31737ccc634e5cdb2e087d5735db4e0b95cd304f8199733ca222608a59732c08a2c1842172dc7e62155caf2849cc172ac5561865c9b2518d09021c0861d95c9331e8cfd70cdb4e2355bd772d87bd6e8cbc63065b9b2ba875d6cfc40a1019ac56c1c77a1f35acb18e9ca9690c06a01c88f102bc0ae2545a3b1d59bad68cc08223e42c30b080353c9ca3672b48b32639ac91cac72a22c4f232699c913c6ca1a6cf4f1728f9ba13c4ca1a6e64d4f1608d4d3bfc8b66904efb28c9a393bdcca670c4ef316f9c99382ca326f543fb2b783f92f2caba2f243d30f49b05154c3e6382454f2639a310ddca3e0dd43db0f6854d12ac3da15444330f484310f5c3d612a44af0f584ad1d0c72a1d047471ca87450fdc3ce0fd485b28d8859236c8b623648d322d88d10dfca3e0df436f28f836d0deca3e0de4d3328e8d31219ca36219486328d8861215ca36215485f28d885d0fcc3ce0fc4d6b3c48d693b8cf223bf4e5b3c88e5938fcf2238f4e833be8e81362cefa36249173c689153adcf1a3c54e233c98e21393ce4e3bd4eb33938ee139ace4e39a4d833ad8d8135bceb635b4e333bc8e31365cef236549173ac891510dc3d210d5cc70a9837328f8371730c972295ca3229548ef2618a2a23b5c7b2699c7972fc3c6702474b01787496a5c3e26a54df30f58df16aec3e26ae5a870f99a85323cb023235aab1759aa91f8c3e21f84bbb0f98bb9687ca4a68744230f78421107c3de107475f1cb875d1dac72e1da4c4b2308c49090c8c609044170f78415106c3de10644130f78411113c3e211344530f88451297ca42297444b0f88449111c3e211144430f8844123fc8ba23f48f322e88f123ec8ba23e47ff1cd87fd1d8c72e1d847671cb876521dca4621d4a6b2908a691e3c7321e344bf0f984bd21eca4621e4873291887121fca4621f4883291888134dca4a34d4d3f2928d3d15bc3ea15b59e70fa99e53a5c2ba3a5439f293839d0e4ca4e0e4439729383950e6ca4e0e64d3b2928d39350ca4a3505c1b1c09c1972ec99268559ff29399fd72dcb3e33f43a329383a172cc6d67205caf0db89c62165cab0a89b1f25c8a320bc9bca6c75ca71fa8841728c2a21835c9f2889bf9726c5b217098d5701ccae3408d0a3199b356b2c31e0c9826a70155ef1c082ca1884e7f23395ed397cbce6b28e5d39ccc4e33f481b1dd881a1ee8e7239f5c970ae8321724ccae3408d0a31a9b351edce9e1ed5c8f06e81c200d5c8b6ea82e1721c7ea2898835720ca3e0a783716f6c8927164e770f79bd9394cf1a39d4dc33948dc171fcdbe36982e171eccb634256bf05996bd299ca420ec8a656eeca4e1de9bb971dc42a60e5c730608035235c8b62355c6f059835d71ac24e2868c566d44a5b2908a59719ca1a0949b51718c0d20835c5f5f796fe0d39981716c7761ef5c573a18d85714c9a63405c4f3428b222545b3f0969b3d712ccae3405c4709683596e1c5f26e185f5710cdce38a860d70fcae22ad5c3b0a782e967cca3e1b899f11c1ca4a1c15c3722d82462365b8702084196b4ca3e)) (q (ReplayFast.packedGroup 6 0x669602f33695dd80ac47a595602717c88ea17b602305284bd807c0c202d8875806c0526784a6f29b8a762f360170388e6a35c57ef80597ee16d98c9805c58a16197a9804c7762248859803c99a0f0831d802cc3e15b5f8b01982127e2600716a857e629600302982fe7f85fff301878621c5ffb28a87ea2f7875620d5ff71f18aea01c8769741cae2741590708e814600d58df5bb98ae1399985626c0722ba87c61d956770878839592c4f27e9518b592862e18c9189592d1ca18e936958fd64a637989a119963d592d6761168472592567759d845e6415fbb003802606256437ee847a11896417eedfba58c5ff363184de5c25fef6609feb62e84c664c5fe766096fe13798b97f8c06a0475fdf00180220a15fdb000801a0a15fd711898ad7f4c02a00481997f3c3060445fcb2be8419764c95a7645fc73638ecd0e5c3aa0e54d172568d15083c1660835fc32c084157e7cb9e2be9f9e1085fbf67b9d3968dca5668d835d7eec46e625583f18b842a60f5fb7646995a13398a57ecc0220a45faf67b9a5206257fb7eb97fa63485b25e957fb16b85aa5fe5faf66c97ee17098c97eadfaa5b95b172589b157eac4ca6295fa72be84157e8c0760a45f9f00380126ff5dbb287816e0d843672cb9db90d4c35226c83657e6c85e26bc9ae2955f9734f8d423308d117e4cb826d549b726d89157e3c07e7e2c1360635f8702088fd7e0c08202288f17dfc74e7365f7b3748e8e3738a3e06a877624589b62165d7f75f8dc97ddcdca0598a1e75f5f7325f82e97dbcc3e7dacaf23215f6728a88fd7d8c33e0f246a727689de1a95f5f2cd84517d6c7fa00d5b1b2619b197d0c9861f75c8f12f8bb62ea8c21694c07601f88f1215cbf21dd87e62158d310b1df420b1439b2b884990b1dc8e7d0839e0e682c66945f5703f80ee00d5edf01e9edd5dec6da5de5bcb6f29bf16c7c8aa6c75f533028c256d1cd1a6d15f4f3ac8ded6d8c3ae6d85f4b2e08c2535fc6ee0cf86a1027c2a23288a0a22d897228c825275e83327c78d9e3688da61b69a7a3ab8dba2d58ec20db83562359e46213809e04a805607c879620281b61d08e5a35f41c71e281c621d5f472b98c29736c10a7365f430cd82be0e55f3f1b5871d7cec58e1825e0f7838741739c3367395f370af99f97ccc95a2848dca69e8dba2d58eba0d588d62028a557cbc4e65f85f2b35b8edd7c9c3362815f23019818d73dc2c673d5f1f09489660cc812548cc2a20a792317c6dd6e297892624a8dc575bc9de27686fe75b9f171bf8d397c4ca267025f0f0cc9c817c2c97e0339d0d7c1cdd638b5e7779d837d049c2a60499cc575cc77675c5f035c284ca64e4d773788d757bfcca232794cd7bedefa7bf992213796e17bfc4c613296ed7bed8ae5b184d26285ef713184ce6615ef3663970a13499397bbc0827bacb02108520b25b92097b9c29e0499c816c7c0ce6c75d730339d71482c96225f92097b8ca0a2365523256896625791e1483d20e25c95217b7cafa14284217b6d4ba4ce86e254b5ed754f86e24d25ed31cf88d57b3cc5643d5ecb3278ca25315ec744f8d4644c5ec300184bd7afc4fe0bd5ebb3159211187c61e5065eb72de9b7633f894631d87de7a6de621f35e8b0939e69187c61e4694e371ba86c61559c0d187ce360ed83c6496861e4bb829e0cc89660948a1a4359e9a7208dca3738dba36983560b981660339e897a6c6e64f053bb1b886e64ee461f7a6861e5095e9b7a69e9e5085e9b4bb93da0a79d7a3679a7a4359e2e4f04d173459e45795c6520a5c0ca0b8428b0a5800a0a25e4f22981663be519f19092e138dd25a79391a6467941e7ad93da795941e0948a1a32d9b764fb8e3643583ae4bb9ebe0cc829e7a686d6313837233f8dce2df9eb938dc0ce38288aa38d5ebf0948a1a4bb83320a79e9a1c58c4e1ac8cfe0d68b7e36f9ebb4d48da603582e57add41e28e8ca679582a20948a1a7ad82e66fc80c618c863a4f293522df8cfe1288c4e1789e9a1c586ee4bb5eb722d8d9e3688da63ab8b563b087722358a561ce87964fb9eb32678b7a1f35eaf1ba9ea57aac6ee1c55e4f4699e4e1c19425793d25a094919e28688b67a7941e50894264f68a323289d7a29282a23678da23699a7a3ab8b563b088d629587964fb9eaa4bb83ae79390d57aac3326b493c17a9c6c61c55ea32c984517a7db4a5095e9b0cc825228688da3c48e9a1ac9a7a72cdcb21c55e9715a85563245e9300181157a3c9966f85b6f0a7833225982522869cd62368e9a3aa9a7a3709b6e0db481725788156d0c3726d088d97a2d3fa72e93ed681da0677f5e8701e81897a0c6ea1c55e7f2ed84bd79ec6b21c55e77750886179cc9d62965e6f2e08c2938dcebe38d8ec179ac6320ba5e673898d9d798c0726b15e5b796941d797cb023205e5b5099e573519421794c1b20db5e4f229889a4fe940e1fa8319792c6d61c55e2b1b99e29791ca0a2955e43302887178fca0a3825e3b69e8eba3825e372c68d11) (ReplayFast.packedGroup 6 0xae8951345cd160dc52f309683326d052e32679e11436c61a10e843e6b990cf69586a11fec6ce0ff85f106fc1be1fe887542fca2223c4b772d98b753c4c9663c450932c68bae2ad507741d93be06990c941dc1b206a90bd37bc14a79f4613293861207a872629083ca00f893a4b893c64d4461300f92e218492f21c9461300f893a4b89352290861243383ba669461300f92e2250891e18483260ee90d5184c03e24e92e24d48a462928a4e031810e04093de43190da43290921dd896a1c9830641d85ee28483322958eba3b09a7a39499f21ef90c22cf84961848dee42f81b20dd53df2918a424f793e250188964f953e322688aa4f853df2918a4243390ca22490c54f1ca4a509893e290941e3519dc650852f324f891e1879d4a4bc53bb573959e13195b94bcca4a2909e591dbc07e2bd876d4b8d56a573959e13184e256e95de57952df00080060794fef3fb8ff22ad4def00f8a4a29392e24b793c637b93b94b8c03e4bc8dee4b852f300f8a4a1b986da37b93dd4b8ca4a29392f24b786de4b859a7250891e76a55eb06b93351aec6ba4ed55df04f9ebd576cc4a2ad55bf2a484bd56cc00e06655ab01e9fc9565caee559c07a106555356595521339565565c4ca13995bd562d54e56584da56a55772c9844512acc3212a556b556959e13795cd552caee123954701b841938ec48a38e4deb35b8de94e7cd464b04f03571959e11c95453bbd05a35190493acc63a7c74e4b567954611e95dd391d5c6567845a56c4e3b2c980aa113403f1b3803d37cd2be4b08d464ad4d7b7b19139357cb2e1114bcb51c94662aecd4651b417353294c235194cd016c6e250f403f5738eb201684c215c957624e954a57a803e5778df256ea04613c95e62f28aba3ba8eee3c08e461b0834e55f85d217a95c257ca02e357403f55295ea016893a3ac95764e7845613085722c9844a02a954637ca04604a803e07b8e3a1b0817235e8e4938ed54a57a95c6016893a291893e292891e0d3957e17a95f23408cde54f946e2fc951937cce3a37c554b4e7805a115954a2cba05a111539f3ac805a55d95c656c846a577939e14e852657a939656e539f571805a56c846a57784665518a46290939e57a9396304872614695da5159466087889a43a539f3ac9576016893a130857238e8df2811939e55f834e49c539f56c95c624f894217495c2189860650f4eb30168a4629381a2077939e56c95c61198eb1558c0b611053a31588c494e7c4562918a4e55d81de6ae8b2657795c611f8eb3551821a5624def27a89e66e44de72c98ad924ed59e571845a11c845666995b224e95452c2c0aa1124a7302a844124ec0aa036cb26112405b2c2805a24e80da24f891e491834e29c957d2c2c6ce5734a7317a8d02290a05e1aed3b235193a9036d4d61b3805a05784c22918a4e1438b0a077814a0798a721a1808e07a857256795ce551805280f8de637a8e4635b86ba03680e20d382d655f9fda17c95da23a87a65754b0b1b3805a057850e1478baa24e84c215c8a46292957604a93a257a9396303959e2c2805280f8dea37b8d7a3ac95da57781f22b18b4a05d88864e753a355d93a24d78a462fc939d4e8ca462928a4e4b693a206c936124ec6ce016815e13085720ff851e143893a558956a55d5a6302480e155ad59e80f8dea35b8dde6ac80520578a4229395ea0fd95b2550954607b809203682d656282220f2556380e814a29c8491550c48a309537f55092da1b6937d550c6e61b792c9535c6ce1c5493b3048939357cc323164adb112801e2ad4ad30259561016c6ce0164437025843529cca4629380a20794503229888e22894d50fdc09a14e9561016d54214084c215c8a46293955a57383f614495ba0168dde37b9ab23818eb229c95ea37c957604d81e602d808e56c852a5584a732918a4a2938c122e79a7630395de56c8b0a2b18b4a5768a721ec9576551821207743f7556954213084fe15c95e62b483f63798e461af95cd24ed54a125405b0f3893a24f894224783fa0fc8ada698805a57c882e357957d558cb1610c555f08784a1552ca462929399550c502567539b2eda0514e5ca462928bb62c68c0d4d6c21e124450314084ee56283fe291893a2928a42293891e4e593ae4e692d212d935a2fc81b255a954a30381de2c6821a55895421f7955e1ec93854e5c50213b84f20ff84b629189e229289ce81993a255788422229395819c3de3518fca81993b1815c3322848355140d55a140958a0ff8a46293a07281da06e08792d681590b981dc9ea27986a981bd546250891e81b60735628a46293957608581dd81bc5d2571832255f82de463606b3ae9e45816c9ea279a059819c93e247a0633428d022d69b9d817ca4a4ed5e472569e45816c5561aa605706a939d814cb2e303604f2d2a04b3ac8e01811d5ba13b9559810cb2e6ae603f01483f180eca46293814a02d81e5669d9a657160372698d0980cc5a216a98e9669d5de11d959d665d99664e852e))) (q (q (ReplayFast.packedGroup 6 0x1cac04a1ca49af25a88aa06a89ad88bc7ee2f0622b175a22730f8c91726c922726545306a81a6514606b2269cea81a5daf3469dad26bc77626b62232da8d0573ac89a73a621f2249511886c25676462172f78c293c9c89a06a896a38287763ae89ae3a18f25884cb02324620f146a0c2143538332c8d0942cd0b20339381882caee881c08210862032bc8c9187fcb7e12861fb23188c215b47871e1887587dc63a3bd547f032947d87cc98a6ed5acb0359ac951fc63a0bc542b51f86e650a61ef007802a1cc81d221d61eb2da8cfd73ace8669e81aa0de83762439ce981fc96e81f61e72db8b5e2ad61370ff810e84d41bf06f8035878c89250361df0c1849d797de5e17b60830faa081876c48e30a607f282a07d234ca0a23461d72fb8c25874cb821f3612722e8a461fa9ffe8495c172919c151d6c75a23c61cf06c9129872cd4648b61c73968ed5762c1aa762890e21861c31fa9de186fc0ce08249af3749a7a3a38eba26b885986eca467ff9be9849dffa8495a131fa9ffe291877a74c9bea2f787526845beb2ad9a566fa49b326c8a55331ccc61be8d4186dc0ce0805f9b3749a7a3a38eba7e6431b1fa83196f9c9360ad9be586cc6da0cc9cc586bc6b22925d9f2499d9d86ac2522365c6b0a7864e71a5f1f1b89f1d869d9ee06661a36ec88fe2619a9d867db8e34e619b08f80820a461971399869864c49e1248b721084e4f2c18769380ce4e380618f02084110d0c2660d05bcf1519bcd862c3320939ee5861c3ea0f9869939ece7a3b161832f9851d85fca461fa9ffa7ff9a5628181c66b95c230a986da708617b2bd8af26eb5c430a986da6b4842a710617701d828585cdba670e61132e0a11185bc10208b616b1e58ead859d6ea136991d858c75a20e5a0b0a79a0a0db615f1d388396cfc10a2e09b3e736615b0a782a647661574ab929a1cf92a5816d12e444873e44843430d0a05976fddbe20e6153287816e0d7614f51581aa43a4ea71cf8ea672d614b694818d851da6e30289d62768872850c94634d5cb72219cb584fc18608b613b6b98a051d5cc8a27e89da77b87562bc8835763c1aa1f99d8e0d74ea73a9896228588d184dcb82128613309080357e4c10e7e4612b84a949d84bcaf61d7612b31595251ffcbbe1ff61276958a05848c0c68485b032609b01848c9921de87d11e0c7321e05e9b2609a526f55b571de89927a69b55847caf62b887cd69bcc0a69b8a59846ccc634d61172e08c1d049c29e0499cc61629bcd844c10a1f74ea73a38ea5843cc0a21e610b2a38ab2321610703582f1840c07a8295df729f9df516dd9ca16d98e15fbd7ee63599aa16497fd83fca8a2ab8c8583ecb2e1274ccf2a68aae333a05d6a5c4926a584a1531c136460546b53186da51a518302881d141ad182034906983dc08a76860f3193864251e60ef020841d83ac08282a60e70ff85f9838c13607460df6a79b41836c44211180be2cd5bd72609b026f590bd835c44a02f8621834c3de0f9850d833d9621629949832c2a618260c70ff851d830cafa10760bf249892a18860bb2a08aa232160b70288111737c6fa73753672a08aa232051c74d991c61929185247c91e28160b330fa08582bcaf22bd88fd538c96225d94e17d4c4b27d460ab2be8421829cb02107536719386524d960a32bc8c81746cc0a7465f5310e80356e8cb3e6e85d1b0c69f5227e87f62db9d19827c6f26875d8776184a1826deba47360971be8715211c9262115d877618115824c6f21c6608f0698205822c6f21c560872c08c85820c3de17b607f31588d981ec00200181d16d5c9926d560771f981aa0db9d4221660732d88b72344606f62f9ef664d60670ff8491817c73222f89516cfdb3e128605b1578241814d8c666884ce64e60475c288ce5a342430ab8241775c926775603f0fa83e2189603b65e998e23397d16b1d97a65f88066614f971f787d22ba9ac53e4cf923e5803580cc2ba76a602f3ec8fb600d602b3318cba15b4a5f297892224a887627f83917b4ca167b44adb0f88ad9379c3e23795c6f2879c6d7a2c2a27a2486b27588691edc95e1ed5eb325f9eb17f3c06a7f35e2f11da029764ca0a7645ddf16ca031483d20a4835d0f0a99e2d712c97e7434a4b2849ddd0e5c2b20e543fb2659c490c6ca4a0c643cf0f383f9765c95a2829d957f2c2b27f250bf26090bd7c6c3b67c65eef17a9eed803c2ba8035f5b21f887a1e29f59436c556102840643660130f09a817f2c3aa67e5b8f3308cba3449b8e34f5ec7281886b05388697afc5fa17b8c3e3205eb3328864233b5d4b1f9a0116e4cffe31590416d0c9822889bad67cc6d21c959a71cb8aae2a2898e23c9bae09e8c850bfc2fe25456435fe981215e97b958fd64258f55e72df849d501c1a65a153e71a48a054bcc4ce65c436337083611f6c9a21cb87322e087d940bca1a4bc501740b888a227901540bd02e22490114f8c7361cc9e414f7c72e1cc9eb14f1c98a23c53bf26988be1cc8cb6) (ReplayFast.packedGroup 6 0x2fa404f8bda2ee13098425ab84d2132985660a8afa38697860138bea2e7986e2b098720989a9e6a2808a76887922e0845682a88ca61985721728abe2c3984e6148b4a30c8ce23b58ee2317426313084d261584ca60a8afa38697860138bea2b098722e7986e2e38a9261788ce2ca912e058816a1d28e62365826252285b2614426315c85ca09882326134b2b61c985e2b584ca60a84d261584c22be8e1a5e188ce013812e23e892a261898a2caa0aa172984e6148d4e1d2816a05b8cde4214b2b2b58afa3869786233806e58a8b2a172840661398522e28d4e61987ae6934b2b01b962a2b58afa38697867e9845667ea2fe12b8e0e2ca9a8e2b49a4e60e87ae12198658bfc0060008532074973d2b0caa21789fc28bca0ba3248456022806e3348b7e232985e58a98662b087ae1d1a1c78718b518becaa22fa48df38685e28bc8c9289788de7e062f713081958bbc4c28bb81965ab62f31789ee98bbd86a13698418bada8a23e5de32649e7277860930f0a091784c99e32d9e118b6e2da7b45f870229f852c8c8ba262895218a8d0a2c88b7e6ae62e773d89510dfc2a632986e20df62e31dd889621862df09488d58b6ce9a3a19cb58b5ccae75161ab286a1a971fc24e71f835187ccc7a87c62d301981168b3c016063435728682520d562cb2e187dd8b1c9960ed8a698b0cbf234c62bf32b9d550efc3be8a862bb069a23f1b98375763c332059888e76360931b1a09107fc1a207f5cb30cc9cb11f7c99e1f758eb2c098e96acc3ea0f886196a6cac288f4a776ac8e0669f8a760f44a3f6a6843126dca2a1d38835219cdd23a38dce28f877606c89b621962b732d89a671e8d022b9a2251c4c6ea1c462b307b82e57decd724c34e6b0fa83e61ab437f7de837d35cd34a3159339037ce6a35c80dd8abc2b602b5ecf7b398297bdc4da6285ecf61084ca5ab5be744e9ece44b5b6b0ab9be5632ccb677147031c09b695ffd8ae7bd99213bcc9660a783320968f167b985a640b45b75ff8ef216d45bb16e98c98aac58e16159ab66a858216b98cd66ad8d616599a982bcbfe7785c472869c45433c9a67844e930108abe1eb88ce1d1a1c62d34e8b32d86211c6c6ea6d982ba72a8cb61559e261b19be21c68d0a31d9f622c990cd376ceca3a5806a0a449bb32d86ea0ae86222699be271e8ae67a5439f29f8b263248d050c7c62e70842b31bf83aa0ac83960c7839d215ca3e1dd81b226e885526fca3e3a28e922458dda26f5bd77408ab56d9ccb66d95adf03084490bac2a219082e9690cbde2ad588b2889a426f5587b2b88cfd5e4dade0f44d4332b8d41477e0ae23f9bb220b898675d510b42c979262285b261e50b342c978e169979d42cc5a216f988141ad06a42c80d6032910941ad06a477476b2ba87698a9c8061e987418a8c99a29a4f072339a4e3c18c5d8a7cbe620f629b1f19bf58a5d86e5cf853a60e6293005800604661cb13c9549384e1ca4894deb00580060444d830128dea03841b706d8d823844dc71818dc57e3df8e7e287d18a3c1b20dec2a60de5bf72ba8b891e0c97a6fd40f7268878200d80f61f4628b28388a673043370cd8391356c3c22984c6308c88ce30c825e3568c61064c02a00481918a1c5da67962832b98cf2321627f1fd888189ec01a00881d90d8c3623aa62770ee872189cc3ba89a626f0f783e21244deb37a83cd836ca1e5414e4b83684462c98e4989ac6ca1c942077f18205894c4a2125a0ef02a8451641c70a0cf9d46687894e37b83a1371dab236c843629e83d90c7cdc624983260c780a201a99057b1c06e78ccaee10759cb76c8102386849166dc8c622e829166ccd4652958eb17aa0ed637dc2e0968eaa3708351634d8de894490f7b19e311efc90a24387bd436c8a259948f726388f510ec6ea43685561a6861a17b85f210f843a09f8c7e31b84ba2ad50db1ba90d9161c58663499b616799b1161c58663a857a672458715d858663862671bd8719150c42a150626321c887a1e281d1897cc924f18c85896c12a05d62575ea859a63858df895970213798dd895c4e213996ed894d8be5b184ea6374f170938f1570ac7e622381ae2179c5670a624f08e8281892c8ba2308c9186fc8aa86f4f372299db67434a5f328863e70849c70728a5e0ec89d62778876252839126fc9be0df49bb27289ba078837d244c37a0dd890e24489c627288663cd8d31891c89a73a8902890ceba26c623f1eb874188ec4f282a57ff5ff981216e97a988dc25a1ad96992efcbbe12f62330949ee580cc3ba80c5e5f79785f5835c61a2a58cbe835603f0948f157e6c2ba32da03d26cc37a0dd890a26c5d8b3a19a7a76249033749f9a3a389022185a3b31c898a68e4a5f0ec8a5d21ac9fe21a5ee32569ee1234c95a2345da732f9da5538c96e5385ed32579ed1436c3de4365faf22e9fad027c6420275eb72679eb57dec8967de48572218855756c8967565c332599c316d4c9666d45e072579e05735c966735481b2218819)) (q (ReplayFast.packedGroup 6 0x22788924fe940e1fa81be07193c27ff85e611293ca60f86ea4f64cfb1c98fd23f589a67148cfe6f88cfa2518caa7759d9e2da8ab63868e3a74ca1e25e1562b4fb935226988aa034983a33f8cfa58a583b3f48fd660e8cc280d583b4d493ee03488aa2d6962b58a98395e1d96a5e198b560ed352599996a62d8b0a5e1c45a63f562b5529665509cfd23f582b27968f376dd8b7a32c8caa2828cfd36bcfd23f582b279685ce7719d6a2df8cc332c8caa282cc2a7878c2506fc3ba6e2831625282ae0ad80fa06f45cf0ac941e4699e5a36b94264f285ce4f68a0a4bb8cc25ae4e831bb9489330c2a218783ae31e925a4358cfe75a8a122de93524fb863a6c74a0b17393da32982a23f486e21b187261878c7a33f9d6a4968b6a4d49dfe6e1863a6f345cf32d9b7a6c993ee506861e28285ce33092ee3cd9629330c0c6035935275a8b7e3a08725173ccb66c9861e1bd82ca89985ce330562b0a79cd63139e266f84ef76e982e536bc2b250982b250791a679697864d4962a2de93ee035864636b925a284824e0b88da236986ea36e8ec238290d6522871686b92ed36bd41e4f091a64d486464f682a23bd8e2e36b8d66496562b469978658a93515b0c2a287d562b33f864615c925a093962a2628d0a32d96c24f6562b18796295e1d1a675a8b7e49696c24f68cb6342898a187973f1ba87215b0cfd23f58c4e0a88632719941a2628c6631c8d0a32c8c2a7868c25388ce223684cc332d86f66c88cc15aec6c61c956ab1bd871558ac28a5e3548b0eb87214a8c06a75450670ee87250c6c28a60042b350782b20c64f3709492590acc8ca0ac861e3cd9bee4bb4f373cd90d61c190664f64f3723282b218791a62828f361c986d61bf86b24bba03e49642b31c193da3f48fd60ac92ee41990d6451c6f289d506707aa09e2fb8c0a4f0907650386da8914f371c8a2761874cc318787210c6c706507925a5068fd23f593da3cd92ee1bf82b241991a66ca94226d189263309b8e31f91462c383ae435831a4d4840a89451472ba8b726eb935275b831a0eb90d5419d3ca4f6925a2848fd23f586fe0ac91a625c8d663698ec23469d566f499060cf8cba0eb86ae43599e64194f373cd90871bc8721419ce0a29593ee2299b1a4fe4f3750693da3cd898e3f48fd67018f36496941e508896e0ee90d68278c0a4f0940e2268f053cdd41e4968a12469a08a4f086b21b186da3c593c93c2ca0e3cd4f07284833276d9ad13b8dba66fc4edf0129a993b5c3ba76a4b6f2dba2153b4c8f23a4cc7a0a04e672628d09398c0ce1dd81ae225820a7158861396c6da8a34e4f0db8eba242c90a2954d4332b8d4278d8d39387d8fa5d88526648481b1cf8819371dd826fe8d93288861d35bc332259a231359c9727a24d4f0a8947d318ca2a8494c5b0a8a1f67c19e2930cdc227c19d0d2d3e10e21f89fa850431b28482a225c947e3698ec28a293fa72b8e0a22693ee0c6940d2d2c25681f4b430329c8929eca1a80f47472879d8d172c3327b944ab2838a550f6cbf270a438b02487ae0389f2a2d4425f19a866e6bd41470e2814608ce262077403b398803a60a41b72ba9d75039c13214c885206d84ad00ec03a6178e661308b060229a8a38684228bc845615c85ca61498725e1984e08c98620f69866123848658a983a0b7804237180963598d92039825e1e488ca39343db08c8c322b2845633884aa58a848260e8b121818b460f68e1e3b544ab33887b22d48ed236c84a900ece6200e9829037c0920128ace1e9a2a607d80dd00ec03a6198746399984213696ae1308aee386804a2b3807a788a2f215c85ca614978661c984e0b78c611d1c03a1d1962a130954a61947473989829185c98e6eb403b00e87a2618403b39998421368e62130803a60a96ae01e9abe8bc857217798725e198523388b4100ece666108e62185803a01284562b384da130982a58aa2f21208ee261c983a6148ce22c48d4e69f461739998421368e62130874629e8b1260a96ae60e807a120a2f2614962a61c8c5a15c85b21609e225e1984e2a1823e67986160a4828226383251d1c4563998ace61084da39884c22d2982a5ab8ee201e962a8bc985261c8ce23a48b4e5e18ed617787452d2c4563c18ace6109a7e2d28ed63b78e5a35b87422008456398982a60e804e12081ea69896292d2c4562d24f072b3a04d3b8c4c260a96ae5cf806e3b84b4b2b38b49399d84213598552d0c05e2b390663c18e6629e8ede2d04c5b3388ace11f8c5a3c28b51419c05e6934dc708c8dc51d1ce5a1d1505f28a9f851d1c04a1eb87466a688ca20082920089b0d3b8c21277a4e631339841383c01606244ab08c84a92cacb2a5ae96aa13596c128fcb1228f407301c9e09365c80a07e9105353e04a2d34c5f317816a05b905d317d06605891452e3e0ba2fa474b1d2816205a92a12cacb2a61284d26214b2b13a84da6114b0f2c3988233998912c3ccde336987d2b0c16e448474b447816e42142631308afa) (ReplayFast.packedGroup 6 0x26fc97226f825241049bf0a8947e26f901a3efa1aa39ccb7e39c4fab4f790513e1cfba294903a5068ed24f789722268a563ae9a7a00480320a18a520f2801e0458f860a794123c983323e34f873ea8f863eb80ce094961d5dfc6d677e568306ca23d503ca2a4f14fbb618903a2a9802a2a6801e0799b4a303940e5a08ff63ee81b25d9540f00a801e079903a2a98aae2a68a8a3ed8fee06c8bf2503977d618d03a2a98a9a0eb9b5e8af8c0e1bb900a2ab8a8a2a98a9a621968261858873fb86de2fc988d61fc6c61c758770a7833279458731bb9ea5393ca120cc889a06a89027628e4d61bc3c66a056170f19f113ddcf523dd8012007811640780ce58558671cb873628a88395e6c2525e64f6f5db8f6d617c1868a7584b28a99a5611cbe626d50bf42f9eee6d0583f1cb8732264a1d160ec72e004873600a8a266859cba2609dbe20d8be606257fb11495e55dbc0ce0328fbd5cacf7e03390215a0c8924f790294fdd3f65fe8582165a255590ceba12a562b2de81194f0d3c262c45bb161962a16e99a958ac58616999a9509ddb677e542316a9875507c01200c802a007a02d3b5c9a6771894e3b5541b4128a123e8515706a9155505c3c673b4f4f0f18f4d503d03a22493de4084ed31cb801200c898a28a8ed26eb44ab22284a9502c9966854e931cb801200c90be3a49b41500c3326ea9c394fcccb64fc53ff31e88154fec98e23c46fb0f0801200ca00e1be8291205c98e20553f75fe964215f859263853f3290899681753ef1239ec54fac3ae6d753d70cc9f3277f53d30cc9f7677e53cf27c89e625453cb25a9bd94f0d6f213299254bbcbaa80842070818a554b9dfc686f525b1b481bd495c3ee62a525385c8351493d71e33997313c3cbe23c3524b02085de10451a72c0a229468c7161c9821a467c386460519b09e9b19465c2a279a50d75b696ea11696c5434c632093978d2aecaba51c50cb2f98c21431c4927a884a141dcb7e30a4e6f116996d364ccb61ee4a6327f8835218cda61e0485b32f856a188481709e88f91f9c27a87c47bb2659dc11bec6c61c441bf49581be1be87ba0b591991eec6fa06f83c246946fb43487ba20581be49686fa5038a266a087e643589c61c887261b586b24bb8a7a50647e707a81961f9481743281bd1f9c8a25af47bb70281bd1edc0ce25d829e7598ce64f346fb1dd8d9225d86fa06f8a6243487b622580ce1ee8e6e69e8e8675788167c493c206b88622168bf21f993fd205d0c606f47b743481be49690d60f19a8241d941a2218a1e1f98776094a2da1ed88162fb9ba1434d1a24694a6306f9cce29850c70ed92ed298d0c6298873e5064a6306f83c206f8a62432ca264fe50c7506873e187907706f9f124fe4e9f286897a3a7a2dd371d61674297290ecc3b273b4d9336494210dfc1aa0df47df2659bfa2de9b762888cfe25187dd364c1be36483c273b4d9306f9cce1879ced33accb677049bf25e9bdd1bec1be26f86fa3028d920f0919d26fd07606f89be0f183c237190c526fc1be76093ed1bec1be7c692ee06f90c2432907606f86fa0f190d51bed07643581be7c49a8243489761e48cea72f8a6a1c889da24986d61be93c234d81b22fb91a6465924a4938ca226f51970cc87760a78d6e79d88864fc50cb41d81be7c690ca0f18a6a1c89a821c9925226686d61ac93c941dd0d233a81be7c681ea4688d9249589764f081de4b990764f491960339a0a0cc92514f4c1ea4688d9206f9f1a33a92564f081de4f492e74b9889606b976d4f4d1a24958cea46993cf06a88961dd829e7478781495c1be4688dc64fb51a343081bd434c1be4308d267a7925643481be7c692ea33a8dc646893ea0a787823679a7a3a19d5a5028d933028d91495c1be7c68d267a792ea33a83c67c49d8229a9a824fd93ea495899a50591a20a79c3133accea8274d9306f9a6e364919f69b89da29a892634d49bf06c82a64fb877626f9cb5466dcce1875157059968133ac1be33a90c30f0a2a133ac1be7c693d63499e9e33a88ca18787221c986d61be86b2500915533ac1be33a9cce4664ceb06f8d267a78cea733941533ac1be3719f1a3028d267a78ce633a86424309cde276919d430d1564f393d2430829e033889675953d706f9f1a3499e9e0f19a821c887261b586fa1ac8a6a2669156500941646686424f554034698a7a4958642492519f06f9cce1879c09455d2ea46791554f6c3e20f784954f2d1964b98a7a5004fd72869c1d3f4d7622bfc38607747df1f387de2bf9e613a5c94632a9d3536bc3323c443730cc8a4a6cb8371231c8c67c94cfb0cc81663299dfe0a986e23728dce36e8e2a8159c6e16285a218249af32a9c510cac32a1ab41bf06f941d173cc3e8a142b30ae8b0a0c941bf0ac85ce7968dae50981bd179c1aa26b9cea89041bf2698e3a4fb935258a90d60ee81be1c98cfa17985e25e14e3b32c8b5a34245e70ee84462c28e95178c5e27f041bf4d493ee0ee8cfa1c887263f48fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba8ae66eb541b09385ca35c9811504ce4e30295114fcdab240152e74b993614f9c00a04653e30f287214d8ca1238253530f187254b1c98a0a2527b2b98d09490c52614c9915455c50e441defa06f439b2be839942bc5125ff81bd11bd65a11b998140ec7ea74f9ca540dc9a66f8501f4d886e24b148bf0f988c222f8baa70f501b12584624d450171208b09247c3fe06f451714581bd246c07666d48af246891d1a7c7421a788ad404c7a620290ae2e09105403d00e40496e213596ed404c4ea1369921403d70264d84d2661500385999713fdda9e63a9bad3fbcaf28924d97007802a0744ad30f586624fd495f2579c0116ec7a636545b705281d10f5c5b60f59dde5eb85ae605458716e99aa16145bb8aa85b90f5c5b6777859e16997b904bcb9a14a812e2b49aa60f54feb1a593e53f9ccbe6ba4fe381196f53f7d6ea62a84ca6474fdb0cf9e153bce14e069a1cd28dca1a3bc40630188a350bac97e0ba4f4725e8f453f3c9668b74fc326098893efcace8a941ab06aa2453eec2125314fab259a1a93e6c7f682b4f9330da2813dbca1283649ef1cd8f6d21ac9ee21a4f8f14295a91ffc1561ff4bbf0558bbd3e2ca2a68e4f774f8809d049c6320494f73061a1813dbe1ee0274f5f28aa15d3d4ca227a645df17780820a04f4b6cb9c6d3cfccb22c9a035399ca7e2a58cb22d98e663244e8f284942526ccd863629a7a3b189b139bc06677a4d0f3479da5320caca3378d0d2b6d8d214781bd28dcade78383cd245c07e1db882e7d09e091d6ca2a1d649032409a0e63d8903240965611b996d240c46a1199669118c90211898aa11a98b9240d89663d847664044631188e6d223cbaa06747fb5a596a616096911f6d896630853a5d247d316494211bed24210a9279179c57a60a429b26983aa76641e70a480360ad88b1075c6c62a98aae00a8a9a2a286ea72a8e3615599a61a68c822b685561fe84bd027c1d60a68eee8278bee1bc87062a6809e1f48fa20cc836a40e802a00785e640081e61148fea06c86da6b497425d58dd20ee842a3a38f523f0a2e21f645e7075829a3bba09e2fb86f21c1809e3e887d20da903a2a98aae00a8a9a2a2801e393900a3fb8f5a07981b21b683ba5d0409f0a687d23e881d6334809e3bb9b4624989021b1a08a3bb409f02786fa1798f7d1bec7063bb45e74108f3e402409f00480320a18cd22ab9b923df904a17990424028c5202745e71b185e50a6caae2a281d6334829a7338c810a6c29a1cb9b42410872e6d08fa240e81d61f4888e1be8a3622d896240887764028ca20a98eae2458e9a3739c2e77f8ffe8249059223d02222383b240c488f1cb9b42200801200c82861cb90421cf888e3df83c65e64f472259d711f6c7da4074f3f1909c111f4cf3e1f49049223cf7e3d68fa24109032408972a22387761cf8e9d3cfcfb63cf83b624a8a693cfcfb60ed99f91f4c7d23ed4f276eb85ea23c49bf17485d623f49031cb801200c828283f88f91f4c1d6351905a1bb833e00a801e6fb9d560eb894e07683a1179c55679743b32899cbe60e429b264872e00487320079d8260f87d20f183c204441d70ec941e07585e6414903a6d28fa60cc829a50293de40d8f2640a877681d94163d7429b0a682a64fc900d075c5e641489be0758a222ab8a8a7a38e3632441d741489be2408faa3dc801200785e60f0811600a8a260ec81d640e8f262a6845257996663d08f463cf81aa5d94f475db80d63d24f433db8f41240c5e626f801200a8a263dc818e00783b20759052349903a3dd8bf22408f464558f893ddd03a3dd974606a81b23d14f772a98a9a3034f7317994164144f4f0f19d813c9c9961cb80121cc801e73b83c60f08f4e1f38f261f44f4f3dc8f4e22590113dcc88e2218f4926fd05273f85e5240d40a3f944ab0cc837500ec03a61a43b3414a2c61bb891212a8f9a1bb9fca0ec8f52004802a3f3818a058890274b894e12a8f52414903a6dd901e2258f75240c3b200a801e07643b341483b2179d04a12ac9be3a0941e40e905217989be4f790166d293de3e4896a24084aa3ae8ebe69e8e8636e9d4a06c8f8e3fd8f8a3dc9dfe89d86ea3f74f8f0a78f8a3e39dfa3f68faf1b59ea5240d0362408fe53e4d02a2408fe13e3c24e86b9cb13e1c96a72d8e8659049bf414903a3d689be3e18bee40e8fae5074f872268aa62ab8a9a2a28fb676b905a2408fed26fc5e640c9fca3df86ee40e8f5a2268a0e7308ec236989be4029ea63ff8d663e84f272e1811126fc02a0078f8d244c6ca1c5490306c8bf21b9890224445e74148fba3d6903a4148a5226f9b4a3e1941a3e4889a2a6801e4f7902a1798f261b5829a0a9900e32d862a77184493e4cf8640e93de3e48faf3938fa13e4c89a34b85e64084f877f2941d26fcf7e4148faa3ee801e3e1802a26f8f8f0769c1926fd03a3b48f8640289722268a525068a563b08da63af8b563ae8a36004803200a801e0a889be3e48f8e22d87768af8eae3298fa5) (ReplayFast.packedGroup 6 0x6fbc00201990c506ac80206a9bee78095256fbdc167c49bed705dbee72e83c60ed912e5029c1654492124ce94e61ed9529705da162489cba28987ea704da2a81e9dbe77a8be601f5bef20081aa5495b1f18f9c41690c1a273e407f30a883601f884168bcbe66179ff630a5413504912d684c3ca1c959072f99b7106ac1aa4ab579778ea2b95dbcbd669055ab043a2c9220e2b61884383329862e710431f220809d06ac3820c781aa52fc706506431f26e81ab7f2831e506a09e2fb8c0a4ce93a64df83ba44b81aa54453a752e86da517431f6d2952e7f28a1252e903e410933a3299dfe3739a7a38a8eba0c786c6419912e3828f36539431f52589a638e94ba517831e4e99dc675a8b7e32a95aa32443834ab92120e094be5db870654b576f6d79c1a0eb8d26506912e32d81a26dd92e6539569729f9e9633f54bf0e09212482c6ea7a99209506d52e3519529482c7061ba952e284933a525945e1b99e7a3c543830e09501421c17a71c4383421838248286c6822952d482c86e0eb86ee0cf952e755a09e2538c0a74ba27a80a8fda5db89d31b2990521bc28a294952e6d2920a322921254aa0f252e92ae525933a51786da50643834218d4654a94ba4ab92120e094961b1945e7aa921225c92ae410903e4ce9dfe3c18dce38a96c24e98b7e75a9076309972a2bc8c6a2f5899e2ad94e6301a21d0e0ca120a8904240f86323598d9e3699a7a3b09dfe72b933a29383ae0cf912e6c7889a53995122678b7a6c1a1c26849a2e21b9d321d489d20e0949b6f189514accda635950d36f19b75421d0865a590864ac828a6fb90d14acd4ba1bb96964ab92120a2949609397961b7945d485c1620d45087704908654b50d348594be4ac90d25265c13349933a8569eda52e92ae4849dfa3738da635996ba525412732986e20498f15701c1621ad835d700c1625bb4d873b38d8e361490f346890d6f7cb7e5ca47b722587b5681da06712490f0cf8a4e1c29d562439a1d6f6c97a7b94ff76f68ff51ffc7fe3fa5bdb6a78f253fddf823fda0a686840872a3a10a0215bd301ba20d6f3c07a78c5bb362f9f5608a5baf07187ea6ba594b16699496e9d4461179abd6e8c9de1aa5b937fc998d6e3d92e62d84c665f585b6169fb551dc3ba76c51c351d86424705b877ea99196c0e0526c09fb5616d2f215f98596cac57e4bc5b0316092f16bac00200581996b5c21e1c95abf59684c65935aa759697d20b799616a6d68e58182de5ba52531aa89fe4949ae50e2c04a0e258bf1cd92515bdd97a5bd84d264a48731cc873621c809d5ffc1be138d7fe13898be13598a1138d7fe138a06d403d00e06f5a6f65896ea13a9971698c55e6b55a4f1cc87360279a3b21c8dee2ef8875683cc1a154849565ad96a06f577f0a78faa3a6871669e977d257ca162575a0b25fa18963bd96264784c662a545b3088b1a30a544763e84c663b40e72e680e5494c73221d809d46bc6b6516944646b816e49459e3003802e0a1a0813b8c3320a78ee20d555b300995b1672c89e3a357cb67297ca5f359cb83397cb5f285a215f994d5f2d7d215d97c966ad5ce55684d256e59a7008800a066585b5f0985a5e8583716c98350c3dece06f42ff0c399b60bf43630968a1a0d89c2d4bcd2f262a596f01d807a4fd524b104924a03e596b60aa1965ab59370728879649c06e5529eea33f59035f297ea16097cd638d68e13697e162ee0aa40057037f08e7633f55fb32d9c2618a55c70199af9133d70213384e67bd44cf5b184ce5b855c362e98b1553d5fa55395c615e95c157ed5c6567857a13995f9621c24e621459363899025f38592652590316a857a5f258e362aa0065e858c3008800a06258bb66484ce64958930019fb1623c13e6c3585b1299859622c5c25f34e1b2bb8e19621c6465ea587f2c09e2161ac06e10458631cf889e765585b4bc85aa613d7c213397e14bcd2f2647407f01f876960fc1626375253193824e25f925160eca7e74858171b281bd4dfc6f261652cf0a789723a3439703392cd0cec00a04441db02881de076833a0e58de94d5d2d64d786e64ed501f4df901e4d540fb0ee80fa0c54f4b3d29dfd5eecd1a867579b0ee810267284922bb849d3b1c00210190c5361c162718490b0a98e8d0dbcd863629a7a3b1890a0db576f34686ad5c0d8be64d84ca5c0575706995e9281c4be2ef8346281574b67b9b0d243c93224357475d1974a657857a631574b16b8582629574765d98aa16599495d0c9326929bc55cadd6a3308d095a5c6ee61f4b772dd8cfd021db420219b015a4da3e7b44fdb1c28fd959acace0158741590cac611e99e1576c3e61a195d9486ca2a705520f26289510e3ca2a72940b302c838d141cafa1418e1931fcc7e6ec520b483920a2568966486561f18d917156add6a2c0a251531c0027534b4309386462d045e761485e6613547f2f9818621054272698e3910fc43e18a54230019d25507e086837527b193825631598112bad27a6f84ae7)) (q (ReplayFast.packedGroup 6 0x6855d3f4d28d464d35d37344a119403dcce83d451b146900d74bc11a04889a68ab5d2766084766585263087985545bc80665e40632018061012c04a8058fbd456caf675d51534989266221925d0e5c39645880d245443970328395418d15a418511f459916e1cf9161443d11e1cf910d2b0c1622b0584f61397a1748d8c285d5d1f1fb84bd746c0667615d1701d806a08b5d032399aad73fd86a10480820c5552b7f0952a1045ceb24e91c172dca868be5cb37ae9225729c57a5b948b308f9fa10adc17a22c82ae0ad908512dc27612d5b336cc9cf971ccd9652f8c291c4c6ca1c453031909301719c2520495c6319186324dd5c571b29b6170fc2524ab55ef1b29e8132fccbe15a95ed70ecc5654f443f332843d70dcb0a0885c330ff849970ac40246f5c23596997e1e99979307c4863074f9b3e68ab533bc40206f49772cf8b8233b897653a5c1f02781ca62f4e0359681ee5d84bf72e680962c5852a10cc4323808bf56f5c88e04d9e86124511b05891196efc19628a9fad6dac3fe125442f6ed9a9d0aac42e0aa860d6d3d1d21cf91d5694c7ea303588f2868a1e5404a3b0948a394a8d76e20d46cf1b38f0e0ff84b21444fc34a88fc13d4c9822889a5206394223d4566b21c9f59590c21677a4aeb32d8ae941acd1a41a44f713d988d4e8c0465904813204966939bcd1e4e8488f0848e6d13ec4fa2235b3b175a0b13f3ca1a3f34fbf0128fbd09dc98e09d486b27888696c1cc022fe8c0a0278ab52c8ccb62c8439f2a5839d468c14a4684e9732c8e95250c9426da48df2c088dd2e3caf22e3414727f81456b7ccd27de451f2888982147851204fa149514dcca42f52fb5148bc34be81ae4cc455f1579ce526dcbf22f044b703d89b509ac89253b41ab2ff84b606a40f71fc9b1a1d3826a03d431f1cc87360c75acb695832a2ad57575d59435341c9a631e827a1f993fe0c59dd63415a332628c72888596f2628ce95ffcf6e3c556a331e96a109dc2761d656a370996a15efdb9e75a573789e99fd5afc3ee5b156a331e96a1341d89a34156a31f9827a4ff8f1e6268cfd5a4c8ba3e28a2a5a2da566f5562f2ffa27d56accb26f19a567404243090803554bc89e6b2424309a824154adcca68c4a3b2868a390d2cbe606f41ff0cb834a07f83a1482d20a17c50432689f91103cab612d904109cc27210385ed544cbe63dc985e3078b7a3664623199867218854e76f1a06152fccb232a8f0d52eddf287a875d1eec99638e8b7e1ee9d6a4f68caa2df8f7e28252af05992ad525c94656a511b05b9119517c15e745542f1b3a0c5506d85e06f541334b96a14e9c8a2034820d4b7cb7a6c152af5a483511f7c0d2599432750287dd03ac2b603a8325484c2e607e83551efce521ef503b2899039482dc3617b51c32548b366b74a3b6ce9ed1078cca628e9dfe0a981e1220ccb60ae888146fca7e2dca25146dca1a6fc9b4e3f351af12f800610650db5d89bbe64845275cd97c214997bd41ac70a0cf86ad410c5126f385193e5c5125ff451713385153e1d1be46d8f8646e4bc306ba2e1049c1264ab41ab1fd8bc1049c1aa0499fca4ce436f82381a60db41ab3e5812606a950241a90da6d294ba46b912e410949633e952d410db4a0cc9502287952e517979641051af41a94ba0cc83ba1c987221ac86ca1b581be7319b2e85450db0498f9641a941a82793a62fb937e0ee941141ac9ba52f4f9704990c25494e6b2df83fe8944b0f18b925503ec27203e43db0ee99f1049d2ae48481260f6886f1bb83b61c843db2c381260f69d8206a912e540886e5394b0f0f6872604983da39a94161b186ca1998f96322952a06f9ece08b954a2c34f9704983da29a892272f89d63e5887639a941606a86c61b2866232282ce65b94953e5ce6a1ba86d604983da29a8956505933a0a79f0e3738da63e582f20b9824e1c986c647095293e5c1aa031822a08b92de89a82cd39ac7220f6c12606a83c639a86ea0f6906a2649bfa778877a275887681e83663e5a0b62e09b0683d849541ac1260f181aa41a950244b8166436912e540a2d246b94e6228968a51781a64ce51af81e9d61436d0da539506b44b80ce53943db39a86f20f6952d40fc7ce1df8c0d0f6c1260f1912e06a950251783da5444e6b24481260f1861e27b871639a81aa54081260f1912e0598a1e1ac86c64ce83320d78db669e9cfa06991ae50b4e6b049899606a83c6065950244b81661f79cfe27689de39a9bde41a8122581490f000a2cd215c29e32786e6215486f22880ce5afa2d258b41274ab812648442971918295049c1aa5408a2e54981261bb890e3a0912e05988a68a28ec23b38da6363886e52e8d667a9949521bd41a7069b7a068a1b65394127549897206a9502287920a40f933a52e8332707886e0499495707dc1e7a986d64b3503f25c941a4ce829e4e9903e3a3520b48295251a8c9fa27f86a1707d50222790437ad94e540fd03e410889e22294e67469511705cd4e79996c1) (ReplayFast.packedGroup 6 0x2b38fbe2e58e5d037c05e1c9871601e9d9a2dc8b828649e866f5965a00a8e1e1bb83ca0b58176037876a20a88f61538c6e424894105dcb722f2a07205d40df661997e65e80de5d847931e48c29201c96a67247930178b8206d85491d0e07234d454b6b19c22534406366198ae596997e65e87a6018446b04f9c8d05dcd3688b9bfd047ddc265f411b124805d02cc7ae8718edd017cc2a02c846a0178c222da8b5a2de9d9a04690664d7854a01b93ee047871600780a23878bb605d454b6b58ad9046c0b211a805e3088b6a2d68b7a76681228a489a61c983aa27b935e460811a4fb94e62ed8e1d046c1222699d9a2b690ae0198bb64e5811a6f19d550b6c06e82940b330a805e11a8c2202c854a59687161b5906665887260eb918e0b682de4ea83724b540b3766965a42e98561c5997e57295ce2de81fa07d96ee5d8813602e83862bf80b274c83ca27b8ddd11ac05e82286b90f4c4c206241771a59bc66e795d9017c05e63e412b523824e47e405f49a805e49781ea766998662b996211a99822bb954a4fb84c21c9821a08798be5d8851a5bb945a308997e04a8bb62038ab605d9bc675941778a68b8a65e879201588126a48175017d8fa499805e57295ce49a806e1c9996211a99824fb8b7a0489d2e5a8830633c81267fda039017d26649a805e5bb9e0e6618aee55284c2516997e8a68b8a203997a1e48ace2f48811017d26a4999e0e661959613b99222e584c22bb806e1c9945a65fa29a2e2997a1e48ace2018bce3b98eea3819a8e0f487425d8805e82d83065f4526b59684666584a632778a61499d8fa62b925f1169961117c45e62b52435b79716119960d105c4161048a827b0520f262899e366516f2779dd1454d912670846a676503b003818d3fdc7063574fd3342899e0484f237579b0936cc7ea8074d433508db1377cb6a269949936cc7b259e4d53675990e11a99bd350c7a21e9967d2d1c8a222993851d7cb121d7447b11d98ce15f97ad11dc57a16a97f111cc472639963a11f98d511cc47a11c847659f447b671847a59c4ac70c291c128fcb122b18b467d3a019110c442111801656f47673bc92fd1d7cac611e9cf24e8453722e920d14bc53614b9916148994514dd93e674852a642452f14d852e63c472b35e94d222a95051bed91259181f65d445331be991663c85325d446fb1be924214a97751bed94614e975d140c50253488aa22594f5152c54a30a455b2608ff5152c55a6619d9a308997e73387662fe8c0a3dd854a265940a2da8b7a350875e45486fa65e9d9620193ee4a487a6596454b15287661c1957663e924677c9271152cc2215687663dd8c0a733997e29499867668b722e097ba1528d9a123997a5968ace20187a61ca929207a81f63f49f11152dd9a2dc9b0630b8f765ee8b8281c845665f998642b8ada62b9daa7549a866538c8a77384c215c997a0f3806237787a636c965a122996215298f91d9c55a73387665028b6a2de875e85599791d9cc2215699861d99cce65f8a3e4f39cba403997a20192a528fcb821238d9a596997a1e992991d9cc221569cce2c690ae2b6903a2ed8c0e1d99cba2648f4e688877a7e347676fd997a721a155156cc2a30887663029bee2de855a65f926a497889249947673088a3e45b92461d99982658846a11f98fa75296591d9d16e28f9bee6619d9a3088b1a2de8d521c599621d98725354d97e66196ee146880e2ed92a63038acb0e3883d1d9cb6a2c68fa201e9d5a5659bce64884c215c8aca2ff8f2206187664a94acb7588ab66638c2e2b28d526b39a0145bd0766fb4f2342292722bf976206b92a928fdbee30898ae28f9246658871611686ea35798f928fcb7e1ffdd761c5455b6fb8c227668c0a0278cae57295ce2da8b7a3509b361be855a1469d8a36687fd156cc02302809e2da8d126cd8b7e2fe9d626f3855a3c8914a491928a18e99611bedd9a3008c0a0278b6a3448b7e32b8bfa42b98ae76a95da1c1994e6e78d5e65898fa15e86f9026d76263e8e1e0268a3d3b6ceda7849d191d9cb6a2de997e1d9916d117c45e5964e0338096ed783d982782c46a6585df310a9289777d96263e86066535dd7302809e2fe9bfe6d15dc307d976176dd97e2e08c0a6639962337951a53b889254c5dab1a190ad769c6ee0f25da30c483022545d9b0f783e642b5d970f794e5763c016001811d0e3da9e0e38d991ffc83e28b87fd762cc666c85d771ba9d196fbe08a37c535328a8ae540ed0ae2b6935204f8bb630a8b1a2e08b723039cce40e871606386ea6fb519f1278716467872531dd596104841a31d8cfd75cce6633f5d6f7a08d5d759db9e39b5d630f79b9e8405d5f293a2e5756c4ee6a15d572ad88c28ab4edb3b69c7a7465d53302809e3008bfa6ff95da5ee5d4f1c18551752cb2e40553cf2c68aee2e24c4331093cd746c4962cba2513b6dd1a128465f3b68e321158572175865e196994e0b78606596848263e42c30b0862510ccb1610c4c973258922))) (q (q (ReplayFast.packedGroup 6 0x12811a2e78c1203e876a0cd8bde1ae92620199fba05581890cdcbea1258af233f86b903ec04a0468c12127804a0468b9e0cd8afa30487920e683de11b9fa610686ba42e871603e80126f1822208b838629b4337012811a304846e06f849a0cd9efa0e68dee08890b90cdc11a0128c12126846e06f833620b87d61be804a0468c12126846e4d795de38746fb37b9fee6e38d424e24337012811a2e78bea304849a11b87ae1ae42bf0af8335046e09e04645335bb976207c997d117c4f22be8baa46b43cf0059e9105fc76a63e98ae28f9981046c11a309415700a817e37a411b0468156012a1ca13c8baa21c95de0e682d220a8d790b4cae22ea83e62df8b5a6f1964a7598ab5055c45e046804a05584c213f8be662682d21158b7e2e091a25bb831207a805362b87fe5d8997a01483ce35da2590c4c7fe1ca997d0b4c2d2419811a0f9804a2ea88722b882d20c48b5a2ad9bc61c9871676283ae1b58126499918e25092450c4d2661ae42d301281562f9811a13f96ee49990ba49181664e4415701288721178ae20468baa0f981be14c8b7e2d88b8246887261c588be2ad95de12f86ea55a80160018022055815259a878e0c481020eb8bea0b486fa2549a5e30d8a2a20981260a1a0391bec1be55a83e626a8a2a6fa43130128baa1c584be0548156001801606f95de55a86ea0f98ae22ad88be1c981160c483060c09da26978c366c48a2a2098d7a37c812605886f914cc04a04688f657782f605282260ee88f6012811a577845e0bd814a08983ae055802200180160f9887214c81be572956a2ea9d8e1f087ca1f1a1e63d781260a18a762548c3680e4a777a082d123dc04a06f845e0468baa571865e2dea29212f465f35e9c0237c45330128ae23558119117c45e197804a2b8811a2ea83e62df8b5a21c9bc62ad853213f839a42e906608b83ae29b92464639d8a049828a29d4533046865e117804a2ea8532577882b808822114cc11a0128b7e14c90b9197c49211786b914ccbaa57784be0528e0114be0364b88115046c11a309412f115998265897d21978b51046c11a012812e14c93ee55283de2d68bda21c8f0e6e794be39b412f012811a14c95e63e3882a41988f6130852e11b98fa648998a596812e5bb452f0468532579804a20a90663e388720f788f652f822e0eb8a6e83080822d68f0e14b9d8a46392460498a7709497d129bd5e61c586d614b9b264639246049894329e92d523dd5e62be841a020852e6a9918d20ac04a04685325798f8e0e6852e42e48132df962911bc46e63e47ff65e880a65f47931278f8d14ce09e14c46fb5a69722233972514cc7922f2452f49a98f9140cd7a0588df10fdcdf21c99fce63e9e0a717439b59696ee07e997d046c7fe455811a4d6872504dce1e2f241337e28499046c11a01287fe45581322f58bde2f98c2621c853104cc7fe125813604687fe45584562e087160fd86fe43a8fba04c8b4e1404137046804a1ff8d264558456126839a21c86fa04d81962f6852d1bece1e43a86fa648998a2fd96591d0cb7e30945337ee84ad14bd03a12bdbfe1d0411b1ff811a1ff91562f283f7387852e1bb8fba124413314c991265099de5dc8b9a0fd813237d9aa212b480f0e1890e83847ff49987924d747af2bc98791e4d8fa648852a662476b63e9fd6660445f11798f9123c216123472f30da08516ed55e1c9454f3fda09d152e0360f2448f02d838683841b7660996211f9659018dd2662b404b0128c222cb848e0188ada4059ab68108221018c48e308804a1529ab679b90ae6a1818613084561c987fe08781b6018454b0129d6e308448f1238c2914ec6ea15444ef5d8998265881a63399349123c48e0128c221219d6d123c04a3088ada42b8b2e1c5a08a1ba939a1148db224344335729ce905dd8ae596997a05d8d810e2d65a5d8996265e9982339838905fdbc680d417765e87ae660411f047965902edc7a3cf8451025c002383404b01298f9017c136467404b0128ada017a1da017849e0128ada01780961468b622e082220528c22723a08a2ed8c0e0e3985e1524097017804a2b6a1da01795e630a804a2b6805e1c587262e080962bf8aca012805e2e08ada6a7848e59696ee65e85ba65f4097017804a7668ada2bb848e115998659696ee5d8809607b8d7a3499dd6662853a2e48431012c05e02ea1da017804a046cb7e12540bb01795e6012c04a6b5804a30a8066017848e42b87261c5813e42b9d9a1a186921bb89ee0f280f20c1a131012c05e1278792017811a01e872602e81ea061817a0858c2279fa1922e08b727668456387965a025804a1da8bca6c18c6e76d404b661997e65e9c2201240bb04680ba037c13e13b9e8502ec05e04687161c9807a1e48b722d88b82200845603784c205f965a05d872e1da8c2222e9d9a57399866589922153976202e83862bf83ca2ff898e2ad8f2230b8c4630d994e66386061608c81153cb9629d97923b98a6d05dc4c2661997e65e9922) (ReplayFast.packedGroup 5 0x28c4827b78221026c0060088c7a0a140672488946741405f822805d014c0525bb405f046804a304805e019809a57984964f68cfe01b84f20ff8e66028812e03b98be3c38c3a30f9251028c04a3048496579806e1c593da1c980fa028838671c852d03ec04a1c593da1c998be52f86ee152409b019804a0468c1202680fa04bc726086849d03ec04a046805e019809a03e8be61c987160e18d7a0e696ee0f2810e01c831103ecbe6304850a04c409b0198456012805e2f984c203e853235e96ee088810a01c809a01440fb019804a017811a304850a1254067012805e2f98be20468c12019813603e906604b81a2463814e67c871e4db86d671592d65ff9245053c3ae4918f6e4b59cfa0cc8dca36e835a09382524db9c92049412f11b814e08699f103ec136012811a017812e8348be6019886a2f88c122e780fa05390ba0e691a26f49155053c76a11b806e1074137019804a0468c121ae846e04d821a6154137012811a04b8c121ae846e01980a20fd412f019804a01784c20468c123e3876a1ae8cd204b821263e98ae660875e596412f012805e2f980661c9880e1c540fb535872633f8afe0e18c6a7ff89ee2ad4067012805e01983de04698be03e94be13c8e1e1428be63048d0a483935e51391525bb880a35440fb012805e019809b13c8135019c04a01784c20468c121da86ba334806605f96ed019c11a0128c121da805e13f8e1e4d7405f012811a3048b9e03e80660f78afa01ba0aa10684561c987162fa805e042821a62f809a12f86ea054814e3349d6a5399eee483998265f812e1e89979053c6861a595ce572998265f9962777881e65e8ce61e894a9026c57263e976266099226588b1269f8ce637f809a38c8abe196998e1759ddd017c04a0468b9e0198afa01780fa01b841a82a87161c983de06f815602883860748afe27b814e7ff97be1974157012811a0198afa03e806e10687160f78c122e798be05584be00586ee0cd9bc614b433735e84ee2f241570178e1e14c90e9017c04a04680662be80fa01b841a3049ad6017804a0468b9e0198afa03e87166b587260f78c1262f86ee0559bc6152415701295de04d4067012811a3048496012811a06f80667be8dee62f83e6304876a03e8b9e1ae815641992460cd8bde6f184be6dd9d8d0cdc76a06f939205b96ed055c11a0128c121da86ba06f80667be83e603e8b9e42e83362f781560bd43371da81be4e4816a5bb4067019804a0468c121254067)) (q (ReplayFast.packedGroup 4 0x3ec04a03b804601780fa0468c1282584a2738850a025411b0478d7903ec05e2cb804a2e780ee01183e230498be5ef9ede3b640ef0118e0203b80fa8278d7903ec74203bce02011804a03b8c12660913a339996103bc05e0128e0211583e230484a262f972a4838389030ce0257790d9023cafa1428be901cc7ae434405306d90b9011c072309807262f804601783e20128b262b8957674d8072014804a57790da2f28046017957632d804a03680be030801a01c805257790da3e390664d7893a10c853633d876e049a17680e4073011805e357a0960128052011805e2cb8b0a304844a03089160238f8e11c81ea69d81761309bad014c052011805e01c8c25028ca922fa40732c99c35014c0460178b2e70d4047014805e5508052309804a0178486028807206f805207a95de6e380ee200882e65e998a62b97625969c220118ade214869d03bc05e01295de4368b7e2c99aea1148cc62f240a3014805e550822101cc05201795420128bda2f8805262f805e0f8822214284fe12884ae2df90da2f24053822804a017845607a871602895de14e84f208884c22f9810a01c8051028c716017804a69d8c122cb80ee12080a208883fe6eb86ea11440ef16e9155) (ReplayFast.packedGroup 3 0x12c482012405330986ea0d9404b1c591a21c9848e455404701780520308b0a2cb80aa0368a72011804a33180ba2f286ba436845e01840bb2c28b3202a80da02e8fd1030c052017848a30980c201780521228482746804682596aa0cd40c362f805e014848a1209d1a2cb83e275a8cea282856a02fc6ea82f4053012804601480be03080ee153805d030cbca0308d79028ca7e02840bf014805e012804603b811e0c783e242e90ea4368baa11795ce11c8b262b880da55d8de622f8fe602f91c233d8d0d014c0ee011804a304811e01440ef01280ee57780fa436804604790e9))))) (q (ReplayFast.packedGroup 1 0x206405f07e9685012c09203940470178046012a04202d80da3094053283952d012c05e011804a01480467a09a95014c05e01184860148715) (ReplayFast.packedGroup 0 0x933289ca1018ca16)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(14,31720030253),(15,58550957),(17,58816572),(18,3911037355040265),(19,14041632284717),(20,3418185304658457),(22,12524006956063),(23,5005812439456777),(24,1588263179654535176),(25,33482459847),(28,8777226625844386),(31,8318658605847752),(33,4475501978753001635),(35,16317976496781),(36,5588725115100351513),(37,23123270279),(38,8777769255250571),(39,105667),(40,31870261420),(43,4439367835568378503),(44,4229350414372873),(47,56979122),(54,31316856454),(55,22994559117),(58,14864921993863),(61,1968278351810740695684),(65,7191447648416401),(72,13766483845257),(73,108628),(74,7190001832966677),(81,16380911755407),(92,17488091900982),(100,14044990873741),(101,27425579149),(103,16868142848172),(106,17211606277805),(111,88108),(113,27836097159),(117,17068650752665),(118,7261059937279625),(119,27690344591),(120,2290930479854796317),(121,469914741051359855680754820),(127,1286238993598760513970696),(129,1750639675707759628),(131,9575657108677128),(140,8387783135665802),(144,1007656607299790594182276),(151,4277237836005866125),(152,16317976496685),(154,8739484304974415),(156,6627124114174597),(157,28642194053),(159,3843905110712587398),(162,28501422229),(165,9855271826630673),(166,33461973640),(170,5588619561984089607),(172,4150924079808725145),(173,1968278032466766537357),(175,21516592782),(176,2272450765371596149892),(177,3501489495608205956),(179,14041896262276),(180,8777226489779877),(182,16860475116169),(184,19248976242696),(186,19257708261908),(189,31854777994),(191,2272955696431133692548),(195,11842610086028),(197,21515020424),(198,3825749904630247444),(201,65389257),(202,2310084218940546442394),(206,5921439639212678),(208,47526547),(210,62233132),(212,19524392069132),(213,9998206727893516),(216,2182737021564630028),(219,896327230221535683084),(220,1749582213826227220),(221,19662099985422),(222,19662106279438),(223,1172956300338697876497),(224,2289767399620361754),(227,8317763639921292),(228,11016497343630),(229,3608801554493612553),(230,12938087790609),(231,4494256487640688807),(232,13078081645710),(236,59087555),(239,59060881),(243,13764334261897),(244,9914565593133),(245,16792828323893),(246,24338838161),(252,10277415978813956),(254,34290919649),(259,300153204930800330171795984546),(260,12392635386500),(261,12392636174501),(262,15691170269828),(264,15692245060228),(267,4403127724828609172),(269,10351222039006729),(270,3843905594575901346),(271,15899748553366),(272,12530075127975),(273,30917873831),(274,30914203270),(275,15829951401606),(276,30917873286),(279,31854514341),(280,31182112809),(282,45176461),(285,3392979916565015077),(286,3392981027888591413),(298,19662099986958),(301,4258906434014102681),(303,31452124810),(307,16240656586797),(312,16243074091053),(317,14044185307789),(318,16868134976171),(320,8953903043336717),(321,31859231381),(325,31720032396),(326,31724754060),(327,2180776548677667080336),(329,5992770589711892),(334,16449635702439),(336,5444222898795205134),(340,16448427742887),(342,4060994891174465701),(343,24335165587),(347,16654588274322),(353,16792832002101),(356,23933823029),(365,11772274744966),(370,1587452352362983956),(371,32931145365),(375,13010166950546),(376,16861684125861),(377,23933829173),(388,29979929252),(389,16797136160921),(390,25549431974),(391,14591656800300),(392,16930406487702),(422,25550742698),(423,923799119578130554884),(424,27296102578),(425,29712021674),(430,17488091893800),(435,2236206182805711176843),(448,33468279455),(449,130743),(452,48061088),(454,4493479884396774544),(459,17075646326949),(465,2784864855931409),(466,8739762410117645),(469,17281938987700),(470,14872049166469),(472,14595962014340),(473,14177456380943),(475,31865277069),(480,9856648229432337),(481,31058662542),(483,15833181032070),(491,65395429),(493,4262747667444241),(494,17141393076248),(495,14819778231545352),(500,12253555608085),(502,8385310039236132),(503,9356605411857),(504,27030023335),(505,17139791915673),(510,4401786243832358924),(513,1750110876922034710),(516,8776939651533956),(517,16796192172697),(519,4511953607518947994),(527,31729223820),(529,29175148198),(533,600858159392839809383961),(534,32664809110),(535,11759150178276366),(536,14817644693957649),(537,1356409523169436475604502),(539,115359),(540,122051),(541,27836124302),(542,31998186638),(543,31998184590),(544,8775502728620185),(547,23123008137),(555,17209454072986),(556,14592735259277),(561,8811378326978195),(564,23380216818244),(565,11969020535539732),(566,11970670340647444),(567,8636830852667557),(571,32805067465),(572,15147331848340),(574,16796599290004),(575,16797136160916),(576,31182098473),(577,10913279717174822),(578,1750498386057641501),(579,27418237575),(580,97453),(582,28367202957),(583,24337795628),(599,23380213668425),(605,1777762884423329694924856),(619,33484301977),(620,9612010123181582),(621,11760318273576465),(622,33475882649),(623,7755225462302373),(625,30253334161),(628,34275153567),(635,51199120),(641,4511848055746156715),(642,8636832474039458),(653,2994939356789273),(654,1533938094539289625),(658,9999035523676692),(661,24202299093072),(662,59095256),(663,10915477798539807),(664,31729223835),(665,30256742033),(666,59093152),(668,24471752329),(670,2994940296313369),(686,34156364334),(688,14038112418317),(689,1163753532324273786793109),(692,16793230977077),(694,31724750988),(697,16042431721685),(698,33480356023),(703,14181890072719),(707,11277390076457),(712,4493410822262697103),(714,8316453933619245),(717,8142874722520726),(720,849632958894326690321),(721,4042273696305664017),(722,11971014608316953),(725,213845),(731,60136137),(733,4494186877221950114),(739,8742592413001900),(750,33733826186),(751,53303467),(752,4474829684793156111),(754,34156429358),(775,16386955234981),(780,2127673134846066193),(784,17281260293270),(786,17212950832818),(790,2289766986495570449),(791,7188076605747213),(792,7508523752178842),(797,8772750992022148),(799,8072368540183188),(802,33350330548),(803,17075369240229),(805,32002907853),(815,63794847),(816,8777915305133218),(817,66968759),(819,4584398230452530326),(826,33476931241),(827,30780246572),(830,1173118358319320021521),(831,65399016),(833,17139785613465),(836,8989294401258658),(837,1750392832935080982),(844,13449173917031486),(845,34291182830),(846,34291182782),(847,34291178686),(851,9857678891561489),(854,59095193),(856,221977),(857,9858297369999897),(858,203529),(859,2994939759442457),(860,8740314044197406),(862,17488091881488),(863,33603806367),(865,6361902446186609169),(866,217873),(867,221969),(868,33479290537),(869,26213949583),(870,28506688165),(873,215833),(875,4087236379032089),(876,27836894855),(878,213789),(880,221981),(881,1959036855615046555656),(885,219935),(886,4493056915609301650),(888,203557),(891,32123213455),(892,34156429340),(894,26488164517),(898,24202299085329),(900,17488072983064),(901,217903),(902,16037050403477),(904,158489),(905,211767),(906,215863),(908,204601),(909,58027701),(910,65392344),(911,201533),(913,29974153257),(914,1996037798770672472105),(915,3876957330356753),(916,215881),(917,117413),(918,19664387989023),(920,3875719578661393),(921,17144093698217),(922,8776738604931753),(924,65360501),(925,16035842445477),(926,181065),(927,16795894581781),(928,81553),(929,211791),(930,17136699139222),(931,1750498386051349014),(932,17141404632728),(933,8777913016878242),(935,785430348292074779144),(936,215893),(937,2183831177381321289),(939,7444104811786046486),(940,1533409089457764889),(941,215929),(945,12531282546821),(946,17135753573012),(948,17139791922840),(949,33464595089),(952,2994524086612492),(955,34150123129),(956,27686616591),(957,10033596720490504),(958,1750498381620848652),(959,1588262417285523468),(960,29973614633),(961,1750498385116020253),(962,1750498178957590033),(963,8530935482505890),(964,4087236378506265),(965,1659510224232135193),(966,2092772301066222106),(967,17131724417160),(969,7755433906367141),(970,211839),(971,5850236838230545),(973,33473004706),(975,33480855193),(976,3609752219764674569),(977,2784586084132881),(978,1172757472211851555857),(979,59085457),(980,2079102966554844799117),(987,30118296093),(988,14112771098769),(989,130755),(993,974692672590014310541336),(994,33480354509),(995,31853726349),(996,33216123572),(997,31724754084),(998,4367592540751627426),(1002,23380213643801),(1003,92735),(1006,21243959945),(1008,2079102966554844799113),(1011,23376048437785),(1013,9998210889430041),(1014,34274895007),(1015,11704359481389),(1016,8598475708082700),(1018,7826077127376555),(1019,32945579700),(1024,16240650252333),(1027,30252567205),(1028,1102195555332212230461961),(1030,15966047651884),(1031,8949360045358632),(1035,1071499418283345197590),(1037,33484271257),(1039,2347050187719911772868),(1040,27835847321),(1047,16796194523781),(1048,3716535688439017487),(1049,49361553),(1050,34272269471),(1053,65394857),(1057,3699788614818142854),(1068,16789065988661),(1071,15490522110117),(1072,115353),(1073,12529670623366),(1074,62495405),(1075,17144220045977),(1077,11429481566732),(1089,12942391724172),(1090,16792827275317),(1091,2291078249222069586448),(1094,4042412786531449357),(1095,1959036856861661084696),(1105,66925201),(1109,25277581452),(1110,16313948932749),(1115,31729202828),(1122,4473915582632194615),(1125,9857678894707220),(1126,14664815962777),(1129,32939009701),(1131,8248834239844517),(1133,2995352075776534),(1135,30783656612),(1137,4041570018404909113),(1143,8601302889474189),(1154,3139339580075857195093),(1155,33477200549),(1156,352252385969729494486747719697),(1157,9996490889242641),(1158,8810758510844570),(1164,12528158519831),(1168,3392557164545462796),(1170,3411066347609993873),(1171,8600948530538508),(1173,11277524294185),(1174,49637932),(1182,8595173534886425),(1192,2236207099252552336546),(1195,1533938094539286545),(1196,14819293834525209),(1201,17140322218133),(1203,3418389980396057),(1207,17140195103428),(1209,3417904513294862),(1211,31854777999),(1212,16240656543789),(1214,8739901728104975),(1216,1681901869892786732057),(1236,16042430671565),(1237,17477337120296),(1240,24202294082065),(1241,33350342356),(1247,66928702),(1248,33481150168),(1255,34123072028),(1257,9575450416527889),(1262,15349720893485),(1263,17140997254809),(1264,6696735056362541),(1265,17140733544596),(1266,11547633910583816),(1268,1389292250501490705),(1269,1173118641306393655828),(1270,60904099),(1271,65376963),(1272,15418705653904),(1273,7048439057683078),(1274,48053905),(1275,31320001161),(1276,49890870),(1277,16791486146613),(1278,15146924716692),(1279,17139789556377),(1280,850137609374258180628),(1281,5005807879725580),(1282,65389261),(1283,17139791923348),(1284,4292643770114779148),(1285,65389201),(1286,27566088748),(1287,2291763680727680510117),(1288,24199113355),(1289,65392281),(1290,4582073155104303135),(1291,16242135356044),(1297,6626366555704357),(1300,15490517915813),(1302,121063),(1303,31729158669),(1306,4583551044637720095),(1309,22722979985),(1311,15145852557969),(1314,49888913),(1317,17144354263705),(1326,17139657445573),(1327,8777914221419170),(1329,24199113351),(1333,49900205),(1336,15421669438041),(1337,4493834069012474530),(1348,4493973705511230097),(1352,15420046226005),(1354,7614485824098469),(1361,15691170269833),(1362,31317904009),(1363,4259256417328851501),(1364,8318859110013477),(1368,24471752335),(1369,15691170269837),(1370,15349719308333),(1373,31320527015),(1378,4259255867573033508),(1381,16034767653517),(1386,603213589625130023880574106),(1388,27425588877),(1392,8316591373581357),(1399,62215821),(1401,33464601736),(1402,7258844643729935),(1403,93869),(1406,17143948734118),(1410,1293724757577654612497),(1413,59087505),(1415,2290247892053446114328),(1419,31595531406),(1423,15965241806889),(1424,11841396611716),(1431,6696735323741704),(1437,3970394376047501961),(1440,10071468406488602),(1442,586208347920316431466054810),(1444,1178105461404713112650906),(1445,8776882628685491),(1448,33476143769),(1450,49376927),(1454,92832),(1455,5779864874668556),(1456,10915890115400217),(1469,6909079044786221),(1472,17135354073253),(1485,14181755332240),(1487,93856),(1488,1178151740606210692957338),(1489,32795871285),(1490,2309849960703174191757),(1493,7260371376153103),(1499,8530935485400226),(1502,2253930516869057101326),(1503,6622644828650009),(1505,22323175465),(1509,1173118887321046627345),(1510,6661688801178257),(1518,17554119163042),(1519,4493834203495223970),(1522,25279670325),(1531,6626916070092853),(1534,8776738601767046),(1541,96812),(1549,4401294476116772885),(1550,33350340308),(1551,2182737021568825873),(1553,14664816235181),(1554,17071072446105),(1555,8315216174537236),(1558,4257672570831137325),(1559,27566103185),(1560,6677217972756),(1561,28642215564),(1562,12392635386505),(1563,59091601),(1564,92831),(1565,10068165572442649),(1567,16860476164749),(1569,2959572290268838425),(1570,10186200738341),(1571,28507683357),(1572,28501420683),(1582,1663311435878284423213),(1583,99982),(1584,23124058253),(1586,33468273305),(1588,16243072505901),(1591,4263158245243404),(1592,8313701097821716),(1594,32927468181),(1595,12942121660461),(1600,16791481903636),(1601,33474056877),(1609,17135354071689),(1613,16383071567505),(1618,12247785040405),(1626,16240925032588),(1627,33476144809),(1637,8601367571130415),(1641,27425580685),(1642,15349720881197),(1644,17478938051124),(1645,28367202948),(1656,14593809532568),(1657,16654588274325),(1658,16173281397397),(1659,8811378329066123),(1660,47536800),(1661,8706509853774489),(1662,42024598),(1663,25543124622),(1665,2292089703466545672),(1666,2181927506129205785),(1667,4259573352637485732),(1668,15418437218448),(1669,59093197),(1670,15491585845278),(1671,66968766),(1673,31998186126),(1674,15489719176334),(1675,14596089127561),(1676,33484819157),(1677,896327513968148231180),(1678,14252095658155),(1679,174877),(1680,19672971622937),(1681,13835337804948),(1682,8425243860378778),(1683,51206315),(1684,8953285932849867),(1685,17279518606498),(1686,2125489690048142591130),(1688,17205419928211),(1689,33479301792),(1690,30256763552),(1691,16243066171437),(1692,17486887374030),(1693,17486887361703),(1694,211743),(1696,59091616),(1697,32123213453),(1698,26486067365),(1702,10189308703244),(1703,27432946341),(1706,16860746438821),(1707,8354875116201114),(1708,49901219),(1710,30914203279),(1711,6626362529171976),(1712,61983397),(1714,300138674135202012154173146266),(1716,19661164658202),(1718,31737106603),(1719,7471477626825246),(1720,33484826825),(1721,13353362459780),(1722,27425577607),(1723,12389946041485),(1724,12393570708109),(1725,4511953607518925965),(1726,11842739051140),(1727,17144231334569),(1728,4403829003053460013),(1729,17556010027170),(1731,14041897835146),(1733,4263158245243418),(1734,28642218644),(1735,2183897761444019738),(1736,33484826837),(1737,33484810933),(1738,4257390668613966357),(1739,147229),(1740,849632184013104097294),(1742,33350313637),(1743,7473132681384593),(1744,32808217284),(1745,130806),(1746,130809),(1747,1885177189232777915416),(1748,2291915846417923609),(1749,4187377981426866377),(1750,65395913),(1751,48054431),(1752,49364625),(1753,17136699140758),(1754,15967257449126),(1755,4087232486191633),(1756,65394889),(1757,65400009),(1758,65376951),(1759,15212553781407),(1760,24603868826),(1761,6274522591290413),(1762,17132664728724),(1764,8597928099768365),(1765,13081981577898),(1766,16040145817797),(1767,4494221511301360290),(1768,17209580676266),(1769,3392699688736281125),(1770,9893138809500692),(1772,3050144231130995850),(1773,16796599294612),(1774,14252096437905),(1775,4511425430014730381),(1776,7190004537305741),(1777,8777913827689634),(1778,1750392832129249814),(1782,1317236374719967764),(1783,17140191679138),(1784,33484288183),(1785,8740317004098064),(1786,1107159247668909791855770),(1788,9857472864203286),(1789,8741766838717096),(1790,59095241),(1791,8989020060222626),(1793,5119329787104736273),(1794,59095200),(1795,29712021682),(1796,545057498543893459748076688),(1797,2290928621338243601),(1798,48053902),(1799,51199633),(1801,65398935),(1802,30783658665),(1803,23380884744733),(1804,8175235813952648),(1806,8953889882942005),(1807,1533938094539289105),(1808,2127673134846066202),(1809,9998210895723034),(1810,19257708261896),(1811,4494256488447059094),(1812,33484826777),(1814,5912387943879447048),(1816,4041640379616094745),(1817,28461773333),(1818,4263157299952153),(1819,9997661133616145),(1821,11428922416681),(1822,33481125529),(1823,1082837881437034504),(1824,19662099985433),(1826,849633063622406318088),(1827,45176458),(1829,14868009003144),(1830,65392839),(1831,59091657),(1833,6272446622878220),(1834,25549433510),(1835,24202295917081),(1836,8740313238891032),(1837,32677140652),(1838,59087561),(1839,59095185),(1840,24202299088921),(1841,19662106279450),(1842,26488166565),(1843,115413),(1844,14041903602308),(1845,2092913033848825864),(1846,27029230225),(1847,66974903),(1848,32125832838),(1849,23932512403),(1850,2272848031429791132713),(1851,65389216),(1853,6836922120737924),(1854,19657938711054),(1855,6345029317902489),(1856,2264003845087975519381),(1858,14595962014345),(1859,19661164658193),(1860,15145850968203),(1861,21513970309),(1862,16455141249700),(1863,14114784106122),(1864,7470927073058957),(1866,7047339814490758),(1868,61710022),(1870,11839786261130),(1871,17488074555934),(1872,171807),(1873,66972862),(1875,17555589781159),(1882,65398953),(1884,17142348867753),(1886,9859950664497689),(1887,10104240880494604),(1888,59085472),(1889,4186388964260782212),(1890,33484826325),(1891,13766483842697),(1892,7984500744212),(1895,33193800328),(1897,15418840658064),(1899,66974446),(1900,11635106588817),(1902,5118802502559740948),(1903,3970640873626081412),(1905,33484788377),(1906,16864778488452),(1910,17133872687239),(1912,32002907849),(1913,14868010840712),(1914,11839114910340),(1915,17281938999476),(1917,33350340276),(1918,19662099986966),(1919,19670830431773),(1920,59087513),(1921,1533938093599765516),(1924,33472999081),(1928,15692245060237),(1929,56979125),(1931,18281157157),(1935,24202297250321),(1936,34279888070),(1937,47270111824),(1938,96319),(1939,1750498175462418449),(1941,9859944751048721),(1945,159513),(1947,61969065),(1948,59093195),(1950,97341),(1951,32123213450),(1952,96439),(1953,11841933744778),(1954,9857678894709273),(1955,33484292791),(1957,16866929110707),(1961,97461),(1962,96415),(1963,93877),(1964,13237654558633497),(1965,17139657446069),(1967,4475607460997318804),(1970,8952248132759136),(1971,11704364767277),(1972,23376050819604),(1973,8953894178684471),(1975,31856872077),(1976,23380216818196),(1977,1587452352362197524),(1978,16860476164740),(1979,32928516757),(1980,8597928905074733),(1982,12942121703469),(1983,34139075191),(1984,8596687921633829),(1986,9859949053882897),(1987,19662099986969),(1988,59087520),(1989,34291182751),(1990,66962079),(1991,2290823138012576281),(1992,14038137640073),(1995,8313688345028621),(1997,42024595),(1998,1465024077460194977409558),(1999,49365055),(2001,64346341),(2002,62493353),(2004,917830097278561411474564),(2007,4006810749037784198),(2008,15414812553360),(2009,16796194539668),(2010,17075377134260),(2011,17075375794355),(2012,9859946764315668),(2014,8740317007768094),(2015,14664815956625),(2019,3898301529181986445),(2021,8988400770710690),(2022,33468270233),(2023,4602378615635663013),(2024,14592727393421),(2025,16310720352421),(2029,8315766739854381),(2030,23128252557),(2031,2309849960698873192589),(2032,16860476166309),(2033,181009),(2034,81561),(2036,27431622797),(2038,28494080647),(2039,28494080651),(2040,7048439730082438),(2041,8175715634696237),(2042,8174478674655789),(2046,30791802573),(2047,60661450),(2048,13766483585673),(2050,16860746704530),(2052,59091609),(2057,7507834272310436),(2058,17556665624210),(2059,5569182390880286),(2060,14868013200017),(2061,33484820633),(2062,8598481078889020),(2064,32122162831),(2068,8601227446249517),(2069,9999031630833676),(2070,7473132537416208),(2072,4494256693794400930),(2073,12461489343624),(2074,3418735867608593),(2078,21244223109),(2080,25280464532),(2082,130748),(2086,7471476821518872),(2087,130798),(2088,17075377134292),(2089,16860475116164),(2090,16310720350852),(2094,33350342324),(2095,29175148210),(2098,5588619561984091167),(2100,25278367372),(2101,16724382278824),(2105,8597930390147732),(2106,16310720350869),(2107,30917873289),(2108,12531135705625),(2109,28507736741),(2110,16455154094728),(2113,5047132831447527958),(2114,33350314147),(2116,14870436729489),(2117,32005788329),(2119,16317308572358),(2120,15489718126601),(2122,7895892067936864),(2123,16315023724741),(2125,13836953670297),(2126,1182643179879890703420548),(2127,14110754415240),(2129,66962127),(2133,14595961948700),(2134,24467488279),(2136,7755226675746949),(2138,1951427411780842859825686),(2139,11635106587276),(2141,14588969297037),(2142,16317309628629),(2143,1040888994796137601376900),(2145,49903779),(2146,1587452355316300313),(2147,12392635386517),(2150,14592735267477),(2153,2309849960703174187652),(2156,19661164658205),(2158,2162384094298133578906),(2160,31998188233),(2165,118895),(2166,31719770761),(2167,8174410238603925),(2174,28367743155),(2175,33464600712),(2176,16868814727348),(2177,15692245060245),(2178,16035842443925),(2180,16868808157349),(2182,4088064381053465),(2185,16866929109171),(2189,1736665005568474495500),(2190,16310720088708),(2195,12390349482628),(2196,15973836477092),(2199,4422057950488651924),(2202,88736),(2203,44385928),(2204,45429393),(2205,49885841),(2210,24202295128593),(2212,13766481745545),(2213,16377557621807),(2216,59064473),(2220,2584130318511991168525),(2224,6885977045511994415),(2225,65389215),(2229,66974398),(2230,3876132708717076),(2234,4403127721062910612),(2236,16861684124292),(2237,27418237485)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26313,get4 s26313 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26313 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c18366459435b0cc9c466cb84a90cdd25a018c0ba6d286c602ea1460cb86b20cd80620d684323469cde733812648980ab02a8a7a53286da18c94310d6d0c20cc816e3469cde7c69cce04983620548359018c0ba7c6934a0cb833602e86c604c86b26d186f2827892624c80624308bfa05b8d1a7c684c2851809e2908f6645797ba6378126288986e5149c9e3d4a17a12040630c782d605b9f1a13088ca01882523229f7a0a28f4e06596a5120ca06133446f71a948d0d9c2d6232836510cc3be546874644e4063287a146094806212b847253781b251040637c6a146094806272f83c62768a6a2498d362fb93368b69321018c8ca0b58cd201843fb0cca14636b8c4e3f58db60fe9a7a53e987651241678b5870e73b406345d90a64c8934a033806104bc16a42240c34af92aa422929a1ed914902ec46e0cb80c210c80ba04c86b20f184821b1913e0f0950e12281660cc848e04b831d122c1660f0899645e93120339c7e18c86464c68cea4b644830f183c20cb80c210c80ba1ac84821b18a1e265832640a932647b902644594860cc8b426f7938d030c0ba73b832e12683c60f086c61228a1e03086b241c90f63c584ef1b990e9126c3c612644af0cc8a39126c43203090a5122c0c202e8132505912104bde0647340c302e9cee04b832e12280c202e86b20f084ae0cc8f4a126831e71b8dbe3a888a207a89962578c4e6f89d6a04887de45f44af0f0843245d849b04b832e12286b2123dc3e0c7412f02e9cee122832e030843202e89961ac83c21c386c604b91620cc8f4a4749be22ba8cea7338c9230fa0d504bc0ba265848a0cb80c21ac848e0cc8f4a71b8dbe3a8831e3ea812e31380ca6f89d6a4dc448f03084324c8448b02e9cee120831e0f0832e04c91fa10c81321ac80ce04b932d120c0c204c94d10cbc0ba0cb9416422432f02e832e73b441f73381260a2825605f432f03081324a9929a22884820f0832e49f9cce1078126855828a09598190cbc1324a981ea1b49cce06581be05a832d120c3c245244730cc9b3111bdcee02e44338b180b9107db9a84b8c290fdc63a841438b1b88a790bcc63a03596c279982f1047c8624a640c30c980bb02e811e0ef922603080ba0ef986e1b1828a0f18a6a2489cbe275833604981323d3811e09494ee05f9ed23a69a7a54689c621d9a424d2433704c811e54240bb04780ba44e41d3093940105fc8861cf88ca8b6981a2fb9b9a84b8c15047c11e0ef80c2047986e04983c63d381321ac81d21b18c8a0a2817e473a09a0d691ea096815e1cf822e742982105fc0c204781d23d386c605f80c2047986e04982520a28c8a1ac86ca21b81be0cd83326b797e905fd86e0a28c8a05f8125074d86e049813247e86c621b948e71a932d047c0ba0479cce44b411f02e88ca07486c6322a2a243d88ca0479071074c0c202e83c207490710d9c28a32292790cdc73e0948fce68f9db9030d2be02e908a61b812602e908a1b183be030415725f824e19385c902edcce43080ba4af81321ac86c6049988e489950a528825225981660d492ae36f94ee3698ea27a28faa23594ca1ce81567de83b61bd9b7e69a415709492ae53b874604ba12254640bb43080ba055816604986b21b1828a0cd835b04998de473433705986b2094835263792ae36f94823698ea27958faa4db8cda3378b82601432f4a6a15603388a237140bb0d6813254086b202e83326c586c652340bb04c835a54081ea1ac91fa4cb82520ed9d8253480ce0cd832e6e094b21b2864202e81bd0d6c1324a94337049988e0948f123379c890c7dcce049431b26d9d425a04133780961650281310c4c162605417723282560c64133289813270283b6685892268a9cce2899c0a1fa9cba01fa07a2f9964276f413304c922605d813241c4177733817506dcc8a473a09a03e825a6044177049813205d86c61ac86ca06f983e47341534c3a0f202a4133733817604c81524499cba53680ce1ac812604b82124cc412f0cc829e04b4153733813205d815206d82130ed9f1106dc1261ac90a236b86c66f9415305d812604c825272e86b27c483b61b181523aa8dc23f583520cc81621b292e9054c2523ea9f7a3d194ed04cc176054912a05d81527339cba7c481261ac83b606d80ce04c816218786d2322828a49e949104cc1320a79335054dcce0549f12074c1261ac83b61b18c8a0a29be649e8dae4c3415372e86b27c49a16260812609481b605480ce225873a0748dbe0d4815e058883e2f9861d074c25225f8e523698ea271682e23388fa906dc1261b18c8a0a2817f49e948105dd2be6858982055c1261b180c3322828a03041531dd80ce2258e9d053d5561329599018d0a64ce93224cb9336258816a018413762e8fdd04cc9660948ef60d4412f2598fd60948ef503ee0f203e411f0a29279046c99a77940fb473863647640ef421883d039d27e4af86364a240c349f927a45240bb0b581625ad9d225e340ab0a7833228682526ea9bf1) (ReplayFast.packedGroup 6 0x3ed92fe2568f364c882f24b59d6a2df80fe3139dca3099d1a7359d9217a87a61ec981d0d8c6ea0d8461f0fa83de18747f385691da6f28ee246d873a20287f11ffc2525df8cde7dc47f361794b11f9c8923088bfe44a47e347a880647e47575df8e721ff431763a82da0c5470b6f291b685a8d9d0e7c5ae5e042c326983ba03aa0327e68dda32d8eca008800a00c823e0b0839e11244033c381aa10046ff09688c903dd19a03d450b52590cd06bc89a06b8bf27918eba3a18f2a21789c21c2448f38e8e6903dc9a228a874e23b80f620e87566119bbd0cfca2a1d388ee03d8c664a8431309e8c7a4ff87e66a785f9080c3ea0f785f1079ca1222a8d8638240b77f280b505dc00200681e502dce8261c80b634686fe22840b722589723a08a521bb820209380b605d8d7a07f833e7a241ff12394cd05dc0b622582021bb987205d8312093897207f833f3688dba22f42cb5109906513429752b990652c41ff0939e8a0a5937905dc0b6225820209386ee25c8e8261c90fe7a286323678e2643f8f5a3d5913e43a880e1b79bde4b1980102dc896080824e3a0987205d80b607f420f351951907fdc1a06882ca09386ee0cf89722848a5207f86ba10f87166ac8cbe1b281be05888ca0818dbe4b9889a2298ea21f8905254294ee5468b6e3e641ff09386ee0cf8a5203282963688daa0838dba2d58d8a232820a06f889a1b2a18601181fe14287e33bb8d462d2951e1fc950d142d052542951a2f98c621f8812502ddc1a0b2889609386ee61c8a4e32f8cb618a8e8a2c8828a02d9d6a1c591a6880850902dc0b66ae80da5a5417770682ca1bb8a4e2948d7a32f8b222948d7a32d862a6de91123a28f5a3d581260a29862448817610f9d6a1c5976e469850b1b2862261381bd05dd13e42e89161918d2e05d42031bb889625c8e8261c90f620a820251e94a650d9c164db831375a850a1c586ca24642032849c1a6de81a252080ce22a8e0a3b38d8e5aa8312080491b75a8b7e8948b02108992600097f9100c4022ad491742ea042191980d23dcd2e5b448bf22f88cb1ad9215225c6ee3a098722258d1a228dcde7c58d3e32e8c0a5cd856e41a89d23f648971bb8e8261c91ce3849072225922e3de8f7e46c91da1b788ca24486ee06f816222881965bc48cb47691b21b786ee049828a09697d522fc91206f48a30cf8a4e21848973a09072384987247386ee29382ca7068cb618a80b66de8b22049825a47a88aa7648c4e75a80da33f486b22e9219218c98a1da8e3a5a448531ad804520ad9b2528470b32986de8b0454f3dd86c62f981866178c2a516a0d250b9bf61d4870a5ee443326288ba10c90ca3e28a2a1539a4a81848271b19b61206d4ca51b913a70593b1203d0ea42e96c243f47ff533863a4ed420f8a29fc608347f331881251f8cb5636e83565178fcd083c8a608347df74a90c51f5c7f274747cb01e8c751f1cb6675c459f2329cb103dc73603d40931908091012c1f6012455b288855911dc59e11d41ab34881a909cc6c609c47c31b1a0e51e8c6c6678479b1b18b8d1e4c0621c947771b1a0251daccaa762475f1b19b9517dc6c617d45fb1b185f917cc6c617c45ef1b185ed1d1c82e45647431b18fed1cac6c624646fb1b1a081184c6c618441e707982811b4c93256a41fb07e9011197ccf233040f709d80f5187c6c648242ff01a82fd16ec6c6492432b3488329153c93e5d0454b16b988914dccb2713439f32c839d10ec6c610e45331b19ebd14bd446625450b3999df513cc6c65aa44af25e8fd636d8dbe3698ea222d82523f38eae1e682e5128cbf2398449b2348c4e0fe448f35194c9122c06237c44832df80a911bd23a094917510ccbe6061916d107c63a65943fb7148cfe2da8e950d8c2ba6d940ff03f8ec50cdcb2e309432f3088c262d6976d06dc8924f28e7a730417f5f8999a23399a1059db0676b41531c3803904cc986042a1122e087e270c40bb6ea82e902add1a309408705480a9018d0c205980ba0cd8d1a7378062851809e04c808606d816602e832e0cd8d1a7379f1a85181321ac81260a283623d383fa02a91f64729202479825a05f43fb3d3932a4c2933245c841e4c743630cb83360a2812606d816602e8d1a7379f1a85186b20d883fa02a906e1d192010fed30a09683f9059c16602e43fb0778c8a4289f7a2f097390d8c32e049813206d80ba0189f1a1ac932e0fe86ca46441b702e832e0cd8d1a7378062851809e04c86b2334836206d80876a08982288986e02141b73348d1a7379f1a85181260a2846e0f18f4e29a892634d8bee06d8cd2322828a6b7843245a8ea6458446f334828a11b81b706d815371a815111bc1de3348c8a0a29ade10c9062457825a5ce443333482520d9930260443630cb80ba0cd9f1a04c843261b8362049443333480ba0cb83363469cde0189f1a851809e04c83620499a822608a22021dc9e3f080861c397ba29f8a862b9941e12884461b290190d8c36211b91f90d8ccd2)) (q (ReplayFast.packedGroup 6 0x2d8a520f2828a0fea15a6db902e47686e248b43fb5e3857231385ae33f9d6a44297821b28e7506bdb4a02d934e3ec8fb6049808609680564bf846e4c58ca606b84ae4cd83fa3139d9222a8f364c843fb02d8fb23ed83f911bc05607a80b629486ea26e93e103fc57232280b629483ca0a290b203f42071ba8881021c056049895a02d8086081930e187947a50d81a67438f061b68f0a37488aa226948e38594825249042870846e4db461f1c189ba20a42071b1a08a078c08601581262568a122949eae08183321a781e22f281a67438f063c286da3738dd222a889a38a8e1608384ee3518a5e53c90421ae44ef54284ee53b41e3049895a01589a6078905641694723c188aa22694f2188951d078c9a638e82a601581ea049895a22d80b628486e277f81e281a8e8e372877222a8b5627b861e1c29d321d5470b27b8f36537469f533900640281fe50f86e65e589a681a94ae18894b5081c126256805602d8fb63ec934e74f92fe4c581ae269933638e86224c888aa08181be39a92d6111842a63f420722a80b63ec8fb6284816207982064b581a22df97be726962d188db764b79eb61d48e9513be1c24108bee15086b9083c20e547446f2fb85410e2d4ee35194f10b0d35e51080d238288aa3b087be3454087015812625682c20cc8086473829e0e29cae11b9cfa069943511bc2523728dce36e8da6484438b3b08da63af8dba3ae9a7a0cc82520a79cfa8ac83550b0c0b64c3808701586c629480b607a9a11015c38a02180560498a526f982c20cc846e0969ee235e8e9a1c19a7a43f9ad243a446f015808643d438b0e29b4a0218056049895a43d825a44f846e26e869e43f446f44f907213b8a350e2c0860b0c0b6429408704980860b0846e0cc86220e283ba5cf870a1bc937e1c786b26c594ca1b6946d1c2c3322569c3a07f8f1a0a986b27cf902d0e2c12602182c211b86220cc870a1c186f20e294ca71a91d91c2d53e71a8e11188c25a2568d261888e120ee973e07f869f77f86e232982a6373902e1c28371188cd2628d85bb29486e62f2446f0b080b674f9146049808609680b60b08d727b88eaa3589d3e1c18056322828a1e78d6658798110b0c126021825a6d285ba11b82c253382a6188922e419a2761ac86d60dc46230a9825a2568a1218c8ee25009bca46d880a1ad873a506950d0b0c5ba049808611b9b4a096805625680b628486ea0b0922e1c58a361ac9402191859e4d5446f16e833204980860968056256862211b83ba41989a689d80ea1ac86ca38e86d619984523c681be0dc835a313803a0a981a233f8c128a5943d11bc25a256a15a11b86b606f869e77f86e23298dce40b870b38a85a67ce469f1ac87f247685a65df446f8568a4a0dc8dbe36e86e23698ea23af900611b9e45188c12609686ea0b08cb60a287161ac86ca3c681be3139d6a7098cfe1888e76152984e5ec8c1234b97b516edb4a02d934e021805604980b61a7931632984ae41989a61b28e3a24681be16e8b0e4b544af25688b602d8a3245d82a218c8d6646d84ae367873a4c88eae2de899e1dc87cd1a7c126021825a01580b61ba82c26de828a45d93221c586ca06f859e4b5864603583ee589986a5ea459f1ba8cea75a907682f8af27a544af25688b628c870a6fc438b0499e7a03fc95a7118f1a36f92b2167408701580b64c380fe1c180860ee937e51e86da50d40876d2870602d80564c3812682286b202191cd03fc0fe01594a503fc0560498d2620a80fe47383ba0b09066269947a1b28e3a50d891a1119c764db40ff349882a02d930e28c80fe51e86e20e28eb21ac936e39c977d03fc29e0cc86ea6de94821c586b229e8d2a12b405729486c603f80568228d79015c0fe1b1812641986c682280550b9d1b24769c4246340571b18a523848bca02d9d3e5df829e25688b628c82e61ff8cd63378c523678eae3b891b66f29a7a1e5805620298761a742e729480b674f829e094895a54f86e67c392ce35b8dca3738b5636987163f382e61ba873a1e981fe53b863a73686b91e8c6da3ac479f02d9315126c6c669840ff0499b4a03f849a44f47576e783f9126c0b6429895a22d8a12294875643f82a60789dfe1b88e8e3728b5627b861e1e7849a3cd9111126c8921e5849a44a479f1b19a111d5c6ea6ac8f5a1c640ff1b19b4a04990667a986d61ba80fe1e7922e1d58d6d1e7db4a1b19ea61ba80fe04990661b587a225688b68568e8e77e8dca3738b56369846e078879e7ad87e20948fce4f58796534479f5ae9b4a1b19ea61ba80fe049895a22d90661e886d68568e8e77e8dca2d58dce369846e0788dd23858dba294804628488021e7a05623688d60158c4e2b5879675a8cfe1a78b7a212884e51085424e2479f1dc86c641987a20498246094834e3df8f3647a879e224879648188d21fa8876313821a08585fa366961111bc95a40291da3cd82523f394ae1e982e503fc0b6284934e1b190661e8812611b93161b1906645d82a2) (ReplayFast.packedGroup 6 0x1686ca1c586d67f28086284876a0439dc62df9d6a0639c2a894835a0cc82421b090fd0d6cfb6429934e4bf932210093624cd8eba3a189b5090c2a677e9a7a3ae82424d8902219742433d691123c39bc625a87e63a3410f2e190ce04399f633f894e23a8f1d06bc9a60168f9e3e89bdd03cc05a1b287161b587267f287f237c81ae52794c2411913241295324d080467b286360a983327318dca3738b563ad8e2a70b860a1838126162858e109898e4f49c2a25d95061278496877827603c82426ed41af7f287f237c86ca1c586d60219d3e35e81fe20a83327319a7a3ae936206b953e53b8cfa0d6950906bcd4625b94f206b835b2f9835910ad2b628d921d103d27e021949d0e5cb664e0436314c9fda1f7433f2e09bfa2649cba2889f4a30a9b567468b9e83d903d090ddf63229b3a6b99a5a12c82410bbc3621c083c9082c79642586de1ce40d344090aa1b690ed032c5fa08f85f1016d5ee016a26a49190ba4de80d201883c20ed871646392d61b582a277e8dce369820a4ec940a032939204982524f4420b4919f0a75e87a64e240d389a805a491937a42e8fca3f193aa0218a1202d87f20f292d64ed86ba4d7898e0cc96a238e97964db938a33e833e4e440cb0c9940a018818e1e882ed01fc3aa02d9185016d5ee89a820a0ed83c20188a5203284c21c587f21b59cce049840e334807e352805a3ce864618e8e3e4c586be29e407f01f840e0c994ba048907203483960cc9cc637491fa47a8d8a4e94397447839659840d34749b4e0349661103c40e1d5805a2598652206440f476917641c833273191b23738dd20698e2a3628e16297854248a8bee2fc92023259de247d93a6479420b89a820a0f283831b29ea9082d5ee1fca26a0ea80ca13086ca011818e1c586d60828cd22698e3a11183825309466352842a3ce98f638f862e1af43832698e3a11186ca1c586d602196a21da86a22da8b7a0e08fb63c3840d0e0c0861da8a120cc838213b86c3533943e5e594ad1a8ccfe24082da11844ef0cc9cc669e8eba4d884ee3fc94423c39b7113bc1a610a974e63d8d9618b8f36520438344f90fe43d838243a420b2f2820a530953a4d095323298775082cd7a2f281fe0219d3e743842a26381a63738dd269e8e2a3858eba29785424d8953e2fb8bf253b820e8709a261de84ee7e395623cb40cb89a84c21a88cd20828a5201883c20c98122422914a35280ca3ce8e3e595965a19186c11e8c99638e8e921dcc76a3c3420b1b2908a1a887161b587725aa9b7a48e92b649c929a06980d222a89b208247731dc87fe1e892b51ffc6a21dca26a0ea818e3e8908a4b0923a4ad928a49c8ca67438c3269e862e3ae927e3cd96a24a69e3e04947736d286a389a87f237c80620f083b61c5914a1ba908a1dc86a24a1926e31692351a8c97e1a847731dc928d1fcc6ca82247cf31385f51efc6da1b894711e9dc9e0494773453927648f877218e86da7438dce3698e2a2418d4d1e8d14a25c86a11e7c79e1b786e24bd479f51a93450c5c9a60c58cfe34093ee76747971b887391ddc3326c7455b4d0808648e451f1b885c90bbc55a147405b25982521d5805a0bb418f009800e0f783e6834818e2f985111dcd27610a928d0bbd0a64c592fe03282a25b09e660bb405b35b86e6016475753394721e8934d01fdcba2f98a2601f8c225168bb269447536ff9d451ced0de1b990990b9c3320b989721ce947a1c2943d1cec3321b88ca68629c4250d42e74768ca60b9471f491914a48c923a45289724a292c249c86e25b08ca60bc8e2a710929a3cc89ca2dea1d634c470b1b9a1891bed39e4af46a34a2908a4b0927270591491a7ca72392462347a831a481461f25f94c251986da86244af25c85c911bc56e161443b0c4827a1be898e1558e360759c9617b8c7e10e95450c4c27a2638c7a0c483fa691894e6bf43fb17e83fa17d442f174842e23e443318e9c410fec5d28ba43771ba85561b186a21d7a18638d947e693837610e9a8a1dd437720d95de20e41af07f950e06b913d0d6d84a12da10a23b42cb60b857e60c42c343281bd0a5c6c6061803e8348f722f9985e61984320ff8c2a516874e6fd41af229890903fc01a4f9408702d8126015808615c825a06b829632281ea0b080fe1bca09e2fb8c0a39381de3bc951a51594b6315977903fc95a096833279381ea29481fe2f282a63c186da03f81a674388aa226902e374820e3158e1613b42c302d8126015808615c825a06b82960cc8a521ba87062f281a679e9b160d686e654f42977de9d9274f889a8278c0a4cd41af049895a021825a01581ae0cc9e4e284846e0b088da7648f1a3a688aa1ad9a7a06f829674382c90b0c3fa28481260159b4a06b846e0cc80862948c4e7148cfe75a8c9a2cf8b7a12b81be1b2891201186d6169858e0b081a60dd8dce69e8e2a3ae8e0a83294ad12bc332096895a05886fe3be8db622a9a7a52b9dfe53c43fb049895a0159b4a06b846e021825a15c81ea))) (q (q (ReplayFast.packedGroup 6 0x19183ee6de929a03580ce5c09635033c0ce0b58a521c592461b1927e191870637c9b7a1c883ca00f81be087986a7639c8e3f740cf29486f66d783ae0ea908a45280e26de929a03382f2491812259586467a9927d0bcca526d783ae42280e26de929a22a83aa45286f61c58cea75a86c62628c4e49fa21a04942e733a898a167412b05b812a29242ab73f9829092c3ba5cf424362c98a21489895060dcca20f8c2a2dc9e21055c8ba28a818284e4053612805104cd8d26be84e1014c4b67da88ed010c5d610b403f0559ea61ba804200f84024ad815604c9ea61b588264d086c6419921e7c38dce369829e41290463cd94ea53081d601493a9075c97a0fd413357b8402010803e54c94c232894664ad81561b18572130a08a0e0879e4d0833201183da1af921e390897e1908de27109ee61ae824a0ff83f262a40e31c18df1014c0e20554043055803e20981561b1803e0109ea641986d604c80861ba8c7a6c9829675a820233f8c9a2da8b7a06a81d609092d64c580524cb42434b3829e201889240c8e9653f41d752b94424c8938a0cc843106ad17685687e104cc03e0108fa23e78f364a681561b19066452897248e829e7a9a08a1ba92c24a292720bc9246038c3fe120404305586c615c840200f81ea130a08a37c9d3e57b804607f83da02183321ef86be3848aba0a59c8239092ce3738d6a3698e2a010953e54296c222786ba04c94ed010cd467bf864271282ea297950e0aa804222780e104cc6c60ff8f7204c9b3d055c1d6100949e075840212395ee07584021fc953a41290464ad81aa53086e205587c6090842a41d877254942433b5803d055c1d6100803e54e86e254c815689c921d075c1aa10081d610386ca82294a63fe8ffe35194a22df9d6a1f1876a28241d711d81aa1b2a08a7aa81d62df9d6a1f1891241d95ee4f68c4e1b58242021876a3c38f7e402835a3ed424345292c23e8923a4a28f0e6d4876a04941d71b29eaa82281d674f86ca8229eaa0908e1235195ee07f897251b86321c2424354f934e48b864e7929a09075c6ca82286f906ac2e6100949e07584020b9833e4ea81aa0759b7a1c184760b984024ad9466487953a53a82424d041d70b984024ea84760b984024ad946648794c21fc953a0e096c21b793420758e2d0b9c4761fc831a02d95ee12b930e51e936e47394a618e82e512bc31a24486d657b80b611d84ae463937a0d692d512bc1aa0c695ee021898a38e844624486d602d87f211d86a22de84ae25c864686292fe4d393164c882a20bc44af02d922e476917618b82e50c6c38257b87f211d81aa491927e1c7864618b914106ac1aa100803e0c687f211d9532527946654e921e471897e12b870a4fa934112bc402487949e187848f1b29eaa4d0431b57b81aa1b2a08a02d84760c681fe54f934a4ec918a0b9431b02d896e03e81fe384882a0c69d3d11de27200f41ab06a840300f837f0f187910d8d77e3378d6d0d6c24e18c84ad0cfd3ea00f43030f7a10a4fd42ef28a861509cc33275f9f0d090c33209386e61919bd9082c69e11841d73759f0d06bd7ee11d85a215d97a5063d9623399981047cfa6021904d034c20a034410f3cf844503cd08e0219135016e12a54c403f016803e0438d92043803e016835a03c410f00f805a03c810e265848d043c10e06b803f57b811e00f805a03c83fe1b1a08a70a833e7338361047c0f20bb803f03c803e090803e01680f20d086ea155875e0759ab272a82727d4403f043805a03c94d61b599f20ea811e0ff85721fc8d7a84d9c2a00f81e2156853254c94c254e94ea0cc82a60918306538837e4f4a066431951636c950500fc6c606383fe00f88ba263827a1f085ee31b8686144850e2f9890e43183027c88cce7d786ce2d89b690d6d8ca09042ef0f099f1090d9f213c83c9047c05a03c811e090899657b848d090c11e03c82420bb8711090c11e04381af03c805a269848d047d5ee06b914a01681aa21b923a0a780f21b1a08a4af908a4a2864249c9c2a743833e0478dcd06bd0c206ac7f237c40f303c805a06a899606b8ffa3ff9bdd06bc0f206a805a265886e06b8fb63ec9bdd06bc05a03c806206a87161b587920f081ae1ee8a360c741ab57b81ae03c886e018a08a06a82420d68402473947a528930e83c86e26818d6e03381267279481100c0f2018a08a21b81ae06a824210094ca4d292267b582a618c824e86293d225e950a72e94ed100c24203e840245d83660499a1a2609a166fe8f524cb8fc25829321100c06285687161b59dfa3728b5670b831d0d6d4ce54f94a648b934e18d897e0c6c7be862424344e907244f90a643f90f603e897e1b8a18906bc0f221b908a49f923a06b87920f095ee452a15a4a2927218c9d0e3738da61e083264a641af4af927e03c81aa45283660c741ab43080f357b80f2043c6ca0e09a1103cc7f20169fca03c87c606b810e4119132412953a4d094660cc9dc670a94be6f1850a06a94ea0c69515043c1ae) (ReplayFast.packedGroup 6 0x4d38642041882a1ad81d1041c37e4b0953a02d934e00c922e01494ce19082a27bf808625b86c61c586d617292ce7c382463739b1a3ad8da638a94f2712860a1ec85461f39eb1040dd161d64057543837e351950500cc056040a26e0ee87261b18031015d14600481060ef80560ee803e4ea8fc64ed9246021898e35193b25ae8e3a1da9cfe0ad976e65a41070ee803e04183be0159fca41992461ac803e09281bd0aac6661989859092cf6e4ea93924e292d605b889e25a833268d40ef00480ed064c4ce19c9745015c24a01582aa89d40eb1998721015d06689d866619b83ba11596ba0c589a603a8e3a1138e460ef803e06f8056252894624b9b8a34082fe064825e05442ff00f830d015e2760bf83ba5ae80550bfc3ba11596ba0c589a603a8e3a113906600f81be0fb86621188e4662a98965d185921198f920bf96310aac3ba11587261b183be00f81be1bc82f20fb82a90ffc03e2fa43f767f9c1a80240d703583f616a98350fdd88217098310b2c3f61f482c90fdd78a5e3857a5e040d7035979d0fccaf2889420b11582090fac6c61d09d02880433f0cf9901016c6c601880590f6cfde043974616c85ae67997a10ecc45611184610e7c39e5c785965c3439f15e85ae5c4438b24c893e6bd43835748e7e55e435b28a940e7da88fd0cfc5b2652430322b8d010bcc82a52742d7043854a16c97a10a9c2a6646857e5f042a763884da15f96e50a0c01200386f28b5a0ba1d441af400995a15f81ad06ac1aa0a099ae16699cd0a0c1aa16c857e66e41af63897c506ad8265fd8582602419304d9749062c60262c40335cf803105dc67204541372398a2d047d84e81485b24bc411b7cb968d045c59213d81161399ca65ba4117656857a65c410f7c098c500bc1ae11e402b0f983de8349105003cffa045810e00a803e0f7802e00380260f883ea125811a062979a0a08b7e0c0411b0f783e2125803e06f8ab20f9800e2a383ea6e1813615e86061608b7e321989d045c10e00f81be0f78b0e3f1410f4fc86ea401402b3fe802a00f81be01186b63e7402b00f81be2aa83e60f7800e0098a8e7be84e200a8be9027dfa6104807a14640330ee803e51d810200c801e04590c5015c11a528809e51e80564db83ba50d810e71d411b015936e027947a18f83ba614409f01483be527405700f9476040801e0ee8ffa00c809e01581178818a7e114409f014811a527405704094760ee8ffa4318033004801605d401f127a20a124401300f81be00780620048aa62a2803272f83c662f887228982ce37b8bea2ca403300f801e018809e1cd8aa61cc8a8a0ec9a3a2fa8192146402b5858189007c01e02787361cc90527908eed007c01e505801e07a80560b5803e693802a3b480324124057027801e3dd80563e0803e4199a4e89d811e19b866a21a8029015d04a0078ff270793de0158f6a3d880521b980863b481a9015c09e00781ea00f9066693a27619b866a00a886a00cc0563e8402b00f8aa62a29fd22fa82a5007c9ee2a9803e00a84be004818a04582a62a9803e00a84be00c80122a68a8a7a984220078b7e2469e12761401f3fc80320048a9a0078112112965e0078a9a112801200c811221c93de304963e3d041172a9803e00a84be004818a06f80322a68a8a00786f611498be4f7838604595e61069ecd0a9c03e06f80122a2851a13386c610840330cf9cee00f81be0cf82f20278a464ef80122ab803200a801e3e8904a3d6900a02180b66d28162341a02e41696b615b8ffe0a986e25ac86b615f83710cfc3aa27b42f3004802a00f81890b8c4fe73442b333281b718a866218941971a193b903dd55256240d70e7978d033c4d25f088ce64a40531c18a5203581b6014824a35e405303386ea021803e035843a1c181b620a80b674f83320ae885a6ac8a1206f81ea0589c0636e8ebe38280f60e2805241081963bc81de5a140f707a882a263803e06f8a5254a86ba0fb96c656798aa06580f619294ed06dc0ce1ba80d60ae808600f843a2638cb66de9dc638e862a0ac83ba79e803e021952a22e81be06d8ebe36e812a28480b6058835e0cc932207992d506dca1204a8e0a73a938904adcea42e40d703386ea6ac870628480b6021803e06f87161ac86c60bc831a32d9b7a2629a321da9b223428e3a3138b3e0358f7e45d91ea2ad896a04a8dba3af8a56227889247e92062ff832d04ac332284835e04a815e28a976e1fb8841035db7a1c18a1202d803e06f897206d824e0cf93224b580d619183ee0b88e2217141b76de86ea28480864db8ffe5208ab603581b65248a461fd9d322ff894a2c888790cfc24e3c5940219193550c6ca1202d8a5274f882a38486ba25c824e19194010bcc0ce02d86ea1c586c61ac8706284808665b9d3e20a8e123c58972093940219385ba54f40cf29480ce1c182e637c40cf1ba8a52033914a1c582ba491803e1b1870637c8cb6269820618a88ba54a9ce9033d246294803e06f87161b1870649f8df2)) (q (ReplayFast.packedGroup 6 0x86dede19281d301b81d1042c1ba07083de10180361488042042882e0859cda099821a23f9f1226a421b09b8219099c26676c410b04283a685b410b09f810a074427f01083de101827d148c5ea6ce9ce509fc1ba0708036086827e157421b29989a9010c34a2be804201b821a0e8d6ba108431717a91a67394043070804206e83160568822074431720c81d30eb822d056ca4e23183de00d842614840432f58afa0f789fa0109bba2e0a1121df81063038c25010c78e27e834a0f78042304862a2d89936074831605e81ba08840431e383de010831605e81ba0eb8225010c34a2be8a020f7804207481ca0eb8391010c78e28089fa27c89da2938b36010817a06e815a3fa83a11e3c9fa276807a148c08a20e404328089fa27683de108803612780423669dbe59d86fa0e440430f7827e0109ce5074c4121e38c41071c0a269c401328a9ffa1fa81c67ff8a4604081d2004a1610fec98a31e83fa17d85fa2e18041130c4c2148417713081751f7c4c272d409f130809d007c4c200747d71309529060c4c2060413313081310c4c4c20c441bf51f81bd0a5c29606f43fb13083f900fc03e06f40a313080a11f4c4c2246454f15381bd105c4c210547cf1309fb9025c4c202547cb13095451f0c4c25594443130844114ec4c214e47bf13087d51eec4c275347b3130a18d1e9c4c288147a313087c91e7c4c274e479b1309bbd1e5c4c2514478384f81bd1ddd51206f42f713082f51dcc4c246b475f130a1a50b3c4c20b3475713099a51d4c4c256c47431309ae91ceda2e06f47371309a391ccc4c27ef471f13090bd1c6c4c23864713130987d1c2c4c27a147031308a051bec4c222346f713099251b7c4c263046db1308e751b4c4c24bb46cf130a2f11b2c4c223745e313085e11b0c4c21e6419f130819d1afc4c273246a31309fc11a7c4c22ef465f1309ee9192c4c282a463f130a0e918ac4c255246271309595187c4c27e7460f1308ded182c4c279f45ff1309de9172c4c27e945c71309c8d170c4c27bb45bb1309bc116ac4c26c345531308551168c4c26a1459f1309a89166c4c26aa45571308bb9151c4c267a44231308421106c4c210645431308be9066c4c206644bf13084bd061c18606f453312e8035148dd3a1ca989228a99ed147c5d617480cd095c03e06f88fa095451356d95ca1319599143c46658c44e75b984d264644cf11a9a9a134991e0b797c112dd6fe134993111ad606134964d062c18a6674257049817f05fa039033def2033a03905fc17e13a8fe1033c0ce3f841ff0df86b9062c4d664c4177105809d045c17600f81be054803e06f81764bc80621b184ce669818a07f811600c95c20bc948a1c8821e87f84b613f8052473930e18e942907fc03e06f87061bc9b46570a02a4bc9fb61809479062c03e06f817613399a604586c60629b4680a9b2a7ed419304982560969149062c03e06f817613399a604586c64bc857e16c9fb6814a00a01484b601480620b9819237c4177045803e07f846a19c86661b1803e06f818a05d850e139947a5bc96e618096e9143d95a6649972180850b1b19479062d8aa629857e062947907fc0521c181fe12d44ff4db918e093924513ccdf209384e3384921d092c03e8278bfa12f411b5319fe1045c03e06f80321b184e219c811a07f84f249f914a491811609244f31ac80621b1803e06f8032138811a07f84b613c800e021898a1da8e3a30a8c222da84f72ed80c513cc0320c6c31a37c41ff13c86721b1806200c803e06f8df20bc84f6045805238498aa18c81fd13cc03e13c44f700f84b606484f32df82e668341931b1806200c82f2064921d046c6c600c803e06fa09e2fe846a12f942204697a1064c03e06f80321b1824e1388672045868219f866601884ee553819256697a204d832a28144ef00f8469138c4ce6f0984d12dc4b60df93a912dc6c60df8032487803e06f837e52783ee092c64662a41573a0837e4d04093015824a0244013004815512cc012218432f004832d0b4c0120b44073004807112bc0127e5449300494e5123c0125ef4483004968911ec0124a844770049ac910ec0121b4442f004969110ac0126f744270049085104c0125db44030049bc50eec0122dd437700497b90d9c01219743630048a090c5c01273d430f00487190bac0126fa42c7004a1b90adc0126b942a30049b9d09fc01209f41d70049bfd041c01234441030049a5503ec01269640c70048ab500dc01200d409300c837e48792b603e86c60418c9e3349b624d0829e3eb9f0e0d88dce5498eb63698e2a0dd94c219082ea712860a024824603185461099b1a53a81d61ae849e17d8c4e25d40fb0a885fe0038106334837e00c92b6487949e03e824e25f836654981021479341040c0120eb86ee67e82c624a81010a8c106334837e00c92b6487949e530897e19393ea4d0870a2f2424b0158d4604141d30048a2a22ea17d041c37e54e896e00c922e334803e06f92c20148a1202d94ce) (ReplayFast.packedGroup 6 0x7a38aea7338c9288986ea835442b02a9e81109d0f60e983ae0df80320f3c3ce02aa0890f3d43600f927e0bc949e529930e47380520cc816651e936e32984310e9c0aa1c943a3030a2f501fc3b601f41e315c81e1054c15200f43931ef803d0e1c7a200f435f02a8715089c3e6089435714e803d0d2c6c200f4337067803d0cac4be00f4203080800d095c93e10e41b34be912642881b243942132769ba1030c0c2502961644e9616095832a030908a685831e08490a60cd9c6a43f9e2643d43371909f1e0c7425703082562899cbe44f432b0308a265858d5a41c40c308480c10c5dabe58c42bf56d95ca13595e1030dcba03081ea1fa8a267338a5a2489c11030c256289940a2969cba26680c24d3951e54f94f21ed922d030d40a72e8a26296899a0c581ea0c7803e09f82be1b980c20cc84aa0588dca36e8356188431751b92fe51594421ed91b10afca264cd8d5a6fe9176128932109fc1ea09f87650a9c51a18f9ef909fcef257a425768589266d141f72c98335061c0661fa803e68589221cd4067061806200f869e733873604989221e2877a29a85b60f0887a2ed860a0019fde1d8a2f630a85422be80662bc9fe66e48cda1d28fe1061c06200f869e8bd9cce1cd8126248878a1de8a6a16d9b9a0f0818621e860a7f783ce09580a631390a6422977e41c418730481f5029c05e5998186586405f029805d09bd6ae61584de60a422b09d8c8907dc87e21e892279c41af0ad86a902cc5c21b186ce17886be01b827e02f81ae88480b233484565f887de2df880207d40b317886c61af827e02f81ae469a21202a822a15f826e334845665699521f78b7e20080b2655426f06b91a61b3806e59441af02f86c61af85c24f189de09b898a09f86ce01b80061c485e202a8b7e1278cea166832a06b41f75f7962202c97d902fc27e08a86c61c486ce1709b3a322872e82e82a61b082761d69b4602f81f50a9c00602a84be06b41f702a806207d427f09f8b022f1822a17080aa1b187120a9859a1789b3a65ba22509fc6ce01b85e209f95e61b380062f1860a30785e109fc6ce00186c609f41f707d84e108ac6c62c082821b1871208a85c25f386ce00190020af85e20c5832b121860a30643170b0806e57942c302a806213c42bf1b182be269898e32242bf1b1871208a86ce001900201b85c217883222539dc609fe0ba12f426f1b3806e00085e209f826d08ac22a614827e1b28c3a1b186be2c085c205686ce00182f60a5c70e1ab427f1788062276870e09f86c213e8a2e1ab996e166427f1b189da1b380061788a2a4698c8a1ab8b7e1828c2509bc6c609b8a2a3228b7e5798c261c886ea738426f1b186c21f780a2579a20265b845108ac6c61af871227789fe08a86ca20e87dd099c0627d8422b19f86c61c49001089cb1a13d420b130a2f507dc63205c41f307c85ae15e95fd07cd5ae16095a106fc39e06f41ef580859656941d363a82da0c841cb561959215e958d070d1fe47c888647841bf5b285825b541bb5d180a902bdfe280080ad061c1f258140a707d80a5017c05e5d9418316480a905ecdb2114415b30fa25d03bc1021ab40bb27ca1fa1ab40ab01880aa1b1949d02ac6c649f815a05e80ee1b1a09e2fb8c0a02a90f6393949102ac15a6d18946249a09e3028bee1b1800e1bc837602188ba05e80ee0cc8a120609b4a014803e1ac803206181ba1b08c121878af684788fa02a820a3e1824602e936906ec9260619ac204541872f7935230a415b01486c651e86c6529817a03b815a02186c6018818600c91ce0039dfe0bc8dce2628e2a10a936e5b09435061c6c649f81821b190f605e80ee0cc8a1200f86c61ac81620d78db669ea1b277f9439060c052142417b1b180b649f41671f187d1056c6c649f410732b86c60039a32319816503bc6c64c340a75d981ee5be408b0ca8701010d93a66884da5c2403700d80420d28186088a1da010941a37e808a0a58d99022c042061941a00d82221d38739010c0360f783ae0af822608a80a600d808a0f780420e4859e0428a61029c0a61094043089817a010408b01e806e08840430af9bb100dc3ae00d834a01088322be822e01b83a100dc04228a8036070808a03b821620f851a1678d9a183a11503bc036308860e00e408b0f786c61af83ae7cd80ed00dc04228a941a3669e6e06e81c20f7941a02280360108a2a3668b0606181ca37e86c60c5851a041854e0b0945a2ed8c0d041dae21dd8bb61004043010810605681be50689fa37e849a157838609b873a1e0415b0108106002810a6b08419042cafa1068349041c3de070842606e81d200d40430108c22056804207281ba07083de04281821b1891e1028406183803614686fa0868c0e03181d604185661488c49086cb6283e4183010945a010810a0608cee07283de3038c2a0dd93ee0e18781056c04241d410b06e81c22ec8bae056404306e81c20f78042042898a2df821a10180360c58cfd086c21a0d2410b0d2810a)))) (q (q (q (ReplayFast.packedGroup 6 0x1380ea07f803e3f7915601886c602a870e00380a21f785424f083762e781be0d28c92262822e046812201f8b7a5af8142014901e49180b6050407f3428cb60ec901e491807e02d9c61048c03e02380ea01391561c38fde0eb9b5a00c803e4f091561b180621ac822207a81a2407924646384fe0148f6e11c92d1046c08e01380ea07f915600f80a21f7854206f834a08b8b9e1b1800e1c3837604880326d6811a07e4123023804e03a81fe455803e02887de15081be0d2822e1b18c922628b9e003870e0dd93c202a80620738b7a04880fe0c1859280280525af814342d93924eb8b4605041cf00f91561c393c202a86c6342893e32d820e0ec859240783f680283aa07681ce0ce422f45586c6324898a2dfa1fe1258cea83b420f0c182660fa41ff2bc8afa06fc0ea023803e3f7915604380aa16b96c5067c1be0e796cd050cd2e5cb409f0278ac24a940eb03a803e01383c22ea85422bc8af66d08afa01881867f7816503acbaa00f80ea02a84fa19c85422be974503acbaa00f826203a41074cf940651840eb00f8baa067871600f808e01180ea6e485a6005868617c40eb5ba996213798a9032c186032823e1618015013c04e03a804e2ea803e1508afa023826d013c726013808e0bf404f1b1808e00f864a01b822e013408f00f808e8bd821e0418725023c03e8bd810607f9ede01e8f8e0b3819a050837e0238b9e7a987261b583ae21e9f4a3098b7e82280322f28df213882760839d3e4b3888a09fc056542427754c953a4d0951653a950625f885507fc03e8bd80321d481061d0815e0df80a21f7827e63b81fe1c9a1fe1c583ae1b5831609d844e14b846646392460b78f6e09c92d509dc03e01493aa112827507fc10600f875202887de09f9e8207f427f2ea82e203180762bc818507fc03e8bd81061d0a08a00f98ee0df80321388172431863a07f4277119852d090c6f21a6421700f8046070c6b637c41071b19ede00f80aa8bd803216e810619c84fa4fd41071b1803e8bd803216e87561f79ede02a81c25d1856e1c182160b982c204197a1085c03e8bd87561f780aa1b1803216e9ede0708ad25d1856e1d080a2085844a57e421700f87de1d586c68bd803202a9ede070974615b870616e806237c82c213886ba0419885070c03e1f7a2f61b1803216e9ede02a833682e8af22e88b9e6d6874689789de07086ae1c382c9070c03e1f786c68bd803216e87560cda0ba2e79b5a880898a2e987427b7866215b82e632d8d0a070821600c86c613f8275085c6c67b7803e49580a9041c03e02a83ee1f7a2f61d586c600c85ba7b7854a5fa833682ea2020418b9e02a86c601897e6164866215b97d60b9805234b93ad070c27e1d086c616ea2f602a80620fb862e19182f21c8821621e80da5e18242070805246a42f302a870e19882c909fc7421b185ba8bd815e02a939249184fe4638a1e18c82761b586ee1ba82724b242771c8821603685264d741fb1b18fde4f081ea4e4924613f816e5a341eb02a80620fb862e19198b645281ea01491d622791d107ad1f2488816e23d41c709e93f9063caf27da9dee6bd87dd061c5fa0f58015051c68e1a29af504bc27e3bc90a5044cafa0208419027cac204b40671a78fe900ec03a1e4405f01797323379719017ccda493404b1f7a0a100ec03a01883b60f180c200f804a0618baa82285420718ae2309404b73383c6030803e8bd83c2018915683d805e18a804a5bb8c5e65f996265e8066596404b0f180c200fa2f60189156017862a00e8c12733a0f62be87160ed83c211a809e018915618a846a00a8cd25b896ea5c196fa3379ef2323804a5a1814681e841a2d880f9027c4d2317992a64b991e019c65207e405f063805e13484b6339991d017d6ea33996fd00ec3c6030803e8bd80620ed851a0618c225168bb68228c0d005c3a600e80c210a803e10981ea02a83c28bd809e2b69156017816600180162ea80c200f811246f8541017c35e02a842607a803a030803e8bd809e45583b60198afe0179756586409f10981ea00e80c200fa2f60d783c202a87960a2809e192800601b81660e684ce47341672ea8329027c3c200f87960a281261af81ea030a2f60ed851a05f80661978afe01b80a500ec2760bc80aa027915605986a61a6803a10e842a00f842607a83ca1b7a2f6802882e185840d059c16600f9436027827602a98ee45582f2114843a10a936e1108fba29c852e118845a11f444363b84427fa957614b9ba6143447f30487d9059c6f2059409f09d803e02a809e82281650bcc27600f80aa3e5851a1c4a08a0bc403b114827600f803a61084d213196ae7b79829114c0aa011444378b847e58c42f309d803e02a809e75a82f1105c7a62a199e509dc03e09d80aa822816610543cf0bd800688e427702aa08a00f84260f3842a07a80aa05984424db927e103816243595de8bd827604c43cf10e83cd056caf220b8159059c42a00f81660bc443b49f80b652744333648996) (ReplayFast.packedGroup 6 0x2698e3a0038c6631c80c6040820a03f88ba00f88e602a826e12e808a1e7954d09bc5167ed92f21cc857a567420b104800103fc6c6099825200f86a206040f300f80aa1b198921e780f249183ee62a820a58c40f3049803e02a8062021808e1bf816236d96be69e92d24eb9dfe4dd408f02380f101ac2521b182660b680aa16486c6099800e01a83666dd406b1b1806a66d83062698e3a09482660b6800e03fa2920a48c72239810209b803e1e7808a7b3426f07280a9099c0aa1b1803e0948cfe1b697467148caa7098cfe00c903626986c615b99e6006800a098c8120c8425375a9dc632a8b7e07686c60038361093d98e66884d664e423f1bb869908bc5d2866422355f95f223395d5083c03e083811b0468125083ca2a26f420b119989507fc13e74441fb50882ee624404302c80aa013867201040d70359f6e0b240ef0ad80ed07cc6c622c86166bc40f702a954e19c80f507bc07a2bb842107ac0aa1b1811e0828515010c0b202a804240041df07c81ee57d404301085b263897c1016c0aa049805a31580864af414f05395b5022c66619c867e02241db2698395075ce3a03141cf6878d3a2e781d506fc02e17b801506cc0ca11b801505ac9a6124412b17c8015044c00610640eb018809e44d403b0df80c200fa2f67c6a1460779b4a00e81b2030803e1d2968500bc02e5fb40d355595ca137959902dcbb62e78f95027cd2602d809e03a8d7902dc08e41c409f03480b602783b60e9409f02d90a673380c2422912e09489660cc803e0278efe0c9a05902dc0d20238d26422801644c8f560c381e202d90fe31e83ca75a985218e90b9034c0d204480d201890a60ed8725044d08a42980b644c40d300f829e04480d2699908a1ad824e04a90fe1b8837244c412b0149131034c112023803e349812a4228f6e1ad8f161b980d104ac5720189a8244b828a8bd908a027a235044c08e0da83ca15c803e10c80c2000a2f6018857200f87162b69a6e1b5879618c912e28d907d038c002308408f00f808e804898e038831204a8052005908a43f80b6214811242990ba1f586e218b83ee636870e60c412b038808e00f8312263a01222e908243c885205a82ba32d9c7a33a81b61b68129068c0028bd851505ac08e804803e038831243c90822149fca427898e43e86e204490ba1f5862e0fb95a6636866619b879a3f74113509803e0c487d1038c08e80480e103ac03a44e40e33498d79023c08e4309131023c086422407f1a18715015c8ba56d82be1db805501bd5b6015d55613495c9013c33e640995e15f9975012d5ba56784ca5564003000803e027804a00080ea013808e00f80320f1805605b807e4558afa108806e00f82a6011885213391b901fc00200f805605b804e012800e1c3807e2be81120dd827d01fc03e01387de028870e000805605b8032012800e03a808e3f793c201f8af20cd834a0a08b9e0509b5a07a939101fc03e02380ea01387de02a8002015816e0f1804a0f68052541405701383c601280ea023803e01587de7da801601f80e20f6407f013807e1c3804a01583c60038afa0dd8df101fc08e01380ea00080560f180324558afa0ff8b9e01f40570138032012800e03a808e00f80a21f7801601581123f781424918646452414375a8b7e0d8411317280b275a40570f1803200f91560a986f601184ce452404b00080ea013808e00f86c6455804a05080320f1805605a80464528c262df862a04484cd05ac05601380ea000804a1b181420f1803201fc03e0118df201f8cc64af928a1909149015c04e02380ea000803e1b181420f1816e05a950a822805505ac6c6455803e01184d20d397c21709d6a0444143027803d048d11a4a7816a420411b1b1851e455407f134991d012c08e03a86c64558afa012803d000c03e07f8002012cb9e150400302396ea01f803e07f804a1b18422002804e00080b275a87de1c3811a14180aa01880ea0238122017814215b805254d946266585b2504969d050c33e1fe857e5c4412301f803e07f804a1b18422002804e00080b275a87de1c3811a14180aa01880ea121812215b833e6658bc9048c04e012800200f807e02c9d6a07f85421b186be141870e018808e014884618688fa19d805a28b956e55c9aad012de821c581a2048808e03a803e1b5970601f80025ba84563099f4a2df862a1219a9e11a96f65b68b1606f84e6166814201241bf00f846a15d860610d8dfe38c865619684ce33785c27bc41437bc8cde169953254292be53b801602d889e1ea88164d2a15a3a3404b00f808e03a807e0009f4a6a796f63098b7e5ba812601281423379ef1068c08e03a803e01f800200e8c267d2831e2df900e5bd8143542873e53b4123023804e000807e01183c600e803e3099f4a0c78b7e18a900e0e6910e5c8400307f803e01f841a17286c602887ca03a808e000844a5b897065b6803e5ba8122490846611a412314a935d034d07a438805202d80d1046c4ae2aa854101fc08e)) (q (ReplayFast.packedGroup 6 0x1c9821e89b83161198fc501ac00a2bc85c201a80a201d95de4ee80aa2e88bd61d7a2f6066813623983be7f740ab00285c24ee8af201a80a20318c3a02b80aa31b85426bd823a00ca17502bc73220c854102ac00a2bc806a0318c3a17093ba02880761509af600ca24d028c00a23085120f98baa031406b00285c257780a24ee851203081f614b806a77d983a09e88e263b80aa3048b5e2c78b6202b8316119a09e1ae40ab07d8c26125846230086b901ac00a0288b5a3098c0217081f60308a9e2a48af2313806a31e816a7f78496118879e46392462098126078977e4d0406b2d68af22a78a921008a9688088e234240630028715017c69e052860e08c405b002858604a404b1ad92b5007c01e33f40430028045007c00a0078b7e18981860808b6a0109b221da84020028f9602d813e0cb85a9010c00a0078b7e189818603280420028b7e00786263e58b6a061807601285f21588226308404b00280ca06181b226b828d010d03685d401f308800a2da8b7e1468ada2ed8771006c00a2b6400f146800b003800a006803e02c86c6172864a18f80aa0009d6a417848a01680d6049400f002801a2be86c6003837600f80b218f80aa198804d006c03e002801a1c68c29006c00a1b1801a010400b00f800a007805e00c81a1002c01e00286c601a804a7da8141012c01e01780aa00c804a4bc9b02814867a16b959e07a404b007800a01a805e02a86c60188bd62f7819e37c80ea01283da02f86ea1b1800e01a801e08282ba0ac8cca1c880ba10f8ac503ac03200280aa1b1882e1b7883218581260169fa2035c25a5fa40bb01786c624d893227d80ba07d81b501acd1e2a888c22a1801e002805e0188032067806a27789ea19d866a0d1872203a80be03582fa216817103ac00a02a86c61cc83d208a93f5035cfde6e186024f0406b2a1801e002819e7f28d1e230805e018806a1988c3e15a81720358516012810e2078121035c00a0188df200c80aa03589ce03a882e18581f2049805a096958103ac05e02a92f257086367b540d70179af607a406b007800a34788c201780aa1b186ae1c381527b39746072818d007c05e1b1800e02a80ea03580766bc94c60078a862a580ee1c385e5007c0d603a86c66bc828a16e9aee1b7872a01da24e08d811604788020538a7e07d945a06782b2097809203d801e01a414f03a86c603585ba6bb9af20a2872a01da24e08d81160478a2a017800e02a820a1209f466c0411f28a86c600380aa27881de77d88ea11e411701780aa04589e60a581c9045c76a26286c6003853610b40d703a86c600381160008bde2f580d61008182000883220886c619e81ba19d8301035c0022f7819e02a86c601882c2138811e1c380d5047c06237c800220c882e05780aa1b186b20d48dbe3698ea204791de23c815a255a0be4658171047c1260168fa9045c05e02a86c64bc811e0aa984e15f9fb630f8116050df46321411702a81921b1805e4bc80aa15f9fb619d867a1c880ea00380622628e3a05383ca04580f605084b23c084fd053ca4e0eb879903ac05e3f7851602a86c601880022f58bde067814e02f828a03a84e219186b902fc05e3f7851602a859202f82d5053c05e14580022f78bd6012814e02a81ce164867a19d80be207810e75a9f6601641cf01785160008bde0678bd63f780aa1b180620a280ea138864e18c8172014953106ec15a000419f1b1800e1bc8375048c2ee01640f7087872102fc6c67db80ea889405f00f805e577805e1b183ce02f867206040eb1b1800e03a40bf01780022ea86c600380be2f7800a0a280eb1da898a07540bf01786820008baa02f88ba28a80ea293870103ac05e1b180ea00c94220bd40eb017800202f8a2a199872219c86c618f868219f80aa01883ca03a88ea03d89e220e40f701780021a08a2a22e8baa1c040eb28a88ba18581de20740bf19c805e1b1863e02f80aa018828a3228032140819d02fc68200086c600386662f781cd017c05e02c80ea02f800a1b1800e02a8672199867e03d85920a288ba1da88e62628c7238e8475041dd3e4d040bf02a86c619c86820178c8a82e80be22e80ea164954e239870103ac5a2308406b00c86c601886b213881721ae831a10781561b89535017c1ba1b1803e1af81d219c866602a80621c8806a013871a1ec8c1a18381ee0819fca877860a1ee855207e805203a81220178105081c06217799fe0f241ef00f80325088609074c1ba00f867202a8cfe1c6804d06ec67206e409f027913d03fdada14640f30e8803d036c0620308002146408b0868b6207d8b3901ac6c67b7801b07b8c29002c06a1b1800a269825209982ba0749c7a32d8c3e003803e06d86722c98032082851602580d9002c03209986c601aa00a0ab800a00685ce269826209982521b1806a802800a829867230f800e00fa0361b78cb2082851501ac0322698e3a09486c60228206111826600f86a201a829a6d280aa03c8591022c6c6099825200f86a2) (ReplayFast.packedGroup 6 0x190760e1402303b80060f7800a0008f8e20c88227b7882e02d9676008802631a80022f5832e12395e63019a75009c00675a8f8d008c016002800600080ee00880c61b59ede00d8802057803200985f60248246489810637c9532012ca1209c402700280063e380b6000882220c882e59d9ede0f780263c98c6e24889260228479009c00203b800a20080160248029008c00a0018002200882e7b7882220c801617589be018868a1a3809222b838a3408029006c0ae0b780b1001c006005c37e0024007009800600f8062005861200095de050814602685f1001c0620058612002803200f80ea034801a1a181660198002001802228a828617b403b09a92cd00bce820024017002803200f80621ba8016045914a4a2863200980f600f868600b402700f806a006813e171400b002803e018802604a86861a2868e050806a03a9af6000402705d805a009801a01d8121002c03a00f80522bb841a01280060ca8bb6038800a00f805200e8626012859e0b4883d014c04a002803a014805e015810a0018165017c03a0028052000805700f80fe33f80562c08111014c03a0e18009012c03a0028386036800a00e838601480b60f7804a05f83ca00387ae0008bd605a405304c803d002c05200e800a3e3804e000810a00f85ca02d859e117815205f814e0f2a07a071808e0288df1002c03a00f800a2c087c2003803a00f800a2c0841a00180521a89eae1f09b3a02d859e1dc824a155936604783ca07180e61b5805e043400b014803a00f800a037804e03b806204386d61bb86ea017400b003800a1f086268bd80422db818a336913a4ec92be54c81e653b402b00a8df1014c03e00e80c28bd8052030800200f859e1c78b024d9841a00180570ca800d014c03e02d80c28bd800200e859e1c781260f0813600380827f7841a2a0832900ec0b600e803e014813a1c2405300e80de014806201b86ee1ba803a01e86f200f8056033859a75a804235e8bca04181a617f809d015c06e0f7803e018805201080ae02981021bb805601f40a7010840a2c08016169800901fcb623068c06010803e04b809d015cd2227e89da0f78afe39582c5014c03a000883201895de20b8afa7b7806e1bb86ea0f7803e0f2870a071813a049805209581da2698d0217580d5014c70a04e883220b9ede07188222be8bd601489e6033859a1748221014c70a04e83de01582ea27c868e2d8805260e85f501bc0f200ec0621bc803a03080621bc803a00f80461bb806e01f80ba029855a0c48105029c046013803e03280a60cc8086284831209e946e54f9b1a5e594ed029c40610283de00f92be02985c275a40cb3348df2011803e05883320218a1209e9b1a3348bca351836e22a94f102ec0b601b80621bb86ea01386f200e803e4d0946653092b606981625ba96865b98afe18187ea5b69ffe05e40a717d83420769dda04082a214c814901fc0b6769806101bc04602d80621bb86f20f2803e35e8312023405f01b8d7900ec00200e805e41d8d79017c03a00f810e01886ee1ba804e00386d6017806e5798b7e0d58c1901bc04200384a62f2810605c81a60de8dd2385853e18196e613a9959017c03e18a8c2900ec03e02d83b60038c2a00e805e18a80a5014c30a87782fa2cd404f01380621a1800d013c046000803e01886861a2868e01b815a207820d012c04617585d200f8cfe0fe804a167803e0188686046404b01185d675a404700f8046049801601f8042012805201380ca04380ba169857617099b9002c00a09340ff00280fd05fc00a08f406f002806d05dc00a06f40d300280d1056c00a66a41530028241053c00a084414b00281ad050c00a1444137002817d04cc00a05d412b0028195048c00a04c411f0028d7d045c00a214410f0029a6d03ec00a5df40f700298ed03bc00a82240eb0029155039c00a70340d700280f9033c00a1aa40c7002869901fc00a0499e8201f404f01f803e18f85ca013a2023228a961f4407f002803e1af91a610580ce0f3817d011c07e011801501fc00a031807e1464047002803e0318046012805203286b60f780d606a87b215187a62a183ba0399a6d035c03e17080b9032c4ea03296e6162858e5a385c25c240cb13a859a105970a16f968d012c04a52740c7002803e1af800218f835a28a93c623f8c360059b4608540bf070803d02ec00a5f240b7002872502cd66e135964d02bd91e135997102ad4c2487864254c402f002802e0098585027d76a1359759026c02617b40971fa878500ec03a027406b0028f95015c00a1f38096037870a01e81ae67b822e6ce80560e0402b0219531009c00a2bc85c2009915655a80d22ea85420e4802a3fa806100ac00a026806a00a9c0d01ac5da0fc402b00285c200991562ea8af2150809a030802a0ca86ee1bc814a6249fde01a803237c8d7a028cbca0418162501409b00285c200991562ea8af215084be23a88e607f406b05a8099009c06a17080261e7800a0f998ee0f8852e))) (q (q (ReplayFast.packedGroup 4 0x1886ea1bb86d6001801a011803200f8f6e043802a541934248780aa05b8026719827100ac03e002801a004800201880161bb800604386ea1bc86d601180320218026138810605c829e18e86424ec9e6e542880653b402731e801d003c012000801a00340230058006006804e00f89fa27f869e03340130058006006804e00489fa27f83920334013005800600280260088bd601886f220080920f780127df807200a40270088016001801a013803e167845e0538839004c0621bc8016001801a002880202480460088bd62be804e0f7803200f801220e814e28a86d2049802a5488b7e1239d6a30980963138bee0099516055802e03e921d00bc01601886ea1bb86f2002803249c914a4a092ba4a58e5a48c8ca621940270028032005812654880621ba86ee1bc808649c914a48c855a4a2929a4aa92c23298866396401301886f20058006006800a200809201183de3668012009920e124402700580621bb86f21b5800a00c922637c810654c803a546402301886f2006800600f800e008859e1718c2279b945a12e838e303402320f801b13b801600b802200980ee057800a00c803e01084e20418df202b80be0e9806208786d61ba801a01280a9009c022) (ReplayFast.packedGroup 1 0x62005800e1a58692008801200086f2001801a01183de00f800a37c801e0098b0228b88ae1248bb6308400b00280120008016)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  intro h16 h24 h62 h64 h78 h87 h88 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26313 := ⟨⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z922,(zp true [21,38,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1943,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z1943,Z1943⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z184,(zp true [7,26,62] [] 0 0 (by decide)),Z184,Z184⟩,⟨Z1138,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1138,Z1138⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z375 u16 16),(zp true [11,38,59] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1361,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z1361,Z1361⟩,bk109.2.1.2.1.1,(zb 18 5 (by decide))⟩,⟨⟨Z596,(zp true [14,25,26] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u93 Z1610 93),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,bk113.1.2.2.2.2.2,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z983 u87 87),(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1993 u104 104),(R (R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1173 u24 24),(zp false [3,5] [46] 0 1 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z455,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1423,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1423,Z1423⟩,(R u109 bk107.2.2.1.2.1.2 109),(zb 29 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z1754,Z1754⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u56 56),(zp true [7,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1018,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1018,Z1018⟩,⟨Z2048,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2048,Z2048⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z286,(zp true [11,19,41] [] 0 0 (by decide)),Z286,Z286⟩,⟨Z1311,(zp false [9,57] [46] 0 1 (by decide)),Z1311,Z1311⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1501 93),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u93 Z1501 93),(R u93 Z1501 93)⟩,bk113.1.1.1.2.2.1,(zb 37 3 (by decide))⟩,⟨⟨Z755,(zp true [19,35,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120),(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,21,26] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1095,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z331,(zp true [11,25,41] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1327,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1327,Z1327⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1545 u32 32) u62 62),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,bk49.1.2.1.2.2.1,(zb 47 2 (by decide))⟩,⟨⟨(R u96 Z822 96),(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1873,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1873,Z1873⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zp true [19,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z930,(zp true [21,41,47] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1962,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z1962,Z1962⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z188,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z188,Z188⟩,⟨(R Z1143 u88 88),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z380,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1397,(zp false [3,5,33] [] 0 0 (by decide)),Z1397,Z1397⟩,bk45.2.1.2.2.2.2,(zb 20 4 (by decide))⟩,⟨⟨Z609,(zp true [14,25,62] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(zp false [5,24,57] [] 0 0 (by decide)),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,bk49.2.1.1.2.2.2,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z988 u87 87),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2006,(R (R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u24 24) u88 88) u92 92),Z2006,Z2006⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,14,19] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1279 u29 29),(zp false [5,20] [46] 0 1 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z472,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1433,(R (R (zp false [3,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1433,Z1433⟩,(m.sepC 47 (by decide)),(m.conC 11 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1769,(zp false [6,18,29] [] 0 0 (by decide)),Z1769,Z1769⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56),(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,14,21] [] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2054,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z296,(zp true [11,21,37] [] 0 0 (by decide)),Z296,Z296⟩,⟨Z1315,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1315,Z1315⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1506 93),(zp false [5,9,24] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,bk113.1.1.2.1.2.2,(zb 38 5 (by decide))⟩,⟨⟨Z772,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨Z1837,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,bk49.2.2.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z160,(zp true [7,21,59] [] 0 0 (by decide)),Z160,Z160⟩,⟨Z1103,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1103,Z1103⟩,⟨Z2176,(zp false [17,24,57] [] 0 0 (by decide)),Z2176,Z2176⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z347 u87 87),(zp true [11,26,35] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1341,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1341,Z1341⟩,⟨bk109.1.2.2.2.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z559,(zp true [14,19,47] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u96 Z1556 96),(zp false [5,17,54] [] 0 0 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,bk49.1.2.2.1.2.1,(zb 51 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,26,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1885 u104 104),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56) u62 62),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z934,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨Z1979,(zp false [9,33,57] [] 0 0 (by decide)),Z1979,Z1979⟩,(R (R u120 (R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z192,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z192,Z192⟩,⟨Z1159,(zp true [41,47,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(zp true [11,47,62] [] 0 0 (by decide)),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1409 u92 92),(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,bk109.2.2.1.1.1,(zb 25 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(zp false [5,29,33] [] 0 0 (by decide)),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,bk113.2.1.2.1.2.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z993,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z993,Z993⟩,⟨Z2021,(R (R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u24 24) u88 88) u104 104),Z2021,Z2021⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z261,(zp true [11,14,35] [] 0 0 (by decide)),Z261,Z261⟩,⟨(R u93 Z1287 93),(zp false [5,51] [46] 0 1 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk43.2.1.2.2.1.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z484,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z484,Z484⟩,⟨(R u93 Z1493 93),(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(zb 33 3 (by decide))⟩,⟨⟨Z696,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z696,Z696⟩,⟨Z1779,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1779,Z1779⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2062,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2062,Z2062⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z300,(zp true [11,21,59] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1319,(zp false [17,24] [46] 0 1 (by decide)),Z1319,Z1319⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1515 93),(zp false [5,9,54] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,bk113.1.2.1.1.1,(zb 41 2 (by decide))⟩,⟨⟨Z776,(zp true [19,38,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1849,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1849,Z1849⟩,bk113.2.2.1.1.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z164,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z164,Z164⟩,⟨Z1113,(zp true [35,41,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2197,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z351 u87 87),(zp true [11,35,47] [] 0 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1351,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1351,Z1351⟩,bk109.2.1.1.2.1,(zb 17 2 (by decide))⟩,⟨⟨(R Z586 u16 16),(zp true [14,21,26] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1591,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1591,Z1591⟩,bk113.1.2.2.1.1,(zb 51 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,35,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1889 u104 104),(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z959,(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨Z1989,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z1989,Z1989⟩,bk49.2.2.2.1.1⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1164,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1416,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1416,Z1416⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 27 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [14,38,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,51,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.1.1.2.2.2,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1003,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1003,Z1003⟩,⟨(R Z2043 u104 104),(R (R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z268,(zp true [11,14,59] [] 0 0 (by decide)),Z268,Z268⟩,⟨Z1307,(zp false [5,57] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.2.2.1.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 3 5 (by decide))⟩,⟨⟨Z499,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z499,Z499⟩,⟨(R u93 Z1497 93),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,bk49.1.1.1.2.1,(zb 35 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [19,26,35] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z1784,Z1784⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,19,41] [] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1076 93),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2075 u56 56),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z320,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z320,Z320⟩,⟨Z1323,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1323,Z1323⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1519,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1519,Z1519⟩,bk113.1.2.1.1.2.1,(zb 42 2 (by decide))⟩,⟨⟨Z812,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨Z1856,(zp false [9,17,30] [] 0 0 (by decide)),Z1856,Z1856⟩,bk113.2.2.1.2.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(zp true [7,25,47] [] 0 0 (by decide)),Z175,Z175⟩,⟨Z1128,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z2203,(zp false [18,20,29] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z357,(zp true [11,37,47] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R Z1355 u92 92),(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,bk109.1.2.2.1.1,(zb 18 0 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [14,21,62] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,bk113.1.2.2.2.2.1,(m.conC 3 (by decide))⟩,⟨⟨Z904,(zp true [21,37,41] [] 0 0 (by decide)),Z904,Z904⟩,⟨bk109.1.1.2.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 54 0 [62,38,22] (by decide)),(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z923,(zp true [21,38,47] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1955,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨Z185,(zp true [7,35,37] [] 0 0 (by decide)),Z185,Z185⟩,⟨Z1139,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨bk43.2.1.1.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1362,Z1362⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(zb 20 0 (by decide))⟩,⟨⟨Z602,(zp true [14,25,37] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u93 Z1611 93),(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1611 93),(R u93 Z1611 93)⟩,bk113.1.2.1.2.1,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z984 u87 87),(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1995 u104 104),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1254,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z459,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z459,Z459⟩,⟨Z1427,(zp false [3,18,29] [] 0 0 (by decide)),Z1427,Z1427⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 29 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [14,47,62] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1019,(zp true [25,35,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2050,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z289,(zp true [11,19,47] [] 0 0 (by decide)),Z289,Z289⟩,⟨Z1312,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1312,Z1312⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1503 93),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,bk113.1.1.1.2.2.2,(zb 38 0 (by decide))⟩,⟨⟨Z758,(zp true [19,35,47] [] 0 0 (by decide)),Z758,Z758⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 51 1 [59,35,19] (by decide)),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(zp true [7,21,35] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1100,(zp true [26,47,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z333,(zp true [11,25,47] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1333,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),Z1333,Z1333⟩,⟨bk45.1.2.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,bk49.1.2.1.2.1,(zb 47 3 (by decide))⟩,⟨⟨(R u96 Z823 96),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1879,(zp false [9,20,53] [] 0 0 (by decide)),Z1879,Z1879⟩,(m.sepC 53 (by decide)),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z931,(zp true [21,41,59] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1964,(zp false [9,29,57] [] 0 0 (by decide)),Z1964,Z1964⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z189,(zp true [7,35,62] [] 0 0 (by decide)),Z189,Z189⟩,⟨(R Z1144 u88 88),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2225 43),(zp false [18,29,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z381,(zp true [11,41,62] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1400,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z1400,Z1400⟩,bk45.2.1.2.2.1,(zb 22 3 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,bk49.2.1.1.1.2.1,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z989,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z989,Z989⟩,⟨Z2017,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2017,Z2017⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,14,21] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u93 Z1281 93),(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),Z2242,Z2242⟩,(m.conC 3 (by decide))⟩,⟨⟨Z475,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨(R Z1434 u32 32),(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 33 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(zp false [6,18,30] [] 0 0 (by decide)),Z1774,Z1774⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56),(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2056,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2056,Z2056⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z297 u78 78),(zp true [11,21,38] [] 0 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,(zp false [17,20] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1507 93),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u93 Z1507 93),(R u93 Z1507 93)⟩,bk113.1.1.2.2.1,(zb 39 1 (by decide))⟩,⟨⟨Z773,(zp true [19,37,62] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1838,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z1838,Z1838⟩,bk49.2.1.2.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨Z1104,(zp true [35,38,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2177,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(R u64 (zu 59 0 [58,57,63] (by decide)) 64)⟩,⟨⟨Z348,(zp true [11,26,37] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1342,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),Z1342,Z1342⟩,⟨bk109.1.2.2.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z565,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1572,(zp false [5,17,57] [] 0 0 (by decide)),Z1572,Z1572⟩,bk49.1.2.2.2.2.2,(zb 51 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,26,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1886 u104 104),(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z936,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1986,(zp false [9,53,57] [] 0 0 (by decide)),Z1986,Z1986⟩,(R (R u120 (R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z193,(zp true [7,38,59] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1160,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1160,Z1160⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1410 u92 92),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,bk109.2.1.2.2.2.2,(zb 26 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(zp true [14,35,62] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(zp false [5,29,57] [] 0 0 (by decide)),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,bk113.2.1.2.1.1,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z997,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z997,Z997⟩,⟨Z2022,(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2022,Z2022⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z262,(zp true [11,14,37] [] 0 0 (by decide)),Z262,Z262⟩,⟨Z1290,(zp false [5,53] [46] 0 1 (by decide)),Z1290,Z1290⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z488,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z488,Z488⟩,⟨(R u93 Z1494 93),(R (R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u104 104) u128 128),(zb 33 4 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp true [19,25,47] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1780,(R (R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),Z1780,Z1780⟩,(zu 51 1 [50,59,19] (by decide)),(zp true [11,14] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1042,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z2064,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2064,Z2064⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z308,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z308,Z308⟩,⟨Z1320,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1320,Z1320⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1516 93),(zp false [5,9,57] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,bk113.1.1.2.2.2.2,(zb 41 3 (by decide))⟩,⟨⟨Z808,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z808,Z808⟩,⟨Z1850,(zp false [9,17,24] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.2.1.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z165,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z165,Z165⟩,⟨Z1114,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z2200,(zp false [17,29,51] [] 0 0 (by decide)),Z2200,Z2200⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R Z352 u87 87),(zp true [11,35,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1352,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1352,Z1352⟩,bk109.2.1.1.2.2.2,(zb 17 3 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [14,21,38] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1592,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1592,Z1592⟩,bk113.1.2.2.1.2.1,(zb 53 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [21,35,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zp true [37,62] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z960,Z960⟩,⟨(R Z1990 u104 104),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,47,62] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1166,(zp true [47,59,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1417,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1417,Z1417⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 27 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.1.1.1.2.1,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1004,(zp true [25,26,41] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R Z2044 u104 104),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z270,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z270,Z270⟩,⟨Z1308,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1308,Z1308⟩,⟨bk43.2.1.1.2.2.2,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z500,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z500,Z500⟩,⟨(R u93 Z1498 93),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,bk49.1.1.2.1.2.1,(zb 35 2 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [19,26,47] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(zu 51 1 [49,59,19] (by decide)),(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,19,47] [] 0 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u93 Z1077 93),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z323,(zp true [11,25,35] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1324,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1324,Z1324⟩,⟨bk45.1.2.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1536,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1536,Z1536⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(m.conC 4 (by decide))⟩,⟨⟨(R u96 Z813 96),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1858,(zp false [9,17,54] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.2.1.2.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z176,Z176⟩,⟨Z1129,(zp true [37,38,47] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2204,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2204,Z2204⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z360,(zp true [11,37,59] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R Z1356 u92 92),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,bk109.1.2.1.2.2.1,(zb 18 1 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 Z1604 96),(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u96 Z1604 96),(R u96 Z1604 96)⟩,bk113.1.2.2.2.1,(zb 54 5 (by decide))⟩,⟨⟨Z905,(zp true [21,37,59] [] 0 0 (by decide)),Z905,Z905⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z924,(zp true [21,38,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1956,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z1956,Z1956⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z186,(zp true [7,35,41] [] 0 0 (by decide)),Z186,Z186⟩,⟨Z1140,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1383,Z1383⟩,bk45.2.2.1.1.2.1,(zb 20 1 (by decide))⟩,⟨⟨Z604,(zp true [14,25,59] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R u93 Z1614 93),(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(m.sepC 50 (by decide)),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z985 u87 87),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2002,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2002,Z2002⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1276 u29 29),(zp false [5,6] [46] 0 1 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z470,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z470,Z470⟩,⟨Z1428,(zp false [3,18,51] [] 0 0 (by decide)),Z1428,Z1428⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 29 4 (by decide))⟩,⟨⟨Z679,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z679,Z679⟩,⟨Z1756,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1756,Z1756⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(zp true [7,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1025,(zp true [25,37,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2051,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z294 u78 78),(zp true [11,19,59] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1313,(R (R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u24 24) u88 88),Z1313,Z1313⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1504 93),(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),(R u93 Z1504 93),(R u93 Z1504 93)⟩,bk113.1.1.1.1.2.2,(zb 38 2 (by decide))⟩,⟨⟨Z764,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z764,Z764⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zl 51 1 [50,49,59,35,19] (by decide)),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87)⟩⟩,⟨⟨⟨Z158,(zp true [7,21,38] [] 0 0 (by decide)),Z158,Z158⟩,⟨Z1101,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1101,Z1101⟩,⟨Z2155,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z335,(zp true [11,25,59] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1338,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1338,Z1338⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u96 (R u93 Z1547 93) 96),(zp false [5,17,24] [] 0 0 (by decide)),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,bk49.1.2.2.2.1,(m.conC 10 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1883,Z1883⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z932,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨Z1965,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),Z1965,Z1965⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z190,(zp true [7,37,47] [] 0 0 (by decide)),Z190,Z190⟩,⟨(R Z1145 u88 88),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨Z384,(zp true [11,47,59] [] 0 0 (by decide)),Z384,Z384⟩,⟨(R Z1407 u92 92),(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,bk45.2.1.2.1.2.2,(zb 24 0 (by decide))⟩,⟨⟨Z613,(zp true [14,26,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,bk113.2.1.2.1.2.2,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z991,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨Z2018,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2018,Z2018⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z244,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z244,Z244⟩,⟨Z1284,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1284,Z1284⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨Z478,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z478,Z478⟩,⟨(R Z1435 u32 32),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u104 104) u128 128),(zb 33 1 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1775,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120),(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,14,26] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1038 u88 88),(zp true [25,41,62] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2058,(zp false [17,18,51] [] 0 0 (by decide)),Z2058,Z2058⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z298 u78 78),(zp true [11,21,41] [] 0 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1317,Z1317⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z512,Z512⟩,⟨(R u93 Z1513 93),(zp false [5,9,29] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,bk113.1.1.2.1.2.1,(zb 41 0 (by decide))⟩,⟨⟨Z774,(zp true [19,38,47] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1841,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,bk49.2.2.1.2.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z162,(zp true [7,21,62] [] 0 0 (by decide)),Z162,Z162⟩,⟨Z1105,(zp true [35,38,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2178,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1343,(R (R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88) u104 104),Z1343,Z1343⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨Z573,(zp true [14,19,62] [] 0 0 (by decide)),Z573,Z573⟩,⟨Z1589,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1589,Z1589⟩,bk49.1.2.2.2.2.1,(zb 51 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1887,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1887,Z1887⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120),(R (zp true [22,25] [32] 0 1 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [35,62] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z941,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z941,Z941⟩,⟨Z1987,(R (R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z1987,Z1987⟩,(R (R u120 (R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u104 104) 120) u128 128)⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1161,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(zp true [11,59,62] [] 0 0 (by decide)),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1411 u92 92),(R (R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,bk109.2.1.2.2.1,(zb 26 2 (by decide))⟩,⟨⟨(R Z617 u92 92),(zp true [14,37,59] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.2.1.1.2.1,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [7,11,41] [] 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z998,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z998,Z998⟩,⟨Z2038,(R (R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2038,Z2038⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z263,(zp true [11,14,38] [] 0 0 (by decide)),Z263,Z263⟩,⟨(R u93 Z1293 93),(zp false [5,54] [46] 0 1 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88) u92 92) u104 104),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z489,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z489,Z489⟩,⟨(R u93 Z1495 93),(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u104 104) u128 128),(zb 33 5 (by decide))⟩,⟨⟨Z724,(zp true [19,25,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1781,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120),(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1065,(zp true [26,35,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z2067,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2067,Z2067⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z309,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z309,Z309⟩,⟨Z1321,(zp false [17,53] [46] 0 1 (by decide)),Z1321,Z1321⟩,⟨Z2294,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2294,Z2294⟩,(zb 11 3 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u93 Z1517 93),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u93 Z1517 93),(R u93 Z1517 93)⟩,bk113.1.1.2.2.2.1,(zb 41 5 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1852,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1852,Z1852⟩,bk113.2.2.1.1.1,(zp true [14,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z172,Z172⟩,⟨Z1115,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z2201,(zp false [17,29,57] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 59 0 [63,43,27] (by decide)) 64)⟩,⟨⟨Z353,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨Z1353,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1353,Z1353⟩,bk109.2.1.1.1.2,(zb 17 4 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [14,21,59] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,bk113.1.2.1.2.2.2,(zb 53 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z35,Z35⟩,⟨Z970,(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨(R Z1991 u104 104),(R (R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1167,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1421,(zp false [3,17,29] [] 0 0 (by decide)),Z1421,Z1421⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 29 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1731,(zp false [6,9,57] [] 0 0 (by decide)),Z1731,Z1731⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 63 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1005,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z2046 u104 104),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z277,(zp true [11,14,62] [] 0 0 (by decide)),Z277,Z277⟩,⟨Z1309,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1309,Z1309⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z501,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨(R u93 Z1499 93),(zp false [3,29,33] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,bk49.1.1.2.1.2.2,(zb 35 3 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,30,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u93 Z1088 93),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z328,(zp true [11,25,37] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1325,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1325,Z1325⟩,⟨bk45.1.2.2.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1540 u29 29) u32 32),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,bk49.1.2.1.2.2.2,(zb 47 0 (by decide))⟩,⟨⟨(R u96 Z820 96),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1859,(zp false [9,17,57] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.1.2.2.2.2,(zp true [14,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [7,26,47] [] 0 0 (by decide)),Z178,Z178⟩,⟨Z1130,(zp true [37,38,59] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z2205,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z366,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨(R Z1359 u92 92),(zp false [24,53] [46] 0 1 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,bk109.1.2.1.2.1,(zb 18 2 (by decide))⟩,⟨⟨Z592,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z592,Z592⟩,⟨(R u96 Z1605 96),(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),(R u96 Z1605 96),(R u96 Z1605 96)⟩,bk113.1.2.2.1.2.2,(m.conC 9 (by decide))⟩,⟨⟨Z906,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z926,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1959,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z1959,Z1959⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87)⟩,⟨⟨Z187,(zp true [7,35,59] [] 0 0 (by decide)),Z187,Z187⟩,⟨(R Z1142 u88 88),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,(zp false [3,5,29] [] 0 0 (by decide)),Z1385,Z1385⟩,bk45.2.2.1.1.1,(zb 20 2 (by decide))⟩,⟨⟨Z606,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z606,Z606⟩,⟨(R u96 Z1654 96),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u96 Z1654 96),(R u96 Z1654 96)⟩,bk49.2.1.2.1.2.1,(zb 57 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z986,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z986,Z986⟩,⟨Z2003,(R (R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2003,Z2003⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1278,(zp false [5,17] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z471,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1429,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1429,Z1429⟩,(R u109 bk107.2.2.1.1.2.1 109),(m.conC 5 (by decide))⟩,⟨⟨Z688,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1768,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(zp true [7,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z88,Z88⟩,⟨Z1031,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨Z2053,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1314,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1314,Z1314⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z509,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z509,Z509⟩,⟨(R u93 Z1505 93),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1505 93),(R u93 Z1505 93)⟩,bk113.1.1.1.1.2.1,(zb 38 3 (by decide))⟩,⟨⟨Z767,(zp true [19,35,62] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1833,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1833,Z1833⟩,(m.sepC 52 (by decide)),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z159,(zp true [7,21,47] [] 0 0 (by decide)),Z159,Z159⟩,⟨Z1102,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z2175,(zp false [17,24,29] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z344,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z344,Z344⟩,⟨Z1340,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1340,Z1340⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,19,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1550 93),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u93 Z1550 93),(R u93 Z1550 93)⟩,bk49.1.2.2.1.2.2,(zb 47 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,26,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1884 u104 104),(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56),(zp true [21,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z933,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z933,Z933⟩,⟨Z1975,(zp false [9,33,51] [] 0 0 (by decide)),Z1975,Z1975⟩,(R u120 (R (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) u104 104) 120)⟩,⟨⟨Z191,(zp true [7,37,59] [] 0 0 (by decide)),Z191,Z191⟩,⟨(R Z1147 u88 88),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z390,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨(R Z1408 u92 92),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,bk45.2.1.2.1.1,(zb 24 1 (by decide))⟩,⟨⟨(R Z614 u92 92),(zp true [14,35,59] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,bk113.2.1.2.2.1,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z992,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z992,Z992⟩,⟨Z2020,(R (R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2020,Z2020⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z247,(zp true [11,14,25] [] 0 0 (by decide)),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z483,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z483,Z483⟩,⟨(R Z1439 u32 32),(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u104 104),(zb 33 2 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1778,(zp false [6,20,29] [] 0 0 (by decide)),Z1778,Z1778⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120),(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [7,14,47] [] 0 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2060,(zp false [17,18,57] [] 0 0 (by decide)),Z2060,Z2060⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z299 u78 78),(zp true [11,21,47] [] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1318,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1318,Z1318⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1514 93),(zp false [5,9,30] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,bk113.1.1.2.1.1,(zb 41 1 (by decide))⟩,⟨⟨Z775,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1844,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z1844,Z1844⟩,bk113.2.2.1.2.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z163,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z163,Z163⟩,⟨Z1112,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z2195,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2195,Z2195⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R Z350 u87 87),(zp true [11,35,41] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1350,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1350,Z1350⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u104 104),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 0 (by decide))⟩,⟨⟨Z579,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z579,Z579⟩,⟨Z1590,(zp false [5,18,29] [] 0 0 (by decide)),Z1590,Z1590⟩,bk49.1.2.1.1.2.2,(zb 51 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,26,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1888 u104 104),(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [37,38] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z953,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),Z953,Z953⟩,⟨Z1988,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1163,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨bk107.1.2.2.1.2.1,(R (R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1415,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z1415,Z1415⟩,(R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u126 126),(zb 26 4 (by decide))⟩,⟨⟨Z618,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.2.1.1.1.2.2,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,11,59] [] 0 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z999,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z999,Z999⟩,⟨Z2041,(R (R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2041,Z2041⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z267,(zp true [11,14,41] [] 0 0 (by decide)),Z267,Z267⟩,⟨Z1304,(zp false [5,57] [40] 1 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z495,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z495,Z495⟩,⟨(R u93 Z1496 93),(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,bk49.1.1.1.1.2.2,(zb 35 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z1782,Z1782⟩,(R u120 (zu 51 1 [49,55,35] (by decide)) 120),(zp true [11,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,19,37] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1068 u29 29),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z2072 u56 56),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z310,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z310,Z310⟩,⟨Z1322,(zp false [17,57] [46] 0 1 (by decide)),Z1322,Z1322⟩,⟨bk45.1.2.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1518 93),(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,bk113.1.2.1.1.2.2,(zb 42 0 (by decide))⟩,⟨⟨(R u96 Z811 96),(zp true [19,47,62] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1853,(zp false [9,17,29] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z173,Z173⟩,⟨Z1127,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z2202,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z354,(zp true [11,35,62] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R Z1354 u92 92),(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,bk109.1.2.1.2.2.2,(zb 17 5 (by decide))⟩,⟨⟨Z589,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,bk113.1.2.1.2.2.1,(zb 53 3 (by decide))⟩,⟨⟨Z894,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z894,Z894⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(m.sepC 54 (by decide)),(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z971,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z971,Z971⟩,⟨(R Z1992 u104 104),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z1992 u104 104),(R Z1992 u104 104)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1169 u24 24),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,29,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1422,(zp false [3,17,51] [] 0 0 (by decide)),Z1422,Z1422⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 29 1 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [14,47,59] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1742,(R (R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z1742,Z1742⟩,(m.sepC 51 (by decide)),(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1009,(zp true [25,26,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z2047 u104 104),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z283,(zp true [11,19,26] [] 0 0 (by decide)),Z283,Z283⟩,⟨Z1310,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1310,Z1310⟩,⟨bk43.2.2.1.1.1,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 6 1 (by decide))⟩,⟨⟨Z505,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z505,Z505⟩,⟨(R u93 Z1500 93),(zp false [3,29,51] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,bk113.1.1.1.2.1,(zb 37 1 (by decide))⟩,⟨⟨Z750,(zp true [19,26,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1091 u87 87),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z330,(zp true [11,25,38] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1326,(zp false [20,53] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,bk49.1.2.2.1.1,(zb 47 1 (by decide))⟩,⟨⟨Z821,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z821,Z821⟩,⟨Z1862,(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1862,Z1862⟩,bk113.2.1.2.2.2.1,(zp true [19,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z179,Z179⟩,⟨Z1131,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z2206,(R (R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88) u104 104),Z2206,Z2206⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,(zp false [24,57] [46] 0 1 (by decide)),Z1360,Z1360⟩,bk109.1.2.1.1.2,(zb 18 3 (by decide))⟩,⟨⟨Z593,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z593,Z593⟩,⟨(R u96 Z1608 96),(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u96 Z1608 96),(R u96 Z1608 96)⟩,bk113.2.1.1.1.1,(zb 57 1 (by decide))⟩,⟨⟨Z920,(zp true [21,37,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1939,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1939,Z1939⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
