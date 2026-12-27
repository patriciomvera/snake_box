import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35320 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 11408965674) (lf 90117)) (node (lf 57727112224777) (lf 9371765728147973521432) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9297978762848117375020) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 1004396186398179364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490266249) (lf 89620801110044) (lf 13490266249) (lf 13490266249)) (node (lf 92487031301390908245950482) (lf 1134999473395925020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778311) (lf 112162400469046) (lf 778311) (lf 778311)) (node (lf 16175177937) (lf 9127264264) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 1116991674574110772) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 131948912214044) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 138553498501216) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 855761998687174670) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 9372062969021915398174) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 8855446074954330406990) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 936856485370658884) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3178861) (lf 134151828045866) (lf 1597579)) (node (lf 1053936882281627786) (lf 9298023787849274884120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 7600977387255553949740) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 950367285460631602) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 13086916636) (lf 1155085) (lf 1155085)) (node (lf 3825639461) (lf 1144013269854748700) (lf 3825639461) (lf 3825639461)) (node (lf 2023623) (lf 8855337975369133785142) (lf 2023623) (lf 2023623)) (node (lf 112434676557187077582389300) (lf 882793497290637324) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966248267922) (lf 1335380) (lf 98966248267922) (lf 98966248267922)) (node (lf 4362592311) (lf 6715389548831227346974) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 8855355995265201438784) (lf 778271) (lf 778271)) (node (lf 139105000063196) (lf 1098959680723943444) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 123708011454623) (lf 1135039060579942512) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 8855256902879259574312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1004396184519131144) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 15973220462) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 9002947964452679057476) (lf 13221601413)) (node (lf 95119232770189) (lf 1134990677303263256) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595529) (lf 9372062976718496792620) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735143) (lf 1062965524495695952) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671480971) (lf 10940039198) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 15033171996) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711950553) (lf 123158187999296) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 91268860657676) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 819741999237611550) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976446263456) (lf 9372026958916594040896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162371) (lf 1071946882005975076) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 6346391613663047041048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 864783493069537320) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 1004407179904008204) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 855774093315080228) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 1597475) (lf 130857453863016) (lf 1122313)) (node (lf 7449600015) (lf 918821190502694940) (lf 7449600015) (lf 7449600015)) (node (lf 942163) (lf 7379562419573154644020) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 1071944681372106760) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027071631) (lf 1008913530458210348) (lf 14027071631) (lf 14027071631)) (node (lf 66524279136309) (lf 109956800512028) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007643) (lf 136353133035596) (lf 1007643) (lf 1007643)) (node (lf 66528440393833) (lf 107761535320076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969714099905612644488) (lf 1008913531800387648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 9298023791147809767454) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9372026963314640552008) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1098971778305130538) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 8264916047727113371672) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947084) (lf 1080956277062533160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 950350790772703252) (lf 7449960523) (lf 7449960523)) (node (lf 3457359) (lf 765703199876530214) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 113259898847256) (lf 11342766245) (lf 11342766245)) (node (lf 100948774286038799349235726) (lf 112161729380396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 1071979317867429924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885787659) (lf 107214597963804) (lf 2885787659) (lf 2885787659)) (node (lf 819754100241744018) (lf 11543085084) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974871) (lf 131953610063926) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 8707745983091911983112) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362510365) (lf 1135030259721961500) (lf 4362510365) (lf 4362510365)) (node (lf 6241820749) (lf 139654083887216) (lf 6241820749) (lf 6241820749)) (node (lf 16980599027) (lf 765699907515662356) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572064459407374) (lf 1135020366734786638) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 98967321215016) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 1117015860944044116) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 13154648132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3457393) (lf 936853181466918968) (lf 1089541)) (node (lf 3020251173) (lf 8855337958876459368472) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 9371864818334892130348) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 127557509644344) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988683) (lf 131954482479132) (lf 11610988683) (lf 11610988683)) (node (lf 7852171301) (lf 918834384642424860) (lf 7852171301) (lf 7852171301)) (node (lf 1777753) (lf 9298077847537477845046) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 1071944681640542220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 8523358271) (lf 7600833264370896437278) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 927847081992372288) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529118) (lf 107762072190996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15101075617) (lf 756688302966538264) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 109962437656616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500738633) (lf 1044957718224109576) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178813) (lf 8781397866791225835556) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 129755526299716) (lf 1006706695)) (node (lf 15906218149) (lf 9298239960631389061144) (lf 15906218149) (lf 15906218149)) (node (lf 16174948559) (lf 8264961099116549947444) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 1099008065611399276) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892837519) (lf 107212987596830) (lf 13892837519) (lf 13892837519)) (node (lf 93696104703966975552176150) (lf 17046683676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711884953) (lf 139650862661696) (lf 16711884953) (lf 16711884953)) (node (lf 8523800631) (lf 8560054939110678544396) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 17046986878) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 113260301500446) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 8855355999663247949896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 91270202982438) (lf 3293443) (lf 3293443))) (node (node (lf 99517145063557) (lf 711652309645639704) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893214411) (lf 9371810772940340330536) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 1062965519932293132) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 8560145024297365651492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869319544422404) (lf 10200834072) (lf 134156391448686) (lf 79791760605869319544422404)) (node (lf 16174653609) (lf 1116979577059786780) (lf 16174653609) (lf 16174653609)) (node (lf 1728659) (lf 8265006135112823734324) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171752) (lf 8560027915313891016712) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14026907785) (lf 1144008874291871788) (lf 14026907785) (lf 14026907785)) (node (lf 31339772715033) (lf 1144024264971190300) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 123159127523406) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 8707908114877520871436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 972865490711117960) (lf 1080971125838446656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8265069198701746569292) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 1098976176351641650) (lf 3293461) (lf 3293461))) (node (node (lf 1035920284480454790) (lf 98966247473176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 9298239969427482083368) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1062965520469164052) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 1062940778772758566) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 8560226092389193351210) (lf 1335429)) (node (lf 128104447402121) (lf 136349643374616) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 131952938975276) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 1062965521677123622) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 1597468) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 94563637493788) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 7527136373262611120182) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 12885426211) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389140509) (lf 1144046255204073500) (lf 8389140509) (lf 8389140509)) (node (lf 6241755165) (lf 7527172407557188288576) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1071944682177413140) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 138551552344148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 8855247895680004816936) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 9298240000213807661152) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 1098992669026058320) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 15570108472) (lf 1409392645)) (node (lf 7315234859) (lf 8855355973274968883224) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192781) (lf 1008900880974118956) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 1728568) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13758734477) (lf 138551552344092) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573461) (lf 1116992771199516700) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 1144014369366638646) (lf 5973385241) (lf 5973385241)) (node (lf 136905641205941) (lf 6567779557548658819084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080563219) (lf 16107462768) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 9371720695450234617886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 9371873836529263165504) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 134150351650836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 352291) (lf 864774695634042904) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 123156577386536) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1004380791624548364) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 7231889378995314442276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 127557308317776) (lf 9597689991)) (node (lf 2886000655) (lf 9372080980121890029592) (lf 2886000655) (lf 2886000655)) (node (lf 15101206733) (lf 112162266251316) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017742) (lf 720652915320127496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9597722761) (lf 13087604776) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974220161190) (lf 105558753935388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 131954818023496) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 97865930522636) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953567392) (lf 136350046027806) (lf 12953567392) (lf 12953567392)) (node (lf 1876163) (lf 8265069196502723313736) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 11141382182) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 7379454317788934766616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 8265042157312772997160) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 14161117196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457353) (lf 8707745998485074772004) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 1581225) (lf 11274616860) (lf 1581225) (lf 1581225)) (node (lf 102762974726248130400632852) (lf 9150485879449511854132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 8781397851398063046664) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1319049) (lf 12080930868) (lf 1319049) (lf 1319049)) (node (lf 35737953542169) (lf 1080976068271767580) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 139651802185806) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 130851279847436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 1135014321366990912) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 927828390294700062) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 127554087092280) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174565) (lf 100065759117336) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 98967589650476) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 116011228725310) (lf 16846250155) (lf 16846250155)) (node (lf 3490133) (lf 104464745218086) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 8781695107665167712298) (lf 1335431)) (node (lf 1044928033423917192) (lf 7600923333064909127704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297806) (lf 900814489111822380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 1044957720505810986) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 109964249595932) (lf 11476787339) (lf 11476787339)) (node (lf 3557187621) (lf 819754091852234780) (lf 3557187621) (lf 3557187621)) (node (lf 2023635) (lf 8855301946572114755638) (lf 2023635) (lf 2023635)) (node (lf 68727597867061) (lf 738678309214519308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 13423370312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8388976669) (lf 7084306415907579953182) (lf 8388976669) (lf 8388976669)) (node (lf 16980353229) (lf 9371846814931498893376) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 738671706507608084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 950336496316022792) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 1099005863165591656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8560172060188781084734) (lf 11074084997)) (node (lf 59926403915789) (lf 9298086838244058185752) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 8855446056262632734764) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 1044951125180874820) (lf 7584211023) (lf 7584211023))) (node (node (lf 2080497675) (lf 774708756708950046) (lf 2080497675) (lf 2080497675)) (node (lf 134152566751380) (lf 13422362652) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901705) (lf 109964048269376) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498612) (lf 8707601870102859120652) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671562903) (lf 16644333688) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117023) (lf 8264952079822667284510) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 1144019866924777536) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443547838) (lf 90170691354660) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400995) (lf 1008889885857382424) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 139649252048936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 950350790235832332) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 93469494558756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 130855843250256) (lf 13355835527)) (node (lf 7449436175) (lf 819741997224149020) (lf 7449436175) (lf 7449436175)) (node (lf 16174948553) (lf 131953475846196) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788341966) (lf 738678308946083848) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10805698697) (lf 13087637548) (lf 10805698697) (lf 10805698697)) (node (lf 9076653868811560468630) (lf 1135012667535654940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 113263388508236) (lf 1007699) (lf 1007699)) (node (lf 17114783927) (lf 8707718963693170966540) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560971784) (lf 927847081589628992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1080973869248577608) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 882798996190953514) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 94568200896536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 8265060171711282511912) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 122605076414478) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457357) (lf 127554355527716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325701) (lf 107212584943640) (lf 92919001325701) (lf 92919001325701)) (node (lf 131954281644200) (lf 927833887449874460) (lf 131954281644200) (lf 131954281644200)) (node (lf 974937) (lf 9298276004821570879540) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 8560054936911655288840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836692953890952) (lf 1008905283517022260) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524279119897) (lf 1080977167783411740) (lf 66524279119897) (lf 66524279119897)) (node (lf 1663131) (lf 16912449620) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 10738581518) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378253) (lf 1135017068199903304) (lf 1946378253) (lf 1946378253)) (node (lf 1026930679425286276) (lf 1144001175227105310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 9372062994310682837068) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1310776) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999399) (lf 819738700702728216) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707800064226900869260) (lf 7527091331768779194412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722712141) (lf 129757338665068) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424599) (lf 130853024677926) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8560145027595900534826) (lf 155653)) (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 9371765739143089799212) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 122606552809508) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261243017) (lf 107212987154460) (lf 110512261243017) (lf 110512261243017)) (node (lf 11289920812058490978322) (lf 1144006672784883740) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778263) (lf 113261912113206) (lf 778263) (lf 778263)) (node (lf 16175145169) (lf 7231979435594699227144) (lf 16175145169) (lf 16175145169))) (node (node (lf 7748434236364146507923) (lf 1144013269854748707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94298575369917379513745432) (lf 138546787287068) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321741) (lf 139653010145376) (lf 6510321741) (lf 6510321741)) (node (lf 8523833459) (lf 114358739402766) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960982613777399830) (lf 1135019267223158860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 9372080983420424912926) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9298239990318203011150) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1044942876427747396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8781505960878864318514) (lf 1335443)) (node (lf 1053936882281627786) (lf 9371810764144247308312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412365) (lf 8265060173910305767468) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 1062965522482430002) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217805837) (lf 123156241842204) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639445) (lf 12214255644) (lf 3825639445) (lf 3825639445)) (node (lf 1630359) (lf 9298059833138968330294) (lf 1630359) (lf 1630359)) (node (lf 112434676543674628493180980) (lf 936836692819181580) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966046916740) (lf 688195) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356211743) (lf 94568603549726) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 9150503900445091135552) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703836) (lf 9932570644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12953329817) (lf 1144046259834699888) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527527676485877828) (lf 9150404808059149271080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 116007603994632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 16375873652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 114362363281476) (lf 11074183301)) (node (lf 130303739125925) (lf 1143997876692221976) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448521) (lf 100067638165556) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 1071971067906121808) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892706443) (lf 10603749406) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 16107044892) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 131954281152576) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 6567806579146423091212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546503) (lf 16912449603) (lf 10671546503) (lf 10671546503)) (node (lf 139650863194270) (lf 105563719991326) (lf 139650863194270) (lf 139650863194270)) (node (lf 876645) (lf 9372081002112122585152) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 1098968479770247204) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 6641539518842936737816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996939) (lf 8265006128515753967656) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 950367282910494732) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 1062939679261130788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 107212584484888) (lf 134155988795496) (lf 40134926082057)) (node (lf 1360147564766511142) (lf 927828389891653660) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 679955) (lf 7527136372163099492404) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 10738532360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1712271) (lf 1080958479508570156) (lf 1712271) (lf 1712271)) (node (lf 35737953558569) (lf 1080973869248479260) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 138552156323916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393785) (lf 8560226075896518934540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972865490711134356) (lf 1080969471201902627) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734412161093) (lf 9371810767442782191646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 9298276015816687157320) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 11409817642) (lf 3195157) (lf 3195157))) (node (node (lf 127005875314855) (lf 8855211858086892765208) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871749) (lf 8855446054063609479208) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 950357387842568212) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 8707628905994274553894) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 8560172049193664806954) (lf 1106053)) (node (lf 128104447402149) (lf 10201235480) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 113261241024556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 14161313828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 286748) (lf 5033271307) (lf 5033271307)) (node (lf 1089971177462849698) (lf 900814488306286620) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 103367511432038938879508502) (lf 136351656640566) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 878307492667850806) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389140533) (lf 1144037459110920220) (lf 8389140533) (lf 8389140533)) (node (lf 8389369941) (lf 138555109113976) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 801728704534691860) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 123158389325908) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 7084360464600666636328) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 1144046255204073556) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 1044949473497514064) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1071961172301299768) (lf 872488965)) (node (lf 24741897609229) (lf 9298059816646293913624) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 8265069181109560524844) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 127558314950712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472331) (lf 136350381572124) (lf 13758472331) (lf 13758472331)) (node (lf 7852171285) (lf 927841584031383580) (lf 7852171285) (lf 7852171285)) (node (lf 6510288981) (lf 9298086854736732602422) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 1098966279404814348) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 774706002963824670) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 8265069192104676802624) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 8707800032884510294036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008911880453079192) (lf 810731499300290584) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 112161460944936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1062965519663857672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195197) (lf 91270471270436) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 130855037943876) (lf 2617319431)) (node (lf 130303739076749) (lf 9372026936926361485336) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 9371765743541136310324) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 15839420524) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 1080971123556745246) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 900825483422728220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454455960) (lf 113263120072776) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130803) (lf 8707628891700623392780) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301641) (lf 17046683715) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592313) (lf 10603888670) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 9150503904843137646664) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 855775199403425830) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 7527172394363048755240) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 1062972117002059788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375433) (lf 8707718976887310499876) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (node (lf 1581229) (lf 1134993975837704220) (lf 1581229) (lf 1581229)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 8707601867903835865096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1319053) (lf 1144021519279570988) (lf 1319053) (lf 1319053)) (node (lf 66524279136297) (lf 927853678659469340) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 131955220676686) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 127552744914956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080612379) (lf 1116998271643877440) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8855365009061525962828) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 11946688562) (lf 3375385) (lf 3375385))) (node (node (lf 8486322021408760414342) (lf 7084360455804573614104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 9372026945722454507560) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1098994317488193556) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 11140530214) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 8707800044979138199594) (lf 1597573)) (node (lf 11342749833) (lf 138548666662936) (lf 11342749833) (lf 11342749833)) (node (lf 131405532684431) (lf 136350985551916) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 1071979318001647654) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 105564055535644) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1080958476085461020) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 7600923349557583544374) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 130851011411976) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557138461) (lf 1144052852273938460) (lf 3557138461) (lf 3557138461)) (node (lf 8389369885) (lf 7600959383852160712768) (lf 8389369885) (lf 8389369885)) (node (lf 8389615733) (lf 1098966279941685268) (lf 8389615733) (lf 8389615733))) (node (node (lf 8191210140627843072142) (lf 139651063988308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 9150395800859894513704) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 9298276037806919712880) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 13959954512) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 15838576696) (lf 4630618117)) (node (lf 59926403964941) (lf 9298077831044803428376) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 1080958476085788716) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 1062972120357503038) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835717) (lf 139648916504604) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 1135007169977434140) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 9298167919530025418806) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 738667308461096972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563207) (lf 16107044931) (lf 2080563207) (lf 2080563207)) (node (lf 8523341855) (lf 98966650126366) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1008911876090396736) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578889967) (lf 747687708834709540) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 417827) (lf 900803493189877784) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 131952670539816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 950340894631034892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 7674611236765148987428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 8781713142954398154832) (lf 11208302727)) (node (lf 7449436199) (lf 756691601501437980) (lf 7449436199) (lf 7449436199)) (node (lf 16174948557) (lf 113261777895476) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374758) (lf 7231754255613330292744) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10805698701) (lf 1135014319756378152) (lf 10805698701) (lf 10805698701)) (node (lf 1107989974220161174) (lf 1008911876090232860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761883) (lf 136352864600136) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 855760899175546892) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 918839888039215168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 138549069316126) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 801734202898137130) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 756688305919426584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 42336231399437) (lf 8855337967672552390696) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 1004392886386851854) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539273) (lf 114360215797796) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10268778629) (lf 878307490654584856) (lf 10268778629) (lf 10268778629)) (node (lf 16174817449) (lf 864783491727163420) (lf 16174817449) (lf 16174817449)) (node (lf 102762974708232082422267924) (lf 1135006070466052148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 91268592222216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027071625) (lf 12080144436) (lf 14027071625) (lf 14027071625)) (node (lf 66524816023605) (lf 1135019264605519900) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 15033172052) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 134149814779916) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 1144019869408149568) (lf 10671579275) (lf 10671579275)) (node (lf 1026932878649893058) (lf 1080950779504394270) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 9298239989218691383372) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 129753110380600) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 7084369463003828371480) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 9371756731943835041836) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 116011631378500) (lf 15772246187) (lf 15772246187)) (node (lf 3539285) (lf 114360350015526) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 127554758180906) (lf 1597575)) (node (lf 10994736873683535806474) (lf 864774696976515096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125265038) (lf 8265042159511796252716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 1062972119015325738) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 112161125400604) (lf 11476885643) (lf 11476885643)) (node (lf 3557187605) (lf 12080021532) (lf 3557187605) (lf 3557187605)) (node (lf 1728663) (lf 9150449851752004452406) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 747685508469276684) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 1423205656265392172) (lf 756691604454309918) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 794719) (lf 7600977398250670227520) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 9002749779680795328532) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 7084369471799921393704) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1004379691844468744) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 15570567272) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 107764890763326) (lf 13221568645)) (node (lf 7315234829) (lf 1008889885857841176) (lf 7315234829) (lf 7315234829)) (node (lf 132505178595533) (lf 9150593961442522431532) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 1062965523690389572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794827) (lf 878296495940796446) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098977826827436180) (lf 13690830876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 112163071557696) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980596) (lf 90169349013516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (node (lf 140200551833759) (lf 9371756724247253647390) (lf 140200551833759) (lf 140200551833759)) (node (lf 8302034753247350751392) (lf 8855446067257749012544) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555359906676926) (lf 936838893184614436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1466531) (lf 1116976278524887064) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 7379562412976084877352) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 1004393985764278284) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 8707664933691781955620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 134154378182736) (lf 11208417415)) (node (lf 4228177935) (lf 10603446300) (lf 4228177935) (lf 4228177935)) (node (lf 16175079633) (lf 136351522422836) (lf 16175079633) (lf 16175079633)) (node (lf 1144045712696983758) (lf 765699906710355976) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1171593) (lf 900827139401121836) (lf 1171593) (lf 1171593)) (node (lf 35737953558581) (lf 1144019866924613660) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 13690896460) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 104463000387596) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 105564055699520) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8855446071655795523656) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 936842191719497770) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 8855355982071061905448) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 1044957718626762766) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359055) (lf 8781713118765142343716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 1008898681950502940) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 9372080995515052818484) (lf 729111) (lf 729111)) (node (lf 16175194345) (lf 8707628889501600137224) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 1008905279020490804) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 1135020364117164060) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 17046683732) (lf 2056347) (lf 2056347)) (node (lf 136905708339416) (lf 8560027918612425900046) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 1946329101) (lf 1946329101)) (node (lf 1026932878448541828) (lf 9298239963929923944478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 9372081008709192351820) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1044939577892864062) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 8264961083723387158552) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 7600878308063751618604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 1310803) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490135) (lf 8707664936990316838954) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 8707718980185845383210) (lf 155655)) (node (lf 10920940896786378440740) (lf 109961363914776) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 61028197556295) (lf 105564659515436) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824868412175078228012) (lf 1044957720103157796) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7379454317793297612932) (lf 107213658325020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100617462112403) (lf 810742494416699420) (lf 100617462112403) (lf 100617462112403)) (node (lf 974919) (lf 12214501430) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 8560145008904202862600) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 1144013269854871604) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 139646433132572) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389402717) (lf 136355548954736) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 127552879132686) (lf 8523833451) (lf 8523833451))) (node (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 94569274638376) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9372081009808703979598) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 1062957274937262148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3375473) (lf 127555295051826) (lf 1597587)) (node (lf 128654337392778) (lf 7527172385566955733016) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434573) (lf 8855355984270085161004) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 14161428530) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797121270128132100) (lf 123158389325852) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204085) (lf 864791188308672540) (lf 7852204085) (lf 7852204085)) (node (lf 2023575) (lf 9371846809433940754486) (lf 2023575) (lf 2023575)) (node (lf 112434676557187076642734132) (lf 1044923083876270092) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966248267908) (lf 1597524) (lf 98966248267908) (lf 98966248267908)) (node (lf 69823350956087) (lf 7379472335485979164702) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 9298077853035035983936) (lf 1827023) (lf 1827023)) (node (lf 139104597410012) (lf 9002866873271107174420) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 15100813465) (lf 1144052856904466556) (lf 15100813465) (lf 15100813465)) (node (lf 99135164195684672269221896) (lf 9297978760649094119464) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454243913) (lf 122604673761288) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506487) (lf 747687701855387684) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 130303739125901) (lf 8855446045267516456984) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 7084369478396991160372) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1062977069569114216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480967) (lf 13087522846) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 16643981340) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 136352327729216) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 7010528436916257636364) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282224791) (lf 16913031292) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 109961766567966) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 7600977402648716738632) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 11007164452) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7181295691) (lf 8855301938875533361192) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 950373879980359692) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 1098968476816965668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098481635332) (lf 819738698689306648) (lf 130857722298476) (lf 9740061028098481635332)) (node (lf 12953428137) (lf 86867055984668) (lf 12953428137) (lf 12953428137)) (node (lf 1728707) (lf 7600923348458071916596) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 6272631650169745866760) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805682313) (lf 1080971124496269356) (lf 10805682313) (lf 10805682313)) (node (lf 35737953558553) (lf 1117002666804314140) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 139651667968076) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 8707800028486463782924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972861642219094152) (lf 1080969474624847936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042054213) (lf 900806792530427934) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990819) (lf 9372062992111659581512) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 97867272749106) (lf 3227925) (lf 3227925))) (node (node (lf 819747502366670982) (lf 9150359763266782461976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713566560397) (lf 9150593959243499175976) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 116008409301012) (lf 16846266603) (lf 16846266603)) (node (lf 3539279) (lf 855775192826708006) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8707746001783609655338) (lf 1138821)) (node (lf 11342766217) (lf 123155503644696) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 11543412780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 14966620196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 1335324) (lf 2885804043) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 918828887084204060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 138550679928886) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 8707908112678497615880) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 1135007172595253302) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362444829) (lf 1117024657037197340) (lf 4362444829) (lf 4362444829)) (node (lf 6241820701) (lf 139654620758136) (lf 6241820701) (lf 6241820701)) (node (lf 17114816755) (lf 87970862792724) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191075032088930599054) (lf 131954482479188) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 810740297540993064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1135043453861691476) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1062963872007028816) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 12751192120) (lf 1409359877)) (node (lf 59926403964965) (lf 7600977376260437671960) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 8855364991469339918380) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 129756532932664) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 136352529055772) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 1008906378532012060) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1116992771199762486) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028069) (lf 10738565132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 15033983072) (lf 1677910023) (lf 1677910023)) (node (lf 4228309023) (lf 8855211861385427648542) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 8855365002464456196160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 114359142055956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 819738698689249304) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 113260972589096) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 1098994316682887176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244349) (lf 6567806592340562624548) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 134153572876356) (lf 4764803079)) (node (lf 1062944631225090188) (lf 9298275989428408090648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 105565196386356) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485263) (lf 15839518828) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955783) (lf 810740302842593320) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841255) (lf 918839882200645660) (lf 105015642841255) (lf 105015642841255)) (node (lf 778333) (lf 13422461000) (lf 778333) (lf 778333)) (node (lf 17114800375) (lf 93467883945996) (lf 17114800375) (lf 17114800375))) (node (node (lf 31337759285257) (lf 17047249022) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 123155906297886) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 9298077857433082495048) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1044926383753330726) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 92369177608216) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 7600959370658021179432) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 1071972719187050508) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408201) (lf 104464611000356) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11342520455) (lf 10201096216) (lf 11342520455) (lf 11342520455)) (node (lf 16174817453) (lf 1144001175226662940) (lf 16174817453) (lf 16174817453)) (node (lf 102762974726248130400632900) (lf 9298023803242437673012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 8781388844198808289288) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14027071629) (lf 819754099167117364) (lf 14027071629) (lf 14027071629)) (node (lf 66524279136281) (lf 112155823800348) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 136353267253326) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 8781713105571002810380) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080595987) (lf 1116999922857476160) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 9298077834343338311710) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 9298086866831360507980) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 104464342564920) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981061849222) (lf 8264952076524132401176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 9298275998224501112872) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 14161182740) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7231979452087373643814) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 114360618450986) (lf 1138823)) (node (lf 15637749925) (lf 139648178307096) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297862) (lf 138550008840236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 14161330214) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 107215269134364) (lf 13624254603) (lf 13624254603)) (node (lf 3825639475) (lf 1116987273641295900) (lf 3825639475) (lf 3825639475)) (node (lf 1777815) (lf 864791189650931766) (lf 1777815) (lf 1777815)) (node (lf 68727329415253) (lf 720657313635139596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83417800140907063963435012) (lf 12885450816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389042221) (lf 6715371534432717832222) (lf 8389042221) (lf 8389042221)) (node (lf 15101305037) (lf 900825484228100160) (lf 15101305037) (lf 15101305037)) (node (lf 8389566573) (lf 10738630676) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874311) (lf 9297969753449839362088) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 1062977066146562152) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 15972810808) (lf 4630683653)) (node (lf 3020201997) (lf 9371864807339775852568) (lf 3020201997) (lf 3020201997)) (node (lf 12396716465226540220488) (lf 1116987273641623596) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574799) (lf 14966833214) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891447050372) (lf 139651063988252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517749035156) (lf 1144014369366392860) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120967257) (lf 9371954895824997842998) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863588) (lf 7674584201973245181964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691241495) (lf 16107724912) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 7084360459103108497438) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 1080969471202066496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204578824383) (lf 765702107344224292) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351843) (lf 918817891967795224) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 136350717116456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 116009215295500) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 8560054952304818077732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 9003074071839315427408) (lf 13355786375)) (node (lf 4228210703) (lf 774706000279355420) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353737) (lf 12080283700) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 7674476113383164837896) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1171597) (lf 878301994438541356) (lf 1171597) (lf 1171597)) (node (lf 1107986125593821334) (lf 1080969471201902620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007711) (lf 138551887888456) (lf 1007711) (lf 1007711)) (node (lf 16577880247) (lf 1062926485121597452) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252196339615170568) (lf 918841539252813888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 139648580960286) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9371873840927309676616) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 93469226237994) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 9150341748868272947224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162629) (lf 9298059825442386935848) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 1004393985898496014) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375437) (lf 8707908128071660404772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11342520453) (lf 900827138058944536) (lf 11342520453) (lf 11342520453)) (node (lf 1974441) (lf 900812289282998300) (lf 1974441) (lf 1974441)) (node (lf 778329) (lf 9298167918430513791028) (lf 778329) (lf 778329)) (node (lf 132507192107217) (lf 7231889363602151653384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1712265) (lf 13087703092) (lf 1712265) (lf 1712265)) (node (lf 31339638497305) (lf 1144026463994478620) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 16107044948) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 738678309348737038) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86871821664394) (lf 1144021520621748288) (lf 86871821664394) (lf 86871821664394)) (node (lf 918844288368394372) (lf 1116979577060229150) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 9372026965513663807564) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 130852622024760) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 100067101294636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 116012436684880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 8781695105466144456742) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 129753781469226) (lf 1204363)) (node (lf 94569476931722) (lf 8855301930079440338968) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092016033906830) (lf 8855337969871575646252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 1071979318270083114) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 112163272884252) (lf 13624500363) (lf 13624500363)) (node (lf 7852171315) (lf 864790088797028380) (lf 7852171315) (lf 7852171315)) (node (lf 2023647) (lf 9298023804341949300790) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 765699906978791436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516071190661) (lf 13826023502) (lf 99516071190661) (lf 99516071190661)) (node (lf 1423205655460020252) (lf 8264898036627138740254) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 778319) (lf 918839882737614912) (lf 778319) (lf 778319)) (node (lf 139105000128748) (lf 93468420816916) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12953329823) (lf 1117024659922944112) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 7379517376979811090472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1004380791356112904) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 1071986464424575084) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 8560226103384309628990) (lf 10000375941)) (node (lf 11611234469) (lf 1080947480969510936) (lf 11611234469) (lf 11611234469)) (node (lf 14027448525) (lf 9150666019036560490540) (lf 14027448525) (lf 14027448525)) (node (lf 8523735147) (lf 1098994320709419076) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080497671) (lf 810734797835231262) (lf 2080497671) (lf 2080497671)) (node (lf 134152566636692) (lf 13825064988) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901657) (lf 113262583201856) (lf 8120901657) (lf 8120901657)) (node (lf 1135043461982748852) (lf 747674507715854348) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282175639) (lf 16644595832) (lf 12282175639) (lf 12282175639)) (node (lf 105565935550622) (lf 100066161770526) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714764448) (lf 9298167925027583557696) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148553160883421374) (lf 1044925284241702948) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351717) (lf 1134990677302804504) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 7527136365566029725736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 950357387305697292) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 7449600039) (lf 864777994168942620) (lf 7449600039) (lf 7449600039)) (node (lf 8855446076609906966728) (lf 138550545711156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 1044923083607834632) (lf 1974385) (lf 1974385))) (node (node (lf 14026924169) (lf 918841537910636588) (lf 14026924169) (lf 14026924169)) (node (lf 31339772813353) (lf 918844280247222300) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007691) (lf 123158993305676) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 7674728317161321299980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119307280490633) (lf 107215269298240) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 864777995511398430) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9150593976835685220424) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1044928582776586282) (lf 3293453) (lf 3293453))) (node (node (lf 3691323431) (lf 7600833261072361553944) (lf 3691323431) (lf 3691323431)) (node (lf 100344827939109294114947140) (lf 9298077839840896450600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1071979316391034894) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 129753378816036) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11342651529) (lf 1080971123154092056) (lf 11342651529) (lf 11342651529)) (node (lf 11289650596080848748562) (lf 1080956277062172700) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 680007) (lf 105565330604086) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 93467615510536) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82814444134824463330082835) (lf 1080962877555081268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 1144027563506122780) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 131956428636256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905574121688) (lf 7010510423617259749390) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 9372026940224896368670) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1080977167783460942) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1071961175657136190) (lf 3408159) (lf 3408159))) (node (node (lf 31338833158153) (lf 9150404799263056248856) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 819749695819005996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1728672) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539287) (lf 97867943788586) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 104465013653546) (lf 155659)) (node (lf 10920940896786378440712) (lf 112160387203096) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644900102929465414) (lf 109962706092076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 1062972118612672548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 100066497314844) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 819749693805658140) (lf 133602945179827) (lf 133602945179827)) (node (lf 581655) (lf 123157516910646) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 7674728314962298044424) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362510381) (lf 1080987063388209180) (lf 4362510381) (lf 4362510381)) (node (lf 6510321693) (lf 138554572243056) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 738678309751390228) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 9150359772062875484200) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1080987063388209236) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 1071964474192019524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 134152364916786) (lf 7158066364012550996100)) (node (lf 1417261) (lf 900803493995544600) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9150503889449974857772) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 116011630624824) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017453136196747268) (lf 131952334995484) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3557072917) (lf 900819985864507420) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002143725928598) (lf 9150503894947532996662) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 1062937482385784844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 7527046288075924013086) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 9371864829330008408128) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454617) (lf 711652306021744664) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527523827993837576) (lf 105564391079976) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 950367282642059272) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 8707610890496253411364) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 8781713136357328388164) (lf 13221798021)) (node (lf 11611185293) (lf 9150593950447406153752) (lf 11611185293) (lf 11611185293)) (node (lf 15101206735) (lf 819754093865517108) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735783) (lf 15570985064) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892706439) (lf 878307491057238046) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 16912449564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270233) (lf 138551351017536) (lf 14564270233) (lf 14564270233)) (node (lf 8523800679) (lf 7674611223571009454092) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159239) (lf 17046683683) (lf 12282159239) (lf 12282159239)) (node (lf 139650796011678) (lf 112160789856286) (lf 139650796011678) (lf 139650796011678)) (node (lf 942187) (lf 8265060189303468556360) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 765703206855852070) (lf 3285391) (lf 3285391))) (node (node (lf 99517413531813) (lf 7084261376612771282968) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302214667) (lf 9150449844055423057960) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 1044951121422778380) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 11006312484) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 819738699561877528) (lf 134156257230956) (lf 9740205152082650513412)) (node (lf 1417385) (lf 1008893184392282140) (lf 1417385) (lf 1417385)) (node (lf 1990867) (lf 864790090139303988) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 7231862342004387381256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155209) (lf 1116999921515298860) (lf 1155209) (lf 1155209)) (node (lf 66524816023607) (lf 1135017065582231580) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 13825114190) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 114358605185036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711134344) (lf 1080969471201927232) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 46734143692805) (lf 8855337962174994251806) (lf 46734143692805) (lf 46734143692805)) (node (lf 8929278100447367282850) (lf 9372081006510169096264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1062947379332612146) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981128999074) (lf 9371720692151699734552) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130305886871693) (lf 9298167911833444024360) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 950367283447365652) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 1044926379994841126) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 107763548586026) (lf 1204357)) (node (lf 15637749927) (lf 131951596797976) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644899552838074382) (lf 123156845821996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 950367284655325222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 548892) (lf 9597722763) (lf 9597722763)) (node (lf 1089970077883973778) (lf 927836086473162780) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827033) (lf 139650191573046) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 8781695088973470040072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 1135014320695902262) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389140525) (lf 1135039055815114780) (lf 8389140525) (lf 8389140525)) (node (lf 8389369933) (lf 139654889193596) (lf 8389369933) (lf 8389369933)) (node (lf 17114816747) (lf 1062937482922655764) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 138549404860500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 8264952085320225423400) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9150666047623862812768) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1071971071261786192) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 13153894456) (lf 4630585349)) (node (lf 3020251149) (lf 8265060162915189489688) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418185) (lf 9150512896649229615148) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 134154579509304) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13758472325) (lf 138549404860444) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573477) (lf 1080963973643681820) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 1135007169977679926) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 6272631652368769122316) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 16107044899) (lf 3691192343) (lf 3691192343)) (node (lf 8523341879) (lf 9150359766565317345310) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 9298086860234290741312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 130851816718356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 319523) (lf 10200776728) (lf 319523) (lf 319523)) (node (lf 128107668971721) (lf 11274977320) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 14161084424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 4228210727) (lf 9372062965723380514840) (lf 4228210727) (lf 4228210727)) (node (lf 132506252353741) (lf 109963242962996) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 16376291444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 927847081589604380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 123158724870216) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 8707664920497642422284) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 900825489529700416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575585) (lf 131951999451166) (lf 12953575585) (lf 12953575585)) (node (lf 1990885) (lf 927851480038883400) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 1062940782262845478) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 7084306412609045069848) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 900812290088566824) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 1098994316951322636) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424585) (lf 8560172045895129923620) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 1974445) (lf 819747494782369820) (lf 1974445) (lf 1974445)) (node (lf 102762089264516544363790356) (lf 9371810779537410097204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 90169080578056) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1712269) (lf 12080021539) (lf 1712269) (lf 1712269)) (node (lf 35737953542185) (lf 1008918473160097820) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 138552290541646) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 129751768203276) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2080595979) (lf 1135012670153392192) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 9371864810638310735902) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 114359947362360) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 9371756720948718764056) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 9372062974519473537064) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 122606553661476) (lf 16040943787) (lf 16040943787)) (node (lf 3473749) (lf 8781505954281794551846) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 8707908131370195288106) (lf 1204359)) (node (lf 128104447385737) (lf 7527136356769936703512) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 139649520484396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 122606955462698) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403045515) (lf 109962102112284) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864371) (lf 1144008871808172060) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728711) (lf 8265006136212335362102) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 81373255860236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389042205) (lf 92369580261406) (lf 8389042205) (lf 8389042205)) (node (lf 16980386013) (lf 8855337980866691924032) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 6567779561946705330196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829785) (lf 1117015865977405536) (lf 10805829785) (lf 10805829785)) (node (lf 44535120453641) (lf 9371756729744811786280) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 9372081028500401651824) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 1071984265401319528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 7674728344649111994430) (lf 10000343173)) (node (lf 7315234853) (lf 8855364980474223640600) (lf 7315234853) (lf 7315234853)) (node (lf 114912858317001) (lf 1144008871808499756) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523751535) (lf 950373883738456132) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 774706000279396382) (lf 1171471) (lf 1171471)) (node (lf 134152566751396) (lf 12885426204) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288921) (lf 9298276005921082507318) (lf 6510288921) (lf 6510288921)) (node (lf 1135043461982863540) (lf 8560027917512914272268) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10268893331) (lf 16643981347) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117047) (lf 810734799982854174) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709622460577) (lf 1135012667535818816) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443678942) (lf 801730904363253796) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368227) (lf 83568521084952) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 138549740404776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 1004392886252634124) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 8707628904894762926116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 129756331606096) (lf 11208351879)) (node (lf 7449600043) (lf 810734797835190300) (lf 7449600043) (lf 7449600043)) (node (lf 15101206729) (lf 123157382692916) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788374734) (lf 76974940848136) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14026924173) (lf 11544059948) (lf 14026924173) (lf 14026924173)) (node (lf 1107989974220062870) (lf 1116998268757737500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 139651399532616) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 9395699724) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 927847081589604387) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1008916274136907848) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 855777398426681386) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 6715389545532692463640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 9371846801737359360040) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1004396184921784334) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391821) (lf 8781695104366632828964) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490004101) (lf 918841536568459288) (lf 13490004101) (lf 13490004101)) (node (lf 1974465) (lf 918826688060915740) (lf 1974465) (lf 1974465)) (node (lf 729159) (lf 9371954894725486215220) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 7674611221371986198536) (lf 16175194349) (lf 16175194349))) (node (node (lf 1712289) (lf 1008905279020367907) (lf 1712289) (lf 1712289)) (node (lf 66524279119913) (lf 113255335444508) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056395) (lf 16643981396) (lf 2056395) (lf 2056395)) (node (lf 136905708437720) (lf 1044923084010487822) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378261) (lf 1008916280780783688) (lf 1946378261) (lf 1946378261)) (node (lf 8412634141899923931268) (lf 1134993975838146590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9298276018015710412876) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 134151156957240) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 7527091320773662916632) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 7379517379178834346028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 129756533358700) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 127554489745446) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 130853293113386) (lf 1335435)) (node (lf 128654404575394) (lf 9150449835259330035736) (lf 128654404575394) (lf 128654404575394)) (node (lf 1712209) (lf 9150485875051465343020) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 14161362986) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 10939432988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1135006070465789980) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826967) (lf 9371810780636921724982) (lf 1826967) (lf 1826967)) (node (lf 68727329169461) (lf 87970325921804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83572884127876) (lf 688163) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 6641602572536254922782) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8265060184905422045248) (lf 1040479) (lf 1040479)) (node (lf 139105000128732) (lf 9002812830075578630164) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15100813471) (lf 1117024662070427760) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1004392885984198664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 15839002732) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 15906218155) (lf 1116976278525345816) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573321) (lf 9298276000423524368428) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 14161576004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5301854223) (lf 10603487262) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 688156) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 12885590080) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 16912449571) (lf 10671546515) (lf 10671546515)) (node (lf 139650863194294) (lf 7084369466302363254814) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976714698912) (lf 9371954901322555981888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9408965512754617893054) (lf 1062939682751217700) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 1143997876691763224) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 7600923341861002149928) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 116007872430092) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 97867541135396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 7449403407) (lf 900806791724777500) (lf 7449403407) (lf 7449403407)) (node (lf 696403) (lf 139650057355316) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 1062937482117349384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1319055) (lf 1008900885470511148) (lf 1319055) (lf 1319055)) (node (lf 31339772813337) (lf 927851479636181020) (lf 31339772813337) (lf 31339772813337)) (node (lf 614427) (lf 131955086458956) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 8707745985290935238668) (lf 2039929) (lf 2039929))) (node (node (lf 720660063086346376) (lf 1008911880586788928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9298239987019668127816) (lf 1925315) (lf 1925315)) (node (lf 3391763) (lf 1062942981286101034) (lf 3391763) (lf 3391763))) (node (node (lf 88859811120682653817520134) (lf 774702704428941336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 9371864816135868874792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 116009215361044) (lf 8255299691) (lf 8255299691)) (node (lf 3440975) (lf 134151425392676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13490135177) (lf 1135014318682636312) (lf 13490135177) (lf 13490135177)) (node (lf 11289920813158069854242) (lf 1116985074618007580) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 974931) (lf 109963377180726) (lf 974931) (lf 974931)) (node (lf 16175177961) (lf 855758700152291336) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 1080971125033140276) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 123151745450012) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7010564466812788293646) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 9298275992726942973982) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1144027563506171982) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 12751994942) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999397) (lf 9297978751853001097240) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 9150404810258172526636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 1826976) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 855777391849963562) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e8a7834ca27f138489f51cd8a46115425f8538a3970a6479c47bb8f7a1eea8e4c85b0fc320ac3f051c78c26114c1fd51c5821a1a5c89551c38e0e1ce28e0c10d02a545fe290833122fd46fe196906aa37b12d42838530a37718d433351b98e56452429851b788b614fa8dac4b9236716ac37751b18a3e0ccc89d452d896610cc29651af819210da8d6c5930ba946ae224841aa35312141d451a78e0244fa8d2c515089e14e28d0c5bf2342159a8d1c48702a14686303870b0e35467e2bd81d2a33b14a419a919d00a2064a8cec529066a455c8818171004d45fe380917f20d5466e283913ca2cb1ec43dc8855101e1dec40691650305466631b866ea32f046c0135195a27a04ac40881830f0b1ef43c251938a2a114429d519189f61c7a8c7c2a91f7d463642087a2a317141c25b913d2313054c8c3c809230b21043b751838bfa419a8c0c6cf0d96159a8bfc169227d45f63d887b910aa203c3bd880d0306134c298510ba216214a8bdc64b082945e62938339031e13ec39c5159a2b21dea8bbc70f0e1a159a8bac0c9082d45ce21e83c907ed45c61df83fca2df203c40642458a32178c3398244a2db0404144516b8eee1db2842d08502a545a628b871ea23b16fc88e51678c5a19ba8b2c47b0a61458e40e85b4a2c31aa43588566a2bf1b3429386a70d5a1c1c39b915d8c8a191c2b3515b8992058a893c51f224d456642a8804a2af14a419a9155828a063a893c531100a21543bd8853224d454e264911aa2a305cc060818ca29b0bc48a6512b8962117c895514f901a203c3dc514d88be12c4095810f02a61dac3b68855109e1dec3f5818309a611c28a5c4c50b921bea896d12d0fd54526402914790aa214a8a2c5190c261c828a1c51f0d920c943955141900a41b289fc51f0d920cc4395513d896e14c289dc6370e5944e62919122a26f0e0c1dd484d909e213289ac3ab0f9b1fac42787cca243132489047ed90821fb2899c50d2263117c2558471225f4264836512d909e215a895c47102a644a63f5884f0ed9449e0c184890e5544963f5884f0ef9448e2609114a243066409c8162a23f163439b511d8d9a149c2db85670e1e191439b511b827a058a88cc6a70d5a159a3c1c80f0f05445e36886f68eef213c3bb51158a2e14f2889c4a50ded4446375910f901a203c422510d8ef6442e42a87b0a21304f436c82d2a20f0c8c1738f6ca20b149c3668738a20705cc0c7510185fe12f40ab459d812618aa2cdc59d0b36129a87fc5ef0ca543f636c8738906f06dc2ce8836a1f715842aa805303d143e642290f7901e1dc287ac5750ba509162ba8624844717a40498245044543ce04d84fca1e3131425350ef8bd2087a876c67f0aea164c10785d2a1d306ec87450eb8b26083c86545378922124c29b50e982020ac485c50e78da2439626285cf0df1438e04c8220a1c313f404883e501691f1e40187c687cf0f9c1f984fca1bf16242da50dd86aa11ac1b5411788d6045a850c5770ba920de02e81ea8e9b011485046fd8e9a20da37ac6f509261bf286dc5e30c45436628c871ea1af157432947418e8200221f1c3ed07c613f23ccc8490f3143560ab87518ea21dca3a5c4f707f5046635181190e9620d2410c54910422124409471d8e3a13ac392437b86b60dea869c05d094d43462c685d4a19f16342e950cd8f8a20ce4118832a197015c0f44817836a205a3c6c8490f19104e0da80470b0e075a02cc35d00b2104c2cb838ca193051c16b428d836a161434481d9001e0a321ffc209036a43240ea854b0a9a0ffa864c00b001a07a42aa8220a18f17a4110479d81f609f23a3c7470f3943163c987a8a1871e4c3ac50a386b6011c2c383768ed30d6c023858706f11d2e3a587688f2721243c94005836607e416190a3000a0a021ffc1e9002a08821fcc3ff09d20fe2860c3cd07f51d76401875ca17f1d6c3e1c8390f8542f60da80470b0e07523c4c8390f1142ee2f9809d044542e6344828e902f1614344828f001e07623a1c743102e1522315c5ef0441189e313854d0c5542de42a877aa16b1a2415786b893970bf417382ff139527ce175830113e5307e85a9062970f2e1c2d78c1ea16b419c32f9068a16702642f48224a1631b0437790af869a20fc42087b48a6f148c29b873709ee10523e8c82b0fa1176e29184bf08ae14ea2ecc5db0a961762856c523098214f2855c52308720f2420b508f8a4a423a854c5f10441427e84f8650a14f41fc0ca90a582e6009a851c58903bd0ef61de8491076d42861ad858306f5427e2f685eb09f942762638164a137131c0b35099900e425e42787eaa12b1434237877982fa1fb44208778a127141c0be852f21231ddc42788068fc70f041ef474f8e9e1f8a846c4bf0a4610fc84684e90a71120e24484830e5510de2928383079210dc20b508f8706106a846c3830a4610fc20b508b8a46112c28a8538a1130f241fa46598d1a0a3a32bc6590aaa195a843c157210b1dec42a876aa10713240b350818e5605a63c1880f10b9057e0b4849502bd41fe09f8171032941f62bb85d0a0f7182c83cc6190acd41de560830d181d41d6290816b099941ce306861b0acd41c61aa843308620da2837c4bd05da1baa266c32320d511d622f8475099a11c2836c51b09561404298506b826a060a04ac4b70a590246048809509f9) (ReplayFast.packedGroup 6 0x48263de83b7180a48a426484c32412303a93cc4330cdd467e0da919ea4531ef49148c050d9a49b4357830917e148de2d6924ea45330141db87bd2412149c9408c0ea4132e148ccd19905fa304a8ccc51b0e0e149c6098c11096a46f42d6880d23f6203c18f8845105a1bbc37886bf0d2248dc316873e8f7b0edc6028b85233248a43de8c0523322e141db92092452305c4ec8c0f05f6145c1848bf10d5e49c438f8bf50dfe0c948a19277a2160d32904c51b182e276417d9208a45349546098c11182e27642d69228a333466493b84c3181d49de8cc8c0f0a464a02906c10502c546666028b85233213242639276a33330141db8b85241a0bf417182ef1826235c6088c1711b22fd45f886d1027a1abc37c8c0d0b4241b4406880f105a46642e185b924f249ee38587090acd49e691b862d0c6a302c2928383094e139c2788723082a17dc20f8670a46f19bc33484310bee47dc604519998223034836880d101e20b435786d10df216846038433233148366028c17181a4834836477189da13ec39143b7970a30143b883b709921ef626284c10f7a303a91ac8410f9d448e91b86f49877461c0a74c2b8ace446436586f2983718449484771876e1dc460247eb8976055a3dec51b13b2301c17d806323362024420876f029e043460647738a460694891477191b2235c184918117e10ede6028b8524f60edc3b884bf246a303a3b8cb85180a49ec1db87070926123c39b84a924f21dc492a864b13b2301c6068c0b00c611bc086837f1812053c21083630ee60e943de87d28ee31c1c249848f0e6e192c31684a90986306c61d8c31185616c428e837f08de308c21083c106c6101c3e583a288df1c1c8a243b7895212443b884bf098e49546098c1713b2303c60686c10a0e117c086906d100e2034404884f101e21043f588450ede11bc377814f06c216840308459076d1dc694192550952304c60b89d9180e1b0403185b10dde3034422810d101e1dc40a75283898649dc607527b980a2e14942927b250e303c941923598261c1c91a90fd25154a0e9438c0f0a3649549418c12a527145c8db528fa49a055a942cc05170a49ec942928f25264a1c6075293a46a304a948c6070acd48d628d8707237a201442a877b05fa149c591907517ea1b6491a8738a51f488c6078c0524f64a1438390fd170a4a2c609528d8272065c03f8160a517146c17e91bd101a203c3dc8bf525130c841a65285970a4a14943c51723994a166098c0f05fa146c941d1bd101a203c3dc920b182d4a060d29114a4ff1aac359915ca4f72e14602927b181e495e291851724ad214e42a851f10a61caa93ec523222949ee93b92798e0e301c25985270a36304c17e91bd0b6220144068855101e1dec42286ef24ca1afc2448bf50e7243f418f8b2302d6060a93bd277180d1e6e41c879aa4ef12cc28d8c13182e0bf48de85b10d8249d688786eea4e7184c38e52718da249be35786f6a4db132437b513b8a3e44ea893d12708f611e4840526b8da21bea934c6af0de946de291819f236d45c633384070bee45c2933c5270c961cdc39d86d9067945d62948383088645d2932c2eb24c71b0c37750fd8a520cec87e52618a52192c0648737094246aa3e5c7db0f95497e0578026a4bb117c237525b8216143434e912aa4b3148c92bc45b0a71495617e82fb13c9494e2869251821a44aa8f4c52123d1493e290834d0f621ed442a88410ef620fc0c1924d89121bba3d1c77f10821e8c8fe4c1d8b5a16c460e524b86fe0ea2924c671248f20fc922c841104d490e0d285da848b091438e524185c60d3291fc1b5056d48f636686f6a45f0d8c1d14803856e48bc15c47498012200c3a4523b8a0e05ac8cac521232918ae0dc862aa47304ac0a952378ce61c7291ac31f23f541ae290833120d548ce1018e6ea463117c0828470a45f010c0ea51bf8a4246fa8bdc38322f548b61da922b89460582914c4bd065242c2913c17b1d49486637786351087486442147f1901e1fc2738c5d91f3539b67478e6d03ea39c2910c76b0fb721543ed50c78a3e1b0491041598372431a0a7c15908f6053a912c32f23f9488e28b91558a46066c8aa52218c6e19bc397921fa28e209290ec47b08f20b2a90dc45f095e044c34e850d08e148663379217905620a2889c4952225485628c86130e35484e36785b70de54846097918aa41f16b437751fb8a3647ea906c80d101e1ee4905c32906994606357871d23021bda904c3292409481e25891c0a40304e42948197031a059c0b180c1240148168e7919aa30318443039180a407146439052018236476a8ffc2fd069947f60ee82caa3f7473c8de51f9825e0b240fd8156a3ef146439150818a3e42028fac4bd0a26117c086869708e247ce8ee86eaa3d7117c08691eaa3e30f2427e51df896a41b434e9110a373146c282870123710b4628591de859f0b3c25282d0a3bf1c04360845f095e1a5c8ef51a9a3521b9a840d081030547be36c91c38a4e470a8f6c45f23d71a5c23851e98306479e886834ca3cb148c8aac4c30a79139627684e522a9478e03f909aa3c3148c8db51df88e21fac3f8884f101e20f442b88510dce1ca432f8716a3bb425c41e51db80e601ac01351d988be0d8c23647a190aa1e828ebc83d0dd547568a3883a8feb21543fa848aa3a71b4c8e8c6d70acd)) (q (ReplayFast.packedGroup 6 0x4c568e4840687bb0d8c92e83dd26271f643f753118a021a74970530fa4ba425c986c8070a5d20362848363101a4972985c6392613101c333874f8e9e20b2983c0ff03194c1609f8026a6071b04980c7010e554bfe25b8472a14f18e485352fd898a173c912d22507714bee3fb839324b94be62d086f8a5ef0a1408152f5814202dc07c52f3a3ba11b2978c3c908294bbe31680b725db0dfc20652eb8a2e14fa35ec63908191ade35e854f0d6d475e25886970a1611c489590970912475a974c4c10a814b9e36184b108be1a5c285906f107620f43fa9097072611b2972c3c108114b8e280869725c314bc84c8470a5bf04fc08152dd8bee1c7296dc7070e754676288810d240e0d8c8ce47498e921ff296cd1d10f06217496bc6370e5d122e371848aa5ab1b6439c52d3897e14e2968c3990fe94b3e32f8406a49b461440084bd249a481a966c4bd021a47ac965d12902a101d606c8075107d43260f090c8a5834b0437352c98b560eaa963c69720dd4b16023858703b14b0e8878472a58312141d152bf8b561bc295ec64b25771c1c39b52678782101a930c5072569489625086f8a3f31f6c20351bd89421bea8d5c3c9082d468631b832f0e5d4676894925ca317145429c517d8c6a101a8bdc701236145c62bc8372a2cb0c7c956514d8da21be204ac2e90129015602a84a6a27b0e0c1da51318282009a877c3dd080e1f6c3ea50a78a3a45c284ac2e923f1424e2db91a093e7132489e4855a4c2499a427c1452339212e28d918a9093146c8be48418a36459241fc529214d20e622f90949063146c849482b8d924892411c5012261207e290914c903711048bd48198a4a46aa40ac51b2379203e0dc90ee8f3b0bf44f9453583661e720c2c521030911ce28d8534850306cc140427f836609fa141c1b3050509f60d9827c843706c410d436986aa0da21b5c35506d5071622f8472835b06b40e244098a3a1022238c45f08e111b622f846c8a67146c299472b8a3e1caa0c4c521031106062908180830f14840c3472d8a3e1cb2394c51f0e511cc628f8730881f1474207440d8a3a1032203c51d080d102e28e840a838706b40e141c1835a07023afc80f0ebd1d9641c87648ff7212c3fd4813909620c23e0c84b0f811eae42587aa8ec7212c3b1478790961e1a3ecc82b0fb11fde42087f68f2321043c84801908220fa3fcc84f0ff103f642780fc8faf213c3eb44e390aa138a3cbc8550f2d1ebe3d7881e8f931ebc3e4476790461d9a3ffc8490ffd1d0642487408a9320642a447ff902615223fec81b0a911fee40a854889c71ffc27147f99002138a245c7fd09151fde3fc848a8ebf1fec24547458fee122a07ec75f01f900263a28008a57316240efc1af03bd14b628d852ca56f04d40c1c52103054ad625b852f8a3614ba959c139031d1cbe28f872ea0df1b0c83744cd8a42133288fc527223d464e2919192a4d71324935528d898e4a32881c52922054ac60d491e0a2db06ec8b651158a4e4452871c1b921c5432e0db90ca8b3b06e42ce50b3837242ca85ac585216942e60dd90b8902f0abc40b428d855e0a32854c1b9215119660dd865883b306d40ec41d7836a075a1b9c35b06e50de61ad83788d1f119c347410388d2040a0e9c1b503a507560da81d483a306d40e841eb836e07aa0f6c1b703d908760dc821c8a7f148c29f453d8a4614f229dc5230a7514e6291853883d306dc0f441e7836e079a0f2c1b703c90dd61ad837486ef0d6c1bb44178a4a105a2a0c5230a810e361ae838c844b06e4112421f8372087a110c1b9044110662928418882b149420a441b8a4a106a20ec52508391cfe293873e8e6f149c39b473b8a4e1cea147c1bb051d0a460dd8290851306ec144428b83760a2a957c13d2105064e2948192831b14a40c6418f8a52063a0c8c52903211ce629387388e7b149c39e444b897e112a956c70722094aae19b91ee844706e411150eb836e43aa85dc1b921750ffe11e83fea11712fc845507f8a5241fa954c5a10de94a9e387870d0c8e44748b086f4832b14a40ca52a5870a129a951c4310bfa415a950c38308860eea04ac12f096e146c0ab918701294a7e1e483faa53b4354408529b898a4a662e486f2a52f454401351d5a3aa1baa94ac33b09c94a4609782caa23f1b5c88f528f8e0e43f2945c60723a51c9630886b30e494a162928383094d4a0e19791b8a2a314a48a8528180c20d841da524585d204bc895444b8a461454225853aa423146c174921090a305ac8bf47cfa48a1f3a3f8c7f110a1495634886f4a34b148c8d251c1827a059289ec6cd0dee1bec354911c901b1f341d1476f8a3644f44068809101e2104422876f2381466e28d919aa413477437652058182031401351eb897a144c8f551c1897a0c0403185b1251d1dee42a877b237d14c628d8530a33305ac8df47bd85d61b0c37543b78f7a1c1c1db9199180a303c28b83090e3e1abc5f843b7a33248243de83b7180a47045c251d18a4204ac0c151c1a4aa304c60889d9181e16b425e851723a21ed4420883f0ede1bbc24491c11819474646c88d70e0e149c1a68309063e1c7c3908bf10e721cec35586b30bc64742414c5270f6a1edc420882b107e20a4377866f0d7e18b439b5199a4121ef438383b7180a2e148cc9105063e276417d851b240a2762914c4272495) (q (ReplayFast.packedGroup 6 0x4d648a250898c264222a1bc6d1229550d64298804a86716dc37a5099a132486a092c5190c260fd2090c125001e0482a18c10d109550be9ce840c809b01349c88c04a85b1a5c375539184ee304296ec4c50b920eca953c6cd0e724a9c39e4c3f8d8230c619992d8809b30140d4804c916f130488b4633a0d61e0c42e86328f571a4496e463386621b2496b462f895a0f722d1c1130d3a0b849bc43c383064494238404d809a3032094c10b05be212a026c9d9180a06745448c3f272218cc6188c0f021a3014955850d08be41b440288071012425c8c2847124ba15c4609921b0d2604a43718301009a04ac591404d8a361c440a887f5005e0e4c02687aa82530d841aa906d1012461440287db021a212c0a7924d090e04a4096812b00c200bc2d085ab0b5a168c45b8b31164a019c1de8753083e110c22687410ffe2ca459383c30c5e101a9c8c63327222a229f9c099004d4e4660789d920da20248c28c1326fe2fd245dc5750e3918ce61f8a89186230143198c0f0a1a41b4403909711761b4434886f50dee1684262906d0d22202c90b871d0bee301c21986708c67067431948bb88e204344ec47fd8b4219c2319cc0f0a1a41b44038809212e461431989c1117222ec590810d27e64844238884b02a22e1434893910dea2c942e285bb278649ec86c8b268c6741b440390970a1a2764086937702d641b44059217100a42dc095923b03021bd438e85a10bee098433445e18bc218cc3fe542993b2425ca165427821a50a261fcc3f180a06745914c3f98622a24a138c3f18191dee3bd8804987f2764607812b021a143422f816b0a42466c4258805100e202485b9097230a0604238925d02a20a940178049285a30fc18086e30fea0e4c3d5c0670eaa1eac18d542da3d6304aa14c2ed23ad509e6068a891862276460294272852303c91d942b8666305aa14cc0f0da20cdc39c84f70dfe13ac0b58521021a143422f919b100a201c2718777212e05f492e80a106c20f4c60480f707ed509e5fa8c0f284b05ac8df90b7100a466aa11d361081950862748538a83f0be48ef54158d5e505438e541d85be054aa0dc0930441506689f8804a82f10ec20c54158cfe1bd2a09c03b06f550461af84fca81f02fc0c0439187221bb2963d2c7281b443c836540b8a0214baa04c64b0829501e8ac906ca80b05a439752838d924a0aa01c6d1247a0cdc37d87390e7a1ac42c69176a8031ce439e923d0df61c3c386858d0aee159a9ffd1770e6d4ff601f81d88b8f16f42e38566a7f715f435c436d8b8e0db41d953f9860216b437853f78b9e1bea9c8c061029a4e4497e53f58bfa2a329f9c12f025606745904c31a7e6277c25b8c30a7e712c425589e0a7e3193c32685668fcb1cdc39c862d063e1f9420640cb82e6032c0c653ef8b5612e4360851f07820dfc31a84070fbe1f849ed885b09b21ca2835c16b20d54fb60b58182871b0e3425353138a121f8c989846ca7d711b49f4d1dd0dcd4d3e3ef8859269d4f6e91a87f70752049c9ed47e58fca1e140c253e78ebe21129f2c7f710b14e669cc8180a7c7160c1b95091a12214c29f0d16f0a614f7e17086eaa7bb04140b253db80c2059a9ecc13d02cd4f5e1c18414a7ab13741f053d3a2de14ca945c61125154f4624984a502c14f3e0208374a79b12940b153cb89f20fea9e4c5cb24d14f1e1bf9266a78b172c37d53c38a0212ac2168363261d4f060638026a62f4c5c23853bf86f215fc1fd53bd8b6249929ddd3670e45422621d9088a7731b3437d53b781721d029dac39b073e3a2a9d9d1590a5d4ec688f85d4904301f40af4605904218129d7c707275b1b3439b53ab80fa059a9d4c49109460592980c6c926014e9e2e28566a35348d440091a8a74b049c0c053a38992059235ec37f0d794e862c3837aa73f12940b3539d8fc2202a9cdc13902cd4e662438408a72f108c933539587b619c29c9c3b527230d8492e538f863e18b439f538d8aea4e2e2f18624a71312fc22a8540a70f1ddc0be53858a2a42b29c1d18724c14e06250841ca6ff04bc1769206a6fb0cec0c7537b8fc2216c397513586c6142489a925ca6f347cc23853778d2211c29bac04106ed1fc63f88716a6e7147c09786c90ebe21743945371880e4724394536f894a063a9b6c44126714dae2e586f4a5974b2c23851a387560ea423591a2a6d3142c087869f08e14d9e27b83fca6cb02841fe53638db20cec39f53618fc21e029afd27b09f948c63489230a6bb0be40a9935b89121baa9acc4f707f64d5e1fa804106f14d5628b8538a6a744a40a75351a4361a748f9468f8daa0a1c347534f880e4d3626e8728a6971384395513fa16e451c89f906aa6931c049a3c6c10e511d1622f83bb077a0df41b08745212e11b287cd33521f2498a9a2c5570d694d0e3e6846ca5ef050497b5341813218aa99fd33521f241ba99ec6c10e554cee321872ea4c70bb493153398706105a99bc36326494cd609782ed02ad4cce36091b8a6630dfc204532f80760dd28d4c6970b5646a2898c57d0c45023e04780b4828f051c898532d8f06061a995c4c10a711de6289810d0ef247aa994c33324754c9e095816b03014c96280869720da4c8e84c846ca643141c298816b263f201485b8180a637020498d531d8e5212240a8531b898a173c9505319a4ba4c5e84b88070a61) (ReplayFast.packedGroup 6 0x1c1c39d85e304d6470c36b92ad0cee49d447e8a0112ed23f645d858111f90006383873b0b4609ac1498711069249d448088bb0b0215fc00090029203470c383873b0bc609ac36b86d30cee189446b88d920f11eb63cd826b25561eb41388b8503ba2fd23d6d1c30e0e1cec13587210b461c7435988cd0a321b5c36992ad0f5a23e448080b5003e45744bbc2711d3a075447e49018f5a470c36b86d30e0e1cec9568011007e45741388e9d11fb400c1148fc891f3008400980b4919b06e42f788cd04411eb63d69005045e3b623d6c23104763b123cdc7070e7609ac47c92750b461c7435991c30942124c95692ab04e209dc47e879b0f5a3f2c1188fae8f5b168485e81d5007e00e43d683b9058607e45d08ba30b562e7247ecb8503f207ec0fa8fcd03aa00e473f48f984d6470c383873b0bc623e41388573170a07e40fa8fc091f31c1c39d826b0bc649d43cd91c304e215cc7e648ed83961acc15b47ad9ffe08bc76947a9932e16ac4bb479b846a08a476280eb1ead15ce2c08a0103a9150e2c081d480033f2481c85730636150c3d687a90f121e4c0d680010435150e2a3854306361eb43c4879b035a000c14148cd8042474a421c4ab25c1168e8e186d30d7e4ab4955884329d213fc28b85a30aa61ae438e88d70c2a0994904890111da23e4466930511f948260da827b1fbd168e13b827129d2145c27f884323861afc95594f12412168c1358c10a9e3210c95694ed84d6304a904d2ad23861b5ca74851709fe210c36986bf255653b490482e105ee2e62a77c199031d4826a7794f124120a6ca7654f18d221a7438e8bf111ea41caa77ccf319ea3eec5d754ed9886316c62c8b8918ae4c161758fba90874ab44219304a9c7069c93e4fe98b0a074a2d1c5a30b5a2e222d1c5ad17622e645388baf096a168a74ec8bb0ba5210e28c851709fe3fa4383873b0c5a470c35f92ab04e209dc74e8c4318ae31445c4884318b13a76189829d05360a5455f8a7129c62b0a74cce9d04523a62421c2eb0b5a10c44214fe9a55a3fa41898ac4a9d700fc0e854e9a55a4c127f4d2ad18b53e969d981809d7b3e947f494611d79539e483890922b953967568f9f04663d8a421c4b510861bbaa28d4510ddd49d62f7821e80df01e403780269f7712d42d692750a613b3e0ee8f4a845753947dd822d04563b3a7ddcfbb04663ac2a72cffb1f5a08e476154e18bc60f9c0ba94e10325538e2d69208a9c3032432a54df8b02074aa6ec03d02452806008801323a50e463938a010721536e0228026a9b3102c267852ea9af140c29754d586724812a69c503086214baa68c5d1299f153432a54498d2252caa0cc1350d8612d419894492587506429851b38e720c7c91d42c9896a10cc96191b2836706bc0d982c8a99b135c20354cb8a0a14ba9c3d3870ef9532625e8152a98f137420354c5a0e61c82346c28b0d1a1a2c39c54058662501483554c3879e009aa60c4f903294c56321837f07824c543985205a95e4812a5fd2cf0319481690290a5a95e064c0c88143214952f68e9873ca8c300fca305383a706481aa5dc4b70a614c360b5877b20d91f8e1b185010fc61f5c98654b989ee0fd2a5bd0b7233152d624a84a30771501ea0392b6a96741bc887919aa9630e2c0638416a8e30204a3854af82e204fc0c754ad8d3e208a98bc501262d4b7e0b892dea223444429854ab865a421283cc5e320f152a628c94a78c3e1c82a52c17109f9528e097884aa9430f04205549f812608929a8c4af26a1527630a8720a93713dc39d53fb8c6a1cba982d1c30e0e1b4c38f93fb0e414b3e0a19304a2fb10bc1e0837f22f90f7621783c1259e0f72a3ec51528f9421608684b102d64212a4cc4470a7d525e25784b9144d525635b8f30a9271b0c3608ab49aff18e46bf5491a6de14f4a47c493092a45e2a46d3e70ddd522e25f845707754dbe27684eb06724dbc19c8738a9131a5c8f954458a2a5112a43c457010212fc1dd5485897e115c2a05209895e48242385483821a3c52a40c5ab1f354946286812f24a151fe0b591d0a8fb114429f547b86c63e228f9d1f308d951e62ae8624a8ef1e0c3d25423817e508c0c454758c6a4dca842c135210a4adaa39c6c3288d51c62e6946f88b20ef2a36c4950a7951ae2ab86b8a8d3010ca33c58503b11fce1d7875186662cf2376c5ab218d0ebe196832f16a9071625a83ae82ab117c0e287e90fe6425c3fa8751107a05541cc86ec908f04ac84291d088eb01141bd43918d9227f20e2c45f08ea0714a3381550ed61d443fa88470721519e1c9839f0fea20ec376546589a214c2a31c6c9231f1cbc8a4d1490a5d0ebe25784bd14750eb61d783ad094d16462c8858f094d409e21791349b1328fc25b8d88917715dc45d4fdf9fbe0a748c74fdfa04e3f7aa1ad4350a5d51862c0824b03b1517e064818ca8bb14049bc545b825e054aa2cc6c1288d515e34e850926f151561b1925ca3ab1c048ea872aa8a71baca28d10f0a5d280636086c31401513e25e8801230a1bbc2448152a89b0034110544b888a14faa24c4d309a24202813c299204d511e25786970a164de2a22c44f0a7d290634e86991481510e1cf8f88a8830e0c22083baa87f020ca1ec13d2135504ea0983b2a8771ce439d86d325164574a1cc6b30e395076085941ca6b34a1c28b844f0c26)))) (q (q (ReplayFast.packedGroup 6 0x38143f994e91b3e06dc24e849f05a60a1c6ff8dd70cb6367412a8e171c0207f470d81ff1b42386487d8e2a8cb736dc12d831f20f238143f994e91b3e196c12b4d9f81b609c46eb8da5219643ac2a581d51b3d3696292852900160034067465b8a4a149c2cc81e90cb6002ca7e425ba0f2203c12d425d842a075212dce4d04ba36dc6ff9079047608dc12d425d9b6e37fc6e090790a4a14a404c90e3019e03542a68271001607546d2425b84b6374c6d883ff0b3a375412e8ddc84b7098412d8e090b3a36ea704ce0907fe384a6dbcdb71c6937fe83c85270a5237fc7f18b309bff41e4293942a9b8337046ff4df9893e123c9d54dc1a0f24dec6028db701d6381410f8dc10bd208ec7194dcb843a087c00694fc9b6f149c2948dff069e0d0a6d2cda51b6e08dc6e54def9bf208dc6f74e1b845208dc70d45f58bea159aa83c34d22161cbaa82c84906994dee1a485270a520d0c9bd5503837208842af8026aa03004405a54ff8b0a07522a1c03f0a8553f62a681d4a9f7024c10e54f98af653de01f81d4a9eb0cac50a54f38b26079a9afc687050538ae2c9857526bd381e2bd82171c0700e40ea4da5846a381a6cfcd9f1c0636941008e2aa9e315543124e078476381a0f5c2e92109014e02981ea8fe7149c29483af0fe6323a83cc26b20f209ac7028e349bb7365c3218d829bb316640f34d9d83de37646e981ff03fa376c7ff8d9ca9d3127424f82d6a44b015c0f24e05a44a149c2948b431b530ccc6644d9f9b3e080c0fe8e049b3f36a40ff8d9ea9cf014c0f454e180a607927ffc0531c3b164c0f44dd78a4e3ffc1998bb884af095c6eb82611c39095e12b82551bb9502e34386a0a7230cac1928b3ca6f7489471a535f83d2006c2b353138e02449a970c34305a5083610680530b3207a2912c5270a524826194832716a9077e02581de9ff71abc3914dbb9ff636ea83cc5270a520d0a3f9c5270a521fca307c60f0acd3fee29285270bde3fea802c16b0a0e05f2801c4ab28153ffe2948b169ff7166432d478f8f5e1e3a7f3c59921953f9626486fa9fc70ccc5914fcd898606948c94fcb8c861cb27e4c37f084e10226b5c4c3034e058a6a9cd531a92109c6b54d45886235126a3c4250852351a6a2c42b086635126a9c423085a354a7e0c5e30c413ede1b1842f207d3ece324838908293ebe28c935e9f5b13149124fa78aea15f43794f578966109c29740ff81fe025c0134ecb896611ca762c477090e14bc8ac81829d63051419a819d0325239e42d885d0fc245bc20384770a5d238631a917d0d924dea120c241007e02d2127c8a90b562262072c0e501e60fda115c1dd065e3f92000c27723861b4c9568ec51d62093c38387210a32145c00086bf255609c4135822a91ab16b417581dd1fcd08ae27f80130abe00940108551016a075411082910456239447388d5170a4c144704ec59d8a1464758824f0aa2157c765826b0c493b6608692109da7068c1a84ecb8e0e19dc39d4ec58e0e149c758824f06be470c24c84fd004a00841a8819d02e93b0e90b880a9d7f14641bd4eb184d6235c13b81b9037615840da8023003e154c00091c30dae126425287070e76149c7588ebf0e42189407594e09d7f004400f8519016930762bf85830e392e7657185ad14e92e1e53e85ab14e9093e127868d858a0d422d1cb85183a2e1c61e424f849e15348e186d709421c1c39d868d251615f438f84e90b462e72758ceb1045208d47614eb19f5a08bc7584b9d8d1a16045ce8eb99d723ee411a8ecc9d7308bc1148eba9d6b08bc1148eb49cff3b1c11a8fb299bf0af45d0c10105212e76383822724ea1cea4bbcead046a3d12346c2270a9a0004383873b25561c8438e84e90d6616144bb92750d1a08aa4bbd1c30dae1284383873b04ee168e5008654849f00048e187070e764ab48e985e30bde1c74127835101d60b142d187e38fc608bc11a8fb68fc73b2c1148eb88b47168c11882371d5d0b161a4826b0589168e1a480a104760934162c1a30099093e1a490b506a209ac0d180eb009a3b4411d822f1ff500068e192ab04e2093c95687070e76470c36b82c504e21e6c00085a311a224f433b89771269168e13d87070e76470c162827104d6178c2b985a30fc60ada500c0d501de105a3f1d2ad0e0e1cec8e186d7058a09c43cd826b0bc600042d186b323a6233c49c87e3119b19dc31247e3a28a25dc49847ad8016005c08f42c580021c1c2d1826b23861cec95692ab0e421c7427f85170a321acc46686910dae1b4c35f84a1092609c412787ad058a09dc2e987e30c022eac67089778b5a3fda162c2c51fc51f8e66f8cf5158624d44988d0519fa12bc05193f119d6108c3f1931319a20d84480c3b911fb03d41d947ad84e22fd45c28c131812303c1759391096a10c4a2942c5845e08c41148ebf1f4e00fc476424f8dae079a000c7070b4609ac8e186d30e764ab49558001058a1eb438e86b329ce233436b82c504e2174c5cc8c8b191216b4127901a91db09c40ea47ada3861b5c383873b255a1eb4138879a8f5b1c1c39d85e300020b142d1826b04f6470c36b86d325561eb413988ed0c4a241c48490788f5b470c13587070e76178c2b98001058a4ab495592750f5a2fd480d82291fb11eb61628b99120e2424645928b0b5a32223cdc67321e900063cd87ad0002) (ReplayFast.packedGroup 6 0x5272addc425017e5512063c14703c201b4063838b00bd56e604083baa48f1ba49238666ab6f33041958d02ab6b0c9c66055b380c6055aad8c5b11ee13f161538fc4ab5f15442ac85d2ab5b15642b186dd2a7556ae2a885590ba14e9e2ac835d0abe0d7c9d355a98aa6156c2e95379895e4de2ad3c4dd07bd569616b82cf0daa0a3aad1d1470e5d4e8602393a08ceb19d439b55a186c6282a60ecc1d06e53a7688f8e9cab3f010c0eb559d8afa3772acdc0b7211d5666021956eab2f071c15e4cdf99be0adaacac101051d41562179054ab27154c2b08624ab2307940f3805b0b35563e41d958da28e4682112c09d044951e62a79478979f16b45e7558b895e47b2ab2c49509260b54a649564a96b1c04a5a5589866e4b52ac1d5831ee5561e2a6855d0d6956162c2824729ed560e787814d1cbd56061248626aaff0b3c16b8141051d55e6abc82caaafb1b6439e54b5a96a4c0aabdc48f09f955e62a7855d0c41355e25784b91aad55dea6491daaaeb0f04211864311ce1cbaab9c69926b955c621194d6a8df0184a37556f8b020762ab6c0c32781552e36083332a95162e2c281d68a93112420c42cb8afa1ad2141c2c705960a0c2c58548aad70bb43618801231a41bc163869104f60ae2ab4c7070e4154a617c9528aacf16c4284836325e555960f08026aac712d4281869d264555861c2859eaabf0cdc1a8555da02a08c482b555b863e0002aacc4231a594d7625a8531101220048c2935ca86b1c04a1a555787060f3a9efc6c327bd4c8e2168363264614ba888c6c1222155560da82b4aaa71b0c17091deaaa31a74238554f8b420eeaaa6c1052a39552e24f872aaa9316ac9ed55478646323a9c8d39116a9541e36086370652541aaa2c6392941550e25f843f226d5506195885308f642c2924d3610811415692486ee8ff742dc8a387fa9e574154795846b207d4f5626893d490a71b04195834d23d21ec427088528ff70cac2fdd33d09c247422fcc5fb0bf21feaa9fc4bd05fe1bba8f9d1f32a7e0b842d58c98aa7f12e428483630d3a4faa10cc7fd043154f636186c1193d54ee1ae8465094d2e76300866c970f2e742d88b86a5e712bc9795539a1ea15d4a7853cd89264f32a9bc13b00bd074ea6f81d32a6b161438d54c9837606dc16a522b892248aa96ec07f29924b72a99c3bb076a15e41bd521988be14243fc48a1913e228401351f98c6a4864337847723f220929a1d4a10e9e19ba90cc6c124311d1e9a183a28de31a6c34982830a931d1c2a446e98dd211e43785531885e16ac89a52f3a5e61bc29d5c13d275551b615e82b50d120a42038c13b00e205828f9c4b90a120d8c34e91f2832306440c984ed28d954be2219338aa5b17f42d5842f07820dfc984552b8a1e0d8ca445529897a043ca2b5527892214eaa92c635084a19b2a91c51f228e1fd4a90c4d92679547e223853b0922125420b84f9031954762849454aa37141c96153058d864c12a0ec12f2839409e2569026a67f12f499f533789664cda9fcc4bd27f143e625e90f8a62312d49885135895a44d2406c4ad10194afe25992be9bbb17a46ee4d539a8a354a6a3c42b1a8d468636491a0908714044214d89838a36223a8c7510e4e0eba992c4ab2649498e25e9262a66b12f499a40fd88c603f2a7ec52729f9546638091428f3716343cd54ef827253ba120c0930481525e25e94968133026410e5517898248f29bec14526f94da625893689037149c40d423f847e203a168c51f05a14c3e2558501261d538e26194e2a9230684a485469856651a2a8ac5172655471628991c49ad704f46b555138c6a531c39655118e020cac89354c3883610641c594c2aa1f14b4219880b242e19c239dc6d70da645dc8ae873aaa1b109c1bf8406a1df0f04877550b832e04e40b3915123b554261e08fc8a9fb11941ae84c90d9a129aa74c6af0e3953262ac85510bae4b8c2e9498180fa175246ec8dd0bfa180c47248dd930217fc46e54b590ae500642687169f530d7c2af835d0ab2111ca004e8f86b60d7c28a845107e939b61ad835d0ab2154425f845707660ed404085d283f73a3c73681fb04023ea2a15c6cd1fc9507e2268e3482b7056c25354098e022512a00c65308294e9e329841ca677084c0ea531389f61c82747ce8f1fea07cc7eb47a98f522652971c4591c694b761ad835d098e0ee275ad4b5213539fe75a8e7ea1f71cac875c489030541e62298124837b06f411b87e2878714341e14e4d8a4e11941ae8e018db23802092c35b06be049271ac35b06ba01fc26383b49c671124715c35f06ba502270dc6150e3938661ad835d25b9385e26492709c2708544014e09842a53e2702c4c908ca0d743688e01827a129a1e1c11302d60f0a6ffc14505ad377611f86249baf1abc6eac4c92479264e4aa836312b925f64c3897d06c6264a6e9c2ff29911f3e3e786709b831b04a0f43cf81860f3c20b45e59f8218842f2873687bb0dfc28884bb06c6043492e880d0fd21f6c1ee47f18a161fc42384dbb8b764e9a6dbc58d0bd6159a6d8c4c10d9a50026d2c5ff0cd9368626191149b3f12d49714d9d82d64c4a3f9c53322b2061232dc78510be4cea24fc4d109c2465224ec78510be1cb212dc37907e9095e83c85250a4e096c6db831f1c0a1fcca748d9f093a09cc32b8256893b41e46db825b063e)) (q (ReplayFast.packedGroup 6 0x1a5c8f583190602028403087e9180a42dc0c080b701f2099c20f8457177a4b045dd565d801232fab2dc7db2b75055eb2b81570256002469a91c506320c046028267178959662bf8622acaf0954a3e8009159a0024568869704aa055c56a94852cae10bc5655657a5822b2a985c3c106fe4c2ab2ac4bd05da1b0ca46565380123302b28c3cd0792033a0abc157001204ac65f91c506320c04602954b84ce2e9a12ac00904aa33020abc2552a96511412a954b08b600240ab8adb0a7e4e247c98acd09d62b2c2108855159d055e12a954b08b600240ab83012c9f09d4539415780120954aa586c1159a12f409585210a1e2b4434b952b02ae2b2aaa5c00915a546ae21e91aa84ab002412a8f7905da31f212ac0092c5205ac8cd812b100a42dc0c0914724763de412a954b199109561808ba7063e1b6439c870f04aa3d8c133821eac8302c4b20564d86663462b25c2ed1ef1592621180bf2941590e137964186323012b1fcad1266e2b2ab14c009156d57fe1338c04aba31b7c2ec8f9b2aef16ac2d88bc4aacf2e9c3b78a02a88f15543114ccb999610cc2138cea9997332c2158cd09a9f353c21984271af9353e6ac842b1a9d48b62638505096a511ca449453020a0d8420f922ca8ab216440086e6a85b0bdcb1453bf827a057c9e69576a77b4c0c896962aa32b16ac37450878256421c0c046f18a0a46521c0c509095e117c09a86c30a4216c4ab38cab291a20ec41e83810f42451c84b82c7267a515438286f0a3d312bca1651e78d2e580282ac4b920a932be25c952a995712e49de4345868a3db2004d641001130065818ae706c62bca5d2ccd52ba2338a3ffd4652679031e9df83f6801300247bc82fd05ce031c5d28ab3061a099c600479f80f204740af40c79ef20bfc17e80c70012284c26193d900fa2eda37ec323026a47a2351c79f0dfa1a8a266c7ff105d031e0048d01018e1334004964302d620544028807216e1ddc83a83270306061409380b723ce0bf45d280bf195601f441091e3195e0414651900527860284654843d01f1479eb21832723f5133619380092bfe479caff84b5239e14c426991d1099a27fa063c0092c7e031c687564786863dfaa1fc36724b9031eb218815100e425c40290b70a0e05acb04813d0db2532425a8009128a33e419381851ef20bf45db943f19aa02fc67788212756041408e811b092251540638ce3087a0f3ab22c0ab01f158feb2180092c7e284ab21c009158d5906393832b1efe0d240bf8342ac67114c1fc558b83ba3d42004c31100120c44b1984b52c3a201c84b85051ef20bf455f8a712b160414410563f864e48eab19d6330622002425e82ff2c3a5836b06881080130024560563d879210f41fd563b896a0b9c19181352a0958de1738f78ac0710c450355319ef20bfc5064009ac6e0524b048293062254c4b0180091546130c88d811d2712511455c837528f62aeaa98c3112c6e0524b0482932c06002455184c327b2446c0828ac32a623f3455d553180c254c403f8ab8ac070c4455f41b38986580a004c6970a1612bc22f85210d860b9c19181352b8e5224a23883b06aa00d485b87a10fea13340c381b30011585e31c9616ac7317f434b8f9f2af23e8a0abc4bf02ad58deb19963585fe3de2b19c311135d14de29b864b088a13a427584152c63128439b53c788424f1a924ca3714520f041bf80bf24920612b17c7990a69587e25a832b0d8204ac3fd849f100a587c840562d896a5872b15c50b2b1558a62d886e88f9b142c1bf84b902c6059c08280612b161f341d45627885219bab12c49709f92f6eb128d490b622f6ab12c5ad0b562f2ab11c3111535549e28a84392a4e4bc2b10c4c30a75587e2698530ac3b1414298561b8a0a514e25a9452ac331a7437456178cde1d3c2065615864e47a29adc47b26b5584e17f9238ac2302fca84560f864e0612b06c7bb2c170c9c1a65609ac120c441858a9aac133174b03c309158d58160b583270305580e22d8540ac0310bc96055cd8bfa5732affc2e705fe27faafec2fd1f754b9621192e4abf74fbc69451f9878247e25e7c5ab179d1bc607d86f0abe70d8caf955f999320bac5e255f7993231ac68b86c323e557d61bf948ca58314241b185ab258157ce257850908d9569e24381828fb31fa43f791470fb2569c39555f1826a214a952c6db254957be17e82e7173d57b62bf8372a58312e496055eb8e0e0cf439c55e980c2057aaf3c383088654caaf2c13d2bc7020c84e55e18d2242baaefc6b30d56159aaeec4b90a120d8c23686e507454fae25793ea8fcb02fc3f255db8d221b9a917c42f245d4b0623687ef212e1f4441e92c0abb316b437450afa15e1baaaebc697296957562d59262aba7152c32a443f897e0e0c21f83b4a7cf0e643fb415788be12f40ab86eb06fa4f9aa09c83b23694a0621f8383097e504caa14157897a1bac41e8845212e43dc236928102ad57461b18cf8ab9f1ed41a655cd864e0d348f487b309c25002ae5c60107c157267c091711f1514de3258445289614dc29c4767a7e21cda0b7d15d0e6d05b636c8736809f1c046644009809e05b40b780090ece0452ae3c6c305ce1baaae2c5750ba1031e06380268bf742dc8a385faab871b0c25e87b10f6a1e844009185058e41bc14f8152ab83110c84755bf8b5610bc33755bd8e0e) (q (ReplayFast.packedGroup 6 0xbc032875310d24eda555c31f22ce1cfa522c85b13f616ac1a2816b09720c9c92749fb82ae216c1c784b9068a136c28b853f088e107c8f6831f23c214ac0b589fb05fe211c0868cf493f74924522482985ce0bfc4fd44db89b64c2c67e44db868a4c2c193923b141d0d160ab885b19424c2c41484db155e4f0458385171f9a130c9d5853b083e111c1a282e7156a2aa49f78aaa868b055c41484c31942136c9e093ab266e05fc1a24b0789b62b02557d3c109722c1c58885171f9a130c360832b15e24eac29d8aaf088e04d457c837f2a461fa4410954d16014f066d08ac08ff74f0420b44db82ae216c650882909b61fec0bf8ac90656591a743c69123ed1fee2d58821020a1c1c2198abf27861404421950f15761a443b5c5f723ed136e9858ac2873304ac25c85210d820cac3fd8bd710761dac26d84e107321bba414ce8710524c2c42d89af15862b2436087fb282554c61d1846b157d207e34e881eaa431ee48b78eca90534c2c42d815710523a1e17f89ae90531c1c25c89af1d0e2b0c56085ab0a2e582c29f841f10513a1e0958e86948b2914a3e8a30a7cf18e433753e5886611ca985c27519411d7e36087a5231a1d7c42c95208733440499e839927c947e60bf930a9943216c65091f9071e1b7c2ec8f9b0b562eca9f0c62d24f316ac93c51f982ae47e4186826f076d4e5e21695dca3f33284538515986fe3b2c40287db272d441e9f087b89a2b1464058861f2c79329602181d099430bf47bc4bd785fe04ac25c85210d821fec195908110761dac8e884d90dde44049f3877e97a71a3c83d8722979b56845034bcb88662b0a42dc1571a2a45642618da10a2e176c42d93ab02fe0d048838c7e90b745640ab85171a2a130c29d8447083e176c8f08da11f9a47e40b5885b05fa3f346d091e10a2e176c261853b083e111c8fc816b10b6145c261853b0bb647846d08ca090b72f5c5e68bcb17a61b0419586350e5e216c42e87e10f06569c9334ca18986328407a93d899433294a7a95f1194132960b586fd194947e65748a7515c62e1c56e8adf05fa47e2061d5e7018610da99bc32306562ad23ffc4b50f621ee48a3916f0ffd0b660dd81b705b1456668a933722b250f4560816b190e0b9c37e5159a66e3454a1e84b5098e01fcaa09159089a551c4028807216e425ca98850123c6057c25181052725551e40a906d157d456655d91591901550668a943d096a140c2988805216e550417391e31546049c0b5834b0305550625a85032c1a14c2a98cabf20ea32128acd07522b22052a95c32b2a8d53d62d69540a66f3de417e8ab917520c341338c06a6170d0c1938f7ea5f73b0c33751e18a2e478268acd1502ae145c2ed9635140947b688a84932385345668a9530a11f04443a44d15ac6a34540bf908f29ea591a847d1ed100a42dc4d7816b064e061405b80bf1412110c21b908f140e192c50784311f2547b640a906d136d41562d6866e9d0f0c9ca824d15999e055c55c8815100a42dc83a8a0518fe587c91d8cd7063e47ba5ddc7072429287609596048f9b10f47c9425589d61ce20abc15704a91d16030963882af055c97d8fcd001233040ab96292cba12bc285800920da201c84b964123da17360bd8eac874f0dfc1d18361214d0e56199818482af055c00485210b9a0e5450b8d1d0986117c34b84af290a34440d98d210b560e9c64881350d861b9c41d90b70fea0df41bf8d1b088e14ec274832d082e2b3405b816b03110e9e69085ab098604f42a084c3083e111c3e68d1a872b173400485210a1e4becb1f83a71a2a117c34b84af0e8a2eecb008363193257dc23681350d861fa4a9593eb0fea57e41bf8399072a01f43cf8d2d06ea111c74347458d2e143c63e807f08ae12bc22f84c30a4204d43618745266e168450e4bbb9a2a58fc0048d17159617f45dd83192bfd2eee68b86970dbe17645dd85ad1f3255e47ca4d15874e58fc97d85cd00122b4464a8d352ca6345482a831718cd415621785ab0bfa256c4ae84c320aa2f0403e879f1042059c08d84a30276009cb2f84472615597e21783cf26174c2c69450558b5617f436182eb20a9594ea4285cc8fdf0bac2d686c30fa3499441d87a123f90e9eb1f85cd25f6130c2878009027a4eacb2984b92cba1a5cb008363178a11b42d887ef02ce1f4403083a6aca74bec004813d23c632e2b21cad50b5a29cab1fc5cd03664bea99bc07f0dce16848f184a329150e9e25c93eb090a0e9a1d2c37f08420e92916c34305ad17362e69652943b4fac41d83610fea0df41da45cd801232ec0ab85cd143a1b7c004963f02d64cdc9168fa32af23e7c2fe8cc2a45b12d4b0e8805216e002434b922ca87b01fca1e563f95a258fc56a807f0862367cb1cc10502bd287636f8009142e2874b1c8a1a8b9b002497d965f0b9a590c56645cdac861732916d1bf1929173628284b50a422b44b1f8aa50d2e116403f84c7026a1b0c3a2922d0b9a0bac539565fa5f6002465d8009266f04f48f18cbf266e32e28fec135065a47f2b2bd305174d585e8df8c9898c331845c58cab18894f7e34c93de8f4704d419687a3237d4e9605b93a4a5f7055c0048a02a59b10a4960c37f0ef302fcb0b45fb8bf647443b587e90efe4bec0a8415782ae09560048cc682af0954a3e965702d60954095800902ae59748e28779259a) (ReplayFast.packedGroup 6 0x4c4464a4d139042122a2e0c5c1091606240af810500ca330c2188cbf262231323cdc4312ab11d36b2d88048b8309d40ab84b50e0e122c03286df02be493c39b862d0c96344c263845923c6128c1dd83b50b821e6c3a680451d7e1c6a689c50324ca344a93fc5030e0e325436c8737249218b46949265817e108ca50939d0a5d47f6198838185d60e02250c065198111d614292e0831301946608189091601948fe847500fa328223ac065197606248fe848b00ca11d4250815ea3fb019465d848b071e4994039837500fa018425c8065085a140c2978809246a47f425c83ab074a3e042d88449177d49960328cbb0972140c216852f100e1ddc245806502be041425090050146496e1378c04a49f124c9cf52158b6257a41d551fd86c632fa23ac507097214c440387770916057c0829005071e04741ba80650dbe4f0c69a85ab08ea34d41c785d91f060f6ca8751f9995629ca250c105159a4f0c5684189891601940c484a10f0e01fc26393d923f11d7e175882b0f421d7c41d837d2a9e49928fcccc11a3312d463e951b199112860c4878700ca128468c8cc0a3db16b493251b38d860bac8fe4e87826e046c0b04d19891601fc26393d900ca12d42838531100e1ddc66184752cae019463e4a45a74a478a250c48b00fe131c9ec815702fe1164af584c709424f4408e95328f0f019465c4475904204148fc4189891601942908ad108be12bc0c48ad5159a2b4c5658509086201fc26394d727b220144038809154a1f6c84b8801026a1b0c3fa837d0f0e131c03f84af08e91e1e032848b00fe131c9ec8aa5159a4994539879f2bce291223ac5a12c860ee44108361020a49720c4c06509162b44257847515b62b345698acb00fe131c22c93d9154a04d40c4883b100a1e1ca6b85a108465104567418986661b0485b91470e5e4cf4316864309c22b3cacd81888f0f4994b27447582ae0194245817f0f0e124c2508acb00fe11641dd83b527a2170423a4787abd604f48f18aca8917122c92745fb8dde0a9437344db8e0e2eec93f87368917122ca3e84db10b605ac03287871a3234cc69f850d021a0ccc360845f097a04ac29085fa9a33216c8cd8807212e141c3c384bd00ca32fc8f68d189bf704342384d1980ca216c28395670256466c40284bd0916148413a8cc31bf63e8c7bc84330dc63e4c3fa843d06fe32f261fc12b1d0d136e42d80652366136c68c8d3289b7019442d87872366136c1338c050a0e466c40388090eee20048c28c3f242a16ac9318c95021a401411d950ea42b32649bf8d34987f216c8cd8807212e141c0ab8707097a122c61f921523db04349bb51b382ae216c03286d919821c1c8d94e8785f2496a68ccc9705da52aa61fc0651a66509464a47878916019442d8cb9089a1e1c0408cbf187e466c6604c3f821a1434095816b100a201c85b877703024bd40be4b07821a319a3c3c06510b62c1c0958cbf174e3a1cada448b80ca280c0ab878723c2216c0b58065091634646938c3f1a41346642d878700ca055c8f085170bb6122c68c8cbf19860d8c21785ab2b920f742238cbc9a3305ac68c8d170d823464b2692d89a232f245e28bbf0d822aba245c4bd0256055c28b85db23c205ac03285210e0e44548f6853f1bf6124c18f84470e6e4744316877d0efe1e043c29097230a1f8496a8d111a3a346c286810d240e0dfc2458470a5ab12f496a93c71a520434a8e52d59a2e56ec689524f80ca280a924c70710a91e1e03287871405024604880b4a433028caff47878f0e216c0328cc12336201c3bb921923f340141338c05014632ea650c38f2ba11e1e650885b00ca12f43c391f92433043465f51f9825605ac42595b7108d41f61e992189943055c383885b00ca2c1c18f8ca09d0f0c04a184ca1a5aa136a583c12b02d6474491d877f178634cc8c28301240d136e26d8f78955f10bc8be863507820dfc3ef937109b21fda522d5bb159d1cee39d873893f71404087869d26b927861e494b090cf1afc9c74865886610c4688437b8afe0dea42dc065156d1e1e1808ba689b71e744e782ed17350d16032815723c22b520e1c4231f25045e021812280cb47e442d8345194201940ab81170b56070a1ccc26717e9070e1868da10e0e2084082826720ee303428384332a1e4f0c42185f71d0e302208bc34519420c3413a826718210196650834500ca0bfc186826713b101960ab8065022e0d140b5885b09720c9c0e185ab249d070e19391e1141e05ac25c8399108e04346c54065868a328442d84db1ef20bcc17f832700ca099c18689e080cb16ac7cd816b03de12e42838815086620144048ec5216e200491a818307460ea42448133005e1b9c03285710eaa1e1c0e182151e89045e42d838f02ae1b7c38389fb0cba16ac08b85171f3620a688f8763ab8a41f438d4117955e216c4fd85ab068a05ac65081ef0972291417382f305fe20a443288670a0e20542198805100e202485b8777100248d41938ec5030606141d483a3091204cc098802f0dce01943a987550e821d8c043811720092abe42d89fb0b5619740ab8707071e1b7c36c8aaf0a2e14fc7cd8737088e447ca684aaf93f6055c38383451942216c52282ff141a0bfc36c85ab02d607bc25c8507102a10cc4028809101642dc91a921715563b140c1818507520e8c099813106aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1464032885b02d6141c2988805101242dc3ed8801018603e41fd80b7077e0f240c08fc90912319490a8bbe8187216c03884b909160284b1c838080af01c425c848b03123f340328057018601f40928c9717861b0c2d882eb0fa1049624580c300fa018402b8157031201c425c838f00ca1b7c23a81250bb255dc28385311012200491a834508663e2c925843d192632ac5df4475956e11bc68c40c380ca122c0c48fcd1982015c245807109720194061812502d6141c2988805100e42dc3bb815f020a40146508267180a08ec2389616868b32646558bc483c30e3c7c580c70866109c1e48d2c824b015c245818900e212e40328521112a2a94568889315aa04d4361845f0a0214b440288090fea20041be837f23f22b3c410879f087a0f241e7811b0ff5030e032805702ae062423792d480af055c245818900e20e3c28c8fcd00ca05fc02b807d018625844af8bc30b62078469d80e7024a107c21e92c11a55078609e851908a604941a280ab0926476c26d84748187122c02b807d02ae01c425c838f0312019442d80c31941049603980c706be13e41e681e0818701f4039851908a6184c09280c3018e0fe427c83cd06f2154c0f0c34523b6057497b40c3814202c40558381020a4efc14282b529fe0ae202bc48b02ae01c40c48fcd00ca030c2508d3b0b56015c20f843d1a5601c41bf848b03123f340328d3b0b561de202bcfcd1a76057c08e838f0a32015c2de80c680af3f3469d896102be047408d813d249e53249ec8491091e12340bf80b10156009c2fd80572a6e078413c45fb8a3205fc383817509fa16f61e492cd1a551286061885b0916057c08280710972019428383811942099c602823b198611c62d5950e874f12e428c8d351a5216ac1d340c390b6122c0af810502ae01c425c838f031214647e6806502fe11bc06180a119820e0628390912009030e229815f023a03e406380572ca1025e9f4847080af493c09e8057245901c603881890f0e1134250848a80e306243c3844d0916507c263807f07023f3403281570a424f6474380c300e2257c64b8d3b1a6604d428685bd020a04742fd8097178517ee257845f0d8616b42fd45bd89160db603f815e80e3030c0b5848b0f0e01fc0c4844d07021b7c25a85070a62201440390b70eee01c408290050142291407c407180fe131c743844d283e208403881612456049c1dd83b5030256a41b780b72c8a009a061c48b0f0e01fc2638e8727b2055c0c4844d283e0e047e680650a422b4456a8aa515a6224c28081350186041408e875f012f37e48f1849b094604ec1dd836d004e16f41e680ab1f5e025c07c475f8d8612bc22f8ad514e6590c2fdc2eb23da523441e837d212e4e4a061c4af11263f34569807f098e4f645528e87089a507c4108071245629cc1da91ed06de2114013916f0186400c2158ace8703062424584530f0e0e04250c4c700fe057c8f184a3026e0ed41b781228703122c3c384c700fe0e040ab818908a63f340328521094211bc9328d3f192e34cc1988135095e1d7c13a8bc28943122c3c384c700fe055c0c4838108a60494032852115a22a9444984af026a0cb42508adb0ebe593a250d24f09b50e06245813d23c61e1a1a2d3d9223601cc035811b004e0f3405580c68313122c03281570a4217ec25084b90312347c68e8517098636848f0853b08be349c690841f088e1b0468d837f0c6a55249a741898942122c03281571782062428b84c31b42478429d953d083e111c1a291f31a7257ec69a43458916062426184a102ae368428b853b083e111c1a2851100ca2f04a9e91e109720e042d58957171625649f78d29192620841b18331020a547490c87d892b334e469890991041255e2d5896327de34a44ab8c9312b247f24b1d53d0972148469c8c9f1a62117c09a82eb2be90e060c481570a2e122c261853b088e01945e08da12a7a478425084b90a4234d46a08c9912ce258c6968331026a0dfc1c095231a221fa4aa6882083132f042fd8065031231a45698c971a660b843618ebe97831284245806502ae2f0463085170986368429d93ab083e111c5e4925b0b564fbc69493d9223601840829026a4b734d45e2925b1a592f2669c8bc91a62496e88d85b121330dfc082880c98c312842fd8065031231a469d8d330d3a58025e0c5fb00ca055c8f0818918d22b4c189925a894301940ab84a10a2e176c65c4b8b897214845cd81351a210d162458065068a2b6c9f78ace8bf701942fd8b8b17823244aa98d1c97832e2c2fd852b0942019421685032ac6325425a852f100a42dc8cc8ad0971717ec29584a1071e062425a848b00ca318c633842d0a064f0c2978105101220044108c608bf714ac2508189091601945c585fb1a3a2b34555d09920d917ee032848b0a5606242508b8b096a055c21685032ac614bc404880115a22aac69c86c1242a17ec5e085ab04ea34d2555c16b096a140c216852f1016485c4048801100a42dcab182bf0e0e1b6493f8d350b5617ec2448aab030548562d882f70ddd2e2e25a8c6318ce10b428193c306c614bc0828809104248d490a8b8aa4cb019468c51f9a3f22a92250c065198212843c3926500ca4b5668c885aa4cb50f424545c18a0655d2250c5c109413afe257811328ad1706032848b0b8201fc65c45c18b82019465d4c45988a) (ReplayFast.packedGroup 6 0x4bc1768152889f113c30985170e421c749ac84f7193154ae24d848d02c9506e3588f738aea1bd2056c0ad0166009a476c8ed1e7208dc11482351ee63d541118e9e91db23b474f822f04763d544078f7291db00fc476854d0b023dcc118823b1eaa506c74f551f8d9a1cf22fac46508ce13c427985f49e27547c78682a51e25547e15182ab1eed19862b886608e7f4b8439f551d87aa0e741b4551189861502866c2270c49198623590dd219a1a9221ac661080610d2861c22704393ef62ee80a72186086a78bc61707f10a6678b82a705520a6478f4f179e2e0a6c1558fbc9e2f3c5c14e8f1a9d5f0c4460a47e38fc608ec1188eae85031a1c140454585861512a2dc2e528b553fe0cf9484a9b302fca6bc135030d4b4e22b92d2a9a306948f254ab865e2382a50c33111c1523619c8000a8ef04e40b3950b01ba45f60b8818c88ff17f41e085130c6a1c0428f837f22fa4dc43ee847f0fae1fe40bc83e0a6a7069c8f252c9a6a617ca5cbc44725912e5609d8197018a06325c9c67f0bb1045607d8114971b2e545c98b91172e0b445c64aed8a02140c2838aeca63f05ac98f8532a8bb16b45d7545782d6501aa28c6c30f45510609d91e2a85b12d4a2854178a0e40143bb88070a65104e20981d70af60ee2923c5ad248d3e960b584b50a0e3e92a09c4b526411fce0b587f286db068c1b65411833e176a2a2c78d0f32077c2a28280a21f12d42d5852d221e1b9a8bcc19902721b348bc53ef899203fe0b3816300a200dc07f4fe1807215ec0eb4ebd9fc208c4114822f1d794fa623481228d131a2414553db8566567a033c0490056019a9e8c47b090e0ea29e0c4bb090e052c1d453bf834e01329c7c7db228e4e3a9dbc4bd05fe1baa9d2c33506a14e7e32593ae871b166c1c653998e0e45a22f8c5f1043d11de412882d0fb645bc2998473099e11dc203539388ce1aea9c8c32925ad4d7619f935c88fb0d2402b440588fa10143fc538f881a102c242934ca5930324964819f09d213b420b9381894606329bbc8110f760bfc8e4c32506991cc60c38185090e122426f84e1081e4724398535d8272066c0c9534f805615a41ed839f06d1328665091a09e333c841548f18a66f116c9745201a40205c4a8550e38bd2438a996c10d108d4c560d193aaa617066409e909b00f6213a97bc5070a61120e1958482a5eb04f436894c8a5cf0cf49564bbba2be2eea970c5c30b7245da241d147216e120a0f0c187030a11ec0f040c38f02030c3f0847708194b662828532a5ab1094aa252cbaa564e42964c19f2a3d11b6255846c9aaf12d46ab45f3895a5472112c5f304494b0625c93da82ab12ec0aa527f884a4fba8d1c4bb234546a625691a8a4cb04bc973525b8a0a54422f0c42126290d661ac85e0a49712bca2e519d89624672916c4b125950f7621283dca45759641fb5219a7021cf290ac2af0d121aea8dec491237947f634f8cf6a1d70ccc31b90ea9a2304d468851f986460cac65851f3a27e3f2a8f8c1051045120e0c2818709c2120a64ec2f105be32728c4d18908e5471e2cc8654a1d72014853d0b7228e1cb439784e121d5426619587b10f7221248a3916f28ca120a848c5af2a1d420636786fa9f97201429944cd899a1a827e4c4852a252f1605f8bc49f5f1a444114ebfa2de5872743cfcb10ba02fc9964df9a73a10226a0c389082d34a6174882a9a3b131437c4d19866618dc24f872d10ba1e0e8b787832976134c8e84d13896e04ac19886c92586127c26990809a231b248404ca1a7a6217204ac063012932662c183f499270ccc7e54c678256061a630c4b72c391e1e29283c908765894978463f896a1e1a05dc0bb0c7e1d22622c4432aad2f261b192c8978b0c9c0c34bc3864e47fa5e0c12b2c292efe1e6809e971718649f84ad5898e4a12539c46528212916325877892cf0bf4aec4963ab4620124acc5ab0ccd255e0dd955490b717dc33447fb887a1f661e484188fa3187c39147878a0255423bdc2ff13e111b6280846c8ef30f24a0b475f8a4a47c22fdc7db216e138426e93988b7b40cc118900089430ccc96b448f8f82207223ac3011f750e9e130866e868b1a5c37341e189a614ba0c4d477030d055e36c83370e79030e3c090b70fc22014a6c40718712206202bc065091606247e6807100ae030c03e815718d23f345e182f70b622b4c699869d24364774374415788ea122c061807d00e6018402b807109720e3c0ab81890a32019436f84a10bb255dc24784330b7a0d142838aab0a5a07844028809101610f43ed9235242e0e9a1a2c34514e516f6633906d03c2202421e923524963192250c0730a32114c309812507f213dc1bc85830e4511d603281890162301402b885b06263132092c519238d030e0c4806509163f34660805700e212e403280c309420494082848f08ea10cc0b58507188a136e3bd852e824b344c092448f891e2b52250c1250186015c03884b9071e055c0c485190916019436f93ab1042124408284750702028424785ab0866128421e83c925e23e2c1fd858d2b89128624784330b56141c25c85311016485c4049235100a1f6c1c080a10a320e9c555930f18ca0d841bf90a6891f31ac5558d3488eb2b5454e8ad108664c421a2cad10d3a400c887942c824b01940388ca1018709d40ab81890c26114c02b80710972)) (q (ReplayFast.packedGroup 6 0x4cda3aac16b09624cb20ecc1d915091b5e25b941c8d4b079c6ec86d725751a860f3922503ca156400590a48b6b0084012817514e5110622093d68b131a449cc458780c6043489a456da9be3fa438e4545835252621b5c19d26f90a061b0850d2c0908b60b5884682df1c6c308816e83bf0c7c40f8c1706762c8a0ecc10f02162a4207dd18728b501a62f188cc80a70104870404b89fa1c1c84f40058af24dd2001c2311eaa17dc1168f350eaa0e3c0348f590ade012c07d8f61044e539401f94f9054a1c540ea81d11eba152c37281d91e120ab47a986870d4220bc41a878d0f321f1c0028f4703be0da4001802f0502396c15f805283bf17dc0348f5929ca0f540778f5a83b353e47ae80350d4903ee113858503aa00fca72404b80d23d643aa838f045a3cd42fb822703de084c1048e5b1e8e00bc02580fb03be51a415782930b6903ee1168f35042a3d741048f470b1201a47ac82131cb61d540f785f71ec24bf4152836b0e2a1b9438e8c7880d308b479a82270b0e01a499d8e5a80d33d541168f35008e089c2c381d9052642f40f78755071e01a47b09469055e3c247a9802d029a03ec1048f4700961512034c22d1e6a089c85e806904123d1a034c56d045a3cd411390bd03de1d541c7804b0f1e3c24016814d00d21d5c3d782151eba1b9486f478f8ada08b479a8227217a07bc023858703b21d541c782ad1ea60b0c10a8f5d0dca16243c792b88eab08b479a87550ed23d623aac22d1e6a1f0410a8f5d04123d1c2c487551cb6012c7aa81ef044e00bc1cf87c505260dac7b09469055e16d67848f53029a03ec2a2c0690a8a1d4a1b5c293073e15a4372871506d616d4784881d055a204ca058f528f8b17dc1168f350eaa1f0410a8f5d1cb60e7c7aa81df1ec20a9437286f518e11f061168f350bee089c3e08f5d29f253923e0c7551cb608b479a8227217a3d642fb839f0f8251a47b08f550e2a080c38e8bd48f831d5472d822d1e6a089c85e8f59073e00bc2fb8f0929ca1a9685e8f590ade00fcac281d11ec20a4c23590dd0f8a20cc38a96470d491d562fb80e729c916ce10791ac851b03ec9af422d845a3d8a0efc2271fd251a42c2946727fa07bc0148047007216cc72f956704121d547af8f0f1f0a593c7ca95831e9e06c404483550b12012c03487530f1a1d040ef80fb057e0a347b3475584663c247ac8f5d1eaa3d1c1cf934f029a012c3e4875700d116ce0f782271d2a3a9c7508e512ace08242b78ea51d363a7c1cf85890096053403487550eae1f043d783690c0216ca79fcf3504623cfab29c23704523d7a72fce5f0466396a99dc0392675594611782351e691e3e3c785b4ac9f3e541cf8f84ac9b08bc7ae56478dca3d52841c07d210559160d28056ab8704bcae15101873e44028ebc10d23ad590e19590a6ac83131436893f6abf757ec2f9563fa6fa13ec9b1508586460b9484256398da2132493590a10ded58a636c82d6a6974d2c80156258d925852b0fc6c12c2948768c6921caa4354841a651d5895e1a5c36091d4ac2f1c2434756159eae190c40287db228e4d369a6950cac0b043492e448b8356122a4b1c32b247504b64b1919a809301240968150abff1a5c98b55fb8fd21f6c9e355f9835242b2ab9c513021655caa4dc50d1bf54866a4d9218abef1434086817ca7b7173c9ed55f5898206842a055e98d9a4392aeec1a124f9496e0b5925aabb341cca7455d189924802ae7c1a52a2101e603c8164ab931324a8555c5899201fc03e91db0df61bdc23485770b221752adbc3290b8156d609582ff10a51d9e8c295ce8d531314366923d0df61ac435492e10ecd56a62bc86f2ab4f13e4276844d06de568e05783f6a777146430f93baa7b713141dd44118822195a825c58527b50956366825521590b3e0dd81b7059d3a4e7499061073e412a804c6c10e5d39de804839f1ced3c0e7f9825f1e0546c619991b102d24fb2964c083213547f609b811b22b542fe17d810d00c64b2261dcc3b0a612dfe34e82f926f11ff6a7486f50bee1ff237ec16b0df92dd662d91fd1a15267e09c818c9197232c004899e8d331a645bf869f16e91a6634c869d16ed380619383211679264e4c98950814f42fc053413b8a4e380202ac13b00a9511e2a59446ab4304f409c833c985b18dc3218c2cab3f12eca2d559b898606949d5558d8be249d439b50f18baa174c36890f0aaf303ac06a818c878712c4095816b0226211c15283c2aaef032475853078272059ca8580db260d55d60b9818c9f8b003c1484e9d8e0e3a7278ccf1905563f12ab3c215233d196619b86d92212196439c54398c2250e2945cfe50aee375202cc4c90d9a04e4294819b23ca139c27584ed094e4eb402c818c891f066ca88436b805a15ac1cf846b06d6123c2da47258e0e145c9cc87210e4a1aac0b7d28b02dd558e3ed914724ce55662428728aaaf1b0488755558da20b4a619c6030bfa30ca3d1c2eb0f45554e2188532aaa3454c95780370245508e1bf9422a7df4fbc0c9554fa51619dc95d513b8e0244ea8c0c4c923015536ac68804aa931854a7455478d824e42999c4b5266553d617e94f4aa8b0b9c944554185fe541aa9ec05d03d154de88e870d27594d6640887bb25114d2e9c78804a1331ec484c8841228e11e49a54c998c6e429a2c7c71f0dea1bdc2c7927a82a7) (q (ReplayFast.packedGroup 6 0x23a447192010abe239446d86530c6e07742d78ff491c7158447186530c6e07747fc48e991d223ac90049c18e223f9437a86cb0d75238609c819d22a22e1415f8529182a0134a468c170cf22384264915b23c6059ca7089c1182245b44eb89dd0baa27942d78c0693cb409481882c31fed27762a88553260d275e2ac855b0d9e57124e0c4c924de49a43678e1291c32e146078c13096a304445cd58f23d91e2609c90828ec714643af4129825e04a233cc2770cf11c6e19f92048cf32a2460a8275076d19d617292888b8318d4ab14397885618d49a541d9a81a4eda0e0c6c9065e1702032c18d09f245d2026cc1500ca01340cf8b970a2e4a4c93e849303821c1c39b947d0ec61c820e0d293172e067c844947d1822302c60b94ab181105be3da9288809b01345fa4065838206a40e08065034a2762032cc15009a19d4602806502de19e4548845f0646145c9698a8b072e2a54a8a8451088e2a3454788e1152e1c1c9d786cd0c5a1c6cafd86af03b10e5e28b92d31516197409585210dbe30642d58a9721f25954414837f072e2a3c22390508cf305bc6029085181905be6028517150e05bc5ff951525a611442238bf717f22fec1ee8bfc82df0bfc5e04065829230540268675180a145c0328c89150e496425484c117fa05bc08682ff1c0208b2032cc11180a052460a804d0cea145c92c84c102de019460c8a97210a30da032cc150a2e01340324675982a145c33a92d3164919d60e081a51382013459081a9180a0b940978a55182a19d459886790f122cbca8a8451164e46745954789965a0e3c4e08b21180a0b9428b86df0b5620a48184679982a07040268b21034a06a433a8b310a2e019603292588ceb2704602838f14aa145c33a8b2d24b213045eb8b2e8ceb0c9433a8b2f2a2a11442238b2711c22ca20e0c04d182a145c8449139071e47840e08b2f16422cb474f84b90d8651f459386791662147c84491e50a7e2704223812f155e2ca233cd1390a2e20a47cd41c18cf251f489c81c113ca478461e90890a2e309c29f8c351ea62a520e0d1e1227230f45ff90890a2e070233cc52123c244e484485170972015ca7185450a7e51f43c481350d86592c4f189dd13b616ac5578f9b0cf2279a3c4cc8913ae2fec5fe8bf907ba2a1a0e0d4e31b42130c7e68c05188214ec61381c1088e238461746758d860b9c8da883b03bf451c9c841c186460cac601416f97fe279454a90851869019624995ea809b30540268c170e0e05b433a80650c8e191428b90fd0a4616d4a6881c11172077c0c895df02dd070660a804d182e4aac33a8a890a2e534460289d9181a023617f8f4e80cb3044955870721fa2c8c60280652556301428b8b1f0b561b7c1c7882904f207bc36c958d203603dc82880df01d603c42178f051dd63a44046825100563fdc05282090eb640c47ec878905e60702414c70710512c7e9698c0683bf30540268c170e0e43f49558c0523de19d44e08b2b03be2c7a5e0c16b178119d628b8675188257e433a8c41098249c45f98a970612301233acc130e0e05b436c85172a2a4e6439086ad0cea11449c551d7833e44e28e5c4c124e12dfe1bf84290c6a531c9a34281821614345bf41918d56585a026cc15009a145ca6889d8809b30540c8804d0502306628b92d315122f5e59182ff02d63d3c5eb8c188503305402682811826461e07b9514985b526cb0284cd8ae21332140d139032258d4597812b21120ca48f08c3d0c6e429c3f48281185e3a1c21484e128450a0689c9089186a0a0461385f3021a2a52140c517088e14ec2489139186a422425d90ab0792035454a828107ed013660a8149180a0134a4285170a7e44e484487272562111ca3e827101ea30b432b8c1d0bb23a4a0c8c19f0321104626086d1278906460c891e1182106462088191230e30120c8c1a1066a06428c3d541033e44e460944118c6e19743939187083e54542088c052a82472c0cf9088a39710a45cb8c2ea35b0ca437651878c6e1974393819f172e038c32b8f8e8823145c0d0853f08223e828b5c4f907e9450619b86d90f921ce2870c69d0d860b8492550df8d9256da3ead64322811d3e1bf84210c7256fc3a7926687c31f541f050dd82720cfc0c750d38a2a10e429f50a585fe475a84fc32b0ea94226a428c0685a304341684fff82423c527b3c5fd20c93d7e0cf93368bc31b2419785e09eab116ca8a4f5387ba111c6174f4f864e1d527a6c33b2af93d1e3fa87e92be53cce1ba932f02bd3c3e28a93529d4f111cae747638bc6574c9c546798e0e447c28b927d0bb6124c95d86790ec53a7e5968b2f0b562c9274dc2ff0ea90e36869838c8e8f12b41b1842106fe1d1a72fc1a725d250ac9a984eb275a19e488f86cd25165214728c2710ba9384e45d85d49087044c4214c7988d25292638c2d5042308447ff4ba18a324222542d0e905a929ce7a681ff1e6523360978d2884bb2e8414882bd001e0972423ce13056d20d638490d928f120ce8e58f64905f155c36d828f05a5207603f91e32882057c09b94da83b304340ec44db8a0e05ac26d4813a2d6481a3f5c33705ad1f2636684c525c21bea3e2c32d29b11f0622683fa8f5f1b34a9b8fe48f1f018c3f5478d8a4e3764ac884f327591c6e28b84c10e361bcc339851709821c6c9c686f286eb01141ba4757834a) (ReplayFast.packedGroup 6 0x381422a841108b61694a8a88b110fe25ec46990bf132120c6473893d019e2474380832b151a049c74340e5923a0cac473893d019e2a340938bc50c6a13041ad835f06ba1e043c287e110be4fec39684850e02544c20f8425085254544c2897b2326145407283b4819f033c484465182d606122d2cb2d0982495c4c240cf803615640f6802103d2033c1918349123a158c01280bf05220cf477f8efd05863c020f4c1e9127a169449684c1033e464c4188987122e067c89c85510abe13048c98f5f0c4224741ad8559292219444d189a5290a25f431c85fd208d261e4c3949112a920c6260819f23263d7c48e855f0ab21c9c328891b1ebe067c89c85510abe13048c986210c8624d47b389448b4b07a449e891d0abe15642d2872710622a5c4738f5f0ca2190c89c8f5f0026009452a811f17f63b3c45888a90e0210942fe9563104a5492767d1391e220434188899097f7218c188887e94ab130452a872706922f069ae80e325d12a5e0cf88e783d224b2418c831033e24b2418c92d098244e48c98985062222722d2c5a503d224f4496891b0e5314540cf90ac8b4b07a449e891d0b4a2cbc496886f1ebe067c49a9485112224941ee89188b4b0f440f4893d123a157c2ac855113363d7c0cf89a30ca244e44d286210c723d9a0f4c93d03d21ca448d85a51061218625b8675229e534a418c91d129a20c448b833917f6547a418cb2f10de12dc21185030a5e20443dd88311232131452a8675121120c621191590c5a4ebc3f1c945062222422d2c91d127a07a4394891b0b4a190c21185030782239c3a1872f064a242452a84c522b224622d2c91d0e4e108c009855f004a156448b86430b4a5024471892511ea172c48c8b2b1122048c3288fe08eb74e3c7e547438846140c23c84850a5e4e74933472983d2246c394874312691d3603f909c8e8724742118503118a1d342994729918a247449e81e91656246c48c84b32ae220143ed96108b9712cc9e387db0fc5169628183c111ce558c394880508f214ba0f4c1e912790f1e3648bf2878b172c92a4353821a22420f4c35b03d230bc83c88d911220c644a241e983d221bc48e8013004a24d4215835312321134448811f1e5a24921a9c891123a2a5c49a8639085607a443784b710c20f441a98013004a141c5e08477100a201c08f89250fb6425c086949b2c0a3b3c2b88367128a1a54215950d09be0f141e388310632029438a875b0cce16943a14ecf926a24742af85590a3216d44a686511d9d2a5e0f4886f096e14ac48e8917152e1b44448898b124a04347fa902b126a10ac2989431262e4c3c404880b05f61a448c2921711a205448728919073e4f9a815c891122e0d6c8154ff59122245c1ad8ff5126a40ae6179025861a23627fac12b118a29542628919084e498440291470fb612245f9894d06764ab4188894497e718d49a64a97921222440f4886f05ca04bca18892483d314ac48e941f12320dfc25984271122262c0f489170a5e201485b87db228e2a5c4849075118a2cbc4a695191fea251483c893483d313240d18bf3275607a25f9c52b1316507c484891d123258944a6827717e53fd619295129fdf02fc1ca4f2d821a3cb27f0c1131e5d3eee1a594309f4b0b94a184f53821a516a7a7c10d1d9d2f068cd8bc09e7f0d6c1af84510a2a0fda793c12b02d6503a78bc1a928f9270618089c09e0b131c1ad835d07660ed404195ae8b6b149c2da4ecf8c6a3cba547c5170a462a3a74fc0b10c4516d6a4685b49c33109c05f8fa490f321e461bc33929dd21e68ab8c3690ef0d6c210836320823c9c34b810d116121d61ad887710ea21fc43c84210d2e0d8c8204e13898e4eac96e4d9d832e34a609c91e2988316bc1d14c3d825e59524bec19f28fa25f261bc1392b5930d60cf947c985f114c0588f16984f157c2ac86552c7d306629581aa980713149fb4bff89564c8a5fec06125f92fee2af855904ee19523f1c8052ae106f60de87e2851f3fbc161902a83d3158c0128559003604f470286d103d20b5412b828e97ef4ecc9f6498b96622294286898a97e715642a88e5128552f5e1a492e68f13065c3c44bc19eae14cc43a841f0856386443e4b318a0e14045924b2f827253f222ac4551c312cb626091a49657116470c4b29a8863e6a592c013004a008400d88a096430cec9564b1f8d22545a546c6d115192a5e9bd8e04952b12d4aff4a8fa92216d638385b4951b148c260953a842f085c7f04a8baca63cfa543c33906a1238e0ce93a511c529563688529028a54ea4f3c3331b392796259922893bb13b498949d78c7234c24e0c5071f76122442548eb8b0a4852474c23d2675239602181d48ffb1abc3fe47cbac9a3a921a2c4ad0b560d12204c37f06c60f041d287cb0811238e35794e904d609dca0d86f5106a09c412e8803a47e200a2d1cb850b460afc46b88db833a1a84ac546798d423b3a2d1cb850b460c7c19c89d9182e04bc694918d10b2468498086791821168e13b8139033a454410e88db23c617642d18b85057e23849128dd92036418412c8f0491c307747fb48db91c21c4409c85290992236c2a585570ab2156c36792012b9211a435d85910df1236e09c819d0992478c8ad88db13ba175246dc139057e0674264816729c2456c4708b8511b627744e048db827206748f191790992)))) (q (q (ReplayFast.packedGroup 6 0x3c6678c8e449e3737a4724846b1c753c6672486e51c593c463e0876888cb06e423384650bd216042b34f05844e49d274fc3d71d3d3c060a68dae8ecb1d9408a4eff821a284a1bdc03b06f519f62ba867d0ba915e62bc83b49dfb139c24680ef01d614ea77cd1cf20d93b8633b8edf8bc61952074c0e907653b3e246957a886b0f5421a4e3787b638da58ac2fd05ce2c5275fc54b0a9a194a74fc3d91c753a1e25691d89c67120c4024083898e020c89b4e2b89d2105270cce191dc2410c1ec90489c33386482b83d71ddd38661ea83db1dcd384e1a6910b0e592a3e19e816d06851f9e78e8e7d029a40023e1cf1905460a841528f1a886b2a3c1ce87c30fce10d2704c101023d37ee1b993e32b51309e9f893ae98333afc42e4bff8a0a12d48a4934897f71a5caf94bf786c63b7a330c32b2131120601a8660880b12042024bd3833a53525e4c507263d2476217891c91a7142c46946e189561b820a9c4bd02a51d1e2848746977704f4b144b1f89625812557c6d92b192a5e83c8bba951f15bca8e4a8d8d9a4a2a52ac30d1d5d0a7e2818bfe851b0a7c14649a58962526a4d1c51728950026388800893434e9c02549919f52012a4c6c2471c11150e1258542930f38ac025463b9c66012a141c487050502ee31d80ba930b14645e9497d825e55aa4bdc51f155d24762578bc8812f12bc04b490985c2570a47fc4252685239e360952291a712bca44462f8a1218ba468c4b327c921fe25b923890f3145ca4e48778cde3b0c80146cf8d9e164c7f248758a0e2fda437c9ef021a2a82418c5dd01121efc3c9821a83e73a040f98fc68fe73e341ed8f808fc70514ad244039f423be42018f9284b71454225825a8dd70ca489d4455834a06ca1a9c4c903324e6a0f4c0bf2c1d070e09591b082eb157c2a88454827712bc22f851d06fe3d1a067c4932575012e0ba892d0096245c09d80cf1122591443782ff124a42943aa9085128a0c7c195890923de25320bac04b122e04ec0bf80cf123a015c60c8891038624d42158174838722449718919084e05d628380bf064e1fca025c175125a012c09d80cf123a070c0d1889110de04ac0f48e19123107a6095835b28e2234418081e90846246c83c835283d34e0c49241c3809605d4496813b019e24740f4891925c61164437812b0dd6070c48d46eba5c621bc1ad947111a20c0483c889106a725148e2892483d3012c0678175125a12d409d891d084e11cc7c9880508a61f6cb08891a82eb012c06786df123a004c2b180250aa207a448c81a928fa478422d892512361ad4a888875023e21da025c0cf126a012c48c85ab123a10a436f95ab20a203dc0ba404b9122033c36f8e6d0276033c48e892d096a4bdc40290b70dd6033c496813b126a012c082891d0856505c36f8f05089a09ac48d80a311b1012e1a980cf009624b425a813b11224bdc40290b7123a068c375cf2710dd0d4e067804b125a12d409d893511224bdc40287db123a10ac7c98175089a56ec48d4175926a1b7c0ba404b809622420bac9192b565202025c925019e1b7c2b185510096251435a86971e623e8c08681a710dd012e0108025027605fc0ba89250a4624d448e835f08ca156428b94e3151e012c4378f4f129904ee1a9886f112204ec4968925021a004c012811f118a067c78a4353918a04ec49680cf06a6245c261819b24fa1f8a36ec7df10b22dfa1a9c5290986066c36f887909da4d4a09dc8c50a52033c36f85630ab204ec1a98139033220c43758919098e54ec43f8e130db921fe1a980cf033220c43758919098e04e448e948d128a24949718935085648346cf4831833204e429480cf0d7e1b04a9d948f12991bae1a980cf123a2244213837f033204e425a86df0ac61544283852f2c2a20144a687db067252340c98945016e1034a8489250d6a18e448d8697126a114c7c844e58d8604bc3fa4353819e12d443784e506a62492370c10d262d0d4e1a9931689cb21bc4928353124a41b44049185019e1a5c4a2886f096a054c484869109ca464437044e5866a067427246e1833a455a09dc8c50276249448b886f123a033c37084b505fe2cc42988809230a20148a38697128a2244903937f0912242494789170b4a2532370c0cf096a0bfc5988531101220049ad892524a6224209dc8c51122245c812891d019e245c418894d112220544049235100e425c1ad846506ba1b8417389090276131c492891906fe4e5c48d8197185e309a370c0cf1122205440488010a0e04e425a852906b61b8437586e90d7e54ec263892512324c8c2d5891b185e24d2370c91d019e245c418894d112220544048801096a1b8437786c31212249434b928f12891b8634886e110fe23d48ef892490ff205440488010ac624948f4894510fe23440e3928f19bd21fe2d685b1126a4b8c48c483191221b0440a8805228e169632183290e5d07a60d49388819f07a406788c488ab3a3c74f8f3e882306a499b40e583525212067c0cf127a239c48b95f91122145c4a2826b06322362067c8e7127a033c072894d0a4638144378a8d024e1b44260835b00260094448811f124a04341e193ed063e1ce4275853925a63ca4228891906c6246a1e1c4b10a1a1df484b8b1f1bf5039649e88e70a46033c70284c10656039441884111342263443e927111520f0c47f44118a46) (q (ReplayFast.packedGroup 6 0x426226bc4d909ad477e0cb913aa3b30b9caf8484f8336130c9ec884f006e35aa8e7d14305ca49da14ec29d17d93ade8e7823704763ada8e7cee9046a3f5226bc4d726e1471e9b884d726e5471631b86391b09469631c952ca33b130c0cd813902c12c1e44689410622244a324cb07189901c63248070a2bb06ec0da8298960f588c62e490f960e27aa205c90f081626c2765c42d1d9545665768530906f376441b8818816b52c41e480b4a29312dc61d513b8192112420c881909f24e02898c1a3104143e660789d917ea528c54450e5aade519c38e40b58016005405a44cb86be132a86bc35d06be105402550cb882a4d0485d841686f70dec1d950bfa89a075284dc5091d0d2f365e68a049ee3203c2f8872084a7405482c82531fe5132e1ae8f7100950e36265838c92af0044011811f12ad204e0b5812b102657da00fc01f2a013ece67b8ac5134a28427cac9a5224a51fa43ac42d10e93e3635794329f0b13dc7d9927a9eef007400780b49ee3112420b415d8022008c091415b82ba4fa40ad42cf859e55dc2a4c04b2409087606485488137087404c809b03193da609094829ecb1b4416b4f498d2222da7a1c03903a13ce626491169e6f0f043174f139f2a3e141cd8f8c9e0f152c9a24a738b26539c78341f583ea29cc7a441f583ea3dc40f88f3c83eb07d40fc8f38819f033c93e4f0d86021d52785c12b096e21d209bc163026e51b2783c13d255e426c2ec4f038db2051416b8833ac7e3f9c0c942a98b36539a153cebf219e195c75f9280853b2fa42d58bd485373c0c82c41d78536075c15490e9054d075e0eb829b85360a5478382a1054a3cdc8258f6885373d94419829b053a3c348258f769e0f3d941518f0a9d4713ec27694a6905f155c86b42a7905e3ce41538f0c905f0a841518f06855320bc15482a51e7120be7bb82a11e85153e28c87d083af075c78990b9001e3a8a0ebc0432b2a153c0eb47e3a95e05140c987e3105e432a852cb99065e2ee284cc6cd02ae1ce2828c1a300e6057a823c4f70e6a1072820c19902724fbc959502b962e2e645388bb1261a2eba345d09713491a2614586890d1649b201dc4f909da02bc21e80c907ee00ec07c4867902a202c90b850705fa57f482a886723f5409604092fc80df01bc0af4ff5a43e199a48ec745123925f68c2897d020a054a7f1c38d05a93f8662d83091589382667f906d19ed2ac60908e09056d1296252849301ee03d40b34a6f9c0231f41968b4293fb29bc17e8ab09397273c4e582fb05c627f27e5c4c50d9a4a627b6cdbb0de93cc622292e882df0b94a2d918502dd3cb6264926e9d470abc2c549d58ade00cc1b449cf9d46273c4e589d49d473a8c5cd82ed178d3a8e17289cb17450fa62c0824926760fa41248769217a08541dd4dfd8a9653c26c6c4a701be37f26c4c51907f517562bd82150ba9174e2bd82150ba530fe28c83f6948f13141da47f38fe63a8a0e2cd89038a12ac2588a468f871f0caca8fde8af315e42ec4c378e1a1c3c8ae94bc9777078c16b490f8226042c50d490d972a4a5a34cd59505a91646954866e82af164434c81571e5a313418c826b17e1212e9b48cbe8f930c5c62647afa37e310a34cc157062e164654d81570b220c5432cc26b151116467968ab68817043c56841578e0e2b1c27d8157081630dc61f440b8e0e102c7968157198e1c1c27593531a01102e3838b5302ae102c7e58707187e1644a8f8d8d25ee201c84b8d0b243633e22c8c70d0e1e1c1c2798527063e0cdc32c942b09922a3434c890d121e2eec3d78567194632242c884b30866049c43a46998e0e25144a087c90f5e335468384b30866136a32cc16b1a16323425a92b7216e201497b41579e5a1c1c66381571e6219642058fcb0d3212dc0858707063e0cdc5a9822d05be323234cc7072a3e3f84383810b109604ac5a941578e0e30fc68081a90816055c79886591f961c1c27590ad0a7a048435b849309521cf418f869905f20b7c65b4699821608b434c8f209e633cb43838cc70cb252447968fcb08163cc43838cc7233620248c286d702ae323232cc7071425102e383840b14261c3438386591baa2a3435d4bbb8e0e243448792e08cb31cd461f87070346196464687071f961cd461f84fb29de068c5a98d0b05c20cb47b64659977619648848101041a057a6d8c69d1a15363625a84ab1b1930fe7968707198d102e383840b1a023cb4663949116a625044a287351f9630fc6d88d0a987f30fc67c4733816244c2205cf2d1f96102c399865d20491cce7f187330e6a1c34387870719de341c21592611012461436b8c8d238e55fa7f1c7350e0e13ec7f18127025606545a94fe38c9612dc085870709ee331c683952f19aa10cc9308809230a05441388063176d102e05b862d0e0e13ec7f18ff524c220144048cc719de42dc3ed9185081a102c36b848709be32340c0836b16a53fd67fa90258e0e409413b8cc6a04b1c1c6834ff58e0e10ac6774fe38e0e02dc25b80c916a604ac9904fe185f2342a7e5c70718b93ea60d1943c9e5b1c1c7968c5d1e5a588a2bbc6cd0982545c2bb86fa9f23476c0b04f818272066c0c74f2d86163cb27b3c32716a53d3e06f81949e8f48ac3134f318e0e3402796c7072c0d3a7e21c83c926ae4a7a720c2a50546208a71bce9f1c6e3902794cfe3182d) (ReplayFast.packedGroup 6 0x994694949119f534a66948a0a8bcb1b347d385e49a53353c7268cf91a522d2c8bf8c849a5309dc6944e4d84ca30cc48f8cdb0352116ca428f9319f614dc666842119cd30ce132891f035233e41358c3319b5353e0b58b4a9a5334a467c87011696070c67a4c338c4e30cc7cf4d2984ca33ec0d4955e93cf03dc0758ee684cb2afc5058cf304ca31c491489e711c62d2a4f3d06b13ce3212638ccf9063209ac6064c37886217f45224c3189d22a5e27b871e84cb09dc1328cf919ee33cc55f8a0b152e33ec360891f19b6140c9154bd38146572a54bd48d25562d2c8358c84948b0984336426584ca2afa136c64b227509966798265063209b46064265923e336c5058cf719ea466c21885fd1016485c18c8c0d04ca517433849818a321abca7486190b1d248e0b58c30923f247ca3e81a9123f0f443f5c0ff19e51cee61b873a8f0f04f426492af0da2454c7f286f721d231c23bcc52925ea3814ae8421189921be40b2821105ad0e361c6937c8cf313ac27b83f684a719e40d1826b099204e4890835311c634a43c4809b006e53840918023004a05c4a3b818d0192195c6a782528cf3132470b91170d4e19e2376c07f13011a6626492f51c9a487a33cc6d124d604f426481a3262a456c539869888771b0423a41298da2146483c927103221abc24a94c9148903fe55f8923123e141c0948cdb0fd62d2c5e98cbf01fe33d491c8533100a202c3ed9147242e10ec642860519f6065c7f34605865218dc96b86eb061a1cb4337866d0d8a1b1c38285690c0910ee2838ca106121bb467d8c5519ee0c446eb8cf881ff2f4c65f87eb169619e467b86ed190a03fc67d818b8db20cec0cb92b309f61ce207fc815100a451c09c892512420ca436093030b4a402499e8cf919ce18b437f851908761de497887870922062c07f46ed8642459233cc7eb169619e426489251242065c98391528cf32f4c65f87eb169624944908679152e27cc3764679997e3214190833f190a24843c481970cf22eba5e9c7eb169624944908507033209dc67a904119ee12d491c852f100a20243ed914710022f4c642930b199a47b47f38cfaa3db2dfc9064bd3896a06644928921234247b467d8baf291a33e49ef8c550f3e2f4a91cc433085633348d78ce6a08324944908507208245e419a8cfb190a468442e916f0a5a367466647eb8a0e05ac3f58cbf064e0c444208cf9061a14641848c0d18aa187c91c8cf7249747fc1338baea47355a43578cfb0e461bfc89347eb924a2484283827719ea2074642813d242a33ec9558cf9243e1b643f58cf72c5a20143ed8cf503463ea466685ab08661af4673843d1f16083c53946bd817e1af290fc3370992500c84c52158c6e0ccc85388050a5a3ea4666481d8a0e466485b8805103a205467b481da16e201449289210a6614b420f842b199a339c03f81a30706311440e8a46810735f42e7808298e74f4c3dc47d18af6161437c46ed86120c446394591883a012a1b5c4330dd904a655f812914160dac65f85910b7a33dc3e88cbf22ca0ca49478cfaa2cb205440887bb23fe424e1869093175d1f4665f87d11029424e1338c0c9fcf0cec0a2892512424df4b1f8193240a18b405b80c92b4e339c6668ccb25d91f4640290b7143a2d2a2c8ca0b06d632fc66d81290b2216f61888cf88b23249465f89210a3216445a5919b100a451c2de8c5503221abc5228cf50fa22c8467d47d18a320ca431b830d0e5a303437f87d0948b424c37a45bd861232fa2c8ccbf12c633ec8b2923a86d7282c094852b19b616f467c8921124a16440a28a451fce485467d86d906d61faa1c6c4fb21f90dae36c81450a522f4cabb836b2b4e13d41c6521599f23f9c8cd8805228e33dc9a48643241b55dc6734fe7866a051449289210da2555416b8287241a33eca8f87390b3213ec3878fe70329483625b961d100a55dc758827719ce02dc67a91418c8610ac9c74a458b7a48522c8c1290b7a282c66d8b4b0b2233dc9068cfb2336202c90b8805216e04ac25b9321016e48ec793826119ce291421b8cf524f233322c8c9251242141c3689215241a33ec19b9403254e547c8a0849519ea1ce43168ccd05ae1c3c219852d0b32202c8b092170b21485690a8cf88b7b282c094921f24524aac67d83350b6633dc3608cdb0a0e16f4915ccf508ea09c45d745bd8a32184c1368273181a3dc45d783010b7948a60908c5502163c8c17a8baf04ca0c4c606521fa55633ec906d329169516ce35791130b65279e955932919f5236e28389e6825304a446d8cf9157e441e1888cbe992b02ac92f48db941633e455f8c85284a2d2c25b928319f6236c13283191819236e19c8c851242236c5d74c47a96e2012094ccdb0252311c64a8abe9ff70c9417284b7220d32565058c852336146465f830d181a187c64a956919f53256402914726ee450c67b86ff1ff5311e55f81291416466c4049185188e1b5c62a4c47992a0c24623412999b604a46428abf1416466c402914720d62d2ca468cfb243e4834a249272a43f468467a506ba336201485b906b2476556c67d4129990a2afc505812918a92cde5a0941d166d485618b8c54a41b184ca748cf6a39f33d413b8cbe8b671b4493894150d5e53a437a82d7098a506c2d94c9986663262883d1cf069a13448834fe79fce45847b651e5a54e))) (q (ReplayFast.packedGroup 6 0x17dc30f96030cd91cfe1ba8075141905be06487fa80eb01d4258810d02de466c370880910161a448c2921728b632241888c8d275e18b438e86f50bee1684334416f821a12c40b78c868d0f03248d543bf896204340b742058b5e19ba03ac07506764ab423f407586764ab439f87e510b60cec9568687062201d40d6c30918b901d618886e10a1a466c4039097163e15c41b08809230a1e44348810d06764ab40a286cd05260b5c0ed8075176e0bec0a7830d00c200bc031836919aa1f1c7d6878b0b4206b4102407586764ab44a2850d2336201c84b8b1f06c2202c90b86e10d221b340a282d92192409466a8433077e13ac276929526c6065403a862d01c24ed433743bf88662514286919b100e425c58f83611016485c3bb88050fb620fc67786392a1a19b426f83bf0bee4d94afb487b9e9e4df241fc0c9087a0f24ad1883e90b70cec956831119c51cfe19d92ad0e7e1f961888d068e7f0f4408684b106764ab4366814505b21434343919b0dc210c44058691261e485c1b08311128a2e948738bb705f630ec0308fad0b42459c39f468786764ab41e1c3111a010dd61ba868710b654542238457083e130463a92ad063e1c1c5a386cd02d60f0c5128a2d06fe1f9242dcbd710b627141a481ab0e0e1b340868f1502421abc0c891130dea532488f8b47118a333242dd2ad069206ac18f83c3141e23849d7862d0e0e1b3435792710322444c37a84a92992168488f887b25ee202c90b885b0e3921ee43d8a2f199b41ec8fb46878d0e11fa63ac45123152f3e0978fa493c718e4a8646878d0e169a484c267162d1a1e2b5868690fb0c241888c748ad704ac7dd923a86eb15ac1ba89c50eaa21f2473c6af2a2d21f6956831f069206ac19e8a0d09564bdc402880b216e485c9f6830d024e21f4470c1211e2a044c4f4487da75e18b438386cd0d5e064437a94c90b42447c3db887d2bb2278a3dbc4310cdd0dd62b592ad063e0f0c1ba8755a30e44e21bac10d255a0f441a481ab1e2a048419e9271098a0dd47c4836316890f0e0b591d10eaa48ec18682fb0786303c1338bb08daf10c4336456b8ad6169c23f8687943a0c441e18d008ad70f442559159100a42dc2b585a786222d4a2b5ca1d08ff0c4450940cd8196033401342c7a16e1f6c50e8b71278e2d92141c28d123e0c341378c0c820f466c4049185100220148a387a10d8212f4197812f05da52cc36b926302a64cf416388e70d0e15ac083870505050a3667a8cf7051a052c48f85a708fe591426181a50f6e2e5c22388e10a2e14ea3dbd64512121edc9ae80e3091d1ede7e68cdb034a130c4708b7116f2145c93f87b696ef01f49cd447f851a169c48f814b2c8a130c0d2959b121249f40d288e1290a2e5c5e785d90cae11fc8304909834a36842de48e186222dda3dbd24316c9169e48f85a719e6205440887bb2a8a32122d3c5a7123e0a34679881510221eec3db8b4b175e065c17e920b23fe33ec18f8f028f6f0c24490892516963154166c19727561244410807d027a45443cf811b240a559401382cd0d47031402f45a7923e33cc40a88110f760c34606832724950a3667a8a0b19ee1edc48f88e10e221b0c25e82e5025e4a2419087b10f6a242485787a110024614163953f1ba60a3434385a70d451ede3db8a0a98e310a48d647b799ee247c47087b7190a4a3c66647b7923e31c44708c851a9e336caa08cfb05fe145c38391ef25a605b418f862d069a1ec43db90b7242e51fcadf8b649a9f247c63888e105fe145c2288d4f21164d54414849323860c7c1a687b1216e51fc5b285ab2061353e17f8b4b19f604ac4294c7198e233d267cc2e726b22052638ca0b19ee247c6388ccdaa8233ea638c91f0fd623843838cf30862219c8494c3d8a3a1b0c17685ab085246d41bf883b187a1f6ca66491f829632fa470ccf90296441a3e9d5bb26c23c9a36ad0d50fa5052e0a58abe85a71b54169484faa9a534a40ec07f2bcd1a662d690c68bc310c42168d5884a7180460a41b3823a41420d3c1a70365052e13b8cf50d32247c66d85110bc2052ca718cf3291a33ec48f8cdb0862066409c825319ee18dc25a86c129a6463c402831f0fb620740c945e1923e336c67c869902962384a488cfb0e02524467d89251242052c4278199123e336ca428b970bc1238667c8cf30862238467d863720822ffc67b48e199e6066409c9179067233dc0c984b529a620143ed881d816e032496a8ce68d3333d40a58c7129c61a6448f8cdb0a222d2c67984310a66201489f921519091a660a5869929c633d45a58cfb19e64aac40e8c848d33052c0d18cf5169633ec67c85270d3233cc26194851cbe4d4c1388cf709ce557c5d785d9179e56444708c848d33247c66d85fd0a22052c40e8c850d323ea467b8471199934a621184251b0d052e0a58abe88ff11fc32186371af930ce22b84251f1d11fe6bf8d8a84cb109423f414b84ca30cc28b891f19b60d2469494910342577489c92eb0bb612a420f8a0b19f633dc66686c1172e473c67385ab0dba25ec400923527a2052c8da4d2984ee30cc5058b4b0256099428b891f19b634a42a28ce69a5333d428b81a92bf2521493e8cf7199a12a42d58f9b105233ec360897a986733e46948c331a9e099448f8cdb0e0206849c48b97236e13b48ab85e1990a33342f08ce69a9f) (q (ReplayFast.packedGroup 6 0x451c3eb9217065218dc9c8830d0e5a21b443486c70d8a276426e86ff0e0a153c2668a0702f610c43db83df0b4234745e641af80b218140d8826305261c4428684b10f6641b440288070f2e451c84b8b1f06aa0ca431b93910e5a1b1c3628705035e30b23d9c4b105261814388850d065218dc83b89271256099c3d98bb084c7285408686af0a1a323c15d8d0320da201c84b8b1f06c20c3460b906d100e425c4a6814503221b443578529077e1de413184c509da13d427d8723254a41ca1dfc0b12775098e836880b242e20443dd8807212e33943bc8431098a409437c8bb90b420bec337834d0c720c7c67880c9032906c6149805903620efc50a41b18c0a1434437830d141a30ec4ec41af835e06c413147b385f61ecc1a65041a5862d3a802c30918bd3f9e6818a150ad62d5262bc30918ad3f8e5aa9075191d3d4e050836107b64eec66e4ec5925224b4ae848cf929a233a74fc6c90c6a501261dd06d10221eec402914713d21abc43688690e221b24192914324821cbc3828703139a18c4acb8105099930ce28c917297832fd408682e521f1015661d8054944b145474f42b5a4620ad22cdc4a70b3654f2437c3250ecf1ab417287668f174be433844cda0da201c84b84ab1046133492e461d822621ba302c0590c0a1e2c7e681a50622289409e959b22a64abc8f1810500c2341c6718bb70c3a3352512cbc118662d4c5db8a25191930ce1338fe497830d245e0471b827213249cd915b00e6057438d4bc1834a2f023bccce50be6335a080c13909921b443bc91532aa2367423481011fc51e2e3028e1306221e2c6838d0116a62c1e31b87d48f170d246668b07128a5742302c311142612c408686051c260c4402c84c10f162d4c195822d1fca0bec1338bb68f17341c5cb819f0c6e33bc8c986570f1630cc67146059c260c445098d070e7e1b440868d0120da1b84402880b0d22451c90b893f12861bdc2628cd508664f0c302473f8e7e284a709c0591c130c446874dd399ae4f0c6724c418dee428437d4479865611ec23c818302d24e423d9ce130f621ecc3828703228e425c61686c725ad04468d886c70d8a1fa408846ad89623d4a088c7051859016602c8fe11ba61ab40888059098604f422a8fcd2b3606946828ce1176a058c0b391e3020a0184669861d8b5e409a182c4c700fe1d3408e95e68223401430e8fe702d6016435686d919fe382467088051012204485b92350f76044495e81e919d904462558dd30d5a016449d893702d604f415f8293029214346828431064e07a4b05865127da3b1467680bd017204c4820810502221d343a08cd30f4e0d8c6208304a0834f0c9878cd306c2131c03f84432279401630e80591fce05ac7048805216e07a4676830d1a2a304a7f3cdd30d5a3f9c419c13d0db2532419d8d59032e064c41980c900960b327f3c05916a11ab6356861d1ba606946d0461d80b237fa307c61d0c1d3f96186831100993eb619092408d5b3eb435684ab0a1a14c440887bb00b2322c94482e31f77099c5da4fad80b233fa7d3c3632bc6334a356c0590d593e960cb8820901b0dfc210880c80f3047403c4dd380b2374c5084e0182ae43f26e9c0591c020c446858dd300b24e645a88691143a44947d94f2782d62d42700ce011ba6397e0cf838c9c0301647008a108d7b10a435e4e019c02374a726d0970be5380602c83111916342c172858924a137ee36c833b028a1ce427d887a9ba7374c02c8a109ba7374c02c8a1100b237ec9478dff8622342a6fdc059179f2f3c6454dd380b2361e5a8856b19fd152606485489aff14349039129163d35f606494c122e9356636c833b1bfd2f3e5e78cfe9a9f05140c9460da57618348e946ad861a304a347c30d08fe55244ec45bf86122cca02cc6ad00b2055c9d6864b00960c2466688f122be448a2dbc6f50b6e16fc88e91770d1d2f5e31d92a68d5b01642ae93af0d5e448a2aec26f14a90eb6366814506760b647a691e50c96012a15dc1bb0022008c0da8075823e0aea02cc07500b21ab212ac5570ab9016602c83490d9a132437d8577034a534412a84eb223e1bb4957833c80b31324366852702720164247915509ce129c1d691bc8fcb45dc9d646ad8d5a1f94470c30918b11f9603a8dd70fc9216e3488f388d5b01d41a4885b17ae238466684c9255a4ebcad0833d24d63ce42c686910d5a208c37693dc91c312ac2868531100a42dc26486cd1bae238409e830d06223d9c49f8b53128605ac3288183017202f40988759020a454c3dfc0f102c91d66255850d0a62202c90b8807212e1ddc411925d200a1a442b880330df21d042d087590f7e0294838939491c3380418888e097af2cbc4678157199a132491e86ad17ad33361a483090c91233e0cb8789099248049cd85530ab606dc0da86ed03ea233a42dc0750d9a216a61dc4f503192f5e3c484c90d9a1bec6ce93b0945f13b40c64a2d81ea0fe242dc3090622216a512c2e30df923865a994571919216e62b8f2d1a0120fe08994ac8ff70c244f447c785ca3de239fcd01179e32321bacccb19fa332c6678ccb085233a203ac37500ea475c0cf94ff098231d439f478b99de3354afd8ce28e7f1b342608dfb1f120c445d2455d8aba195203ac37500ea1cfc50784ab0a1a14c4405921706220c341848a1313d227649d794e90c5a) (ReplayFast.packedGroup 6 0x4447f280bb1422427c17d8fba80b3044405d8059025a06940ae91e11bfd0576261899116a224e4900412d8222032c05d80591bfe28445a88517033e2e5c949941119da195c6828cd30c8610a41ee8f8f08a23382094c1a5027245445cb804b23b6009c08e919c822302ec7f080bb061a304c088826f0251044614980cb0622044405d8dff061a304c49d8937065205dc096815d028a0ad405d830d04de304a15ac937127641b440387d7100a451c149850d1a0a18dc96b872d0d7e1b1c36284dd0dfe1c1426694a902f63384218874327aa0f7c67685f706c61c8466981af89ce2b52096c329017624dc49d906d100e425c3bb88050956147c286845f1f66284434895f7163e02841b093bb19c20f4c27187050e0630b43638641025904a605d80cb0222361c508812920da201485b8b5127da049c3ea850d1e4e449c38187050dfe13741868c13126e24ec6ff88070fae0c441498d05295218c467084cd086204140bd83df06c61d3466941ad8d220616276919082bb0444065906d100a451c25580bb179e322c50886c9064a546c3978b510c5a05742d291df19d9057605d80cb02222f3c50884ab1916546c5a8813920da20148a391430e061c1437f84dd064a1b24397830d182624dc49d815d10221eec40387d706220a4c2868d05295249043188ce1176a1334218810502f63e9c1ef415da0da20443dd8805228e0c4405d8a55196e46847d68d9304d22fb2099c2b5056d04a61958b50822302ec67f40cb80b2343405dc11102521d5c0ae81850252032c088850d0b7e05ac1958ccd18ae1f548369127280e20144038703216e120c84b93ed026604c418488f311de310c3688f3922961a44627846d1d0e0d9c1b0836518a202ec5d08c5282bb04a40888757025204440ae86d11e5a15720aec0cb022201641a481ad08f206bc0ae92cb07ae323223cc1ad019601649658111279206bc64693c907af05aca038d00835f061492d8851190d06b6065805925960d241a0811106222d4c59e93c9162e0b8c816418580b240140888e1302fb0d249e4815daa920c341db41298222032c02c815d07ae05f47aa812912c60612094c10d1eaa340c0d781290da2452c6e9417d938a0d247aa81ab1ed24f247bc82fb162d05760ae8e1308fe0cac4b1908506223e546468f490785058e2cd82d682bb169c065c05902fa032c0d68349032e04e42648163273605740398123004a040438d41ad899249c409c8349032e4e6c19f80db0325032e0888f5f02fa0164065887d035a12ac41f961d100a451c23c95190c7911e641f84788c7b310c47888f50201032e065817c82ef41b440291470a1a13840bb872d0e5618f432086c50999032e26483110d1d015609c85290196033402a80268d1f25144a092008c0b13d40ca456b8642323a23cc31118f505f60888f5f02f90d561888c8c82fb04440be835507af0c2434789e886ab0d24086818522661a449b5830d1c360eda0d8c2fb241504a60d78129200906be1868bc12a9240120c2cc572a9241da0bec47f02220f0c8368807212e14343708b1f0d220d84188873f0da24a6c5d28c2f14a904463028755022223840d78605022205f40d8818500b2044468484ab0a1a41020d8c1af022214a40d88c8904234bd47028100836306bc0c2811120da20443dd83091f5a06c43c48b90836304440d78931126a57420d7c05902220614684906d10221eec194830d141e30441a682fb04ce2eca0c2c11119f905f670b8c8882230164088817d035e061431b8c570faa16fa0c2c7b320da201485b81b1030a044c42d8822830b41b440290b7036204f436884c91206241459d816b064e06149f6830d017202f40988759020a1efc0b141b18612312c83a8b3a835f05f40888059200a315c8368805061223d48a388f12342310c080c1390a5213240cb950b020205c4a2f417d8222181438880590a1a0d2414986af02fa41b44029147035e0d0c10883290c6e4e448d087d50e5a1afc36386c5167a230c45f870503621332108d06d06920d0c40290b709922d544a589471fc605ac193818527da1b4409e830d017202f40988211020a1d620d8c13d020a08420d7c17d20da20148a381110c0a06bc9c886bf1e5906be0888059119d05f630286af022201641a481af1a060d0c31b8b4d02d611e4b2190770eea1fa441281b1020a05f20d8d0770d5e565c0d88c870da204f4108417d8a1a05f492e8f5306c219b41df83d719b906c631b86c92342501442f8b1d0f763eb20d7cec5022301640d78797022206c483688110f760d541948637069a1f5472089c286ab0c244f741118f2e06bc302871100b2143408687fb022241b42b58805100e451c84b8b1f06aa0ca431b93910e5a0c2436386c50e0a22f4266411180b21fec258850d0c6e0c2447d88f7167204ac491964302211fee3d9856b06122cea3d9c30918ed1e5e02c87b30f2e28523d9c293035e181438880590a1a04347f387b320da15ac4029147118622fc194863727221cb436386c50e0a13323d9c059035e1ecc7f342638b360b520d7c1af0ff601640d790050c0a1c4428684b118ae41b44028807228e425c58f8355065218dc9c8872d06121b1c362870511de30b20d8c30913d906be30280590362098c0d787978362181435782930e2214344f886d1141a41b440288071016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec223fc47d1c02077a23ec08d190e02ec02c82e707bb065c7bc41df811a340a05dc30d13b201641ee86c108fa02ec38281df100911f605d8a0f0e0a20443dd805907ba0ca48ff826913990f761ee808d069206ac02c847d13890f7623f8a15251e02ec38288110f760164aa289f0877f05fc24540bb941a023602c808307ba0a0c0468fe5077e01641ee80bb29ea0d24b228267139902ee7f28059077e020c1a483dd0176145cb2282830eda1c1c9cc92d329521a445029601140d1db602c834907ba591450a43bf9fca020c02c834907ba591414183bf065621a442d43bf810601641ee80bb050621b408682ff025621540948d7f0eda1a447f28361212e4e641df87bf0ef121b67f2805906920f74b22885b84de283a3fdc9f506c627da3e3c50d0a22336a299c2fd246d0f761ee80590ff6216c29984c30176145c9218fcd034a14ec2238b450f8e2d1a299c3dd0ff6016429982ff138914ce42d853307b9216e1ee87fb169e11541ee87fb169e02ec1ee87fb01060a0c4e281290d22386c7f247fb8176488c3fd48298b6242c23fdc0590ff6550441480bb0a2e504450247fb90521fec05d85172822334241ad09706c21ca23d9c4290f6520a602c88292a8220a402c82ff033e2e5c3fd872719d6195c3218f7490532e5c02c882918e22822414c7fb141d1ece2d587b28ff74a4c05d43dd8176145ca6880590ff60f7441a8b4f0176145c96980831052271417f90310b562d1241acb5507bb02ec1ee870721fa01640cf877b1ef10f760cf8b970176145ca0880830ff60a3402c8d09142a335c67882ff07ba10a467284511edd1fee05d85170ff656f47f247fb81764a4c5aa477b85ce1dea2f0cab12b2d04a6286883500b102ee02c8083069204a405d8311065659144368282817717840d28311025201643fd94d12b9e521405d841f16d246b45bd40bb89da06947e684c3061204e45cb8f81031a012c05b885b18ba4f646ce920100c225e44c189890176263a42dc1290e4e0d2419f45e1862217843fdc31116a604a419480590d822e5c67785a510be09d43dd91ff176d1786094805908fe5504683412980b21fec09483492c8904a63fd84550b4e1fec18883090bc2490c94684ed172a250462e811b025117865cb87fb1f9a0c442f080588ff71fec188885b064e21b650988699d36016242dce0910b60c4472f8b5290b70c445a9819f0622016442d963513fd216eb1b805890ab0164257810d2c25214622b83b290835144644483f879a031a41ac10d05fe44ac24493788ff7020c14147eb945e45523e3d27f16911efe9438d088b2316443c047b38c6a19bc41287db228e2dfa3cbd0d72985128605584a08eeb065c5bb475986763c0a21ac349139500be01784348e9f09dc9244743a3f6016239fc3db13a91ca62868b1e8e37052c5684705902a0162041c6df01051b5e32386450c96012c2b3421d8c96087427b913b033a2152362d3af0c8a191c9cf804b2231097612e828a8d431c1ca1d425b88a2096a347c22711d9139625e84e4836f06dc350463d906a1c722f0cd0719de338c3a78cd48b8b16b414e45bd8652343a2c8c7e108f1157650e8b528a67541c02cc059010633da250c453218111e61e0855c87af04e40cb91511f210b1eaa78681130d05f61ae835f0b2104462cc8d588107016404181111eaa16f20bbc4c124b213ac9d684c10cf64ee2088c08300b205dc08891cb07ad044604181770ee60164088808302ee33d40be9515088e0b1c6428cfb1d3e339a163c8e707ad05f62608c7519b65454223851725a62d045b989c916ca2dc409784bb02fa2de4364897a82fb2d9425d93af11ce18b459b9221278d020e1848177010601640be8c54810705dc088805901060f5a15dd56d2b81020e67980831c2e0aec5a58cfb12c6282a15dc1910a0e1abc1a493af0e0e375c91e862d0dea12a426280ff0576447c2f0852f100a0c3416384790aa21714aec83b6858f03fc02595d9058e277a23cc925184d020e31e8cf30a0e03fc041847902d647e442084a119123eb45f0447996822dcc5bc8b1b08620c946399240810733cc31e80ff0a0e11e48fc923b0d1e12846448d8b23e6107c69480830bc112868fc850701fe10c42998805216e451c83a93ed19621224250468f948628f44fc843123e511e607f850716822dcc23c8b788c7b0d246eb81ab255a0c7c679850701fe18f4347816b0a0e48ec42089f92482274a347cb4116e62c6c4e484312482453c95a463d81fe4ab418f8dd70a0e1abcaf4923d0bc212a42978805216e18f45a087c7139118f6785907513f118c6025844921ad15762109330890718e4b1343df8706291a088c05907be044402c8482899b0b948d0910b2511120e2418c85099a2484492810114151336679919b10221eec1868c0d04ce06c45d7448389060c2449089251416574462a44839ff633ca23cc43119411026684863919e10446088805907bf475c2de415d808e0ef2088c11100b233ea088c11100b205dc0ae817d07af0c2462a415da55a0cec66d8c8519e60f5c3c481970d4a05747a843d79416218467a43d3884a33a215ac417009505de02c85bc82bb07745d7412d8bfa1b5a088c72907a201643f540cb892a063205dc4ad0842102202cc05901763f8202cc1110176016426181a524fa37fa02cc0cb00b2) (ReplayFast.packedGroup 6 0x2ba42108afc8cb7298452f836314c919461b18ab88bc3145c96945bf962218e457e45bd95ea0d8c57445a78fb60df493345a596b217f45b045338a662a4c5788603161d14ce299804d0c022bca299c5ff27e9094e2998d9104a635c2299c533187217f461145798af23a52041c083170115e6750846b1d5515ae58c82eb167d101e1e08635084a101a2aeccbf198a1a5c66344078a3e1fe43ee88572ab2101a299c5ff0c0635ba26bcf4303a2010c0af448b8d9e58e223fc3330cb63fba23ec47d1492180c518447d8bfe180451943c38d3e290452643b7923a17ca198c3311a210e6600c8cbc86ab335c68491e719c90c4631b86431a590c3642c918d10550b6621484bb0d920b62184c019197d0c168c2941c85b318d41bf91c685af507463e42cd8d8218d4166837f09ad0b36360851f0b561b741bf92c085630064663418f80323132080d2f50201062e00c8cc88253006466041118d8601640a540bb8032330a046c0191405020e5c18b7d16de479c5b5405985c24d4200cc08300b20d24046801902920efa041c08301760c34591408382220c3409487051012461405d808317ea4a3c05d8a548107006404186ad050504a6186812882db1b6c5dd41298176006402c82ff0af2305a088c0bb011a41da05dc08d003205241a480bb035658d402c40bb8316016405d811102da06140a2801905fe1d0c18f8f4f031d044604180bb011a0b347a681450676062c1588019050604a434881110ee221ea088c92d028a0cec36c82d90322044483942cd80b20234137801905fe33f4a838d028563062c05d928f0ad64014194805900320bfc3a1418b86220f0c3828805216e062c2ae80188317062c6fd80ba83170f0c188805900320bfc2de874282db006404186910dc20a0a05dc16d03160ac400c805901060b3405d8c89050604344e0826717310b360468c870032020c190876705050ac600c80831c361a4409482828457071c2f0418b861215ac3bc8c4282db0d5466683c301771c14404801900b20c844be40798d860b9c3774019803205ac0c5816d0e0a20443dd8809246a201c84b8805216e016405d808306920c9c0f4830d030619440938487016e0ac416682d707320644146830500ae0edc36c94c92c16302c46c807d01ee03ac1158c09272e01e460343b78e0a01641868805228e3044aa38c1687330c34757830584ce0b3216bc2cd003205b43828805216e0c3483a839880f3131c1c180792a6508ae28c8437079208ac61980c7008a4ea2166c2b1003205b43828805216e0c9c0b58183090e049c40887bb00b20c345e181e90316202491a8807212e02ec0418b85059a0a345e18bad2c1634545d59397060a2ea2166c16d00b21c1440887bb17860c445db42b184ea00640b6870510221eec02c830d178609bc5c2401983164dec0b687051016485c40887bb100e425c402914700b2006405d8083059a23144608b4f2a8e55145aa8b3d027a1b641db831f0e7a442416b862d050a166493c8b45098e11f486495e500f2009c1468105056258ac6228f6716921c1c133842b130a2c8c5ce8b4688fb16643168b4f162e166ca7382fd0b5a415424b847f1c510ede00c816d0e0a20443dd8059061a47fc4848b22859b09d40c5816d0e0a20443dd8059003223144608b1705fa47fc905831f0b4e1a845aa418b8612062c133830d17e1062e0b680190b7e016438288110f760c245e18b8882db023483b826706920c3416683b702da062c02c808d176253d41378cfc859b05b40c5831100b202345f38a5529ea09bc6c841dfa44a20da0b6c08d02da099c83b416d83be062c0b5808d00b211f41e187070ad606441938929176233cc257853319fa0b340b643c3811a0f0a23ec1df031605ac18483110032023402c83492bde11f424585a50c7650e419e89290e75169604680592bde0c9c0b58083051a12bc2d286fd173d1696299884089173124a288b8e88fb2f9ca288cb2859b50e436b422b8a3210f494f8b8b25e1062e0468b4d003302ec0c5801900b215e417382fd04561c1440291470d820ca418685a527224024316847d059a2fd446b848a859b0164115857905ce0ca43828805228e1b042d2939105fa4024316847d061a20a41348931126a0b32414cbf5173209a4644457986521d0a245c8d9059911f65d691df176508ae3828805228e01643608309065216949c890090c5a31648ef8c5280330c340c58727017602342b5822b06521efc24581970272454423e857900320b323dfc04b0192132c4d0448b80b202342458059011a36746ab8bb11052333a115c3490e4e0cfc046856b0272065c8a88193295e0314064804b0af20d24393833f0272065c0c99225011a0164af78c8704562ec22bcc79f004e099c46f456b811a315a23ec11b050a4b7a0c5c30d03150f762d88d5a831711f42b580bb03161c1440887bb00b20f74133954517e90f762bc87070e0a20244008059096a0d241db83dd0ef22e64644896710ce1a44218854f19011de667c805887bb386c34895c717320bf41ee457980b2020c0cb85791042041413a828d1ef22a541738c8c8af31c1440887bb062232347d68bb68ad7016405d856b200a065c7bc82fd129225341668bb88ad70d2419f856b032e3dfa23fc41f0af2433a23ec0bb08fa11fc41981de8edb003441f448b85fa)) (q (ReplayFast.packedGroup 6 0x78c00c8107233620143d08a7327921abc38e8ba7122e244c66488cd18fa3e3446f4245803232449bf8d2283c700640838cc3048a041c50881e3233620248c28019198a31f49bf828c83c709145398a1115f6466c405921714621c1c1698019020e30140a286d91e9a3564a64862d03c61daa57dc6910dc20a323b5c917130a1dac543c431197528c600c81071986041c00c8c05011a466c4038777100a451c1228a7305a6245c4898cc519921b0457d863725ae05149a3831f09c21bfc0b6828d0dc257dc34880a3130a32ea122c2d30032041c6028a11146229cc35782450032466c402914719862bec66442458e0e4ebc38f82450de929ce00c8107147a3012518ca11020e28c435790e716420064661919b1016485c4049185100e425c4029147096e00646648cb9197e18dc219810d0e521dac33786ff073e4c72518ca11020e28c251ec0190632331a518c0192c8228f434886f50b4228c2508c10701191dae5ce866d0ed632ea169c10704f10a1e14382d2820f09dc08349d58d22041415e4107820e257e0ce8a868b8310942e0456b962a15aa188c65d0621249e256922e91b300644ea416588420592418c2ed124d1e7617d879c8d5b1ab446c47f58296257a3afcb8504e6301209bd11b026d056e01b815a8e5729cca7944d9846620c21f4c3e92741075e14981d6823b006408e4357a33620248c292351002201c84b8805096e146c21985ab236a4f043fa42e994223432083c2e90ebe2c6c0ce88e3274a3224684919b10121b2428d812f096e20148a3832f0e5613643fb8357125e041c6824b1b8ebe283a42ac25d108d1d7e58e8507033a4e943af8815100a202442a8b1a8ebf0ba458e88e3233620143af8d0c963b0ba450a88e3033a4e94283839096374614647937f029528466479305177121568a386c125ae11d413890a51d6255dc05b914117591d7e8a391a119163ac4abb80b7228233b21c8c3910c6e28444f884b5065e463c21584310866282450391af14090ba6174819d274a09ac13885a317e91a3e2e7885485d309c42e5819d0ebe0c645098bb705d21a3a3afc3191919172e0ce93a480770f2421e94b10ebe05cc0b8803b004d11e625584b7136d01ee263807a84bf11e412f85ca963317249344b0f961e10cc65c47f588be043439487f507260542587c42b086232f48d78cba95f7468463e45098e0e1422330c32b0cc10b3e0cc82ce95ab3bfc5634ad1914a00644b04aad992e00645564ab394da00645b14a999226245cae84a97985e32ea533cb5f0032299a330c7b10cc242dc8a384d309a243ea549d0eb20d902ee05d8ac294d745443df91da859f0cd40d982ce94cb0c0490742078b5e018c1034a5f89562afa2dbc6d90b6e444ca644a5580c610cc2d791a29487400c7618da4948331f45d38ed9197d21de215863910ed28f63708a37863234da518ccc7198632e428285ff2a1d28762d0950e941b00645604a0b820a20845d34119805a04624ffc2eb206127f60d1955e93f3032434384a3032527d60018f9e80b31b0c02c4509951e4b6a17cc54b28d505961b1850905f104764fe82e305ce29fa03dc13d023a01ec0b2413b825e1b0c09d46cfabea0d4c06e86ce93df18dc83249ed88ae573a4efc2e92b6527564ea89ab05b626b21d2c2fb00c60e924ebce3f1c960f6c6e846d5a7c645c437a43a589761b541d249d585ca0bc454c49d38e022b1a4e5c6830de9102e00c810d0815272600c8cba85f30dfc877422d897a042c17c822c93870a0c55f498f95f60064697498996c2006453544098c6e10224c3c4c10df5260e00c8c7c92fb18b461e497b80322ae24bcc019158d143e285850e92cf16848a64963896204340a8495392a6006444d495f96ba0064532494d96ae006452f494998c60b7c648494598da3274510493b89864f6249bc8250cd11e760a4879d05d2326a49ac9c700ae287a498c16b16850c4618889d6925718e461e49298146109482980ef1dd9249e361929092430064562491d8032296a484d60b221a2f12482c01915910336066818c9207190c51b470580321c1247dc019153523be00c8aba8337066c477450f8a1e336a47bc019154523d600c89ae91e71e744e748ef89864e6a476c2830e35238609584b72641237e0c88c1a848717a41218581217d235e46b88a291b3354c6ad8d6f08423602356cd450d59235e00c895e827f04fc8be42b586ba0d7c15a48cf8a322a5c61f48c38d4e18f2306c57d1ee5017630d860c80b753cc2c98e1d00ba016a45fc227044121d62598874917b1c1ca54458b8072162a43ec4ed22d521ee366886f84d65632433d0bb0cae43fc9a088668e9713ac3a5486d89d64d9a205c40b13d521a627693ca80b7016c87845ed8b1a195c3298ebf0bda4ce486848678b2e105a145ccdf0515216e1a78a8a90ab46f49ed484183ce07942a5800b03a920fe38488bb1b6d20de54081dd1565029e1ed80a6802b005400680848b2b16342ca86fa843f089c10f4147828e0b52414c4910926167c9ff47f99a4234d468b93c31a751b3e0cd86ce8fd74e841de47799d86534a3b3c58104924cea1b4c23d2681029e01980a706d11d0e55b8ac9064a2a8a37ec6fd156d1cee55b870586522b2237ec32115451b6e28b95688b7f18dc2df46cf82721faa356cd471aa210bc6b4469f95ea) (q (ReplayFast.packedGroup 6 0x8646ce85d9029e05b418f81e70017002c0918017036d002e00581b783ca07d20b6c1390332057c31b916d1b3a17640c981b70192195c0b681fb1731079e5da836b175104ce01e8199027209ec0d98d9d04d604cc06d80f501ce063427684f902e22774063959314d504ce01e819904d609c40d987bf029e04cc0da8841057104ce01e819902be04140d987bf029604cc15c81bb1f5e0ada099c03d0332057c08d813902ce12441388d9d029612ac0a785071bb2079491281e7172a155c27c8291083a04cc84b8807199614ba13dc27b0432053c01e82d300fa09ac17a83190626317217acc150b460c5c62142d78b9a3c52169c03d029e06646ce815f04d60b5c00b86b722da04141388ca505a50b5e35b916d020a048c005804305a73f7c13885d903ca07d45c6427b807a053c10c827a859f395c76b82031dd509ee0cc8139051e09c43df81b304d609ec15c80db22fa29aa15cd201092204e48a8815f0d46465a147c1bb0aa606d42b286b5056d09ee42081e70aae3c1c66f4219807a086447182b8843300f40a7850704f60a3c10c814a84f700f41a98199027209ec0c6817114d60c5c4a0427b84f600f215cc13922420d4c01b819901b606340b88122851f0d4c0cc813904f606340b888f114d509ee06d8352845749bca7486af0d961d9c66f42198956066409c91fd22420d4c01b852b1b3a29ac47181bb0aa6156c0da85610aca0de40998cdf0ca6425c4039003083e036c0c684ed09f2106435683f70e660fd20f1c1131b62208a0a7c03d03320cd4167814e8217466c403909723d6316a01ec22b021600f400c81e3007a02320f6c5fd18d9042e15c803d807a042c19c909903da08ac13d948d043109ee01e810b03da523462e83392336201c84b909918b647ac0a541ed833a042c19c822b03da00f484c94af291a0a240a581210d6e044c1e18f211e4a3c7c16089f0845700f4700810b821609ec01e8019031e02340f1c4b7233620241828c7c82170a3c13d81e30032062c16983c50216141c00c86d104564dac94d8ba719720bd4031914884570064348822a85a709ec15cc03d031d0a3e00c8a0304f709dc0f1c28f096e09ec01e919b1012461415c81e3003231aca0e8c8883c70ae4147827b007a466c4049185096e006416b81e2857309ec00c8cc304f60064664803d04f60a3c15c8019189a0b4c1e2ccc51b8232fa169c019161e466c4059217100a451c3ed82d3197a0c4c6028d15197632fc085919b100e425c28380190e5239042f98361229232e4030839188860f7a169c637028a141c3ad80b705a60c7c52281950bee2772169cfc925ad0ae68cd8807212e0064626884b198d0a3e00c8a0304f700f42e5827b096e466c4049185051e3224a0e8c58851f09ec01e85cb033a078c0858ffe84f709ec507428b886616aca16427b942a172c283839104f603242e587bf033a141c43589f1234221748b7852d140a110c262931b22ea3114ae085ed226e13e403b94be84f7172c32b86370a0e28244f8842b03821b2482c8a072c2a11345024219a33620248c284b7283a322cab98c8c83c7466c402914703c6310a0f6c03d13d1078e8d08c5e82db18dc197828f2045053e13887e2820f00645d3403d83c6041c00c803d029e280c63e8cc5096e466c36182ed2966201440494a30d221e844009185020a498c15c827b212a552a0a7c219020e07b400c8a03007a33140a281e31992053c0b6422b8dc232fa0a7c6c12336201c84b88090a0e006465f810d0e520d8446f8cb904ea2e9c180814f0b4249320b6c019198a3324360919b100a451c48989170322141c6618afb25ae10ec38e831f174e05b48394219a51e07b601e8a112336201c84b81070032331c66291eb050500f60f1810703da00f4508801918fa5524661919b100a451c35791a119921c1c2a794e9197e17dc086919b1016485c3578019275e18b4295923d0dea13142d087f910ca199a01ec1ed0d5e078caa48107003205143688b212992330c5018cc9197e466c370810d100e20244059097246a461490b86370e520d8410c8ba72b2e439c115803d19724eec122d3c31975086648b86af14aa32e4262914d0b42170c2dc866f24f6261454341ed83c6041c50881ed043200641348a408433041c00c8cbf142207b408380190da2466c4039097096e078c28386e1021a49743488361253632e49e18a9683db28440838019048a330c663810703c60b4c00c8c7d025e466c4059217101246144039097096e141c5208cbf038e1b8408681330d221c540a8828b2bd20af4030855719721eb421981ed04310b4e00c8c7d233620148a391a1199109160838019198e28440838019198632fc37087150dc2041c00c919b1016485c4049185246a078c587954b0d22295465c8671098a259a0f1ca11233620248c28807212e0f1416981e30032041c539928f08de0a0c122810d0e524f0c1b08a3114810f1608381e305a6023431d876b0612006437083c514811dae19d8957254d0b4e53982d31422078c08380190ed6332466282830d82466c40390970a0e0064086872906c2237c518d4711971237eb0a93c3197a2e8465d476b9422466c404880105a612dc0f18019020e141c6648cc5174e1b04180876f0dde32e42d08283029f0c044049185100e425c0868729029e0d84a3742d39422) (ReplayFast.packedGroup 6 0x4441a88d0702a30c641624131829604c418c8ad5142632349088271176d04c60b5814b0262501c18f868c826309ac5fa4111866e56241a884eb09ee1c3c135887b058a03dc0758f4706320fecaae843119c504260a5806520da20248c28067138a04340848b51152a054c5a992ab1679042603280bd036d03f62d689fe817b1b349d7926924de163445d84c51ca1019e0a5811102e2019c05c8a931a1a2aac62f40b99a0a2aac62c406782e204440a585070526079c0338d09128e252c05c838f009228547d4827105d101268368809230a201c84b8777100a42dc0b584ab021a1b8409593272bee1ca40a989c1009102e6684814b20da202491a8807212e20143ed8cd70866021c50a81a3076e339405c86bd19e102e60d187cc810f16ac37083570dc64932033c14b022205c40f384ab2a3607d4644806719a23ea49948a0e80cf12ac497893320da201c84b8805216e05ac2838333072a449c85393ed017a02e42ef87030c8204c4033869b06ca11b2033c749021250fa024c69302a20124043806700661d4c3cc874104fe03f20fac14b152605c20f3d06d100a343464c8d0482e304440a580650a0e2d3c5a88b550d8205c4599869d00b20a04aab8b3d138a062e7d48b4482e301945a888c511822d3c0a584ab0a0e05c40d181b303ce0db47d4944102362cf4013954d0315079e0d981a316a21b0446288c1169e2d142969557100a201c40486970fb6451c84b923516a62fcc1db8b49168e146421e83c92962031c64a811b01ce057a0b8c6c100ca141c4e2847504e22c5a088c14b022205c40f381f518be068c7208f7883eb052c255951b03461e1c7bc8e411885079e0b8811102960194599811303461e1c34488231ef20a5c7b541718222052c09081e502e241b44049185142a18740f38c5e82e301948368805265205c20f3ce4110fd079603289c5166604347208f228223052c08881a303ca49a43578f2d04d61e1c45d816d0d9621520f2c06503ca2d546878d0902d641b440290b703ce46fc64741e78346132428393151f52454c5dc8cd7020a16bc41187152a1d07960e0906d100a326446d8d06838301940dbcb53063209ac591418b8a5e14b42158b45188a2d22088c06512ae044493486af1176062c5aa8a1524760c7c2d9826b108e06b6461825c8317052c032906d1016485c40286af186253a42fb92690b42255c0b881ad169e23140c581b71302146421e84910e3e20fc20a41b7968e10c43fe41ad80ca48ec18f85b30ea1062e5a78b49085646ea0b8ca0f19322712088c06502222d4c50993291a1d044613581110632305a088c14b00ca41b44029147063230448bd8b2280cb05c40328019007a002c0888cc908de32fc65d81971b3a32e460e947a80cb002c03280190aba331c65f8111199233140b8803d0a0e065c1368cbd0f92065c6ce8833197231f421386c328a6367c1758a0a82e304cc00580191986141c032800b0032331425a8b0f0a5e202c90b88091002201c84b803d032e245c4898cbf243631346ce8833197231f465585ab0d862e9c373877510421e7c348855d0922041408d93c303ce32ec3b886870bee32f431c8958826704440c54101a21e1eac2384065826600f426481110272002c29480191226245c65f8cc9032e04043c486cd275e1e3463e8ba703ca18b40ee8cc3161e05c40328cbd1fe63854801844d094e20142d38cba82e300640058111199200f43c48ba71226079466193af0c5a141c0a78cb8826700f40058019198e2a643e441258ab2157c32990d68223002c00c89130e4e06b4088800b0032331465f8c4d0d82044c9a8931105ee2c3c5d382751985044601e84c9035a06dc00581390a0e006448b8cbf189a065c0888113026631f427684f509f605c41eb812329ba0494032803b048a32e2092c4f9197a049465c95a7038232ea092d3c31eae32ec40281250fb6451c1e38cc283cf04e40cb890c835b079c0db800b007a04e42838019122e32fc0cb8d9d197207ec064818d09da13d427d803b197606b414f41b7801607d400c87bf199206dc6ce803c836f0844005803d027200642ae8cbf1972065c064829f031a32ec27684f5036d084600c8507001607ee6628cb92c3e32f20fac1e7001600643e48cc68317002c0c541e7807a13243df920083cb1324362923c8213042484741b789f600ea0c2d3e11e9905b60dd923e829f14b421985af25f504ce0cb90dc80cb032403241118a520842005c277007a002c19c9179291a141c0a781850d8605b408888f1033204e40c980c9026631746298c59029610ac6cf8697020a443c9468c4e830b00f40cc813900160ce40c980c922f2523449c8d0519da04cc2158c5b02962dd4421414f807a066409c800b0672064c0649179029e32246458907190604cc2158c430296044c988416d851e04ce0cc8139032606cc2a4400b84ee002a00bcf791ed60b0c7a8400b826608640a7803d0332005c644800b104204140a58c5921c23412005c14f002e322401e81330432066409c8bb300165384135809b0b46036c0c6817103ba29ac75e82eb1339002e135801700162eca00bc27104d600f4099827b0432066409c801701b606340b8818513ba29ac2be85650d71005e00b8bb9001704cc01e819902be32940a782191b3a17640054017807a0664099815f194a)))) (q (q (ReplayFast.packedGroup 6 0x1efc2c388828b47006431d88b48b0f12dc1958783093e2174396862d21ae05f420f80b71c6611ca2abc8730032218a2a4c39b1d091276135849c8a2709ac026801b004a008400995030006157c2a8863b0c463e7a24ec55f004208840de424d997e32e41b18cba837b09340de804c856f0adc1938da8856f2d541948b4281f703ec83641a785f612ac280853110221eec8e44111893a319a026c1a7181e01345448019180a04442a4855708be4224856938525d212b427682b7266e111c2898587164e3094610936f0d9e455c1bf8c2913b62fe438094748b0f51ec8444513951200642ab9089071e04449c286d4856f2a2400c855721120e3c602811125d24e142a486d5266e111c1388b851f120d8c6128c210b5e4b320d3ca890032012460241119512044400c8c050092303a088ca890032304c2a485570222069c0268bf52a22422428982b7020a03d40af42b78d861a5ca39809705d61d7c2d58c10834f2fd42a4804d034e50a441e41a7809a152434b906f13b104465448587022200642ab8c05274a2c8a088c587151200642ab8a8902fe161c0268019180a557c844838f1826152460b86c1022205240d341118d2e117c25c85210a262764088812b021a48b43f492d1012d069e2a48a8900323014aaf804d1e5227647e68d6b034e0ada19ac145066a064a2c3ca89003230140c58c0e8adf212492045658d221c543c545618a0a50d22abd3bf180905a664981690e6115260a58c0500322a42287c50f1fba08c47dc450f845208dc80e448b827a1d32083c10714e111d668f801915dd10ee00c8aea87f72484662435792ca0064453433180320194660430d86260c1c55b425d81560f346c4418b84e2172c0c592ab009209dc12e81a30f0e062c13b8fa900924aac5628ac315920d5c198425d95862b2452d8d19135d062e0c5825c850b000c789418b8316012432c418b8b9609dc0c5814b00920a14186906d158a202434b8801135e2b0c9fc83c384e229c2186c71104d60cdc024951f220a557c93a84eb09ee1c3c07580f71e8e55743a582e8850b27f40c5c2770e220a1413b8fa90346052c2558049061a0d4418f827107862e1c0c58ac8861b068c7d4813d21060c348ad43df8e021fc42ff8ac287af0d5c56443c7862a2a6a1e2d6511d310f0e2828a7f15ca2c342ff909084733d147cf82391d590ede25b84b313650de625d89de86d739343be4365935e344c55143578666296a1aac6370866463a198cab914e210cc34c4263a1c2098c988428580920a12186c6d1027a122c5428f38860b12dca6542f594ee10c453e42e9958610c455d42d3a12e1ddcafb907d0e510b160b5938728fd0aee21785af0b0d0a161428505158d0a164d78a5b096e14c440282bb1591098e6448433154d05062348141050a098a15dcc991585079e0f3947e85730aec025844321ad054e2ed84e902a50ade08293bd06a9029e2b780a6854f22d4024899a852f49eca62400b996a002c55a429189a20cc2140c4bd14c909ee2d78d6284db426c4ea93c283fb3fac73981fd1f5509861ea94b484bb0124563424595460bb456242198b764202108ce4f1c7e11ac6f641f183e207dc0fe8ff70ba63eaa0f8ce731d2207c42e98e6e83f707c473741f59fb240c40fe8e9083cf04ac3bf918512c5079617581dd23420cbc45c921d10b106de0b581b683c71b042868697244e025a0e0ca83150229dc53e850f0d2e17f4a5a41b78d861e8a0c5c6c10d2e51549814171821e45220a9c457054e4f5a0a8c0491a0104de551832f159104c6778817b1e5d044e20b8419071243fa085cec30259042609a830d234d0406ac88f4a817b2f940248a7e817312dc095929d2975021e1fa822307ed019e2188c4725b101663618344809309dc033814b009202f4043805902d602e40808001063e501c6218aab1915040605c814b009202f4033808700b241b440290b702d6042418b87ae8173052c05e804900ce021c05c92ab0d6e04247d481a3062e316c6278697152a16ac0828f992262176202cc065169e2ccc5a8811300b24c4459e84330315021e03281012556000418f8087166627144fd8b5082030404084c1e318b9040618b810b13d102f6033804902ae052c84c9589063e02f46ea8a8d2856447c34881a30dda47c40af40bd829604840f2808782d6021a024c0670296141c02480bd02d641b440290b7021204c49558001063e501c9f68c8b1912049c24481a323c6040463f41318296019c02480bd0212052c83688091002201485b816b095604c40a881371a0a322434b8a950f7a04148988bb282a346fc6464137834641b440480650a0e14ac18c94ed152a0414898836d02be40ac030930518fe10cc8d441318346052c836880b242e202419b8fa904e209ac0988d0706323042098c5d90a0e04c46858bb719aa171460a927921223dec130800301323bda098c3191826301c54a84330e8a46a2084cdd509922a343488823020a06cc0d1826b2262075409b40bd80ca2d3c0e08dd725562d4459e8271162e1a9474e88d48093019c0a5810902d601249558001063e021e91d940713e1012605e8109029641b4403909700ce01245078d0723d63412024c13102960a4c024833702a20d42024d06d101224fc4a18d0b1426021c0244111982647ac4ec40bd8212019c05e8131066e) (ReplayFast.packedGroup 6 0x1a4434b8a8310ee2c4c2388afd226217dc08d8771019900860c58aa28037066413981392592062c3608727096a04dc55c83551585004e00981270032158c033855102161ad42ac81a1115a006c2e8824f20c5006e00980671cda0382009c12700320384076889d0222012c070844521ae18b40768537024a049c00c806700260094010801b115a226444e88b5025a2282092c125024f042c093897104d60134070804b0026157c2a884470a8a06a415a90d70a2a023c9a0862929c9049e0938067034223b434b896d02eb09ac18c804c81db3cfc0769444824f0384025812702ea111486b817d0cee3a3a0bec56300ce154408586b50abe00844aa826b009a088431490210462419a0bac175024e158c033855102161ad42af89550c4209820bac0e1021605d2093c3d1024e0384033835b1cda05f21adc5510216157c310856300ce1ad4130c26b11ba419a0bec06712da25744a891e712d104b69a4912d17f5049e088804b01c211141e8856300ce154408586b506b6157c826905b07aa419c314826b1325044602580e1088a435c15a83d106b6154421f928101a219cc70c40e18216019c025835f0222049c1ae80e112e225b44ae89550d2e0a7c4a8812d10361042096c10b022203844b8806712da257434b835d12aa158c2a886b50abe18848c1896881c3006408588b106ba246c070801900960d7c09684410342049c48c829f124904b6070804b0c96042c033862d06d600640938b310ac6154435a835b034222d48268bff06520982070c12706d612d400c835d01c218b4092889d11521de4096412580320492070c019021622c40be90d700ce0444085855106ba157c310836b0ac61ad402585590192110c07085d11196015c60f869711910dae033893c86bb0f440938067021604442b185510d6a0dac1ca889512e225741ae8fa3152a03b40bd8ef2872b0064448436b80ce22b400c896c86bb049c088810b00ce006407f89710d2e25b20d0c10b00ce004c0128021003622c445686971141049e5688111822209ac026812704ee06842ff88a8834309ac2af8551021609dc311804b06be0d74500826b009a157c0108eef045e088480e41278222049608588b0822309ac026810b00920c644cc410b80ce042c0d080190222265c024896c8223068400c810b0222049c0928ad1118e25d440a816b100a42dc64c839512d202dc26541258342042c093826b009a012413b8125132a019c025855f0ab2154421e844312fe189447c85d10f5218040518ee88343042c088812700ce004c0128021003622d445688a1110622940d0818b283222220d0c067115a225402b87d50c5a435c070817c8217049c4c885170222049c033804b20f2111494393550986042c1a480190aae22d445695b511050446088889100ca24b2088c11104d6013402580130abe009401085510036145c0d0944b0a7e540c21c862513e904460888890854f0c7c39c86d914dd049e44881110b6a012428b892c8223006448b410b8096111415a80b72562155c44a895512ba25444639327021a0daa076c0ed01a60ad2033c06704d6042c47c81110abe1544312801304e2075424e410b80ce09ac088804b06b6157c2ac8551087a0ad486b86530216188c1fc80d30a25042e28c85b480cf04440258067087a042ca8a81748217012c033843d21ae04442af8559056a194c05b835d0d0e2b440858969112a231c20e94fd1c6a049c4a884331791042e568804b00ce10f408882b506ba0d6c00c88a901be036c7c98a4708662262033c067054e2b44088810b12d2255444a895d0862019480188c7100a42dc2248c9912e9112603288c712ba12ac0258525255a0c7c26d947f12163814439410b86be0d740258a0102220d6c00c88a9113a2c9421890031016485c08586cd257618b43db866d173a17dc0268e1904ce110c44285af1131042e08881250222038c4d0406782160a9c0338ad1082325d444a897100ca236c463410b854e04442a8855f0c422b44025835b00260094010801b003222a444e88b10bfa4a8c824844311320d8c450406782220a9c568804b0a4a042c7028b2f08222b444b48955112a25c44638067121510460888019115222744588883111210c496c832710220c3c3dd804d2482099c442410b8aa204442af8621054e2b44025835b06be0d74208810b056a02dc064841d003222a444e8a0108621fca20ec41d15a1042e153898b0222012c22180e302151076463887311c22252085cad100960d7c1ae841d0c5a112400c88a91132227408588b0889325a44aa895112e2042e085852c88230a9c02581ab019203dc15a42a78096111c15a80df25d10446025863b0c62132c22487bf0c5a02dc1538757165a1044a8a85870032218c44188b511620cac38081108b0f25544398975118e22544b8895d0a3e05ac993870105a70b4c3be42a78c761efc2c385a30b720a9c13b8961118e2254199812b11b6169a153c5870c760a9c4ba45b98b0e18ec2dc827712e916e62c385b904ee25822dcc5870b72218c02488728b73168c2c3804b0c761efc2928e0504ee231c44a890b0666236c09a85a792e221d483c89548b47161c595827712a1161e59580191132006431d88b50b0e00641a4804b0c761efc2928ad10966218c7028b3111064b0c44445878692168c56880190c76)) (q (ReplayFast.packedGroup 6 0x6ce7eb9019217a42ec04341a182a6068c07282770106195c0d4826b009a0c648e281a11f3a18046bb8d4d0f6635b20a9c1a302a6039413b80830cae09c40d4826b009a4ba49c280f5063247147ce86011a9a2f740318e6082a7039413b80830cae068c0d4801704d601340f98a39238a294451587b3149a4e14313847d02a506866c28d7b238a18044944153925228ca041c27704e206a422392e90106112c0a940838352111c97592e9172e068c13b82710296005c135804d0bb2070431381a1010606cc18c8d968367078c0ff85ab036607bc5ef41ff8632359a0f7c5ad0a1a06cc51a8d7b021a018c09586972459078e5f78a4f1af20aec6b241a184d609dc0d4844725d6070431392e904e217645cb81a30296005c02681a103c607bc0f9819b1ac606cc6bb41f384d6013418c81a283df0c645f641e383c607bc5ea82d113a107be2d581b306322f720f1c6c10b5a0c640f181b31466248c5b641e394561b0418091f512462da20d0c5d903fe07bc0d08b6714520ccc78641a1834216c405080a303c635ca0f7c3191b2506860d0831914910686086830128b206820d9c42f0c02413a0d1c27704e206a413580e503663c5c0d1844725d24bac2ec82f70a66189c82f41a39e2e06cc07281a304ee09c40a581a904d6013432b81f322724bac2ec82f701de3bac830823b0c6e07ba0f9c2770cae3c5c07281a3029609ac299862713de07be5718af115f2190c0b241c1aa4e3afc86d8a24836706a4a3e81a304e209dc53e863701ca29d40a581a904d6013453b860102ca29e42238b9725d24bac52983330381068e072814b002e26fc2588277162209c4541826b009a2ba403185af1e2e2bd42de842f0c021f3c1d541a190262dea0cdc0bd1b2616c46af40bd8b5a09ea04dc50b2bad005e13880bd0136005ca718bb0817b012400b8a7081373b4c13b801704d6026c3138fcd017a40ac0cd800b14f5066e0248bb0817b005c0c58bb08137005c04d818b1762068c49d80730179026e0d0819b04d6005c0d1902b0272026c13984d7036602f20cdd5cf01ea066c1a341a184ee005c0d1826b0342189c7698339066e40ac072935302963cccae78ea709d603d425280ef0e6e057c0f9862d020a29dc53a95fb14f106867e680170346557c1a88339205502f605e80ef2b9e07ba05ec14b04ee09c400b81a304d602f408281ef01ca3f3479981f314ee06842998a75083e111c31783c114f107ce13b8271002e09ac02681f303ff0c645f441f39f9a0394138801704d601340ba8bdd17aa18040518bf683df09dc138801704d601340f7804906322f9a0f7c01714f6062c005902a83432a0453b8a7d14ea17f47db40bd829609dc1388017034609ac026815f279a0db407a81a10ed2075470383150b0a098c0ff80bd03e601240f78b8706ba3caa0f9c1f304a63caa0ffc1a302be03d4ae741c1838229fa0d0c1a3034107ce5e88bd9085e2f8a0f7c04905e9005e13581ff002e068c264815f03de493c1af827703e50d7e3e888e486ab123424d816683e307c47ea8229202d07c611b82311f69005e1af81b303fe09dc0f781a304d601340f981d50a9616042bd801720be40c411881f107fe406a00bc1a304d607bc13b835f03fe07cc85e81b303aa15ec75a815f055a013417b835512763c3cae7884101de0b3c0518bdb002e329a1afc1ff04ee07bc0d1826b09ae07ca1aac2f700920d542d785ad1ab90d7611d8ee283ff039c0f781a304d601340ff823929ca0d6e1358dca86ab0f746c741ff8ece068c1a880e704d6203c01241f383de07cc39581f583ea0d540ff82011d010d569198fc686a70ff407783f4862b039c51641d390da074a17bc1ef170e2c342d78ae485d70c641e342dd85ba0bdc64d4221837a09bc11042b5862a0c1c56c4299846e08ec759428f8c5606f2144cb5900322982139c26b10b60132131c4c90df109868108f1d08d6403a127c5991dc107f612390bc83f7091c10494f683e707f40f981f703f508ae13581d1009900961358025009906660cc8ebb04763f720ccc237033107467a282291ec5068613582390099066611a8eee82fb322430085ff195104b6564836514b5049e4fa804c824b1854026411b803222aa025c04b02230064446410b9d460132025c91311e206e40da81bb00960a8414a8fbe81db152ca6740e189d652e2066c01303724fca037c26b101d019e09a8323095615ba025c26b009a3f1c1149000806f062c13586af24d253a4461857519be08540104025869e0f12010ccdf10063f140ea401b80261c7430685170982163a005c19900362b146ce800a8037004c0c5826b009a1324890835322f2041400d822b029612acae888b302da22bc34883de803700846ce801a804345e4564401b958644841a980370316052c09184ab0a0252bc18f863715722a8c21994628017052c00586c10a0200845618ab905160bac00d8a70801714ac0c580250096524c0058b1115d206cc55082e1051614040a5404b8366004c0a5826b291a003c008800d0dbe062c1448a9b0d6e1a741318105053201bc8cf8b8720c500960c5802515921b7c09c948d0672440ca578a9b0512004c13581230d6e457414c806f03a1009600986df004a523419c828f24090096009814b0a0204e40c5852b2926002c58888b315d216ac145910f05d6) (q (ReplayFast.packedGroup 6 0xe407c8271083e00042e58175007a195c1358049029616fc52188371ff101b60b9819d027e003c1db8657002e09ac0c684ed09f20124036844d07e6010c01f804700720ff4138800102ea17b401e867d0b7e00840d68ef087e706740c684f909da09c4135841103aa16041a9406d89f213b4135846d07e601b420885d10b020fd21f9c4f909da09ac07c82710a8610441fa43b7833a003c21e80c907921a1ca588113027e05cc23684a3145d0e563388ec308e503161db8472801f09bc062800e85af146420881d501c254d2062c5190c26114c13a841107f20384ac28722801f114c13a841105ae003cabc854310f9003e13b800f04ea104422996330ece03e40cf80c485af09dc229849523160316062829682e702ac0b98bbe818b0c64060400f81be09d4007844b07da0fcc30483950b02146427580c908a603142e8804304ee19fc33b82d6889709bc225859984ea1042225c4530895030600c80651a79003e13782750182003c06284530822112e06a83f8818b16040ea8394818309d406480c1018a114c0da8027066e11b40218047007217c41e5859907f2184c33b82770cfe037c16bc2d708961cda16bc3bd05ae0064306830f15cd183600c8e93061e263c3218b1285af0ef416b8acf15962b6c3218e928c0315cc1fa4297852e2ada04dcad715b2026c56d45f38a5231e4236c1b5004e0cdc23645f189ee13ac01f846d808e0fda14bc30f158d089e1b0912f08d9012656180bb00920a5a0e9c22703a50a3e113828e86bf089c86d40ad844e0d7a026c0ad009909ae135804c8bdb089ca2345df844e219a2e9c227118517461138e028b9b089ca7b45cb844e21022e3c8bd00991716acb804c86730ce4026405d80ba01322a7c54f009916eea54804c8123089c048408f844e023a2dcc22721c916de1138f76803f089c00f40b5844e02d22dac2271ee116ce11390ca8b4f089c6fe45a3844e53ea0acc22702b1167611390e28b3330bc026456d844e15b22c7c2272715161e113863c80d3089c0344579844e4cea029c22700a515ce11392c48adf089c4234567a77601322b1c2272acd157e1138fe88ab3089c9fe4557844e2aba2a8c2270be1152e43c804c8a8b56f40264535844e55ba299c2272b31144e113880e89b7089cac944d7844e54e2265c2271c0d129611394f8893b089c6e5447d844e18aa225c2270ae5112611394de8133089c04c4439844e51a220ec2270b39104611390bc87bf089c85d43dd844e205a1e3c22721510396072804c8497092c0264249849201320e6c1cd0099091e123804c816702cc026423d847a01321d5c22720ed071e0e3804c83ab089c0ea4279844e09e2137c26f009909a6134804c872b185c026436d844e189a1adc61b0099073e0e7804c8607089c311426784ce0132054c0a900990b3e30f804c8027004c02642c19602006469a40b18162013214bc08319f9062609a8188840755d401340298a2e1c8a000c35b04d600042c281d500523fa414994f71c061abc85a9469009a0084101822f1ec6400478e87e71ffa0d3c0bd9007022a0b04b178760840709ac02683491d5a3b3474b8ed71da20d3c118814d1db63bbc16085350f321e9c18182cf03ee43b476041ad845e400478e87e72036080c0bd89a8804339f41178e56800309ac38e858103aa00340ac90bd0086150c026814b052e0d3c000808304d61c742c083c7036a070402690bd0a860754021800d02b2052c14b80211bfa03dc467402184d61c742c0804d217a150c0ea8043001a05640a5829706da0f1c38480210316200c0d68613072a0eaa1e3c36d0e3a16041358803009a42f42a181d5008600340ac814b052e06b41a7800122d21c7c28c8395075601240c581371db50eae13585811c06150c5d882772a720b3a0d6c34f04d6505493485b303590e560a5826b009a08bc130436d84d615b214bc579045e3d64784846b1ec1074e85e94df29d6074a093c26b024d02f62f780bc82eb020c560808302ea3402009c013052d02b600980ac86d7004c2db403b802600ea1b2c01318550d760098828828f004c0a3434780261f9202ac01300a90ce6009860e80bb004c02e43378026325217bc0131f090bd60098f6c85a3004c35042bb80261aa214ec0132bbd09ee00992ce84e7004c8c0425380261c920ffc0131b7507ce00985c683df004c9f841e3802627ca0e0c01324f506ce00991608347004c88c41a18026474a0cdc0132401054e009907a81cb004c83940bd8026159a013c013004d020e0a980bd0106068c13b81a904d6013418c80e52272376a072c277010602f467581a30296005c13b8083017a054c0cd810d01ca09c43218d6117d636542d88f17101a35d20cdc9031495054e05e80e504ee020c32b81a3029606a400b826b009a0c640a9827104ee1764135804d063206a40cd92eb1e2e307407780f51f2e3e1c7308ea9073e028c6a4419b8bb22fa40cd8f9682a744e49c28d5f1492360c6b9810d2bf502f607282770106195c0d18271035202f489c92eb1e2e307407780f502a644e42ec826b009a3e5c7c38e611d520e7c0518bdb1a95054e7318c1d1ce23e241cf86370c72355205ec277035209ac05e947d0c4d02f607282770106195c0d1827104d601340a985d90342114428a8319238a02f482e8237046206ca05ec0bd0539) (ReplayFast.packedGroup 6 0x2c0c187871a841713cc2738723022e0a940a5820a854b3c6c11d82179b6611ac6e1420b803228da08bcdeb02f6373a06bc0d71bd60a8c71740d7854a0aac6f240a988d2045c0548497091a035c1dc83b50ac608f412480e99c3e03dc1c780a79b6a37dc6f98ddf011205ec05340d7892e123410b88fc815300fc0da8497091a03a41dc83b5082615ec105855901ae02a419040e9892e123410b80e88c3b1c849c9424b889a092a1face1f045e3742125c4f1092e139c24683f507ee0ed41d984cb0495186e0a58a1b003226da1b6c8fb13d508ae7058e0d09f901be037827704d60db41158eb9000309c4000422b845609c42a1422b844603ac11546179cd208a473c46018a6a18022dfc6650cc616fa30ace8d046239e2307cf5b04523cea306cf3d046a3a920fcce2d03f23842190c49b092e11a419046099cca08c473545f39dca08bc80945f18b02010c0ea45ebac9a3d7475282290a863cf22e5c5cb1d9208ec80b45cb846208bc77445bf9dda08d47ed458f84ee09ac0d480830b760db42c780ce8b7706642d1c5a30a1d16e61b685e7186215f4866458f86da163c2be93991d7d16ce28b8ecf26a90a6614c8ed5046a3f0a2cbc2311ddd16461ef855121e6430a2c6c8fb1539151e2a3858d0a2e16d22a3c547063231722c6c3c5089253922c3ce5b04523962169c16b05a651fa2b7c8fb04ee31322a3c2eb153d0b1605182c4864b0c941a687b10f72451c8b79465228511e617d878e88e7209441687db22de278c267852c83474ebc91e85950c9a068a238c5032aa511b614987c280170194005444f88423cda15ac31305690de609783788897005cb2240bd837202f221ac95700950fce10f826a82db05b402543b782da15ba1cbc651157d0bde17b845b2a2a00641b98ac682d302fc3218168869302fc1d542f780320c741cb845b05ee24740cf8541092a53fc8a88221069230041b9c30f04dd0886af693a1279e0dcc2a682208693067c7c442f788b61154393801906920c749498517250e30744d3828914d222044a6865b0fea525c17f86c1208654a42108a5714c650e417b92092bc21c7a1cbc9212b6a0cac0bf801908aa26dc18e89b50e4e0d241cb9287183a26cc1b1834320750e5e00c839713790eae2c88c66872f1c9c1a4801913862b241fd89af05fe475219cc8f3086a273c3ce8a1e866b006418c831318d90c1600c83048643017c013431d8a2a09bc958844f01550c6e1cd83a11cea08a47334305862e2cd2162c10d058909fe137827f088a0f7c2d9849101be150214bc2fd05f626ea13fc26f07be111478284188137026c38d427d883610642489420800f1e4c3cc827d04fe001c2a3821a84f736646cd84fc817b163405e42638d5e0af2128c30d02850896368826283b3325c0328aa483a71c1c2a741ad803203fc699418f8cba10c4215843b0f3610ac68d41758cfe49aa0b9c60706c9050e0c78a9a82670c7400c831a8263065c9cd412991b226c454e82df1549044e1908cc081830eac66040ab947a0a5a036c129158100f6007803d00da10f406483c90d0e52c48ba84a30712044c32981730bc617ac2f984ed031a1da407583f880db00f40078656807b00f461a800f009201b400c81331a7e02ac0608317063231a405881c70262412c834871504924192055c62d0c6a05bc695406d801e0124036862d02de16fa036c0c1001e012461a806d16161414055843d01921f641e4868722ea165c57486530866053c2f19057150617fc13340ab8092195c57e842b20b203dc7d0406d8182003c0248c35007a01b40da814302ea2b4c0558657159e10ac0d690590966113456540ab986a2b4c024843d01921f641e4811322ea3afc0558acb016210cc1af955c835b1414380842b03a614ba0bac0c1001e00f461a8ac10e021cec396885d22de0124282852d02ea367455c4143828630d456041438e0201240a18175136206b40e9c805228e1cec39641ad89fe13a42968305159610ac8ba8ace82eb11e460c86ea828713fc27687010092065c09c92b3031a0c7c05b80c90e5a195c42e916f0a5a050c5708af7089a10ac82c4143872e367456f40c1801e012461a803d00da03045848b1315b22c0c31b832920da20148a389d30e5902ae32b8ebf105e1a1cb1e838906be0ce2036cc3502ea146405581d30ae606b400c800f009201b42dc8043007e00e46198021060e195c2df8fa513563cbc0a69034815701b4055860b0b0217dc28c800f009206b41128019007a06d456481430e3e30c42c381d9157209442808abe84a311c484883fb05ea29c20ecc44d22ea17c455f8abd03aa10ac1cb8209202a09447f9414380321a4415986af158a2afc3608501221e2ae494681d9135d02ae28c81b50e421c744ee81432af202ac057827a844b28340d6c1ad007a33020d6c03d00ca2ada0bac2cf016216ec38e814389ee146438c8f1107f901b628c806d059e02c42dd82251e2221b2036c5190b6900f6135806d035a16d41db800f02ea005c01e8657033a050c02441ad801e0edc32b819d002e14640248175007a050e2df8fa080db003c1db8657002e09ac03681430a3201240ba803d0b7e407c06a822f1de1050e036800f04d609c406a80e3082200041fc83f70b020f2c181406d876e06d40ce801704d6003c19a813f02e601b40a1827b066e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c2348043005603ac1aa811e8057001c12485f107ea082410a8249092e12641d88464800f11a4003802b000e00b43b48031055e0842018c0310066091c2ac854d0462527c70f4033806200b43b484e7006613cc003872111d500ce27384f107fa13cc391820b04d6035c2b788fb18b207b46314031800e00b43b4846900623c6c15790b8806311a4015c043055a048a003ce4b09e2139c016876901320ff4279802b04120ffc70f8115000e412c3918031011200cc2ee8e211c4e187c14a821b218a04ca019c3ff0066387a018c02d0ed203a2003c3ff1c3e082408a84f109ce00b43b483fd014e001c01a8dc2800f09ac0168769015202b46f38e211c4e00c400340ad87b62aea054c02d0ed200640bd824d1bcd029e26b8116805702a40fb84f109ce00b43b4809907fa13cc05680a70e4600ac074cdc308262e92053c04308d20acc091402b89e608f470f849909360b5427884e7005a1da41fe8723005600cc1ea8e26806700cc1ed817c805700b43b484f109ce0ff431080a7005608f40be8e1e815b07dc24c849b05aa13c4273802d0ed202641fe84f304960ee41f4843905861c8c11d802d0ed2370c2098ca906c6328a054c1f70932126c16a84f109ce00b43b4809907fa13cc246821320961c8c05484cb07d202b4158823b0e2a03a2054c2130152412c0168769047a387c1db836706c605f42098ce282fb022413589c91f7902a68258061020a126424d82d5005a1da46e18e211c7a383c713823b02fa1c54161826b0b4202a465183d9226907de27884e7005a1da404c83fd03ee084c08b85850b16174447482931c3e085c6e18de71c42389c0188480842f09ac01a83db0932126c16a82171bca05ec55d4217842e00640bd8c911bc20b0c6f1421794ee2b341718aa8806b09ac6df8db31b7a00d41268019000d07de27884e7005a1da404c83fd09ea13cca9581f71b8636fc6d9827b029a2f320fbc09909e2139c016876907fa112408b86912a56126424d82d503ee085c6f38da7029a389a10bc23d1c3e09ac016876907b60a9426c81c7042a085c46c894889b3136453b8acd1552018c1718da289b300643e3810d192249145de41f789ce09aca9584f1005a1da41fe84d706da071c0fb83db136a006450b41f79b4e383c71381f71399085e7138da31c520e7c10b44d78b0a139c27982930c391126a95849909360b5427a84f309e2139c12583b907d20b0c224823b1b66053413d4449805a1da44d689f70ff6028c6e143e9847636fa1dcc23b1b79092e11d8db88133392c12380930462387a049c247007e06d41ff8093293e02642a68579064107f62248248822f139c016876909e613c41fe8723041609ac12581fd0c421c5408b8aba83fb189478d8abe805b0ee401693a109e2125c273848d07d207f43e043b9805a4e8410a820c87633c142cf42b19b9e08ec724424b85622b1a106c497091a1134adc41f9a90e06aa074cdcf1b7a371c0748db88153349400c8af2814f1c546d6402d8152029c0e781c7005a0ab4159804304960e3c0da84f30932126c2738247047a092470f872303f2083416a83b71c5a388c6e48e11058632045cc8e3703ee0ec46d5420d88d2125c24685930bea0834a7983b501ee4f6408f43b78932126c16a8217076e1c541ea82a51b7a0ee46dc43d59c42383c1dcc2c319190ede71e82a51b9d085e6df82a51c4d07e624b848d120105f624c849b05aa123437c8e3d1c4e38847078e390e2a03a616186e5196d029e054802d055a0acc24b848d02fa0ee43b380a7047602a401682b3055a05f410b80e9022a0ffc70f417d8af60eda074c0a9005a38b41568e231c220b0c24c849b05aa0acc24b848d07721be478c8e45042607e45d140a7815200b415984f309ce1c8c10b82ad0496126424d8dcf1b7a36fc6e18dc9022a1c5470f83ff05aa36e4161817d19524a6c1ea8cb71b8a1b943418dc6805b125c24680a70772263401680e9014e123424b83b507721614125868301ee36d411d86271bed0456118822f1b9100b605481c701d2561411e84e709ea02a40e3826b01d2126c053909d055e0a4c1c784f309e2387c12481151b7a36fc6d9827b005a05340468006814f1d9c053448182f6001a053c0e90b0a15e41c780e90b0a029a003c26b000d04561358293011204546f38e3b1c4e38840bd80310bba086c55b8a710f2a0bec3b2411584d60a4c01982a50c4a37a47168e23000f2adc53882fb05c604540038760854b136439f40a7848e23a470f80f1014d03a60748217892e12344c680e7077103a6125821719b6123424b8623077215ec1da868301d238f46e783db0c4e3922074c2170152123424b8623076a0ee4341824b05260e3c15280e90af6189a152c2151b66370c152958104921c4426b86df09010a96273814b09e61c8c6e487151606006469b4217891a125c31183b90af60ed4125838f0d060a9410b824b091a125c31183b90af60ed4341862701d3082c11e80e8854b373c313820b054a3c6a313cddd049208bc70f46238ece092c27984e70e46082c13586230032045c31287151a6e349410b80f51c6d18966e4817b1bd1188e12584f309ce1c8c1088cdb1606392c310c41307b6187e38a8e3c88271c546e742a59c7a373c39f84d9047a387a105c4f309ce1c8c10584131e360a9411d8dce8827) (ReplayFast.packedGroup 6 0x4b40a8406f841601ba119c51303a1082e13585190b6a082a0a9c5190382054c355871e82a707040a99202841700040e8c23303a2082a119c2170415087e0758a8a8437086c80682291fa1086e11b82311f6108661e48d40842f03ac75c421180320a5a105c2cf016206f208dc11b12d5076680d822f1dd5044e37e801900ca044c0ec420980322b720fdcfd3045240520fbc50f083a0662015c6492c1200aa0f6c27501ce263420883bc819b06e420a879707160332018c1bd03da00c40de41cd839a407411d8ecc83db085420889cb2c66073470c826119b507361178596838b02fc84341a987960d4a0d3cc330ca903a607b89f4805700ac663408380620922009c0e91176004a02dc05b0105068628a853e833b17cc11d82311d8d062e163871c82df182c2e986af05e9052e09b8e8b206e0e7c81e4137826e3a0c1d09038826f0e742a4412d84d60c6400540fd9cea08cc7294037896e4622012c00b156e2b2436482bf0e86163401b83fb004a2b1c52f91b8806f12d41738324804b002c55b888d157e005c13993c9135e069c5384017857e002c55b906d10221eec00b8a710dfa490200bcac320da20148a3801723422b2200bc00b156e41b440887bb002e296c0129545158900960058ab720da20443dd87890cea26ba00bc00b156e58ec19183fb00162adc83688110f760d3416d82e50b1a26bc6eb80ab04cd002e0058ac5002e26bc25e802500b62b040c58aa3006e09dca468ac314b61fbc1e14037806e09dc561403780162b14012805b15822b1c00b89af03160914551826b0cba17fc81982710bda29c487a80fc801709ac446812d1582062c5518277158600dc56385ff0a0a002c52d8137002e26bca5d8805100e42dc426832d0f8a127c55e871705d60aec34886f5143a2ae209bc00b14b609dc561812d1582062c5518ac902de0ba40ce400b825a2b0401b8ac704ee2b0c0c58aa3001626bc25b895f159205bc36482e9026e158201bc017029604b4560818b04ee00dc54d8aa3135e048408782df1e4504b60198082804b09dc0418ac1158a12d4564818b15461b244468ac3002e04b40d08025157a18d4215814b0a0204dc8c741a1958612d40c58aa3109e2aea0ced1f309a60a420b7c16f1572020c560865d0316223400b844d025a00940418ac1157a10ac56486350cba195c82c416f9592020c560865d03162a8c364888d002e26bc0968025157a0b642689614804b067401e826b079210f40b780c913f252c409f83370bbe00920bec931156d05ee5338431051105deb0c91dd0c7d05c60ee8aa482d315bc62c415d866a0ad42c640138a2e130410c801b0d4e004a0a3c5e3034104ce199816882533fd439740e583220392093c03902b9047e2b7856d0569045e213842d19b104563048237045239ea076cfd3046a3b9a074c6d1130d035e26286f32ac206ca05ec2351ba102b601f82d6815310441fc40a7814e0bbc17982db1745029e16e8bc705c22e6a04cc50102e1024e075854080b7016c24986d90da609ac01981a904e231d493e854100de03bc0498099013f1274a72409999be11b42a34093ab0e1ad410f85850379016e02d81a928fa01bc2a683f3024d016e02d80170869016e13b805a811308bc7b1405b80b6145cab48f1700dd016e135809900b6145404980890e7a027c1a781fb131a0d7429e4089814e1cd404440a780b61ce41a7947c813f422c39b876910d9024e437826b0132024c0de409986060d7c38787368127016c28a886f04d602241a7853f07d6143a02dc05b0b1d02260d4835080b721bc02d826b04e2173202dc06f04d606a4a724033898231d40bb80330eaa1792019c6db2a2e00cc0bb86cd0982149c04492e90a7206a407880df01d6067c27384e909d613b488293ad012654bc12a80ed0d761bec347805b017a09e404f81bd11d607340a3833c81271b3404484c10a7213ac9d692e901d606a4ae79517006605dc2bb86fb0b2a43442ea8267037a155c14c85ef036604a446c8319128902260bb86cd098203bc07b8457088e42b427593ad04aa03b437d8595017a17540de40358fc2103a019c177098206d40dc804b0066422c47385e5037a03aca424033898205dc02588e70066024c4a7803506ae06e40da80110aa631d42f2837712a606f4044895a8127012c47384c102ee00cc01a8357037206d400885530032225c63a85e506ee226c0de889f011317f4217836301de40fa01ac8af003225ba019c55b0d9a09c4620402b862e2ada003c3330755000e003814b006603ac01982470056392c0498002806700b43b4802b000e13c427383fd19b600b43b489d680570924015803304ea090c1fa4033805609d42a1402b80563bf401582490b02001c016876909e2139c160803301ee0fdc03485a70c4e37342ea8dc70cc63712019c581091a464c3138db48063085413c402b8492001c24c849b006200ac71885f10a6610e410a8209055a393c7238e1505aa389437282c3195900c6124802d0932123437d86f70ac6175435785ec80571d9ca9585f7000e00b43b481c51bda36bc71f8033147e28ec5138a0f0b560e741ca4007800e00c42a18271005500ce7808e30805700c4003858103f6092427a8499093600ac1ee82d501d655e419e8a6f1be100ae015802d0ed20842018c007049208fc1fa402b800e)) (q (ReplayFast.packedGroup 6 0x280a152c00112250a8e0008ad285430004552429980022b3214bc00113610a560008ad88527000456d4291800231a2147c00113d50a2e000897284fb00046a1427b8002297213cc0011685097e0008b60845700044e3422180020d02104c00118dd07de0008cc8826f000466340ab8002330a038c00100e2091c07589a3015501c618e91cd214609240018071088a052c29b852304de16440ce853f00022e5c0788343056e04da038c1f7239a15ec222932b00e209d42eb41f7888a037c29f414b8cfe052a0aec5410a7e1244715414b8296000429b8b970685052e5cb8001088a0c740ae95432bda09240a58537056d07a62f488bf0b3a003400e879682bb111433b80db04f900b62cc802d03d2168a016c1e9005a13bc27a84ed02b907a630981e1800202aa044c0891d5900b613a802c82bb16440e6402d88a607848a28411005a07a41ef815d04ae02f60cc83ed07c602f411541e9805a3ae20f0c411005a3ae401685130e9500b61f783f1005a128413a841101d60f1c545402d87e207842dd802d0ed107861f883e507de13f412b8573041105a632e81e1163205a20f0c4590b921314149804b03c2184c303861106ca0e141bd83ba83c30a4c13784590b9209d4342856d03ed05ce2e484c50d5e53a4a1c921302e506ce03f8248831b113cafd865f101905367bc8fff000205347a282a111f6243c2c6414d80023ffc151836d029a084c7314187836645320c2c00107322af20aac4e909ee1c8209dcf9b1f260e6c7c441338db20514942405b80b64232020c4470986010440e4119838e041a061c327017e10ac31c80c3030e07a40f0848709be37e201ac13309c200d208bc16b0a0e030c0c0847b090e50bc2974035817e04cc7f7847f09ba1e04242803480ef111c28a83c921a6462c2488417016e034c99383f7106a1df202dc04101b2579a020c4bf070601dc1da804700820dbc1b892a1188a13a428b93d7219e3f0402d40cf93ce3e4c0778eac818b0f249eb824880f30c1c47d406d800200ec019801704920a0c5a18001063a05ac4e4800108aa01b4086840b10e201e41298a2080f30c64137406d86c612b441c80a304dd015e00080568077000455b40178002045c09d8019158e005c12480cf00da00ec0cb89af05fe01e455e874f15860b2446886c310162a8c90b818480f3000409d8017003200ec0cb89af05fe092408b8ac7019e01b425c842706fe031440288090f421f6c400923500f22b0c2d592bf2a62513a03cc00108de4a3c37e8abb1546097c418403b800204ec00b8249022e006456380cf00da01e409c928f22a22a8c173803b157a0464561846f157608841cb902e823316ac239848280774a3c55186c30e0e22343a780c91586267c14584ed09ea140c01d8aba80f3000409d80170492045c00c8ac7019e01b44d782ff00f22af43a780c9158610cc16486c32a422a8c18f8d4e80f3000409d806d003226bc00b81170492109c1bf80c5100a20243ed8801230a01e4551814506763d34977819280f3146c25c801900f241bc272959f266a16a422f846108c60aac08c40cf8032067c5cb9293251e36840678abd15862a8c4be89ae8277000408b8249198e2adc032806d0066067c5cb928f27320fec6d0947d197a31f43488a0311da04ec65d41178002045c388824900da00cc1fd818d02aa330c13d82791cbe31f213dc001172e32f47e691a5197509e6000803307f60634388815519862e5c65e892b140505560008b97197a147455b803307f6067c22a838d11da15745018c7d021a04bc36182ed02a90636000803307f6067c00c818d063a11541c68abb13861dec55186c3195d06360008b9700322af401983fb033e2b0c0c6963f154618e4a968c3d15763f344d7418d80022e5c00c8abd00660fec316952d186a2aea08bc001049201942598505022e2adc56180170a5a16ac404880b1002485c03c81851545045e000806506e62ada00bc11706e6005a08bc019158609ac019818d06ea005c1248117003209e431c8abc84f312cca65880b242e14140a78da504ed06361358017031a092213bc267020d0636019821d031a18b40008019061e01b456182670a0a053c083418d819248649d684f709f6411c20c84a301ee0632138c00100322f2c0364017802e045e08b826b80020fea08bc001006601b204ac639084e08140a78825099e1f6c4f1401780020fec00c8249002e04944468ac703c609ac237939f279226bc5518aed022e02540834017803225e45908abf002e2a8a135c12506762f5a130c36b024900a6348802884ab000419f401b8d5e05b400d424992f60922126c52128fe0b4c3be87130d15092e357801a8493000465c42458d2e4ccc25a85050696444211fc135096e0b94a8241e383c60492083c001020d0496000856f009600ac1868124805700040154125824a1b1438e423d9f96191c32281b2846b000413c420b80024b9a053c00104ea15bc0538fc6841303ac6f741bb95620af20d3c0f707890576000815c82a3000443284310866082208dc00100d90306000832b069a214c3308135155901d6000834280470be42b981a6802300040dd8011004606d4025811b1bae1abc03a406f8002030202dc28f04cd002e14f82ab2785000602d800b000201bc2dd826a80df01bc005412da02a08bc773400b8016) (q (ReplayFast.packedGroup 6 0x8400c8107013e0d941ae8b0b026a0b8c8ec882b04d61e940b9827321ee092423c89b8813f0064a0a826b023a58ec0608ab48043003c04d9209002a088400c826f00fe00840168275020e0dac52c828906a2437c0ee8a6303be3fc204dc00f04f209d4137801500fe041c04d83130ade027c15781b7002309ac00882c729d1027e051832d013d028e00a800f044209bc04d807f00420bcc18680a306663dfc0758eda813f04d413a826f01360c4c2b7816b020e060c3bf918d013e46cc135409fa82a01fa04dc26f00fe0084016801504ea041c00782a302e20a8414c832d013608841499419013e09ac05f816905d61c6c1248c1d03be0d8c7f6409fa832535c13590b702d22014765824881370054150832d064a01fc13a81070e0e062c04d86c504d606248d9409b816e02fc175864b2c622062047c34b063209ea016c02d00ff0784137402d8072116c22a800f063a005413a810704de47849aa92872a2a03c407584a90492307419c8435005a01b4047402da50e00e418e801905ee0c1c2b782530442482434f9028802b09d4083800f04de005418e845508b600e4016807f23c21d549aa928701e203ac2548249183a023c00c82f719ca29b458285bd012626fc09583a4811f23b404783d7052e09ec14c834905d5023e04d8289011e0b0417a816b00c6071204dc0a306c6394c76e806308420b6a03fc039063a027c03f809b06321f1c13e825f05860b2419982c481370f5c149871b052a0a6417586030c86026c0b294370491027e00c82f7061e2c4a03fc29706320af2016c015001e09bc0f083530cee1b6a010c613005a114c0709202802b09d4083800f04de008433f8681013e005420882430ece0ef412480e302ea06ac09d4015804219fc13a8107002a03c40fa401584de003c010867f013e3ae40ac86810cee06e40f4859d04ea041c07c807f002a50dc13580570806044a03fd26b00fe09ac12485b10c19027e010867f0cee09d413780eb01ce03542a182230401008613780210b4609bc13a80ef0142041cac2898d03da08f437a811e804309bc0cc826f04ea0732007c26f04ea003c0758021013e073624e81cc813f008400780eb033209ba010c26f0a2619fc137800f01e209d407580f7013e10441de824903b204b41d0802081c709ac2d881d8813f09bc10b800f84de09d4007809f0cee19fc071823901ce0354100c1070b0e08fc10085ea847f3bd47a082591e6908e6071800f078a09ba08fc23f0491038e04f8681001e09bc2ce8223068d027e137800f0472168c137400f84ea09bc208800f013e03bc2a1898d048207b41428248813f09bc13a811f013e09bc1b880db01c609d4208867f21660ef41248373282a07821b9c10704d616c42f54371813e1a043b380f8813f09d404f826e86d30ef407e8248868f03e4073897704dd0c8e280931884b70f9412d430588ae09220d3c1a71cfd07ce24b846703e60eea0c7c18f07a60d7a180d2d304910b5e28c83c70e4509fe02b8288847f16c41354203941e0b042fe82bc80b74b4c22b908b097e00e402d413f827e080a11ec23d08223bac07780e701d60ef4124823f04fe0e747c1427f9dd6091e07780eb1f1508fe77580e701d6397211ec2471dd5087e1cf82488423009c0e4946c833b0c8c11f415d825612dc17d950482970e0c12440298dce17dc0144147aa8209aa08cc4bf0491044e16b801914c504363ed8423017e592497285fb0809035e082874c81a717247e586cd098a1e3411e86b101ae15541a340d18db64e642be91c3028e4b6a04bd411002d024e57e801905b9023e135821106020b02042c0e7037901c69f5809706c60b040868298807309fc01c4051882a106424880df0a7500e601c814b037a087c137403980e213a401c80930492023c18e93a102961114137805101be106433d827f01f90146137803901260924047831d2742052c222815d01f219ec1b480fc807301c4274844500a2105c1c5803880a3014401cc0390126084c22a808481270c7403893a109d211141c184bf088219ec1d9408f863a01c49d084e9011e4db4068843e811f0924038831d007e145c27f8537172e024c04780d31e6209ac02b828906a20d2c3fa836305ee1b0434b827b27d60c142d88118812701c42748445082e124404940fd833a172c1cd83a101fa3a22000c00102250db6000839880630004018417b800205ea04dc0010135020e000808282fb00040be4171800205c20d6c0010359047e000811e83f300040fc433980020ce2182c00106090946000825085130004144436b8002299a05dc00101750cc60008330831f00040c741438002050a153c001054d0ade00082b686cb000446b435f800211d21aec00115590d5e00089c886ab00044c1408d800202321a9c0010a110d460008ab286130004184434f80020efa1a5c00113110d0e0008934868300042b5431180020c4219fc0010b490cf6000873a866b0004537432b80022a3a027c001009d0c960008892835700040d5430d8002327a181c0011a4d0bd60008d1a85e7000464842eb80022b3a16fc00118c90b760008d3085b7000450c42d780022d6a169c0011a710b260008d368587000469242c18002285a15ec00114410aee0008a22856b000448a42b380022442158c00118990abe0008c7c855b000465d42ab8002) (ReplayFast.packedGroup 6 0xc600c808e805f006413c40278992068a010d3f9020d004621586390021007600c80030e0e153c1569097216e01940be8279054a14348cc810d055e061409e81ef039e0d6c1368723035e092200ac62d0032019413c82a50d661aac0f781850856004605f8116801b00ec11682aa800b10240244003801e000c00a80052aba000c00a80e88007005400181d101060034001801503a21d9c002844d077a0fc4096400d8492004400a80030196001405d801d001a05bc13585ab048e0762006c01d0176003412480150006074408385430b5e1f2a00ec015007a000a006c015000607443b380a101ee03ac006821508222e4c33c801d0e3d003612480050ed20032008c015000607443b380050ac651842b980110492003407b8015000607443b381fd0a66057c0a64011802a000c0e885630a6a1134093400384a2008400181c90469000e01085810006028426d85a70382009c3b38011005e4e84010858103aa08543b38457077900be0ea875504d6085400a800504920ddc00680bb01ee16ac3e54011804216040ea82150142000c26d85a70382009c3b3801500220014017824908ba0ddc006402f80421d9c2c081d5042a1fac01080a10006136c2d385810382009c00a811e804f00fca3082570121008600a80051d7203bc0fd401f8936181200ec6af0abd004600880158aa202842898720802308d4050801101aa03bc00a80cb079202bc0e882190c02072c0a94015802203bc05a80d50a4a02842db801f002a000c01f80270f2e02441e7870b0e0e0e243294015802203bc07580050c1d004611a8005002208540d340119d72004407a8443049203dc21e90a301350046002812c801b003408e822f1ced0036771822f202100160108005001e0034ace84db0b4e014c124841f017610bc21480cf00464e6487f81e8801b00440028021001e014c124841f014202ec006842f0852033c2ba857f0046545400a8b9704d603c413f40158636185c1ce8fcf0452402a008c0050042014c12480a10b02003600790cd0bce01a420f80bb01da10bc214805100450016010800f00a6092400680052146005400e801101ce00ba00ec4a50ac615ec2ec81d50d5e010c0184005849206f40428115073a0e840f880050435005610a82130023004430a8015073a08c4805400d9e0a00840078053008e02ec1248429085e107c006801d013a0334011c43b05e900860078053083e008c12e805f00de0b5c23e807900423adc2df80ba8043003c124841f01d6039c06a80af0fb200841ba858304b501e620f802300de014c050876907f206a4a4f406f80be107c011805304920744037821300f203ac14280530ed101e60e882490ed203f2037c1d1082202b418a836880bf107c011825d008e074410a898d0151011e05083c70e4100f604181d080471864065800f00a6107c0508023038200f407580d50a7e08641ba403d80be008c383841f231651f424880df215600f2011c053083e028401184f900be51f407580c7187e011c119405f801e014c12480bb086601ba011c0870196107c01185250ec627841e4846900060cdc03f8c3e8047003c02980870c16032c20f83750a4654548c5947d0b6602042488493092a03c41e6803d00f24aec21c90b50046093c11a82d50206084406f805e807b003c0298375083e545401e408781421c7a040cefd07cd00f60298249001e02ec214809304d616ac2fb841f01421db403c803d022618dc64c893680f305640e8405381424b4c00782350102107c029807903a208541de808707e202f40448436817b003c05e80ba8113037c044408780a601e40e8800f046a020420f8215077a15cc06580bb0142021c6c4963d0e960f2c391829d070a522c05e408780a6003c05d80a101d603542ed8437017901e6029800f017608d404080790196107c05083df010e0dbc07c848d0936126424b820d03e6363410785e904ba0c8207cc0a1001e02ec2c880798a46149412b8078819706d40dc81d080f301e4065831305be10ac14840cb85d610ac15140bd80de10ac0c2407f8e3202f2029c0a125a6003c05d80a1031e014c06f952f0b720552029c00f024a08d405d818f2a5e13e427b84f10706149420f8081263603e4135805300fe032c1da4125801e02ec0c780c9046a01fc98d826a814313a428c85170142107c00780bb031e033ca9791750706037c06d807f046a4f6c13540ed883e003c03480bb031e4f5c067c24902a210bc1af40a181da03dc067823b1f3e033c07680a1024a03dc4bb41258b02033c07680a10a321a046ee811f81ee0222076c0cf0142146408f80ed025a16041ff90b300d20a6a08fc0cf0476415a08ecedd1caa3b8c1de821e81c70c2455f40d3825605fc0be82ad0de230dc0c040c18b4207e2053cac7003204da051c4c70491027e09280d3002d026e5948e6280ff02ec02b817a805f03c4a72402180420e841cd8e67046e3a22010c015046e3f3c7eb8e69005e3bea00ace8d073a4112008c3a107363a241188e74801f09bc13a8107002a01fc010800f0ade15b409281bf014d003e010809b003201fc0168015001e004404f88a3110e58ec440409f805a026c00c807f0042004404f8275020e0bf4a1c818b05a21a44355831f0dae4aec35f90ae813f12d42578afe8043026c137807f005a005413a83070ade)))) (q (q (ReplayFast.packedGroup 6 0x42dc00a80a700320a340558345086616ac2449413074e4fb2013c0150055007602f8029004600bc09e84c70db24a14278881b08d20e0c00a8525004e122c00e812302b601141c84027814e008c09e826b051a035c54a401d805e008c03d805f0db204f4a6480190916041448f8023005e04f4263805f0db200a4942846708d2208c34882250b8607bc15c401580be00bc0148023002a4bd401340158052008c36c92bd017600bc135828d1556050c40a8807100a008c36c81912576005400e402f800a00bc1a7826a805f001408d802f0026006415b8034805f00140118019005e0984348830902361b84155402f805e001408d402f803200bc05392ad063e00d691d82aa805f008c36880290a4a0064046919b2476238418b880510160c7c05b82b1017642dc90b82a501a60f2421e82190fb2105c32684910946125c0c38163050e07fa002c013000a008c00c8035000600bc019870723de1b6c1358279030a0a9419582a70c9e03940a1844b001900be00c81f7000a00d402c8049005e008c02091cb04d61b04491801908960aaa020c01903ee00bc01a8005030a00e402480390032111ca8a826b051a3264360844b0fd2248c90d828e806b004c00c82790052004c0118035008200cc00c82ab014e00e405d826b00ae016c141824923ce01dc15640418046004c0148035007202ec0538019055607dc02781c2806b111c291813d09860694acd893b2c42139c22582a904d63d940198074805f004c01740178266005a014c00506d9004e002836d172e0cc2008c145002e0cec6be4005800a019400c800f0176004413c40078b9e0922002c11b0086001c0098029001e029c13584010092001432b8425234a0c1482c40298046397c00980a7000e09ac02180190052092403691a5017500a600980a7000e010c00c89ed25a600bc2758283054e09341554013800e09ac02185170026041c01a86db005217dc31c84250b5a19ac41287db278e0c0201ac00f006a004c0838517000e09ac02184010032012400284250b5a19bc47f8825104e02fc3ed880106a24f1c36082490502490c11540358026041c28b800704d6010c20092930092001421285ad0cde20943ed93c728220922009c013008200a628b80030a8a02ea009c517000e010c32e863900261b6c2fb828d02ca0c02009c0430c72197428b800704d6004c014824906fe4f1c2d587df246a249c14640298086008c00c959b28220aec3e983508027001c02184250c72145c13583c10032004c1249411006a09e2009c6c106fe16ac25c86dd26e24c2440086ff0051001e02183c10a22008c0038639084a01a422b8249278e1f743ed87d7104a2f4c102810700de099405380132396012a037c03300bd01a600c80332a2a029c00386390802197432b8043084a390c0fb85fd084a0f042888701080e17040bc83e080bf00640fb400780461b4401984c10086006402484551ebe50dc12488b70df61a442d087470fea0b4c30d80bf000d010e1ab805f0086012420080190622195c228908b20b210a4124404386ae3f341ab8515012e006413c835700be02fc00c8043264e0aaa021c0330efa425c135828d0032010c4d282aa80bf0c741ab405980720612028c0030a95011e00b809f0d9a300a020c00f009100d632180348047008c018c00f0175008e00c865d06aa011c011805104d60a34361845f095e017c05394270d2e00c411583430a4204d48cc87ef0efe041c40087f700b21b9c1be80c1049100c6028826b0cba0a341aa80470046017c0538697003206942258fcd067e0a248f382490bb60104018811304ce18e421281070682491a02fc26b0006017c0d2844b1b420d4413381e5020d017e001865d051a143413586c30032178412485ab00be171c9cc869100e1017e135801900dd014e8f396010b12029a028c051008e1dcc053805300a2011c0d28355004600cc11083af0cba006402f9621088e0c4432b8f7c80bf0d54011804700660ebc11084c1020e077402881a50a46139c0804051808e00cc0118355003201443fa822b06a2117c258812f0a3e1b248d0885710b2425c8c2918d0fee1ca4466837d020e017c124839312c5017e42b90970e520d8426085cf10a101461aa8023008e00cc00c805f049201e41d7801928fe01a43c287ed10be468416981eb03ce2694028872880bf0d54011804700660ebc00c807f097651fc0348785230a217ca0e837923420824083828b0496017a03fc033003201e631982ba80df01bc8cc822b06a2563caea406f8efe1e14400885f2baa468415d40698efe21648cc91a106a10146348836117fa041a011c04729fe011c61a8b97033e0d54124801700a209ac89c80230b5e041c02fc0a700a70c641334023814e006418880530126008c364832f085e17f409440538032014c41287db228e4f1c8d0830280a7029c32e80190852199c10285fd020e0c0c3c4870105b2080a028c0170492011c61a8b9706aa006436185ab0972014441d95db008e2e5c61a8249002e00641aa8051104a16ac25c86c310761bbc170926302da120c5cb82df05b6130c0cd405186221f6c8a391a119ca4f1c16e404786620d54017832d008e046ca2b9199216e20142388cda808f0d54017832d07a206b4a2b811a80871a4434b80a7007f000c0e94031800600c201ec0030b8d) (q (ReplayFast.packedGroup 6 0x140cf800d01760c7401c845b008606147c9854108420462006c005033e002401989c304d6009497580a70342010c8f381190a761a5c006929505da00d2006c0090066270c0128005033e09ac28581a10086479c2fe81190a764a5401a906f007e20f426a9400800b00cc135800d005e004c053800913861a5c2858005007604ac17f912b020a005400780bb00120bfcb05830f0f6a17144008020802b002401989c3005e04ac135800d0026029c2858697000a00ec17f80150a2a010cae68030807f1a5c22f86c320de4cfc469883b00c249941b084e506fa016200ac02f001e00cc00680131e0e561c13580091386029c34b850b0176009429c8493023216ac0298043000a00ec17f801525e61cdc1b0870d05960382012c03304d60c14228805300850056004803304d60bfc05d86552c16111c3da85391002465408c4013801204ac019826b0046145c9cc80130d661aac0f78005030a00ec17f8908801b00240a48033138609ac011814302ae048434e810f292a145c06893990026014418f82f9002a00bc40f800c802b1b6c28b819f0a7e111c76f400980120102005c0e3003601a40048041002a046c019802905ee02ec01280352396029c375885f0f76002a012d1a105ca04bc42c918d105609da00ac52b0012010483688110f76000401a8069002a002c0148267020e1d6417d960b005d00562958009008241b440887bb00d2008c0d58015017609a40238107036200a200ac52b000200d400481ab028a010483688110f7620243c886d100d2095c0058029067635640ed80150092099c08382fb040d005613380df003e166a005c1b104ed002600580150236001401d8001006a015455f8009004a4abc0078dd7032e02ec0148b07005d00960348267004a09ac002800b002a00ec0008035157e04f408382fd007e059cad880a2804b09ac002800b002a00ec0008035157e04f4034803d020e0bf401f8167014609bc02f4009800a2afc03480a704ce001401d80150236000401a800b001209ac26492af0da200940cb810520da00bc411880b0d22485c11285a1001e1c542828005007602ec06185652a1e19a40c2841f05d218b40624009800a00ec0838015000200d408d82fd048a00fc01480090eb200ba032c005007600a419e87ff23fd01560a18005007a041c55f800500760bbc00a8001006a04f408d800b007e4abc0af816704d6041405185b102ed00fe002803b002a046c0cb906d2c1a00ba01ec06904cd009626491c0802b002c0d28fcd0086573c182845b088e02ec0c2802504d600548d280a6804b02ec2618033255e00a401a939b294200ba00ac1a50986445428b80290a76005422381848017002c03e80f103ae050a005c00b0037001401d400b80d601cc011800b034a006c09c813f01ba123a00dc00b034a130c03e80252236006a012c02f036601f4083800b034a0094261801900c2041455f803d266e02ec813947d008500f601e826a803700bc083803505c600fc019801b00520424053403f84d600bc01ec00924fa029a012c5b10b5e09ac99b80ba801706cc03e81070236036c00c8abf20da202491a85010966018400780f5017610cc2d7814f07522794316837d08360612000c11b0002029c012800b00820004053811b00322afc280803d04d658ec17386c30d2e00bca3991e92c36065c09c8105108a01c48b782711eae08740c2403d80160104000802b0236006455f8069007a00bc0338276807b008c0f180bb0d9a132408d81970272420c0b391fd020e01cc0d98055012a0612005c001014e006455f8023023601dc963819d004a09ac023802e8003046c0008041001e01da000c11b00322afc28084ab057e01fc00c8abf0236019415f8197027201c40008691053e010c01e806c800301940cb813900e2006455f8001023641b440887bb00d20afc01f80430016050c2e29241020d01c605181b302c101b6036807880cb046c00c8abf00d20414040804100f602c4038403f80ca00fc3b8807880e3208c038869106c201ba040c4ab01f501ee00c8abf0236140425582bf00f601fe017963b258609ac105802880f7006455f8043020a046c9e181b3014604c2012c0190616009203cc2552565000615f800080ef0b9403b80a726b2318203bc0bb099a2184014803d008501d60e3826d0092001c37c4047875a011a038c4ab06450006000833480df000c2b3406d8006042a034c00303c1019600182ce80bf0e3c2ec405d8776092202dc3b3049101661da824880af1134124404f88860922025c387049101262628248808723bc156404191ea0aaa01ac8f7055d00be48e8278805324140fb402785660064445402382220a9200ec2b50032223a00ac4290599004e001805d2ad1001600c8005002609e2002c00502360054393800f00923264402906d08e203fa00ac507004600bc09e816b0a42006400a80a700be1b6400e8249096614c4402880b242e5324013810507020acc48f81e108be2a541918823278609ac2b883670d221c54389869503c602ec11284e3086616840458667014a1d741ac4027804e008c02f86d9005e04f4a648507003a092425985311016485c0148525006a13240f180bb22b64e8c219807d00e60364079810702821e5c3168204806b003c1358507003a092425985311016485c4048801100a) (ReplayFast.packedGroup 4 0xbc0a28011030a10ac31c801508ee19bc36c833b0b42005c009804904d6415401e8106802f003c05d8005023600440c2842b0c72006c23b866d0bee002497f88050fb6001c0178001006a005419d8145001a008c1be804b24ce103402180b7032a41fc034804d10d1004e29484a700ba007c06c8df48023006c003802f0032004c19e80050036000400880348027052c003802f001a003c05d801b000a046c0048013002e012413580e305fe3be200bc0050036000401a81450a52002425380170da2051c014401389e2032420b4007801a003c05d801b000a000401a8009023612dc09580c3064e0614424834d02ba052c17f810704d60124003914d00b61a4411380e2801b003c05d801b000a046c006802f0186004a006c41f002a001400d8001006a003405b8020802b001408d800925fe202c90b88110f7620148a3800f0176006c00c801d004e00a438286370e5a274caa08015069a1bfc135804305e2436435781428043051419d80f70325005631b83290e5a06c43819541272219bc33686c70ad217e48b1400d801a004e0278184801b001408d8009083e4bfc40287db001e02ec96a805700850016006800901c600140058143021e00aca8a830508a2111c021818d0309001600d8005005209ac00695410011003601680ba800b))) (q (ReplayFast.packedGroup 3 0x2ec4688809246a2004219801b001212dc17f91b50b564afc242944f074611ac0714011896e5874404918510020bfc8f48697264a122488086e8801b001408d8107001a0044032826a80230024002811b0036001c0838015017600440068029096e5054053961d10221eec0d8401580c6234421985af101248d48c293d108f10046004801b020e0bec0038063000a004408d401382860c2c00d401182860264071400d8012006c17d800700c600140008035023612dc011800d0a6202e43b78809005e09ac3c881450676011c7b280bb03b6081a006c005023614040714007801e02ec002801b000200d408d800d000e) (q (ReplayFast.packedGroup 2 0x1b44001811b000e003c05d88d1100e425c004814901c6005c1788143038e1abc03a81bb04c6010c02280b300dd006600a826b000a046c003800f0176234440291470036000401a801900121224095802f16420cf496b8028802f001408d8007001e02ec2198009006e043c0058142802b001408d8007001e) (ReplayFast.packedGroup 1 0x12001408d801b000e0004053800304d6004407140038002029c00580128003006400680050036000401a801504d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35320 : (runProg 6 (evenMask 217) (s35320,get4 s35320 0) p35320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35320 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨Z1005,Z5001,Z1005,Z1005⟩,⟨Z1996,Z5452,Z1996,Z1996⟩,⟨Z2750,Z6300,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z186 72),(R Z4122 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1278,(R Z5086 u78 78),Z1278,Z1278⟩,⟨(R u43 Z2219 43),(R (R Z5655 u29 29) u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u88 Z2882 88),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4458,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R (R Z5179 u78 78) u106 106),Z1433,Z1433⟩,⟨(R u45 Z2330 45),(R (R Z5745 u29 29) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),(R Z7129 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4636,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),Z5311,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z5843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,(R Z7377 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R (R Z7632 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),Z5019,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2050,Z5481,Z2050,Z2050⟩,⟨Z2781,Z6506,Z2781,Z2781⟩⟩,⟨⟨Z247,(R (R Z4168 u78 78) u106 106),Z247,Z247⟩,⟨(R u30 Z1318 30),(R Z5126 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2238 107),Z5676,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2968,(R Z6925 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R (R Z4530 u29 29) u93 93) u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u23 Z1577 23),Z5210,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5764,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7255 u92 92),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z813,Z4716,Z813,Z813⟩,⟨Z1856,Z5359,Z1856,Z1856⟩,⟨Z2628,Z5980,Z2628,Z2628⟩,⟨Z3572,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7821,(R u65 Z68 65)⟩,⟨Z1127,(R Z5045 u106 106),Z1127,Z1127⟩,⟨Z2081,Z5507,Z2081,Z2081⟩,⟨(R u23 Z2805 23),Z6658,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4210 u29 29) u93 93),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1361,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1361,Z1361⟩,⟨(R u107 Z2274 107),(R (R Z5712 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),(R (R Z6958 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4546 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1621 u93 93),(R Z5252 u106 106),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2486 u128 128),Z5785,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3317,(R Z7304 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z904,Z4922,Z904,Z904⟩,⟨(R u45 Z1892 45),(R Z5376 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z6072,Z2666,Z2666⟩,⟨Z3633,(R Z7445 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3930 u29 29) u93 93),(R (R Z7847 u64 64) u128 128),Z141⟩,⟨(R u23 Z1168 23),(R Z5065 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5608,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z6776 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z388 72),Z4352,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1417,(R (R Z5159 u78 78) u106 106),Z1417,Z1417⟩,⟨(R u45 Z2311 45),(R (R Z5729 u29 29) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3054,(R (R Z7021 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z613,Z4572,Z613,Z613⟩,⟨Z1731,Z5275,Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z5813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3412,(R Z7330 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z970,Z4961,Z970,Z970⟩,⟨Z1967,(R Z5404 u106 106),Z1967,Z1967⟩,⟨(R u49 Z2693 49),Z6178,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3684,(R Z7491 u92 92),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7612,(R u1 Z18 1)⟩,⟨(R u88 Z1016 88),(R (R Z5005 u29 29) u93 93),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2018,(R (R Z5456 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2763,Z6340,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z200 1),(R Z4144 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1301 u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z5659 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z6865,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,(R (R Z4472 u29 29) u93 93),Z466,Z466⟩,⟨(R u30 Z1531 30),(R Z5185 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2334 45),(R (R Z5749 u29 29) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3137 109),(R Z7175 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z750,Z4666,Z750,Z750⟩,⟨(R u107 Z1827 107),(R (R Z5341 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z5854 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7742 u92 92),Z35⟩,⟨(R u30 Z1100 30),Z5025,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2055,Z5487,Z2055,Z2055⟩,⟨Z2785,(R Z6550 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z276 72),(R Z4176 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u30 Z1325 30),(R Z5130 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨Z2976,(R Z6929 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4534 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u23 Z1581 23),Z5215,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5768 u106 106),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4905 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1862,(R (R Z5364 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2642,Z6012,Z2642,Z2642⟩,⟨Z3598,Z7408,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R (R Z7829 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z5052,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u72 Z2085 72),Z5593,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2819,Z6694,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z335 72),(R Z4232 u106 106),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1384,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1384,Z1384⟩,⟨(R u107 Z2278 107),(R (R Z5716 u29 29) u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3018 43),Z6966,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z565,(R (R Z4550 u29 29) u93 93),Z565,Z565⟩,⟨Z1625,(R (R Z5261 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z5792,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R (R Z7310 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z923,(R Z4931 u106 106),Z923,Z923⟩,⟨(R u109 Z1918 109),Z5381,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z6086,Z2671,Z2671⟩,⟨Z3641,Z7463,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4077 u29 29) u93 93),(R (R Z7852 u64 64) u128 128),Z165⟩,⟨(R u88 Z1240 88),(R Z5070 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5612,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6788,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4366,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1421,(R Z5164 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z5733 u29 29) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),Z7027,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4576,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1754,Z5283,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z5818,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,(R Z7351 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4980 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1981,Z5413,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z6218,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,(R Z7527 u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7618,(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5009 u29 29) u93 93),Z1025,Z1025⟩,⟨Z2032,(R (R Z5460 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2771,Z6386,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1306 u93 93),(R (R Z5096 u78 78) u106 106),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2228 107),Z5664,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R (R Z6877 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z477,(R (R Z4513 u29 29) u93 93),Z477,Z477⟩,⟨(R u30 Z1535 30),(R Z5189 u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2338 45),Z5753,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z7185 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z774,(R Z4688 u106 106),Z774,Z774⟩,⟨Z1840,Z5348,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z5864,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3510,(R Z7386 u16 16),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u1 Z40 1)⟩,⟨(R u30 Z1104 30),Z5032,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2063,(R Z5494 u106 106),Z2063,Z2063⟩,⟨Z2792,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),(R Z4184 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1343,(R Z5135 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2246 43),(R Z5697 u106 106),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2987,Z6935,Z2987,Z2987⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4538 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),Z5773,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7292 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4911 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R (R Z5368 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2648,Z6032,Z2648,Z2648⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R (R Z7836 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u23 Z1160 23),Z5056,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u72 Z2090 72),(R (R Z5600 u29 29) u93 93),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2834,(R Z6715 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4272 u29 29) u93 93),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1408 u92 92),(R (R Z5151 u78 78) u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z5721 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R (R Z6991 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4556,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5265 u29 29) u93 93),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),Z5797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z930,Z4943,Z930,Z930⟩,⟨Z1943,Z5385,Z1943,Z1943⟩,⟨Z2675,(R (R Z6098 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3656,Z7470,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z176,Z4082,Z176,Z176⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2178,Z5622,Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),Z6803,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z4426 u29 29) u93 93),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1425,(R Z5168 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R (R Z5737 u29 29) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R (R Z7035 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4584,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1773,(R Z5292 u106 106),Z1773,Z1773⟩,⟨(R u49 Z2530 49),Z5830,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3437,(R (R Z7357 u16 16) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z991,(R (R Z4991 u29 29) u93 93),Z991,Z991⟩,⟨Z1988,(R (R Z5432 u29 29) u93 93),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z6262 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3713,(R (R Z7545 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,Z7624,(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),Z5014,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2046,(R Z5475 u106 106),Z2046,Z2046⟩,⟨Z2777,Z6432,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1312 30),(R Z5115 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2233 107),Z5668,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2959,(R Z6917 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z484,(R (R Z4520 u29 29) u93 93),Z484,Z484⟩,⟨(R u30 Z1539 30),Z5198,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2363 109),Z5760,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3189,(R Z7192 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z809,Z4704,Z809,Z809⟩,⟨Z1847,(R (R Z5352 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z5954,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3553,(R Z7390 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7798,(R u65 Z64 65)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨Z2077,Z5499,Z2077,Z2077⟩,⟨(R u23 Z2797 23),Z6634,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u23 Z314 23),Z4194,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5139 u29 29) u78 78) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2250 43),(R (R Z5708 u29 29) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2996 u106 106),Z6942,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4542 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1608,Z5242,Z1608,Z1608⟩,⟨(R Z2482 u128 128),(R Z5778 u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z7297 u16 16) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R (R Z5372 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2662,Z6046,Z2662,Z2662⟩,⟨Z3618,(R (R Z7422 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R (R Z7841 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u23 Z1164 23),(R Z5061 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u72 Z2094 72),(R (R Z5604 u29 29) u93 93),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2838 u87 87),(R Z6764 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4328 u29 29) u93 93),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1412,(R Z5155 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2307 45),(R (R Z5725 u29 29) u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3044 107),Z7012,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4563,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5269,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5803 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z7325 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z934,(R (R Z4955 u29 29) u93 93),Z934,Z934⟩,⟨Z1959,Z5392,Z1959,Z1959⟩,⟨Z2679,(R Z6132 u92 92),Z2679,Z2679⟩,⟨Z3675,(R (R Z7482 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z181,(R Z4100 u106 106),Z181,Z181⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5081 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u43 Z2213 43),Z5650,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,Z6813,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z401 72),Z4450,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1429,(R Z5174 u78 78),Z1429,Z1429⟩,⟨(R u109 Z2326 109),(R (R (R Z5741 u29 29) u93 93) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u30 Z679 30),Z4614,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1781 u106 106),(R Z5302 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2551 113),Z5836,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z998,(R Z4996 u106 106),Z998,Z998⟩,⟨Z1992,Z5446,Z1992,Z1992⟩,⟨Z2737,(R Z6280 u16 16),Z2737,Z2737⟩,⟨Z3719,(R (R Z7565 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7607,(R u1 Z5 1)⟩,⟨Z1009,(R (R Z5002 u29 29) u93 93),Z1009,Z1009⟩,⟨Z2006,Z5453,Z2006,Z2006⟩,⟨Z2754,(R Z6312 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z187,(R Z4124 u78 78),Z187,Z187⟩,⟨(R Z1279 u29 29),(R Z5087 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2221 43),(R (R Z5656 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u88 Z2885 88),Z6856,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z455,Z4465,Z455,Z455⟩,⟨Z1434,(R (R Z5181 u78 78) u106 106),Z1434,Z1434⟩,⟨(R u45 Z2331 45),(R (R Z5746 u29 29) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3117 45),(R (R Z7162 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4642,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z5312,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z5848,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,(R Z7378 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7709,(R u65 Z31 65)⟩,⟨(R Z1093 u93 93),Z5020,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2051,Z5483,Z2051,Z2051⟩,⟨Z2782,Z6518,Z2782,Z2782⟩⟩,⟨⟨Z267,(R Z4170 u78 78),Z267,Z267⟩,⟨(R u30 Z1319 30),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2239 107),Z5678,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2971,(R Z6926 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R (R Z4531 u29 29) u93 93) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1578,(R (R Z5211 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5765,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u72 Z820 72),Z4720,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1858,Z5360,Z1858,Z1858⟩,⟨Z2633,(R Z5990 u92 92),Z2633,Z2633⟩,⟨Z3575,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R (R Z7822 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1128,(R Z5046 u106 106),Z1128,Z1128⟩,⟨(R u72 Z2082 72),(R (R Z5587 u29 29) u93 93),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u23 Z2807 23),Z6661,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4211 u29 29) u93 93),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1362,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1362,Z1362⟩,⟨(R u107 Z2275 107),(R (R Z5713 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),Z6960,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4547 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5258 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2491 49),Z5788,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,(R Z7305 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z907,Z4924,Z907,Z907⟩,⟨(R u45 Z1899 45),Z5377,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2668,Z6074,Z2668,Z2668⟩,⟨Z3635,(R Z7449 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,(R Z4052 u78 78),(R (R Z7848 u64 64) u128 128),Z161⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5066 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5609,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4354,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1418,(R Z5161 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (R Z5730 u29 29) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3056,Z7022,Z3056,Z3056⟩⟩,⟨⟨(R Z614 u92 92),Z4573,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1742,Z5276,Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z5814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3413,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z971,Z4962,Z971,Z971⟩,⟨Z1975,Z5408,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6190,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3686,Z7497,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7613,(R u65 Z19 65)⟩,⟨Z1019,(R (R (R Z5006 u29 29) u93 93) u106 106),Z1019,Z1019⟩,⟨Z2020,(R (R Z5457 u29 29) u93 93),Z2020,Z2020⟩,⟨Z2768,(R (R Z6346 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1302 u93 93),(R Z5093 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2225 43),(R (R Z5660 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,Z4476,Z471,Z471⟩,⟨(R u30 Z1532 30),(R Z5186 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2335 45),(R (R Z5750 u29 29) u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),(R Z7177 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z752,(R Z4676 u106 106),Z752,Z752⟩,⟨(R u107 Z1828 107),Z5342,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R Z5859 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7383 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7745 u92 92),(R u1 Z36 1)⟩,⟨Z1101,Z5027,Z1101,Z1101⟩,⟨Z2057,Z5489,Z2057,Z2057⟩,⟨Z2786,(R Z6552 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z277 72),(R Z4178 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u30 Z1326 30),(R Z5131 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2243 43),Z5691,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2979,(R Z6930 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4535 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R Z5216 u106 106),Z1582,Z1582⟩,⟨Z2435,Z5769,Z2435,Z2435⟩,⟨(R Z3234 u64 64),Z7279,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4908 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R (R Z5365 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2645,Z6014,Z2645,Z2645⟩,⟨Z3599,(R (R Z7410 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R Z7831 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1140,Z5053,Z1140,Z1140⟩,⟨Z2086,Z5597,Z2086,Z2086⟩,⟨Z2821,(R (R Z6698 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z341,Z4240,Z341,Z341⟩,⟨Z1385,(R Z5148 u78 78),Z1385,Z1385⟩,⟨(R Z2294 u106 106),(R (R Z5718 u29 29) u93 93),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u107 Z3028 107),Z6967,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z573,(R (R Z4551 u29 29) u93 93),Z573,Z573⟩,⟨(R u30 Z1626 30),(R (R (R Z5262 u29 29) u93 93) u106 106),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2506 113),Z5793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7312 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z924,Z4940,Z924,Z924⟩,⟨(R u109 Z1924 109),Z5382,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,Z6088,Z2672,Z2672⟩,⟨Z3652,Z7464,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4078 u29 29) u93 93),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5071 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2175,Z5613,Z2175,Z2175⟩,⟨(R Z2863 u24 24),Z6789,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4368,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1422,(R Z5165 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R (R Z5734 u29 29) u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4578,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,Z5284,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z5819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z986,Z4981,Z986,Z986⟩,⟨Z1985,Z5414,Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6226,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7619,(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),(R (R Z5010 u29 29) u93 93),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2041,(R (R Z5461 u29 29) u93 93),Z2041,Z2041⟩,⟨Z2774,Z6392,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),(R Z4150 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5098 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z5665,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,(R (R Z6882 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z478,(R (R Z4514 u29 29) u93 93),Z478,Z478⟩,⟨(R u30 Z1536 30),(R Z5192 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2339 45),Z5754,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u30 Z3165 30),(R Z7186 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z775,(R Z4692 u106 106),Z775,Z775⟩,⟨Z1841,Z5349,Z1841,Z1841⟩,⟨(R u113 Z2605 113),Z5869,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z42 1)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨Z2066,(R Z5495 u106 106),Z2066,Z2066⟩,⟨(R u23 Z2794 23),Z6616,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z292,(R Z4186 u78 78),Z292,Z292⟩,⟨Z1353,(R Z5136 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2247 43),Z5700,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,(R Z6936 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4539 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u23 Z1592 23),(R (R Z5236 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5774 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3248,(R Z7293 u16 16),Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,(R (R Z5369 u29 29) u93 93),Z1884,Z1884⟩,⟨Z2651,Z6034,Z2651,Z2651⟩,⟨Z3615,Z7417,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,Z7837,(R u65 Z117 65)⟩,⟨(R u23 Z1161 23),(R Z5057 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u72 Z2091 72),(R (R Z5601 u29 29) u93 93),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2835 u87 87),Z6724,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z381 72),Z4308,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1409 u92 92),(R Z5152 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z5722 u29 29) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R Z6993 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4558,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,(R (R Z5266 u29 29) u93 93),Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z5798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7321 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z931,(R Z4946 u106 106),Z931,Z931⟩,⟨Z1950,Z5386,Z1950,Z1950⟩,⟨Z2676,Z6112,Z2676,Z2676⟩,⟨Z3660,(R (R Z7478 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4084,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1245 88),(R Z5078 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2179,(R Z5641 u106 106),Z2179,Z2179⟩,⟨Z2867,(R (R Z6805 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4427 u29 29) u93 93),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1426,(R Z5170 u78 78),Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R (R (R Z5738 u29 29) u93 93) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4586,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1778 u106 106),(R Z5299 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2532 49),Z5833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R (R Z7358 u16 16) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z992,Z4992,Z992,Z992⟩,⟨Z1989,Z5442,Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6266 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3715,(R (R Z7556 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R (R Z7626 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1067 u29 29),(R Z5015 u106 106),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2047,Z5476,Z2047,Z2047⟩,⟨Z2778,Z6436,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),(R Z4158 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1313 30),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2234 107),Z5669,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,(R Z6918 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z488,(R (R Z4524 u29 29) u93 93),Z488,Z488⟩,⟨(R u30 (R Z1541 u29 29) 30),(R Z5202 u106 106),(R u30 (R Z1541 u29 29) 30),(R u30 (R Z1541 u29 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5761,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3205 u128 128),Z7200,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z810,Z4708,Z810,Z810⟩,⟨Z1849,Z5353,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z5956,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3557,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R (R Z7802 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u30 Z1115 30),(R Z5042 u106 106),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2078,Z5500,Z2078,Z2078⟩,⟨Z2801,Z6638,Z2801,Z2801⟩⟩,⟨⟨Z315,Z4196,Z315,Z315⟩,⟨(R Z1357 u92 92),(R (R (R Z5140 u29 29) u78 78) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z5709 u29 29) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2997 u106 106),(R (R Z6945 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4543 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1617,Z5246,Z1617,Z1617⟩,⟨Z2483,Z5779,Z2483,Z2483⟩,⟨(R Z3261 u128 128),(R Z7301 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z5373,Z1888,Z1888⟩,⟨Z2663,Z6048,Z2663,Z2663⟩,⟨Z3619,Z7440,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R (R Z7842 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u23 Z1165 23),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u72 Z2095 72),(R (R Z5605 u29 29) u93 93),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2839 u87 87),(R Z6766 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4336,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1414,(R Z5156 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2308 45),(R (R (R Z5726 u29 29) u93 93) u106 106),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),(R (R Z7015 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z593,(R Z4566 u106 106),Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),Z5807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z7326 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z936,Z4958,Z936,Z936⟩,⟨Z1962,Z5393,Z1962,Z1962⟩,⟨Z2680,Z6152,Z2680,Z2680⟩,⟨Z3680,Z7483,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,⟨Z1254,(R Z5083 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z5652,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2873 88),Z6814,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4451,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5176 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2327 109),(R (R (R Z5742 u29 29) u93 93) u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7077,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u30 Z688 30),Z4616,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1782 u106 106),Z5308,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2552 113),Z5837,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z7372 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z999,Z4997,Z999,Z999⟩,⟨Z1993,Z5447,Z1993,Z1993⟩,⟨Z2746,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2746,Z2746⟩,⟨Z3722,Z7584,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z7608,(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),(R (R Z5003 u29 29) u93 93),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2008,(R (R Z5454 u29 29) u93 93),Z2008,Z2008⟩,⟨Z2759,Z6332,Z2759,Z2759⟩⟩,⟨⟨Z191,(R Z4128 u78 78),Z191,Z191⟩,⟨Z1283,(R Z5089 u78 78),Z1283,Z1283⟩,⟨(R u43 Z2222 43),(R (R (R Z5657 u29 29) u93 93) u106 106),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),Z6858,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,Z4467,Z459,Z459⟩,⟨Z1437,(R (R Z5182 u78 78) u106 106),Z1437,Z1437⟩,⟨(R u45 Z2332 45),(R (R Z5747 u29 29) u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R (R Z7166 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4644,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5316 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z5852,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z7379 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R (R Z7726 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5021,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2052,Z5484,Z2052,Z2052⟩,⟨Z2783,(R (R Z6530 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z270 u8 8),(R Z4172 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u30 Z1320 30),(R Z5128 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2240 107),Z5679,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2972,(R Z6927 u16 16),Z2972,Z2972⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R (R Z4532 u29 29) u93 93) u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1579,Z5213,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5766,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7270,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u72 Z821 72),Z4732,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1859,Z5361,Z1859,Z1859⟩,⟨Z2634,(R Z5992 u92 92),Z2634,Z2634⟩,⟨Z3578,(R Z7401 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7823,(R u65 Z70 65)⟩,⟨Z1131,Z5047,Z1131,Z1131⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨Z2815,Z6674,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4212 u29 29) u93 93),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1371,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1371,Z1371⟩,⟨(R u107 Z2276 107),(R (R Z5714 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),Z6963,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4548 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1623 u87 87),(R (R Z5259 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),Z5789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z908,(R (R Z4926 u29 29) u93 93),Z908,Z908⟩,⟨(R u45 Z1904 45),Z5378,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2669,Z6078,Z2669,Z2669⟩,⟨Z3637,(R Z7451 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4073,(R (R Z7850 u64 64) u128 128),(R Z162 u8 8)⟩,⟨(R u88 Z1238 88),(R (R Z5067 u78 78) u106 106),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5610,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z6780,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z390 72),Z4356,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1419,(R Z5162 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z5731 u29 29) u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,Z7023,Z3067,Z3067⟩⟩,⟨⟨(R Z615 u92 92),Z4574,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1745,(R Z5279 u106 106),Z1745,Z1745⟩,⟨(R u113 Z2519 113),Z5815,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3415,(R (R Z7343 u16 16) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R Z983 u87 87),Z4963,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1976,Z5409,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z6194 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3688,(R Z7523 u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7614,(R u65 Z20 65)⟩,⟨(R u88 Z1021 88),(R (R Z5007 u29 29) u93 93),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2021,(R (R (R Z5458 u29 29) u93 93) u106 106),Z2021,Z2021⟩,⟨Z2769,(R (R Z6348 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1304,(R Z5094 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R (R Z5661 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z6874,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨(R u30 Z1533 30),(R Z5187 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2336 45),(R (R Z5751 u29 29) u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3143 109),(R (R Z7178 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z772,(R Z4680 u106 106),Z772,Z772⟩,⟨Z1833,(R Z5346 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z5860 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R Z7384 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u1 Z37 1)⟩,⟨Z1102,Z5029,Z1102,Z1102⟩,⟨Z2060,Z5490,Z2060,Z2060⟩,⟨Z2787,(R Z6554 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4180 u78 78),Z283,Z283⟩,⟨Z1341,(R Z5133 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R Z5695 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2983,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4536 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u23 Z1589 23),Z5218,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2456 u64 64),Z5770,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R (R Z5366 u29 29) u93 93),Z1869,Z1869⟩,⟨Z2646,Z6022,Z2646,Z2646⟩,⟨Z3601,Z7412,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R (R Z7832 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R Z1146 u94 94),Z5054,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u72 Z2088 72),(R (R Z5598 u29 29) u93 93),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2827,(R (R Z6700 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z344,Z4262,Z344,Z344⟩,⟨Z1397,(R Z5149 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2297 45),(R (R (R Z5719 u29 29) u93 93) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3031 107),(R (R Z6970 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z579,(R (R Z4552 u29 29) u93 93),Z579,Z579⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5263 u29 29) u93 93),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z5794,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z7315 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z926,(R (R Z4941 u29 29) u93 93),Z926,Z926⟩,⟨(R u109 Z1925 109),Z5383,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z6090,Z2673,Z2673⟩,⟨Z3653,(R (R Z7467 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4079 u29 29) u93 93),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u88 Z1242 88),(R Z5072 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2176,Z5615,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),Z6790,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z394 72),Z4422,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1423,(R (R Z5166 u78 78) u106 106),Z1423,Z1423⟩,⟨(R u109 Z2317 109),(R (R Z5735 u29 29) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3076,Z7031,Z3076,Z3076⟩⟩,⟨⟨(R u45 Z631 45),Z4580,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,Z5290,Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z5821,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,(R (R Z7354 u16 16) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z988 u87 87),Z4986,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1986,Z5415,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,Z7539,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R (R Z7622 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),(R (R Z5011 u29 29) u93 93),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2043,(R (R Z5462 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2775,(R (R Z6398 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),(R Z4152 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1308 30),(R Z5099 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2230 107),(R Z5666 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2952,(R Z6901 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z480,(R (R Z4515 u29 29) u93 93),Z480,Z480⟩,⟨(R u30 Z1537 30),Z5196,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2357 109),(R Z5755 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u30 Z3176 30),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨Z1843,Z5350,Z1843,Z1843⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,(R Z7388 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u1 Z44 1)⟩,⟨(R u30 Z1112 30),Z5035,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2072 u8 8),(R Z5496 u106 106),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2795,(R (R Z6628 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z298 u78 78),(R Z4188 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5137 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2248 43),Z5701,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2993 u106 106),Z6940,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4540 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,Z5237,Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5775 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3252,(R Z7294 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,(R (R Z5370 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2652,(R Z6038 u16 16),Z2652,Z2652⟩,⟨Z3616,Z7418,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7838,(R u65 Z118 65)⟩,⟨(R u23 Z1162 23),(R Z5058 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2092,(R (R (R Z5602 u29 29) u93 93) u106 106),Z2092,Z2092⟩,⟨(R Z2836 u87 87),Z6725,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4324,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1410 u92 92),(R Z5153 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2304 45),(R (R Z5723 u29 29) u93 93),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u107 Z3041 107),(R Z6997 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z589,Z4560,Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5267 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z5801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7322 u16 16) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z932,Z4949,Z932,Z932⟩,⟨Z1955,Z5388,Z1955,Z1955⟩,⟨Z2677,Z6116,Z2677,Z2677⟩,⟨Z3671,Z7479,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4088,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5079 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u43 Z2211 43),Z5645,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2869,Z6811,Z2869,Z2869⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4428 u29 29) u93 93),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1427,(R Z5171 u78 78),Z1427,Z1427⟩,⟨(R u109 Z2324 109),(R (R (R Z5739 u29 29) u93 93) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7053 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4588,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1779 u106 106),(R Z5300 u106 106),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2549 113),Z5834,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R Z7359 u16 16) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z993,Z4993,Z993,Z993⟩,⟨Z1990,(R (R Z5443 u29 29) u93 93),Z1990,Z1990⟩,⟨Z2731,(R Z6270 u16 16),Z2731,Z2731⟩,⟨Z3716,Z7558,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R (R Z7629 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5017,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2048,Z5477,Z2048,Z2048⟩,⟨Z2779,Z6440,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R Z4160 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1314 30),(R Z5117 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2236 107),Z5670,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,(R Z6919 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z499,(R (R Z4528 u29 29) u93 93),Z499,Z499⟩,⟨(R u30 (R Z1544 u29 29) 30),Z5203,(R u30 (R Z1544 u29 29) 30),(R u30 (R Z1544 u29 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5762 u106 106),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4710,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1850,Z5354,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z5960,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3559,(R Z7392 u16 16),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7803,(R u65 Z66 65)⟩,⟨(R u88 Z1122 88),(R Z5043 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u72 Z2079 72),Z5503,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u23 Z2802 23),Z6646,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u23 Z317 23),Z4201,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z5141 u29 29) u78 78) u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2252 43),(R (R Z5710 u29 29) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2998 u106 106),(R Z6949 u92 92),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4544 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5247 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2484 u128 128),Z5781,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3262 u128 128),(R Z7302 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z883,(R Z4919 u78 78),Z883,Z883⟩,⟨Z1889,Z5374,Z1889,Z1889⟩,⟨Z2664,Z6058,Z2664,Z2664⟩,⟨Z3620,Z7442,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z7843,(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),(R Z5063 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2096,(R (R Z5606 u29 29) u93 93),Z2096,Z2096⟩,⟨Z2840,(R Z6774 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z386 72),Z4340,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1415,(R Z5157 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2309 45),(R (R Z5727 u29 29) u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,Z7016,Z3047,Z3047⟩⟩,⟨⟨Z606,(R Z4568 u106 106),Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5271 u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),Z5808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,(R Z7327 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u23 Z941 23),Z4959,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1964,Z5395,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6160,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3682,(R (R Z7485 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4108,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1275 u29 29),(R Z5084 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2216 43),(R (R Z5653 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R (R Z6817 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z429,Z4454,Z429,Z429⟩,⟨Z1431,(R Z5177 u78 78),Z1431,Z1431⟩,⟨(R u109 Z2328 109),(R (R Z5743 u29 29) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7087,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,Z5309,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z5839 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z7374 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z1003,Z4999,Z1003,Z1003⟩,⟨Z1994,(R Z5448 u106 106),Z1994,Z1994⟩,⟨Z2748,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2748,Z2748⟩,⟨Z3724,(R (R Z7587 u64 64) u128 128),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7611 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z1014 u24 24),(R (R Z5004 u29 29) u93 93),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2017,(R (R Z5455 u29 29) u93 93),Z2017,Z2017⟩,⟨Z2762,Z6336,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),(R Z4142 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,(R Z5090 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2223 43),(R (R Z5658 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z6863,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z460,(R (R Z4470 u29 29) u93 93),Z460,Z460⟩,⟨(R u30 Z1530 30),(R Z5183 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2333 45),(R (R Z5748 u29 29) u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),(R Z7173 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5324,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R Z5853 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R Z7380 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R (R Z7732 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1095,(R Z5023 u106 106),Z1095,Z1095⟩,⟨Z2054,Z5485,Z2054,Z2054⟩,⟨Z2784,(R Z6542 u92 92),Z2784,Z2784⟩⟩,⟨⟨Z272,(R Z4174 u78 78),Z272,Z272⟩,⟨(R u30 Z1324 30),(R Z5129 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2241 107),Z5684,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R Z6928 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z512,(R (R Z4533 u29 29) u93 93),Z512,Z512⟩,⟨(R u23 Z1580 23),Z5214,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5767,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3211,Z7272,Z3211,Z3211⟩⟩,⟨⟨Z822,(R Z4904 u78 78),Z822,Z822⟩,⟨Z1861,(R (R Z5363 u29 29) u93 93),Z1861,Z1861⟩,⟨Z2639,Z6002,Z2639,Z2639⟩,⟨Z3581,Z7407,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,Z7827,(R u65 Z71 65)⟩,⟨(R u88 Z1133 88),Z5048,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u72 Z2084 72),(R Z5592 u106 106),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2818,(R (R Z6686 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z333 72),Z4216,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1383,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1383,Z1383⟩,⟨(R u107 Z2277 107),(R (R Z5715 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3016 43),Z6965,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4549 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5260 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2499 49),Z5791,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3324,(R Z7307 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z920,Z4927,Z920,Z920⟩,⟨(R u45 Z1905 45),Z5379,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,Z6082,Z2670,Z2670⟩,⟨Z3639,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4075,(R (R Z7851 u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5068 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5611 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z6786,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4360,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1420,(R Z5163 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R (R (R Z5732 u29 29) u93 93) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4575,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1746,Z5281,Z1746,Z1746⟩,⟨(R u113 Z2521 113),Z5816,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R Z7349 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R Z984 u87 87),Z4965,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1979,Z5410,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z6206,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3691,(R Z7526 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7617 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),(R (R Z5008 u29 29) u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2022,(R (R Z5459 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2770,Z6374,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1305 u93 93),(R Z5095 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2227 107),(R (R Z5662 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z6875,Z2942,Z2942⟩⟩,⟨⟨Z475,Z4508,Z475,Z475⟩,⟨(R u30 Z1534 30),(R Z5188 u78 78),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2337 45),(R (R Z5752 u29 29) u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3145 109),(R Z7184 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z773,(R Z4686 u106 106),Z773,Z773⟩,⟨Z1837,Z5347,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z5863,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7385 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u1 Z39 1)⟩,⟨(R u30 Z1103 30),Z5031,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2061,Z5491,Z2061,Z2061⟩,⟨Z2789,(R Z6562 u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u72 Z286 72),(R Z4182 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1342,(R Z5134 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2245 43),(R Z5696 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,Z6933,Z2985,Z2985⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4537 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1590 23),Z5219,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2457 u16 16),Z5772,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3236 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1880,(R (R (R Z5367 u29 29) u93 93) u106 106),Z1880,Z1880⟩,⟨Z2647,(R (R Z6026 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z7833,(R u1 Z101 1)⟩,⟨(R u23 Z1159 23),Z5055,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2089,(R (R Z5599 u29 29) u93 93),Z2089,Z2089⟩,⟨Z2830,(R (R Z6710 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4270 u29 29) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),(R Z5150 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z5720 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),Z6988,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4554,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u88 Z1659 88),(R (R Z5264 u29 29) u93 93),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2508 113),(R Z5796 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R Z7316 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z927,Z4942,Z927,Z927⟩,⟨(R u109 Z1931 109),(R Z5384 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z6094,Z2674,Z2674⟩,⟨Z3654,Z7469,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4080 u29 29) u93 93),Z175,Z175⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5076 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2177,Z5616,Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6792 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4425 u29 29) u93 93),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1424,(R Z5167 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2321 109),(R (R Z5736 u29 29) u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4582,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z5828,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R (R Z7356 u16 16) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z989,Z4990,Z989,Z989⟩,⟨Z1987,Z5416,Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6236 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3712,Z7543,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z7623,(R u65 Z25 65)⟩,⟨Z1031,Z5013,Z1031,Z1031⟩,⟨Z2044,(R (R Z5463 u29 29) u93 93),Z2044,Z2044⟩,⟨Z2776,(R Z6412 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z231 65),(R Z4154 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1311,(R Z5101 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2232 107),Z5667,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R (R Z6916 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z483,(R (R Z4516 u29 29) u93 93),Z483,Z483⟩,⟨(R u30 Z1538 30),(R (R Z5197 u29 29) u93 93),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2358 109),Z5757,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z7191,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u72 Z808 72),Z4700,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1844,Z5351,Z1844,Z1844⟩,⟨(R u113 Z2613 113),Z5871,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3536,(R Z7389 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,Z7797,(R u65 Z63 65)⟩,⟨(R u30 Z1113 30),Z5038,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2076,(R Z5498 u106 106),Z2076,Z2076⟩,⟨(R u23 Z2796 23),Z6630,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z300,Z4193,Z300,Z300⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5138 u29 29) u78 78) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z5705,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2995 u106 106),Z6941,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4541 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1605,(R Z5241 u106 106),Z1605,Z1605⟩,⟨Z2479,(R Z5777 u106 106),Z2479,Z2479⟩,⟨(R Z3258 u128 128),(R Z7296 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4915 u78 78) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,(R (R Z5371 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2659,Z6044,Z2659,Z2659⟩,⟨Z3617,Z7419,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7839 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u23 Z1163 23),(R Z5060 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2093 72),(R (R Z5603 u29 29) u93 93),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2837 u87 87),(R (R Z6730 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4326 u29 29) u93 93),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1411 u92 92),(R Z5154 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z5724 u29 29) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4561,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5268,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5802 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7324 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z933,Z4954,Z933,Z933⟩,⟨Z1956,Z5389,Z1956,Z1956⟩,⟨Z2678,Z6120,Z2678,Z2678⟩,⟨Z3672,Z7480,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4092,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5080 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u43 Z2212 43),Z5646,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2870 88),Z6812,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4449,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1428,(R (R Z5172 u78 78) u106 106),Z1428,Z1428⟩,⟨(R u109 Z2325 109),(R (R (R Z5740 u29 29) u93 93) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7063 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u30 Z677 30),Z4604,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1780,(R Z5301 u106 106),Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z5835,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R Z7360 u16 16) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z997,Z4994,Z997,Z997⟩,⟨Z1991,Z5445,Z1991,Z1991⟩,⟨Z2734,(R Z6278 u16 16),Z2734,Z2734⟩,⟨Z3718,(R (R Z7560 u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7631 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5018,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2049,Z5478,Z2049,Z2049⟩,⟨Z2780,(R (R Z6446 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z244,(R (R Z4166 u78 78) u106 106),Z244,Z244⟩,⟨Z1317,(R Z5125 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2237 107),Z5671,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2965,(R (R Z6922 u16 16) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R Z4529 u29 29) u93 93) u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1572,Z5209,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5763,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7246,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4712,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1853,Z5358,Z1853,Z1853⟩,⟨Z2626,Z5972,Z2626,Z2626⟩,⟨Z3561,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7819,(R u65 Z67 65)⟩,⟨(R u88 Z1125 88),(R Z5044 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2080,Z5506,Z2080,Z2080⟩,⟨Z2804,(R (R Z6650 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4209 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1360,(R (R (R (R Z5142 u29 29) u78 78) u93 93) u106 106),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R (R (R Z5711 u29 29) u93 93) u106 106),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z6955,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4545 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5248,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2485 u128 128),Z5782,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3263,(R Z7303 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z894,(R Z4920 u78 78),Z894,Z894⟩,⟨Z1890,Z5375,Z1890,Z1890⟩,⟨Z2665,(R Z6062 u92 92),Z2665,Z2665⟩,⟨Z3632,(R (R Z7443 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R (R Z7845 u64 64) u128 128),Z139⟩,⟨(R u23 Z1167 23),(R Z5064 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5607 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z6775 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4350,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1416,(R Z5158 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2310 45),(R (R Z5728 u29 29) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z7018,Z3052,Z3052⟩⟩,⟨⟨(R Z612 u92 92),Z4570,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),Z5812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3403,(R Z7328 u16 16),Z3403,Z3403⟩⟩,⟨⟨Z960,(R Z4960 u106 106),Z960,Z960⟩,⟨Z1965,Z5396,Z1965,Z1965⟩,⟨(R u49 Z2692 49),(R Z6170 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3683,(R (R Z7488 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4116,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1276 u29 29),(R Z5085 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2217 43),(R (R Z5654 u29 29) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u88 Z2879 88),(R Z6840 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z437 65),Z4456,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1432,(R (R Z5178 u78 78) u106 106),Z1432,Z1432⟩,⟨Z2329,(R (R Z5744 u29 29) u93 93),Z2329,Z2329⟩,⟨Z3105,Z7120,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨(R u43 Z1789 43),Z5310,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z5842 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1004,Z5000,Z1004,Z1004⟩,⟨Z1995,Z5451,Z1995,Z1995⟩,⟨Z2749,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2749,Z2749⟩,⟨Z3733,(R Z7589 u92 92),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35320 ok35320)
