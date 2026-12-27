import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s29199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695835664408) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 7084369471799921393704) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 936823494652919816) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763)) (node (node (lf 40134926082057) (lf 864790095440904244) (lf 40134926082057) (lf 40134926082057)) (node (lf 166030416855054) (lf 7379562419573154644020) (lf 166030416855054) (lf 166030416855054)) (node (lf 131405532717199) (lf 1071954577378918414) (lf 131405532717199) (lf 131405532717199)) (lf 2023607)) (node (node (lf 7748434236364146507923) (lf 1134990677302804504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 90167738564644) (lf 2023635) (lf 2023635)) (lf 3473693)) (node (node (lf 1269907) (lf 864785690750451740) (lf 1269907) (lf 1269907)) (node (lf 105565935583414) (lf 116011228856382) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843421) (lf 1062957276011003972) (lf 1843421) (lf 1843421)) (lf 3359063))) (node (node (node (lf 1335435) (lf 100060054863900) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957384) (lf 8265060171711282511912) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772262603) (lf 7010402336126691033100) (lf 15772262603) (lf 15772262603)) (lf 8389501005)) (node (node (lf 5033517067) (lf 1008913531129298998) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 7084387493895012302902) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 846770198366470164) (lf 53331750395977) (lf 53331750395977)) (lf 16846250171)) (node (node (lf 117110136283283) (lf 6862999526919656341528) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957843482) (lf 950340894362599432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272265) (lf 1062952877293404198) (lf 15101272265) (lf 15101272265)) (lf 3457327)) (node (node (lf 1843353) (lf 837769590141796380) (lf 1843353) (lf 1843353)) (node (lf 1614019) (lf 129756532932664) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 104466221613112) (lf 1925315) (lf 1925315)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 116561319460892) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 9297978762848117375020) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 846770197829599244) (lf 114912724082885) (lf 114912724082885)) (lf 9298226494919463764140)) (node (node (lf 42334217805837) (lf 918839888039215168) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 8265060179407863906358) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329751240) (lf 1062952876085444628) (lf 123159329751240) (lf 123159329751240)) (lf 2072801)) (node (node (lf 10268893331) (lf 7822257240352062128152) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1062965519932293132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 936852087995236394) (lf 2056413) (lf 2056413)) (lf 3506491)) (node (node (lf 99517413531813) (lf 918839882200645660) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 792710509358055432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1044942878306795588) (lf 15638241477) (lf 15638241477)) (lf 3506545))) (node (node (node (lf 10134560903) (lf 864785690750451747) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 9298077842039919706156) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 855787292689154060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315699)) (node (node (lf 13892706439) (lf 1135020368882270286) (lf 13892706439) (lf 13892706439)) (node (lf 103366241058964) (lf 7822338323837052616762) (lf 103366241058964) (lf 103366241058964)) (node (lf 990910679573217428) (lf 855780697230000164) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293453)) (node (node (lf 84628054252196339615170568) (lf 8265096191712208519192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135011022429913260) (lf 116009483534372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241820701) (lf 127555160834104) (lf 6241820701) (lf 6241820701)) (lf 3457353)) (node (node (lf 100616656707719) (lf 1008922871206674460) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 792724803009429512) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 954846689523949592) (lf 155659) (lf 155659)) (node (lf 128104447402149) (lf 7084387486198430908456) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1062952875280138248) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059)) (node (node (lf 110512261111943) (lf 954870335466537012) (lf 110512261111943) (lf 110512261111943)) (node (lf 105564995944616) (lf 8265006135112823734324) (lf 105564995944616) (lf 105564995944616)) (node (lf 1071971074416656526) (lf 1062952875682791438) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1908953)) (node (node (lf 46731190509587) (lf 7822176175558769311768) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 9298167925027583557696) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023575) (lf 7674701308757696561188) (lf 2023575) (lf 2023575)) (lf 3195173)) (node (node (lf 12550627467) (lf 954857684640038940) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 129756533489772) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 130857454403688) (lf 942183) (lf 942183)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 102259078152220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181131819) (lf 6715425585324827770924) (lf 7181131819) (lf 7181131819)) (node (lf 15772246155) (lf 1071938084570038284) (lf 15772246155) (lf 15772246155)) (lf 110016824868412175078228012)) (node (node (lf 13624254603) (lf 864793387533336634) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 8264979114614571089974) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510223437) (lf 936845489449074708) (lf 6510223437) (lf 6510223437)) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 7822230218754297856024) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559979) (lf 950357387037261832) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564270233) (lf 1071986464827211814) (lf 14564270233) (lf 14564270233)) (lf 3309875)) (node (node (lf 319523) (lf 927841584031383580) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 116012436914256) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 936853181466918968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 138551552344092) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 7822257251347178405932) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 96766418944012) (lf 112713566560397) (lf 112713566560397)) (lf 131407344877774)) (node (node (lf 94567463469188) (lf 954868685058244672) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638464533) (lf 8265096208204882935862) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 936830094138802196) (lf 942163) (lf 942163)) (lf 3162371)) (node (node (lf 1237139) (lf 7527136356769936703512) (lf 1237139) (lf 1237139)) (node (lf 106115557187765) (lf 116010289102868) (lf 106115557187765) (lf 106115557187765)) (node (lf 1728667) (lf 8707800044979138199594) (lf 1728667) (lf 1728667)) (lf 3440961)) (node (node (lf 125906229469349) (lf 1135012667535654940) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 792711608869699592) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 130855843889232) (lf 15369543845) (lf 15369543845)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 954857684640038947) (lf 11208351879) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 9298167914032467279916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 7674728317161321299980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329300565)) (node (node (lf 5435940873) (lf 1135030264486920288) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930791) (lf 9298113878533520130106) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 96768030048292) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 84122774184073) (lf 810740295393411100) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592315) (lf 950357389318963242) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 104466222547006) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 1035920284480454790) (lf 6715389554328785485864) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 1071950178929688584) (lf 57729259970569) (lf 57729259970569)) (lf 7047258185) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1134996726496591896) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 7379562412976084877352) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 1071964472581062664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846250155)) (node (node (lf 756688309476966532) (lf 864791194952532022) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105564995944616) (lf 9298059832039456702516) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436465229) (lf 1071986463216599054) (lf 5436465229) (lf 5436465229)) (lf 8389615723)) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 9298113886230101524552) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 1071971071529975844) (lf 5973385241) (lf 5973385241)) (lf 3326245)) (node (node (lf 1279072873654468620) (lf 837768490630152220) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421873) (lf 116011094655026) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990885) (lf 855781789896474674) (lf 1990885) (lf 1990885)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 105557613084700) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 7822230229749414133804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 846766899294666764) (lf 44535388872717) (lf 44535388872717)) (lf 139104127590605)) (node (node (lf 13624500363) (lf 954865381221621818) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 7600923349557583544374) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 663625) (lf 801722101290909716) (lf 663625) (lf 663625)) (lf 16980484285)) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399583387) (lf 950340894631034892) (lf 103916399583387) (lf 103916399583387)) (node (lf 761883) (lf 1062946280492073002) (lf 761883) (lf 761883)) (lf 3506487)) (node (node (lf 1368227) (lf 864793387331960860) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 14161510516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 130855843004472) (lf 7047258181) (lf 7047258181)) (lf 3244397))) (node (node (node (lf 13221798021) (lf 927848736896958504) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 7527136367765052981292) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 130853696012300) (lf 114912724033677) (lf 114912724033677)) (lf 7315726417)) (node (node (lf 112161729912964) (lf 1135012670153392192) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915996995749) (lf 7527136375461634375738) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 6567806592340562624548) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 12282159239) (lf 9298023787849274884120) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021037) (lf 950367283447365652) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126020867216195738) (lf 97868346490930) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1135017065582231580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181895) (lf 792714907404632072) (lf 5302181895) (lf 5302181895)) (node (lf 6912794663) (lf 130857722937452) (lf 6912794663) (lf 6912794663)) (lf 3375485))) (node (node (node (lf 1122313) (lf 1135001672419213347) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 7822239241346715402292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504246261309063182) (lf 1071986463082381324) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 13724904574675183108148)) (node (node (lf 149538950201352) (lf 819738698689249304) (lf 149538950201352) (lf 149538950201352)) (node (lf 93696104730989123407757334) (lf 7822320312737077985344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 8560090981101837107236) (lf 581655) (lf 581655)) (lf 3293461)) (node (node (lf 14563877001) (lf 900812289282998300) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 950367284923760682) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 129754989985900) (lf 16980353237) (lf 16980353237)) (lf 3490127)) (node (node (lf 31338833174565) (lf 7527046293573482151976) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 882802293115224072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257833) (lf 878296495538143256)))) (node (node (node (node (lf 1204359) (lf 98966985670684) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 8265006128515753967656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 936823497069035528) (lf 1663051) (lf 1663051)) (lf 8389501035)) (node (node (lf 900812294652502150) (lf 954863182198259747) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 63225878470707) (lf 9298086853637220974644) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465225) (lf 846766899831537684) (lf 5436465225) (lf 5436465225)) (lf 16980599027)) (node (node (lf 83418980840616371454885892) (lf 7822194189957278826520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511056563710617616408) (lf 9298113888429124780108) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101272277) (lf 855780697364217894) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 1237135) (lf 927840484519739420) (lf 1237135) (lf 1237135)) (node (lf 12953559217) (lf 116010423058482) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 103366039339058) (lf 1990887) (lf 1990887)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 112163272884252) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 7084369473998944649260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 792724803277864972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598604)) (node (node (lf 1946263557) (lf 900825483422728227) (lf 1946263557) (lf 1946263557)) (node (lf 8929061901273685835922) (lf 7527172402059630149686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 1062930883168108564) (lf 123709085573321) (lf 123709085573321)) (lf 210014909153342)) (node (node (lf 1677910035) (lf 8264961083723387158552) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 116007872430092) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 801734199945347114) (lf 1007643) (lf 1007643)) (lf 3277113)) (node (node (lf 88253503491431971867082756) (lf 954865381221548060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 1062965524495695952) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1044939579771912254) (lf 7852564549) (lf 7852564549)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 878300894926897196) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 9298023798844391161900) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 801717707270930444) (lf 130306960629957) (lf 130306960629957)) (lf 24696914000)) (node (node (lf 122887) (lf 1135017070347386952) (lf 122887) (lf 122887)) (node (lf 846776247694688404) (lf 9298023806540972556346) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400632852) (lf 765702104391434276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 48932092846101) (lf 7822338305145354944536) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100905971885) (lf 950352990869733412) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389402717) (lf 97868346982450) (lf 8389402717) (lf 8389402717)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 1135019264605519900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 8559955857719852957704) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1071984268622495824) (lf 15638257831) (lf 15638257831)) (lf 3473789))) (node (node (node (lf 1677795333) (lf 837768490630152227) (lf 1677795333) (lf 1677795333)) (node (lf 4228210703) (lf 7379535397975390371892) (lf 4228210703) (lf 4228210703)) (node (lf 114912858267791) (lf 1071950179332341774) (lf 114912858267791) (lf 114912858267791)) (lf 974951)) (node (node (lf 10403094675) (lf 918817891967795224) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 7822338327135587500096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 103365099323428) (lf 1777863) (lf 1777863)) (lf 3490073)) (node (node (lf 1946378251) (lf 1134999473395925020) (lf 1946378251) (lf 1946378251)) (node (lf 106115691405495) (lf 130856045068330) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401323098192) (lf 936853187909517374) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424597)) (node (node (lf 57728185999399) (lf 9297933724652820332584) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 846774595607740424) (lf 128107132035271) (lf 128107132035271)) (lf 15638012073) (lf 878301993096364056))))) (node (node (node (node (node (lf 155653) (lf 878307490654584856) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 7822239234749645635624) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 882808890184990728) (lf 128107668906181) (lf 128107668906181)) (lf 16040960235)) (node (node (lf 79791760605869319544422404) (lf 878307492533633076) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1360121175145234446) (lf 7527136372163099492404) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 131405532684431) (lf 801718806782558222) (lf 131405532684431) (lf 131405532684431)) (lf 16577880247)) (node (node (lf 1220629) (lf 6346436649659320827928) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9298086860234290741312) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 936852087592583204) (lf 1728663) (lf 1728663)) (lf 3490077)) (node (node (lf 1269899) (lf 900814488306286620) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 116011631509572) (lf 1581121) (lf 1581121)) (node (lf 1843417) (lf 130855038484548) (lf 1843417) (lf 1843417)) (lf 3424599))) (node (node (node (lf 1597579) (lf 107214597963804) (lf 1597579) (lf 1597579)) (node (lf 1044931881915941000) (lf 8265096200508301541416) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980235) (lf 1071934786035105804) (lf 13758980235) (lf 13758980235)) (lf 8389500973)) (node (node (lf 9597722763) (lf 1135014320695902262) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 7379535399074901999670) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448841) (lf 801737500627714068) (lf 5436448841) (lf 5436448841)) (lf 1135045111048913082)) (node (node (lf 99516071190661) (lf 7084360455804573614104) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104749883086422042) (lf 950350789967396872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843417) (lf 8560226090190170095654) (lf 1843417) (lf 1843417)) (lf 3506479)) (node (node (lf 1843393) (lf 864791188308672540) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 14160920632) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 114361826410552) (lf 1925283) (lf 1925283)) (lf 3260771))) (node (node (node (lf 11074084997) (lf 123156241842204) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 7084387488397454164012) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 7674611223571009454092) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413527748780)) (node (node (lf 81000834017453136196747268) (lf 918841539252813888) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 9298077847537477845046) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 130854501384212) (lf 123159329734856) (lf 123159329734856)) (lf 2072769)) (node (node (lf 1253527) (lf 8264979098121896673304) (lf 1253527) (lf 1253527)) (node (lf 9224227824150619963546) (lf 950352989393338382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 1062952877561839658) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 95119098552453) (lf 927847081589604380) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 7010393326728413020168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1062957276816310340) (lf 15638241445) (lf 15638241445)) (lf 3391859))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 9298086849239174463532) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1062952875548573708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1126035163082014898)) (node (node (lf 113259295359110) (lf 1008922875703066708) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 8265060181606887161914) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 1044931881579905060) (lf 972894631594852500) (lf 972894631594852500)) (lf 3375377)) (node (node (lf 10330573028832560988168) (lf 9298113859841822457880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1135012671898681516) (lf 950352991003951142) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369933) (lf 129754184122424) (lf 8389369933) (lf 8389369933)) (lf 3342667)) (node (node (lf 127005875314855) (lf 1135023662652096540) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 7674593206973476683784) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 7822257249148155150376) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 130854501285896) (lf 128107668906121) (lf 128107668906121)) (lf 16846282987)) (node (node (lf 92919001325701) (lf 1008905283517022260) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879678120) (lf 9298023803242437673012) (lf 11879678120) (lf 11879678120)) (node (lf 1071971074416623758) (lf 7674701296663068655630) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16510681304)) (node (node (lf 29139004497941) (lf 8264898033328603856920) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 7600977402648716738632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108004269683425430) (lf 855774096939008036) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227941)) (node (node (lf 1279038238836817932) (lf 1008900880973791260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475369022) (lf 15973638320) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 130857722839148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835))) (node (node (node (lf 1089541) (lf 107214866432028) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 6862999537914772619308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 792723703766220812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127639757)) (node (node (lf 11476787339) (lf 878307492936286266) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 9297996782744185028662) (lf 102816619585683) (lf 102816619585683)) (node (lf 663629) (lf 1062946279015677972) (lf 663629) (lf 663629)) (lf 16980599021)) (node (node (lf 810731505810817156) (lf 8264952076524132401176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648939) (lf 116007603994632) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777817) (lf 801737502104109098) (lf 1777817) (lf 1777817)) (lf 3359031)) (node (node (lf 352291) (lf 954863182198259740) (lf 352291) (lf 352291)) (node (lf 46734143692805) (lf 127557510332520) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876069) (lf 104461389774904) (lf 1876069) (lf 1876069)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 774711505823563816) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 8264979109117012951084) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 103365905317900) (lf 130305886871693) (lf 130305886871693)) (lf 16040935630)) (node (node (lf 112159649513604) (lf 954870336271843392) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325255864357) (lf 9298113876334496874550) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 792724804888477732) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 12282159251) (lf 7600923333064909127704) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 116008409301012) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 1071971071932629034) (lf 2056395) (lf 2056395)) (lf 3473729)) (node (node (lf 99517413499013) (lf 927851479636181020) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 7010402333927667777544) (lf 5302198343) (lf 5302198343)) (node (lf 1062977070777794724) (lf 114361826705488) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 954857684640227372) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 6863008549512073887796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 8707800028486463782924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329300533)) (node (node (lf 5435924489) (lf 756688302966538264) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407855654) (lf 9298167921729048674362) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974937) (lf 801730897383931940) (lf 974937) (lf 974937)) (lf 3490065)) (node (node (lf 10268893321) (lf 819747494782369820) (lf 10268893321) (lf 10268893321)) (node (lf 4362592311) (lf 116009885696042) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 107764757430340) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 6862963506918730334248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 96766150508552) (lf 57729796874249) (lf 57729796874249)) (lf 7047028777) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 1135014318682636312) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 7527136365566029725736) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 8560226073697495678984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15772246187)) (node (node (lf 900803497552822404) (lf 878307492667850806) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 792723704303091732) (lf 5436465229) (lf 5436465229)) (lf 8389615675)) (node (node (lf 46731190509573) (lf 6862963498122637312024) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638497305) (lf 9298167929425630068808) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 936838890231824420) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 1279072873654419468) (lf 864790088797028380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575601) (lf 950367285460631602) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1062947375842525234) (lf 1876163) (lf 1876163)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 107215269134364) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204834) (lf 8264952087519248678956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162573) (lf 7010501415318493364236) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590573)) (node (node (lf 7453250302387237781643) (lf 1008908582051905594) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 7822284278442500816950) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794705) (lf 801722105317441556) (lf 794705) (lf 794705)) (lf 16980353213)) (node (node (lf 954862087049461892) (lf 7379517368183718068248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 950352989259120652) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 130853696258090) (lf 680011) (lf 680011)) (lf 3522871)) (node (node (lf 1400995) (lf 900822184887795740) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 950373883335802942) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 114356994572344) (lf 7047258149) (lf 7047258149)) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 1008913530189774888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 7600923344060025405484) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 96766419435532) (lf 130306960662733) (lf 130306960662733)) (lf 202317388120144)) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 7600923351756606799930) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 765702100364902436) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 1253401) (lf 7527172385566955733016) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 950373880517230612) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810525) (lf 103366039830578) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 8412526040113757855906) (lf 927853678659469340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893181639) (lf 846758102933078024) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 129754989494380) (lf 16040927463) (lf 16040927463)) (lf 3391869))) (node (node (node (lf 1677795335) (lf 1135001675037114412) (lf 1677795335) (lf 1677795335)) (node (lf 8707709976289488437388) (lf 8264961099116549947444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504246261309030414) (lf 6567779558648170446862) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 13724936101521842143284)) (node (node (lf 149538950184968) (lf 837753097467166744) (lf 149538950184968) (lf 149538950184968)) (node (lf 93696104730988573316399126) (lf 8265042170506912530496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 974871) (lf 8707664933691781955620) (lf 974871) (lf 974871)) (lf 3375385)) (node (node (lf 972861642219094152) (lf 918826688060915740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341815) (lf 950373881993625642) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 15973449904) (lf 16980353229) (lf 16980353229)) (lf 3539279)) (node (node (lf 22542605918217) (lf 7600833269868454576168) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 936845488643768328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638241481) (lf 810731499300347928)))) (node (node (node (node (lf 1335431) (lf 107214463729692) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957412) (lf 9298023796645367906344) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302231115) (lf 1071984263790657544) (lf 5302231115) (lf 5302231115)) (lf 7315742797)) (node (node (lf 900812294652502148) (lf 954863182198366262) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92484965266054652776169490) (lf 8265096207105371308084) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223439) (lf 7674584206371291693076) (lf 6510223439) (lf 6510223439)) (lf 16980599019)) (node (node (lf 83418980840616371656237060) (lf 8264916047727113371672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 9298167931624653324364) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1044931881714122790) (lf 14564368585) (lf 14564368585)) (lf 3326251)) (node (node (lf 1564815) (lf 954862082686615580) (lf 1564815) (lf 1564815)) (node (lf 1581245) (lf 14161510456) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 936846586813218866) (lf 1892547) (lf 1892547)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 113260637044764) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7379517379178834346028) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1071947980174835724) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1135037413930598572)) (node (node (lf 3020136461) (lf 900825489529700416) (lf 3020136461) (lf 3020136461)) (node (lf 1482805) (lf 8265042165009354391606) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 81371645542420) (lf 123709085556937) (lf 123709085556937)) (lf 25636585534)) (node (node (lf 1677910023) (lf 9297978751853001097240) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109995) (lf 116011094343692) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388744587329562) (lf 1062942977796014122) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3309881)) (node (node (lf 88255274378863047984037892) (lf 1008908577555300380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 130856045379664) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1062953978281427006) (lf 7852564517) (lf 7852564517)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 878301994438541356) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 8265042159511796252716) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 103363488710668) (lf 121509793800333) (lf 121509793800333)) (lf 7852679219)) (node (node (lf 5301723143) (lf 1008918479804039244) (lf 5301723143) (lf 5301723143)) (node (lf 103366241173668) (lf 7822320309438543102010) (lf 103366241173668) (lf 103366241173668)) (node (lf 121510330671253) (lf 801737501701455908) (lf 121510330671253) (lf 121510330671253)) (lf 3293449)) (node (node (lf 10330428896601853558792) (lf 8265060162915189489688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864795044787683500) (lf 116010289233956) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510321693) (lf 12617908280) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 1368103) (lf 954876376337989660) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 792723703497785352) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 1071986467645784144) (lf 16577847527) (lf 16577847527)) (lf 3506557))) (node (node (node (lf 2751668233) (lf 837768497676632116) (lf 2751668233) (lf 2751668233)) (node (lf 166030416887846) (lf 7822257255745224917044) (lf 166030416887846) (lf 166030416887846)) (node (lf 131405666967695) (lf 103365905334286) (lf 131405666967695) (lf 131405666967695)) (lf 974903)) (node (node (lf 12013707411) (lf 927825091356753944) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 8265060184905422045248) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 855774093315080228) (lf 2023641) (lf 2023641)) (lf 3375389)) (node (node (lf 3959660571) (lf 810742494416699420) (lf 3959660571) (lf 3959660571)) (node (lf 12953575611) (lf 116009886187562) (lf 12953575611) (lf 12953575611)) (node (lf 193520556802136) (lf 130854635831358) (lf 193520556802136) (lf 193520556802136)) (lf 3473749)) (node (node (lf 57727112241161) (lf 7084360464600666636328) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 7674647250169005228040) (lf 128106595147913) (lf 128106595147913)) (lf 1049465172316979368) (lf 878304192119652376))))) (node (node (node (node (node (lf 90119) (lf 927848735823216664) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 8264961092519480180776) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 936852085713534984) (lf 128106595131529) (lf 128106595131529)) (lf 16846266603)) (node (node (lf 92919001325703) (lf 918841538447507508) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751766697) (lf 7600923348458071916596) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071971074416656582) (lf 130851413622798) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577781943)) (node (node (lf 15944596496403) (lf 6715371531134182948888) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772813353) (lf 8265096213702441074752) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023623) (lf 1062952877159186468) (lf 2023623) (lf 2023623)) (lf 3522845)) (node (node (lf 1532059) (lf 918828887084204060) (lf 1532059) (lf 1532059)) (node (lf 175926223028280) (lf 116012436815952) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843409) (lf 1044949474571255888) (lf 1843409) (lf 1843409)) (lf 3473751))) (node (node (node (lf 1335443) (lf 102258473984028) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9298113868637915480104) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 792714907673067532) (lf 15772278987) (lf 15772278987)) (lf 7315497005)) (node (node (lf 10403029131) (lf 864793387331960867) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 7527109351664846848054) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 96766955814932) (lf 5436448841) (lf 5436448841)) (lf 2072701)) (node (node (lf 117108257235077) (lf 7379508360984463310872) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124557991190806554) (lf 950352988990685192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272217) (lf 1071971071664193574) (lf 15101272217) (lf 15101272217)) (lf 3522863)) (node (node (lf 15033958552) (lf 900819985864507420) (lf 15033958552) (lf 15033958552)) (node (lf 1663171) (lf 116011228954686) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 129754989428792) (lf 1990851) (lf 1990851)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 123158389325852) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1071950179198124044) (lf 114912724082829) (lf 114912724082829)) (lf 131407344877774)) (node (node (lf 112711552835723) (lf 927847087293972544) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 8265069186607118663734) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 103364026073108) (lf 1728595) (lf 1728595)) (lf 1843393)) (node (node (lf 10268893319) (lf 9297996766251510611992) (lf 10268893319) (lf 10268893319)) (node (lf 9224218816401005428890) (lf 950350790772703252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 7674701312056231444522) (lf 1728715) (lf 1728715)) (lf 3375425)) (node (node (lf 125905692598437) (lf 954868679756480540) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 7674476113383164837896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1044949475376562256) (lf 15906676933) (lf 15906676933)) (lf 3178869))) (node (node (node (lf 13355786375) (lf 864785690951942188) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 103363489202188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329415253)) (node (node (lf 1006739465) (lf 1008922877850550356) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930803) (lf 7822347331036307374138) (lf 34638441930803) (lf 34638441930803)) (node (lf 990909030104334484) (lf 1062946280089419812) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408145)) (node (node (lf 10330573028832560971784) (lf 9298167903037351002136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 116011094556710) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 15973351480) (lf 6241755165) (lf 6241755165)) (lf 3375437)) (node (node (lf 819747502366670982) (lf 1135030259721961500) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874309) (lf 1071947979906400264) (lf 57729796874309) (lf 57729796874309)) (lf 1908841) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1008895936929988632) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 8264979106917989695528) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 7674701293364533772296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943819)) (node (node (lf 110511187370117) (lf 1008913530995081268) (lf 110511187370117) (lf 110511187370117)) (node (lf 12886352044) (lf 7822320306140008218676) (lf 12886352044) (lf 12886352044)) (node (lf 1071970524325265550) (lf 1071971070053580814) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056315)) (node (node (lf 46731190542357) (lf 9297915701458217795608) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 8265060189303468556360) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 8560226089090658467876) (lf 6510288981) (lf 6510288981)) (lf 3260709)) (node (node (lf 10478164980977407000588) (lf 1135001672419213340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 14161412212) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 129754184188012) (lf 1892581) (lf 1892581)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 105557411520540) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 7084360466799689891884) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 6567779557548658819084) (lf 1679437) (lf 1679437)) (lf 139104127639725)) (node (node (lf 13624270987) (lf 927848738104918074) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 7379562420672666271798) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223433) (lf 130853696077844) (lf 6510223433) (lf 6510223433)) (lf 16980598973)) (node (node (lf 954846693886673028) (lf 9297969744653746339864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 116011094310920) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 96768432209962) (lf 761931) (lf 761931)) (lf 3408183)) (node (node (lf 417827) (lf 1008906378532012060) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 129756533588076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 936856480001851448) (lf 7315726437) (lf 7315726437)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 864783498371137576) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 9297996777246626889772) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 936845488912203788) (lf 121510062301381) (lf 121510062301381)) (lf 16040902862)) (node (node (lf 112161729912970) (lf 1008911880586788928) (lf 112161729912970) (lf 112161729912970)) (node (lf 64325255864341) (lf 9298167919530025418806) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 7674593222366639472676) (lf 1728707) (lf 1728707)) (lf 3219847)) (node (node (lf 1237127) (lf 7822284261949826400280) (lf 1237127) (lf 1237127)) (node (lf 103916399665325) (lf 116011094409236) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663131) (lf 1071984266072358954) (lf 1663131) (lf 1663131)) (lf 3506497)) (node (node (lf 125906229502117) (lf 954873077803057180) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912811079) (lf 7674485120582419595272) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 1062977068025610344) (lf 7047274535) (lf 7047274535)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1008900885470511148) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 7084369478396991160372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1071971069919363084) (lf 1695823) (lf 1695823)) (lf 68727329169461)) (node (node (lf 1225023080049508360) (lf 774702701744455704) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855638) (lf 7527172407557188288576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 846774597486788644) (lf 729111) (lf 729111)) (lf 3522833)) (node (node (lf 10268876937) (lf 837761893560287260) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 116011094589482) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 114361827197008) (lf 16980386013) (lf 16980386013)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 7084324435803647606824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 103365905285128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282128667113555558440) (lf 89620398440472)))) (node (node (node (node (lf 1597573) (lf 92369915805724) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 7600923341861002149928) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 8707800026287440527368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224444023324234301610)) (node (node (lf 900812293645844612) (lf 900819985864507427) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 32439284441139) (lf 8265060178308352278580) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 6567779561946705330196) (lf 53331750412361) (lf 53331750412361)) (lf 1007731)) (node (node (lf 46732801187861) (lf 7084324427007554584600) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953443865) (lf 8265069198701746569292) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 96768163774502) (lf 6510288921) (lf 6510288921)) (lf 3211559)) (node (node (lf 1269903) (lf 900818886352863260) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 1044951123972915250) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 97864319959090) (lf 1876131) (lf 1876131)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 109964249595932) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 9297969755648862617644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551661581) (lf 7674584201973245181964) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845)) (node (node (lf 1155085) (lf 1008913531397734458) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 103364025581588) (lf 114912858317001) (lf 114912858317001)) (lf 1139548160517701820)) (node (node (lf 954862087250813060) (lf 7527091320773662916632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 116010289037324) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 96768432701482) (lf 1007691) (lf 1007691)) (lf 3178809)) (node (node (lf 1466531) (lf 918836583665713180) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 950373883738456132) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 129750157590584) (lf 7315693637) (lf 7315693637)) (lf 3342701))) (node (node (node (lf 1105927) (lf 810742494416699427) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 801717703244398604) (lf 121510062301325) (lf 121510062301325)) (lf 24696946792)) (node (node (lf 122891) (lf 927851487487967304) (lf 122891) (lf 122891)) (node (lf 99517816152213) (lf 7822284280641524072506) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 846770199440212004) (lf 64327135043605) (lf 64327135043605)) (lf 3326211)) (node (node (lf 31337759301653) (lf 7822320290746845429784) (lf 31337759301653) (lf 31337759301653)) (node (lf 139101174472885) (lf 1044951121959649300) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321749) (lf 855781797546934322) (lf 6510321749) (lf 6510321749)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 954875276826345500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 7231790284410349322248) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 8560226103384309628990) (lf 16577798375) (lf 16577798375)) (lf 3416479))) (node (node (node (lf 2751537159) (lf 1135014320024813612) (lf 2751537159) (lf 2751537159)) (node (lf 4228210727) (lf 9297978767246163886132) (lf 4228210727) (lf 4228210727)) (node (lf 114912858300615) (lf 1071946880797409294) (lf 114912858300615) (lf 114912858300615)) (lf 2023543)) (node (node (lf 3422724115) (lf 864774695634042904) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 9298059838636526469184) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557378146326) (lf 1071954578855313444) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3408153)) (node (node (lf 1269787) (lf 954855485616750620) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1044951123436044330) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 12617908340) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 57727112241189) (lf 7822194198753371848744) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1044931879700856840) (lf 114912455614661) (lf 114912455614661)) (lf 15638241449) (lf 810731500307120152)))) (node (node (node (node (lf 1597575) (lf 100059182293020) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 7822320299542938452008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291179273090748661770) (lf 1071986462813945864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389501029)) (node (node (lf 2885787659) (lf 954870335600754742) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 9298113875234985246772) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223439) (lf 738671710534139924) (lf 6510223439) (lf 6510223439)) (lf 16980598971)) (node (node (lf 99516071190675) (lf 9297933715856727310360) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115755) (lf 9298113889528636407886) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 130853696225318) (lf 1777877) (lf 1777877)) (lf 3359023)) (node (node (lf 104463940632718) (lf 1008905279020367900) (lf 104463940632718) (lf 104463940632718)) (node (lf 1581233) (lf 116011630624824) (lf 1581233) (lf 1581233)) (node (lf 1892515) (lf 1062947376379822130) (lf 1892515) (lf 1892515)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 113262784528412) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 792727002301153292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1067481769849749676)) (node (node (lf 5167620109) (lf 900825483422752832) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579237) (lf 9298059833138968330294) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322191048) (lf 855787293226024980) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 25636552766)) (node (node (lf 3691192343) (lf 7084387477402337886232) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 950367282910494732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 93466273447978) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 1135009369000722460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 129756532998252) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 130854635929662) (lf 6778560549) (lf 6778560549)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 837764099630121004) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 9298059827641410191404) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1062926485121597452) (lf 130305886822541) (lf 130305886822541)) (lf 111830139851395719213236274)) (node (node (lf 647183) (lf 954876383787122766) (lf 647183) (lf 647183)) (node (lf 103366241173652) (lf 8265042167208377647162) (lf 103366241173652) (lf 103366241173652)) (node (lf 990910679573217476) (lf 96768029556772) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178765)) (node (node (lf 10330573011789929414664) (lf 9298077831044803428376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1135012671898730676) (lf 950357388916310052) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6241820749) (lf 104465416306744) (lf 6241820749) (lf 6241820749)) (lf 3375433)) (node (node (lf 3691323431) (lf 1008919572671741980) (lf 3691323431) (lf 3691323431)) (node (lf 15503777927) (lf 6567779555349635563528) (lf 15503777927) (lf 15503777927)) (lf 16040911047) (lf 3539325))) (node (node (node (lf 4899151881) (lf 837768491234181172) (lf 4899151881) (lf 4899151881)) (node (lf 166029074677774) (lf 8264979113515059462196) (lf 166029074677774) (lf 166029074677774)) (node (lf 131405532717255) (lf 936845489046421518) (lf 131405532717255) (lf 131405532717255)) (lf 2023667)) (node (node (lf 12013723795) (lf 954846689523630104) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9298077853035035983936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 936838887815708708) (lf 1777815) (lf 1777815)) (lf 3391773)) (node (node (lf 3959644179) (lf 819749693805658140) (lf 3959644179) (lf 3959644179)) (node (lf 12953575607) (lf 14161412152) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 936856486444400708) (lf 193520556802128) (lf 193520556802128)) (lf 3490133)) (node (node (lf 31338833158153) (lf 8264952085320225423400) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013061) (lf 801715508247674888) (lf 119311039013061) (lf 119311039013061)) (lf 1925227) (lf 864774695634100248))))) (node (node (node (node (node (lf 155655) (lf 954846689523687448) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 9297978760649094119464) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 1044938476770623496) (lf 128107668971721) (lf 128107668971721)) (lf 15906726091)) (node (node (lf 110511187370119) (lf 927848737702264884) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564995944616) (lf 7822284277342989189172) (lf 105564995944616) (lf 105564995944616)) (node (lf 936862535504150670) (lf 936852086116188174) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023657)) (node (node (lf 46730922074131) (lf 7084306412609045069848) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813337) (lf 9298113881832055013440) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 103365099814948) (lf 1630359) (lf 1630359)) (lf 3178789)) (node (node (lf 12550627475) (lf 927836086473162780) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 127557510234216) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 130855843790928) (lf 843877) (lf 843877)) (lf 3490135))) (node (node (node (lf 1597587) (lf 102265520603164) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 9298167911833444024360) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 846758103201513484) (lf 13893197963) (lf 13893197963)) (lf 68726792233005)) (node (node (lf 11476770955) (lf 864793393975787578) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 7822257256844736544822) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223437) (lf 103365905383444) (lf 6510223437) (lf 6510223437)) (lf 1711436586065756252)) (node (node (lf 117110136316053) (lf 7527082313574408159256) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559987) (lf 116010289004552) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777865) (lf 1071984265803923494) (lf 1777865) (lf 1777865)) (lf 3162419)) (node (node (lf 303139) (lf 918834384642424860) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 116011631607876) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 12617416760) (lf 1990819) (lf 1990819)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 138549404860444) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 7527109346167288709164) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871749) (lf 801737500090843148) (lf 130305886871749) (lf 130305886871749)) (lf 16040935654)) (node (node (lf 112711552835717) (lf 927848738507571264) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 9298086854736732602422) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1071971070456234004) (lf 696403) (lf 696403)) (lf 16913268928)) (node (node (lf 12282175639) (lf 7379562404179991855128) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 950352989795991572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 1071961176327831594) (lf 2056403) (lf 2056403)) (lf 3408193)) (node (node (lf 99517145063557) (lf 1008911876090232860) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1071933686255026184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1062963873886077008) (lf 15906676901) (lf 15906676901)) (lf 3195253))) (node (node (node (lf 10134610055) (lf 878307491996762156) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 9298113870836938735660) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 7674701295563557027852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329415221)) (node (node (lf 5435940877) (lf 1135030262339436640) (lf 5435940877) (lf 5435940877)) (node (lf 31339772796967) (lf 8265096210403906191418) (lf 31339772796967) (lf 31339772796967)) (node (lf 729171) (lf 130853696208932) (lf 729171) (lf 729171)) (lf 3440913)) (node (node (lf 10268893333) (lf 774711497837576220) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 116010289283114) (lf 4362592315) (lf 4362592315)) (node (lf 8389369885) (lf 11812110392) (lf 8389369885) (lf 8389369885)) (lf 3391821)) (node (node (lf 1035927981128999074) (lf 6641602578033813061672) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120437257) (lf 7674611221371986198536) (lf 44535120437257) (lf 44535120437257)) (lf 7047274569) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 9297996775047603634216) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 7674728314962298044424) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943787)) (node (node (lf 110512261243017) (lf 1135014320561684532) (lf 110512261243017) (lf 110512261243017)) (node (lf 12886352040) (lf 8265042163909842763828) (lf 12886352040) (lf 12886352040)) (node (lf 1712209) (lf 1071984264193310734) (lf 1712209) (lf 1712209)) (lf 1024123)) (node (node (lf 46730922074117) (lf 6641602569237720039448) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953542185) (lf 8265069196502723313736) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 8707800041680603316260) (lf 5973385289) (lf 5973385289)) (lf 3309861)) (node (node (lf 1279072873654468628) (lf 819754091852234780) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369016) (lf 116010422566962) (lf 21475369016) (lf 21475369016)) (node (lf 1925349) (lf 103366038847538) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 105564055535644) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 7527082324569524437036) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 738667308461096972) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 11476885643) (lf 954865381221548067) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 7527136373262611120182) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223433) (lf 96766956306452) (lf 6510223433) (lf 6510223433)) (lf 16980484317)) (node (node (lf 954862087250813074) (lf 6863008534118911098904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001394393267) (lf 950373879711924232) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 103365905563690) (lf 1007709) (lf 1007709)) (lf 3424567)) (node (node (lf 1351843) (lf 1135007169977434140) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 15973638332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1062963868517138488) (lf 7852597349) (lf 7852597349)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 878307491728326696) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 7379562415175108132908) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1062946278478807052) (lf 130306155323589) (lf 130306155323589)) (lf 131407344877774)) (node (node (lf 918828891447050372) (lf 1008913531800387648) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7379562422871689527354) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 792727003911766052) (lf 1990867) (lf 1990867)) (lf 3252619)) (node (node (lf 1499287) (lf 8265006119719660945432) (lf 1499287) (lf 1499287)) (node (lf 139100906021045) (lf 950363984912433172) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056347) (lf 1071986465095647274) (lf 2056347) (lf 2056347)) (lf 3522881)) (node (node (lf 125906229436549) (lf 1008916274136809500) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912860231) (lf 1071934785766670344) (lf 6912860231) (lf 6912860231)) (node (lf 7986798631) (lf 130857454501992) (lf 7986798631) (lf 7986798631)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1008913530458210348) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 7527091336166825705524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504246261309063238) (lf 1071984264059093004) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 13724936101522781798452)) (node (node (lf 149538950201356) (lf 810731499300290584) (lf 149538950201356) (lf 149538950201356)) (node (lf 93696104703966975552176150) (lf 7600959383852160712768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 7674647265562168016932) (lf 974919) (lf 974919)) (lf 3277077)) (node (node (lf 14563877013) (lf 864783491727163420) (lf 14563877013) (lf 14563877013)) (node (lf 532543) (lf 950363986388828202) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 127555966730344) (lf 14832804045) (lf 14832804045)) (lf 3457359)) (node (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 855780695350951944) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257865) (lf 107212584484888)))) (node (node (node (node (lf 1138823) (lf 107213658325020) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 7822284270745919422504) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 1071971069650927624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 927848737836482614) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 32439284424723) (lf 9298077846437966217268) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465225) (lf 738671706507608084) (lf 5436465225) (lf 5436465225)) (lf 1007675)) (node (node (lf 83418980840614172431630340) (lf 7527046284777389129752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710617616424) (lf 8265096220299510841420) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 5973286937) (lf 103365905530918) (lf 5973286937) (lf 5973286937)) (lf 3162411)) (node (node (lf 1564827) (lf 918833285130780700) (lf 1564827) (lf 1564827)) (node (lf 12953559217) (lf 1062965522482430002) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1062952878098710578) (lf 1925351) (lf 1925351)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 112161125400604) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 6863008545114027376684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 738667312487628812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127393965)) (node (node (lf 1946263563) (lf 1135014320964337722) (lf 1946263563) (lf 1946263563)) (node (lf 8929061900174174208146) (lf 9298023804341949300790) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 936830091722686484) (lf 123709085573325) (lf 123709085573325)) (lf 25636585590)) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 950357387305697292) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 801734195918815274) (lf 614427) (lf 614427)) (lf 3211577)) (node (node (lf 1351717) (lf 927843783054671900) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1062965523690389572) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 936853188714823742) (lf 7315693605) (lf 7315693605)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 846774595876175884) (lf 130306155323533) (lf 130306155323533)) (lf 24696946768)) (node (node (lf 5301723147) (lf 1008916280780783688) (lf 5301723147) (lf 5301723147)) (node (lf 103915996881045) (lf 8265006138411358617658) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 7674611236765148987428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 31337759285257) (lf 9298059816646293913624) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472877) (lf 130856044888084) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321741) (lf 1062947380406353970) (lf 6510321741) (lf 6510321741)) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 1008918473160097820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 7674512142180183867400) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1071971073274806334) (lf 15638257863) (lf 15638257863)) (lf 3441021))) (node (node (node (lf 4899020807) (lf 878301994975412276) (lf 4899020807) (lf 4899020807)) (node (lf 2886000655) (lf 7084387492795500675124) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967751) (lf 1071947980309053454) (lf 131405666967751) (lf 131405666967751)) (lf 974963)) (node (node (lf 10134659219) (lf 900803493189877784) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 7600977398250670227520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 801730901410463780) (lf 1777875) (lf 1777875)) (lf 3424537)) (node (node (lf 1946378259) (lf 1008898681950502940) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 1062965521945559082) (lf 516151) (lf 516151)) (node (lf 1585320401323098192) (lf 882809992380973118) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391829)) (node (node (lf 31338833174537) (lf 8264916056523206393896) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 130853695979528) (lf 128106595147973) (lf 128106595147973)) (lf 128108474212521) (lf 878300893584719896)))) (node (node (node (node (lf 1204363) (lf 100066497314844) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 8265042157312772997160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 792711609138135052) (lf 13893214411) (lf 13893214411)) (lf 7315693645)) (node (node (lf 2885804043) (lf 1008906383028650038) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 9298167918430513791028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 663631) (lf 792727002838024212) (lf 663631) (lf 663631)) (lf 16846315707)) (node (node (lf 117108257235091) (lf 6715425574329711493144) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 9298167936022699835476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368537) (lf 936852087726800934) (lf 14564368537) (lf 14564368537)) (lf 3408175)) (node (node (lf 1581209) (lf 1135006070465789980) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 127557509644344) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 130853830033458) (lf 1990891) (lf 1990891)) (lf 3162467))) (node (node (node (lf 9463472261) (lf 116559171977244) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 8264961094718503436332) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 765688906225369100) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135037413930401964)) (node (node (lf 5167751181) (lf 900827140743299136) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579221) (lf 7822338321638029361206) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329751244) (lf 936852086518841364) (lf 123159329751244) (lf 123159329751244)) (lf 210014909153342)) (node (node (lf 3691175955) (lf 7527109335172172431384) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 950373879980359692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 855787294702420010) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 900825483422728220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 5460866824533992112136) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 936856487249707076) (lf 15906709733) (lf 15906709733)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 878304193461829676) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 8265060173910305767468) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629901) (lf 76973599031308) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 13892706443) (lf 1008919579315667022) (lf 13892706443) (lf 13892706443)) (node (lf 99517749035156) (lf 9298059835337991585850) (lf 99517749035156) (lf 99517749035156)) (node (lf 8117540287063797563540) (lf 103365905514532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244301)) (node (node (lf 10330573028832560988180) (lf 9298086838244058185752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1135012671898730668) (lf 116009483042852) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369941) (lf 114361021104184) (lf 8389369941) (lf 8389369941)) (lf 3424585)) (node (node (lf 88859811120682653817520134) (lf 1135020364117164060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 7674584199774221926408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911015) (lf 3359103))) (node (node (node (lf 4899282953) (lf 864790088797028387) (lf 4899282953) (lf 4899282953)) (node (lf 166030416887822) (lf 9297996781644673400884) (lf 166030416887822) (lf 166030416887822)) (node (lf 113813078204559) (lf 130853696028686) (lf 113813078204559) (lf 113813078204559)) (lf 2023655)) (node (node (lf 12013756563) (lf 1008889885857382424) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 7822347334334842257472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 1062939679261130788) (lf 1728711) (lf 1728711)) (lf 3440925)) (node (node (lf 3959644171) (lf 837764092583575580) (lf 3959644171) (lf 3959644171)) (node (lf 12819325111) (lf 14161510576) (lf 12819325111) (lf 12819325111)) (node (lf 193520556769360) (lf 1044942877501489220) (lf 193520556769360) (lf 193520556769360)) (lf 3539285)) (node (node (lf 57728185999397) (lf 6863008542915004121128) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 103363220275208) (lf 128107132035269) (lf 128107132035269)) (lf 7315742795) (lf 864780748853870616))))))
set_option maxRecDepth 524288 in
private def p29199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4407d8bd7059206fc383870b072e1f343e487170f6208ac18d862906ba0a8c72f8be3181f09d413b8c0d0f8f066c5e6462980aa2f7c2db85fd0b42163c59786a50c5210b421a87c7181e15c472083c29d0715a42704e818d0239fe29385f90d1539f61238c048f8f10b421a87c69cf702ac11a4e798aa2379422480ce8eb31e3c3ac4e7784be301273ac44b08be1542739c3d5082939c60fa8be29cdf03ec736c047025539ae22d85509cd318043144e6787c217b2732c3d70051398e04e80c29cc30e7c26a83ae9cbf06d42cb859f03da006415c4e5d8a36142a72dc06f03d539662f1850a9caf180c31d4e558312061c0144e5380d207b2728c59f0c8d1b26364800a80ab01545f94e4f80d208d42cb81ec9c9b061c1a04e4b8ba6191a14ec1a905ce0a72724c5c70c75391e3088550878f0e8422e83c69c8b0e7c2dc84d50761390e0d7804d05ae0762720c51b09c138e622c84470aa11c9e3e687269c6b152c2334e33870230323e3c3c7181d1f161d083c68f6b01bc28547a78ba617ea38dc06903d11c4e241850a8daf1b5c3da46d38f9a1c4a365c1af00a217240eb46718e36190e2c586d70f4d16ae1d1806b090617741ef446b8c72105e30286070aa1073e3018646813f054417f40559802105c5eb8e39082e2f5c72081af08d6081471f8c0f1c86027c606805503aa00340f481e50bb20b8c17a8c1317f616c407a8c1909aa196c365829e813f11ac7218205039e38d43e34055882e2f5c60c8e4108d6081471f85c308221b4c2d5858d1c8a2f9c72181cf181e00ec1cf81af03ce07a402a8069179a027c3218e33181a0bd45fd80f50cb6002c33887c50d91190e171841717ae3064720846b040a38fc2e184110da616ac72181cf0f8e303417a86429c8b08140d78e3703aa16342c78e449c8708140e78e41035e06ac0d68be717f638dc0ea858d0b1e079c15082329c6f003400781e90b2e08d271ac205039e39040d7831b1c662f9c11982310b1e003c0ea4e33863a38ca0e7ce411c7e303c0d781d3039e07423e2c7cd0f891f1e60087c705ca38ce7198bfa8f8f105c720846b040a38fc6078e3317ae306426a85b90c872fec32d86430d971c9c36587c50ce119be30482348c8703d414d446b98322f8c7208c010cde2fec23582e305d2303460281af05a2190a378c3a100a217241e146d389a6135460786cd874201442e483c488d72f8c3378bfb082e2f5c72081af08d61354366446b97c639043378bfb035e11ac366cc0f00a2172471981d88ce71474270446b882e2f5c01d83a7073e1b4c1098c131c8216bc0f7846b0e6e1b343aa87c7075e1bc4339446b88d63002378ce410cde2fec20b8b2f0d4a1bc460a8623180a0b445188c118a3a138a378c5c70c76180c60846d39c820a2a08bc1170da61bc2719c2d11809378e3e687168cdf06a420b8bd71c82300407a865b05ce0a7c39386cb0f8a19bc71f8c0f0b721354338466f9c82300417381a90cb6105c5eb80f5053e1c9c365873503de11ae18b83830519105e72081af009a11ac60a85c703aa076410982bb05aa304c5fd8c190b5e105c352863b0c06305a235ce4308d5105e32d81ad082e3002235c46b178a013472081af03a208145f1866f17ce03240518e328cdf39040d78de308d62f14053823488d7185c0268e41035e02d42358be71c8607640e88e370b22170c2e48205181e119460284351c6a30045f18bfb05ce391c537441783de08141098be318260b9c33787c50d961c4c3938417000e0a7a723c68105fa13f43454e4583d2005c11a446b848211ac721c2d7180911ae05a8617009a390460081af03b207442c885c30b9208146078c19086a30142328a2f05822fec07d8de1056e1a04193868b09fa0bfa232c46b0a7e1192720c25718091ece21184668eaf18a406187b30dc31e3c37046cf8dbe1f243ab41cf809a2f5c0248bc50056003c1cf81af0b1e16ac2e381cf182a306421a84d507621d4c3ab86cb0d9e1c5c3d8823517ce06ac300809d048208ac314831b0d4a0d846024e3f835e01442e481d49c7b1f243854e3b8c2602c411b4e379c6e2f5c6008e39859a306271bc04d03b216446008c19058230145fd8e35865603ec15b46dd8dba1d4c0618115076138ce13b8bcc9c63183c11a4643864e0ac415980110b22076231fc63f0b1e190a717c0ab0c1208e2716c6030c9d1d863df87609823305c1f28c109c57132c28c850a9c5312dc20f84869c4f029c12480c88807100c1fb850a9c4b183c3244e239706142a710c3330572167c11c4e1f8c2208d270ecd610ca2358a70dce130c893866350869f0b51385e6f7819d030600a270ac3d507ae07b220bc5cd03bd104620b84f90821384e306860b0aa1384629481729c1f1e4c706c7d50eed382e0c180b29c131de43e586fe9c0f156c0c685791c0b1bf4701c7d50f253806213848c9bff06bc0d8821e8db31b643b84dfd824e05ca6fdc3d3083e12d42434df989720f4c2454df787a612e42434df58d3a1ad26f9cbe117d607e45fa464d8c1e08e2325c64d0b2e192a6f8c17b063d0cfe3098550867b0cfc2a7833c9bdf05240c0819c9bdb02f4077462d8c5a18cc2d44deb8a1a15542bd4de98966379e28a857e8aef14542bb4de5814a02a42a84de38b46163c02681d89bc303ec15a4ddf834e06ea6eec0470195) (ReplayFast.packedGroup 6 0x132c2b889ee9873156c1b2838d0e8a1d343f0879b0fbe1e6435e84eb0af51cc633d81dd071a1d143a687e10f361cac3cc8ec705e10a0e34e884b14ae156c0c2828318720d043988915061a0c4c51c82a114591cc634e818506860d0443188670286067405587310d020aac17f80691c6e00a261cc36506fe28e433d8ee68ee31fa476b857c8d7f346c1018df28507295c0c2869d05060d0c35f8f330156053c3408863046a165c38d82fe8d7f212c52b8a390e62245433d837703ba1afa398ca390d3a06141a18863028606740558e4f05d70ddc425828703ba3462141c84b030a1a741b2837f147219ec0ee86bf122a0bac2b982870e62294c24e80dd05051cc620f8b7d0aa11cbe03481e48d7f04f428a82f10e561f84379815f020604343398a5485d72944425837f14720774431852b02860a1c06680bd18722cd472042838d7e0bac178829309e20d1423982250ee60a0c392c7510e491afe398872f0f361f2c3b887e508e214d435f4f3f83ba0bc279ec2811e771f9c390c7bf0e413ce62b986b49e6f04340c74f35825204840144f33829e3cc60c2819c9e5f1a5c1ba86b89e5b05ec4814f2b8a0e141417d4f298ae21ad2793c0bd03193a7620f855085f315643478e9c85ef0bdc28482f89e4b1c0c3cd87da9e4715042a183409e43107c2614f1f9d160e2a78ec2ed063e1cb63968f1b8faa1cfa78cc7e10e551e063f0878109e9138628f84e09e2f1d443a74f158fce1dbe3df876e9e1b01f40b14ee586d60e2274fc10d02bd3a7635c89f99d6e15ea4fac7e10fbe3c1a4f8c2951be127be09384e093cf0b340ae4967899e1542425c9e710963a7a481c10b031d212e4b3855b1dca240c75587950f961bdc3c887e10fbe279c36189f90d1e1454425851d0a4e27d44f78e9d00fa27ae0ae89e989e61ada3d1c7390b161edc3d1484b92ce156c77289031d561e443f087df13ce1b0c4fc868f072a27c44f5884b0cea1a0435c837713d127c64f389670ab63b944818eab0f261f5437e817b031e06440818e9d017a27c2425c68b1096061478a814f05fe3c340ce4f159e0e27a2789c4f102b93c4603e815c9e1f0f241f84f0d8bb21c6a783c67b1ded3b960cf89e69d0b170c0e949f79d0a1f7a4f6c513095e15e24f3c96713da279c4f48f0712060c2c09e8ee50d8227dc7798103021a27d4339c4cb0ce53c2e2b884e09e0f0db433d81a113ee3c0e2ad8ee69df31f843ef8eb09dcf12cc2be89f39dce1e424f3c9ed12ce279c4f58f0312061a040a78f071e1227dc29185850d821a2c1af82911ada2dfc77c849f0a160f4c4f94f098ab63aaa783c6971df9279e78189030d0227b40a7837f05f60a844f383111e0e1b041b182911ab53c1e48189ed12ce3aec4fb4f0392ce06844fb855b1e053c161bf818505fe1c6c0ce4f038d0214ac34585e5096615f4780c7990f361f0432c4e838a46132c7414efd86d23bf277fceab1dfb1e4477dc7e10fbe1aea77cc2891ae6392c2e9858f0bf53bde1bb86b89deb1f2c3974ef38ab61454755815f1de31e54777c7cb0ded3bb633f867d0b513b964fc868f1dd53aee1b78eba93e33b944f84eeb86da3a9c7584e8b9d161f7a774c7451dcf1f843ef86bc9d77156c75d4c1189963042772c9f51dc3132c7704ee38792142a770c56f09c13b7e26584e09dbb0ecc26e4edb8b7e18ea76cc4cb09b93b5e3cd87989dab03ec1584ebb8a2a3aec2bd4ed382f6063a768c18f1d9f3a3437a4ecd86ce0e2a765c36507153b260a6809b87ae142a04cc099001a026a763c4ed0af53b163d585ec9d2704342638e929d870a8419e4ec18d261a9a75fc2a106813af618382ec8e671d443994ebb87123ae63cc879b0e993abe2aa8eae9d6f1e4475ac7e10fbd3ace15082fa9d6319ec1b686b89d5f044474d4ead86220dbc1c44eab8a2a15ea754c6b91d4f1f7c3f0874507113a961e984148fa71f543e94ea38fae1de426c4ea18f2637aa74fc6c513ed1df63be879b0fb61a9a3bbc7770faa1e4c2bd4e9d821a067c48147798f961de274dc4c70a1a13647078dea9d331f4c74bc7d50fc53a563bb87d50de93a4e26c87790f963a4637f818e9c07380c3e94e8f9c0a063a746c7d50df93a2e3f087449d131a3c3534e8785be1a2c02185c303a93a163f086fa9cfb0624214c4290aa119ce2b88672837700f40dd4e778ade0ecc26f4e5f884e37da72dc0a71c61396630786469ca706c42f18e5a9c83079c60ac67f1cb1303e2cf85a301fe0ada5f3c5a30b2e018c0f44be3808e033a37cc79b0df12f3605380c88f931764729427984f22fca068c0af0aa10336066800f01a11f1e293850a873328b4514830913cd09e6602839904f20a323d8c60904651c66600805517be0b2c60c470b8bb2083438d42798e162f8c13c8c170e2f177c323470b9cfa303c5f3462980ce142a13cc279178a0974602427984f239dc60a42799cfa2f9c04e805517be00d405a85fd0b2e08ec0da81a70c2e16dc138862906360c9c1158c0d0e321f2438581bb04f209d40f78bcd0e362f8a314c23b1cfa2f9c02a80b50c2e09c43148bdf0b6e027401a85fd0b3e165c60081b5034e0adc15c82bb05c606fc38387090f9a1f3c38b873704561ec4606827904ea0d9c5e68be30e3607bc18b47b185ea2f8c13b87c68c5301545ef85b7013a00d42fe8c01034e)) (q (ReplayFast.packedGroup 6 0x1efc37447638f961d8a32ec7d50cb91e0e3ea87828ecf1f543b347438fc21e1239ec7e10e791c763f0871c883b1d0c20e478b8e861eba3adc7430eb51b6e3c786da8e731edc39c46ef8f6e1bba2c5c7cd0b151b263e686c88cbb1f0c32e458b8f3e162a3c4c7a50b151e1e3d0858a8a771e3429d47858f1214ea3c1c78b0a7513d63c284f48ec71e0c27a46d58f0e13d220ec7630839002e36a800a83bf17340d4c1a903bd3df600f82b69cef146c2b78e769dab06d476a4e45807639123e4c1b10f9139ee0d98e7a8e3706c438d4e5b8366396a717c1b31c5d38560d88e149c3f06cc70f464d836619320ecc1af03b1075e0d781d6878b0e841e24663899e198a080c4d10201074e0d781d283ab06bc0ea41d1835e07420f5c1b103d507b60d881ec846306cc11841e9836207a20f3c1b103cd07960d881e489cb132c27244df8996137a271c4cb09c510ae1d2842a87830e841e043c387420f0a1efc3a307bd08e60d98238846706cc1194237836608da11ac1b304692f7e02a8bde97f709e45fd42b7836a0ada15cc1b505710ad60da82b4856306d415842b3836a0aca6f0c1b51bc13cce1bf8f328e1706c43854e3b836638ea7bdc3b708c53de605a80f29eef0f542854ef18a2a058c77885769eeb107c2334f73807e024226ec4cb09b93db61e9850a9e0b0ddc17c4ea3859a0b3c67c4e8580e20e9c207472b9d0a149c425828314aa3a8c48a872b14721a0434585ef10c6053c1488f0500f60d7c5bf8bed1d3f0fec285472b8a220c3409e867b1d3e1bcc3f0872b05d53d7e34082a11e970dfc0a782fa9c47106405a84668cab149c20283fb0caa388a781c4d51719217e336885e90bb0a0c42e4efd861a3c0a77dc37f1d653b462b38ed29d0b293c4258e851d4624540408585052202642588bf29d4706847424e878fb61dae3cd876a90bf131c2b3885e9d0b0a0c3634a378d1e159c35349ef828e05ca42fc6a7022a3a8a42ec29114b2294431f80cd0c4202f462747999da2056a204c41f0ad612dc23043998ac204347694385835e3a12141c84b05063d7c2048399070a0c54360891a870b3d7c204884b05061e641cc869706d21b041c246f79dde058a1c2c91b070a3aa43a484f309d61f2c37b8f4a8f331e641ccc74f0732244a37ec1031dbd102629584091ebe0a0c425879910ba0c2418786c102f621b451f8a330d2e0da4340814713de29942b0838b0e8a1d1c3f087d50e7a1bf418f8ed30526040c743817290bb3d7c20482830f320da434b8387870e3bec3a247998d82292a204c52b1ebe0a0c4258f6d06120c3c3a784088ea31d141c5474f8d2e0da477e838b09d61d3c35c87510fd5195626a8b8d0a15102642e885f146e28ac340814713de1a2c52485e51bd61e643cd874d0f823dcc2f985ef1e7219541c5836505f60b4c708829107f610242598b850a153ce634d86990b51195632c8655094e185c79c8a469ee727bc5248deb0f321e6c3e086810d16179452284ad0cb13db67af82831ee63db42ad838f0e9a1e6c3cc8deb0afa292425385711cee291a7b9cf5f05063db42ad8a451d8e27b27b8c5430a9e1ad23afc7cb0ebd3dbe28b81629edb0da434b8efd09d63aa27b5c79d1da61c163a887048fbf1f843ef86b89dfb156c34b8efd0af53da63f087df1d2d3d9e7848f658f223d8e3f087df1ec31a5c7ac4f5f9ebe1b0452b4f5f8506290c7aec6970ab612cc2be87911eb71f843ef8f5986ea1aea74bc69706e619ec35c473f8cf627c47978e970e7d27c634b837313e13d5e28f89ee89af131c26b4f55817a06427a9ce8d0e8d1b9e3af87cb0dcd3d461e583f09e9f1db43714f278aca3c9a7a5ce9f02be299408186729e8f1e442be4f4386120e3279fc5730ae229441d48a5490af0b6c42b82dc9dbb0b1c0c746d180161e3c3684e31836638c2270c4cb0ae2138275fc1890846154275dc103031d215e02681d485071b0414146e59d1a1b92376c7510dd91db63f0876c8e631a741a78ebe8cdf00fc0644165836619ba0adc16509da056a175c3771e7d0a1e75a87b885070a0c1a7884b05d63b745198287121e0e6618a8eba850f0d3c2ad8731030a050c295819d07321a0417f806910ae0a1c0f4836f170230521ccc3991e811cc6425836506fe0e643988a289dbb06947a1886d10960bac1878185028614ac7a5819d071e1d1c3ea86fd1dba3d347758a3f0d023d1c17f4f4d8a7214bc0c74edd8206045476e8a649e973d0c42582eb061e0d941bf8a3f1e9319ec7748ee49e8f0a1c38d8b7d18293d0e7a182ea9e8b057c77787489e87156c425830f1e830e3c785c7450e9a1f843cd87df0f3215ec2758ee786de1af276ec4cb1e1539de2658edc987302f424980ee8e5f132c73b42eb85d606940a7837f1e6614ac340872f05fd1ef63df87bc8e5f218c1438c390e350bae52b834f145a212c51c83051dce3d040c28143033a28e4431872f05d53d0648a810b1e0704f47794ee794720d9433d8f02987330542ef8b8a89bb0ee426e428398720a0a763c7990f361d341c74e4f82ea063a71bc68105fd30e661c828706de35a261cc36506fe30e471b4e418a223a7a71bc84b147e19ec1848ee9071930e61bf8365109630e41848315061e24441cc852b13de28f46f587910f321f843cd87df0f821af433a868b1be71794259865893df) (ReplayFast.packedGroup 6 0x393c4c0855b0d8e0a0c0928f57145a15c428f84cb1db20e9c79f8a4f095a27b43c887930e7a1d9c1f68a511fe21a2c3408a3913e2290c34e81850aa2106405e843887db0a240b78e4f024a1b1c7ab851f0ae23b641de81d914ae26042ad8f3f149e27b43ca875f095a144c1d38283099605b40b390010bca1a1c77183ec9e7f0a240b7851f0d8e15c476c83a71c9e260452b855b02060ecc52884a70afa3c3e80587929c9f05bc33986c698d31e4c353ce8d0fa61a9a52cc5350879295604281452035294e33e866290cf153423344a18aaa143425083a91f691dde3bb84d890cb0f142e2846690c33fec35a45ff8d3a0d3c35a42298bfe1d0a0b7ca551ffe293c52b850d095a15542bc87931c1a08a408184d707522944144816f02da26043cb87bd0f2a1d7c74687911d6a1b1c79f8865083e21847278f0e90c312b4430486594ae293c25684c11f7a21861f486588e570ab43314229a04a08a414489810e56022c52b8fff149e12b452a8a51098603341e083a9017a31a2114c28913021cac812808b02e201c41148a571ffe293c2568a550a1a15542bc87970f7a1e7437687950ebe15cc430841f1f7e407c24680f30cae02d430b8469078a218e2c6858f0c8d218652b8fff149e12b452a850d0aaa15e43ca875f0982294c1e583ef074e3f3a3d8c4f90a0e05ca114c9810e56295c7ff8a4f095a295428685550af21e7437687931d1a1e4475a828910ca218c430886714b24094038816b011602143d88fbf1c2e0d9407880f301aa036405c9027017a08a4521502786ca3ccc51c841d8cf63ec2114c73d098e1a4c0bd8ed106421d0c0848229083a002a3d8ca5714b23ffc52784ad14aa14342aa85790f223ad4347900f01a61ec2812c2892047050c80d50218bea16a280fc50507923ea41f8501d883e123280dc52b02e540662e487c4a02f1dbc3cb4fff94ae29544c0872b0512023c2aa850d0bf215ec3c98e0d1ffe040c80ac4d7074e1f82809c67d056540461e984bea01f3ad43b6868f0d6e13bc2394fff9ffe3842806c0630435402e05e8fe2a013012c1e15007827a19ec36a87e90d6d217642e87e6a00b11bc78a86b6a0071f0c1115001851a088a789c3f307e213547894fff8a4e14243454ffd8abe044433684d89ff7152c2344ff9808a024a26ec51b09b93fde069819c85130a247fac58503493fce3b487008eff1dd43bf8eb50e0a1adc29c818c9fe317e42fa83c29fdf017c049409b81260064095406780ce026a7f6cf390aa13c3e7f685510d3a290c74b8a390d02053c345850b0bca3c3a7f6c5011fd71a2c7f4c5e50cb13f9e34786b69fcb011401f84648513069436082889fc715947468767031a3f8629b84389fbb011c0644fdb884216a26d8c64b1b613f0e34182a50cc53bee29a86b6922b06141508f3306820cf43508e7a90bb1dbc2384289834a24547ed8289149e01f42588fbd0ad6260452c89150a4621743478efb14aa132c7e18915149e01f47ee4efb94b21a3c48a8a4f0a2e01f44c0885f145a3f7451c8681029e3bec1af8ba9197e05447efc04101253f7628b813d0cf6057477bc6f31d6a3bda7edca510956260452c8a51019a18fc05e862118d50a26290898114b2245442e82891cee29527ecc01f02550a262b38289122a3f647408a389fb3144426385f9027a19ec6fe807102ba1bcc37a87811c1a0f2426b83a7081937f62fc8dfc9faf0f243c04fc394721a040a88fc29fab00fc2314fa782963e9a7e9c0ab1c613f4627883ee9f9f1e5c3de879d0dda03cc05a84651f9b185c32b4fcb9c2612042154fc987a6121a7e3c42308c53f163c287aa9bfb149c6fe4fc38f86024a7e0c4fd03393efe06980f09f7b0a345f94fbb8842154242ec10d14aa15bc42e4fb98eee135a3bdc7690ef53ede2398f150d753ed626b8e0d0f2615e27d9c14900513ec634786b88d4f3d343534faf8c42195a7d6c7d70d4d3eae33a8fa98bca1a2a7d3c2a302013e9620f84849f4716cc6ef4e0f8af2383c26c4fa1829204027cfc36503393e7637882e09f371b443c44f9984f2015416d4f978b820f0a7cac5671d81027e0f0809e9f2718843294f8f9f1e058a7c8c0510b9207627c7ceef1f1d0f361e683ec9f1f1e542bf4f8d8f2215fa7c5c41b08dd3e2616a820905f93e1e746879a9f0b17941114f838ab615da7c0c2a105ed3dfe2ba86c69d373b6476f812907853a4e76c8e21809e0f0a6fec7cf0829240e1bb86bc90bb147437e47e18a4e17e43eac4130f9f14143454443888615423e6c5f908211f2e340868a8f5f0f4c206428993021cac144885d096239dc5274289834a16144c0872b0ad2212c48a807b0a3a217414480990f5e0ecc397840d0082019404847c38082011426f415182a21efe032850a8f6f0ef476c47b190c6219c35d86b706ca19ec70b814f14711ebe28e84051db10a261448bf28f4b1244310843708de1db43b246558d0e195236ec39f0db91e862b08e9285d719ec175479f8aaa3a6a3cdc56712051e3e0da8e20837716f40dd478d83661ec23c3c51f1bf90a7e0d6829e853706b414d422b835608aa1d6c39f07590ebe1cf83ae87630e7c1d841bf834e06fa26cc4c709b106f60d381bc8373069c0dc46d58f361b52375c79b0dd51c0e3cd87028f0b1f3c3c347558f9e1d52384c7cf0e111da63df87688dd3))) (q (q (ReplayFast.packedGroup 6 0x429e02c81a8a14b18bc2d4464d81561932851c4b30afd3ffe2868ffea143177c38d509f872a37ba84ec2c91a0d377e0178ddea13701bc0348486a13300d46ef42ed860e0bb2832c03f20c92c2e2538b0aa12f124424b8b0c9617126c2568b0aa0ff180c31c416980c205a483f50958a3a424e2b88ed89c17037c7054fed8ae63fb2848c4050b8201141e247d58a4e1f52847c5130afd42364a38e771291405e24d908d0d6e13ac2778579202e11ba846c7e70fd21dbc76b846f09d215e2845cc4b19be090c6b85089846608e40538272a10f17d43455085808a170420283c2a10708e413450818f7a1e5a836c5710ae61f125f0d06d040207d45f0506da0da2f6a83fc041012d335617080fb0571310683f8cd5188208fc6184cd58482335283fcc631a0a08f46a1507d801e007c0964d3f801a00640964c619b7634fc1208c60a0f705b40484e0f8a1a383a83cc6ed0f3941de05e80f299ab090c66a507580920742839cde51fb941c637a8e8d031541be7028190a0db07ec665502fa05e3cb26cac21103a133de6958d57047e336a659c01f026532c66f2904d019132566588cb319ee0b3464a4cb385960b246594cb19b2a32c41678cea90b3216405d881a83a7171c0e94193808e04ca0c5c18b0a62064a835c4710a5a15e2834c557094e15e2833c0e101be00a2832c0a30195418e05380caa0c30134272505f809a014426f487b836a06cc19e887aa0bb14d4237505b8a3215a482bced920ae3b7a82ccedf1db203ec82bc04f025541562a085430685414e60a81ec81db02f425280eca0a337bc828819d1c2e15341ed8486a0a3141c0a68487209f109c014472f8a361cba826c0470096137a825c0a301c541262c882b28fbf1a5c3ef50478a961182822c37b030a0d0217cc67b05f11e7e336879e8eef15543bb4fa194860eb205cc1811f41002e05c800a8f5b1b6c3d6504388f612fa820c41b08e140fe33082b49f6705347d9503d879611ba81dc6210d5140e631086930d513a161e48e84885710ac2a8477d8efa136271ecc53047a34d236fce3d0dbd1f5e288855f0cda3ff43bc87d71d8140de31386a8a06b337c697823d189540ce11f8d70a063013c3e2502d8fca3a5a814c52f0af53ade35e8eb70af1101e20383f90a15175e2eb85d50a151f7e3ef857882bf04f40af4fc58752135a7dfc65f1bc1387e1a08e1f0679095612a816493e30a141394733845e16a2396c7330fd50bb609e829506e619ec4f8872d05d93d6e09e8e409eb305ec2b381909def12cc2be4ef3a0521032750c10b1de5381e347817b149f0dd418f4a45821640b251dc37906920a8479147df8fbe1e42518c7030e8127a603d815a826b3a34750412f826a0044097497b895202f470349198bb207b248ac00f012504e609c88558d8a05ba3adc69710a9002e05e80b7075a1d6c005487180920322435c07b01e121a605580288c870224014413982de1b0c09c40738c8601cc005473b8c323e6a177c349073a0bba0bcc37d0692245209cc97b02de04e448c8a6714ca3c243c887931d6a3a343e9873b02f221c4524417986fa1a040a782ff03b60bec75a871d0ace21ac434831b1e660a840698a310d1e1e6c0bc890f9d121aa4333866b0c3209f435b822b0cf219c239dca6514ce293c7828a3c8273293c4bd816f0272246c48e8deb0f223ad478289110d020df40a782fb0e76244c438c6931eb11cee150813b121d04e6527897b02de27a409c8a6906fa1a040a782fb021a1cec525885f9da21a4c42acf5b0df51cee1508a3302771a3c42f413985c604342b08f090f261e543ce8e8d1c1a1d7c77786ed09b2135c1cf85b910aa21c425989eb02b628ec0ae8a4d027204ec0bd8f2d031a02e405e80b700161b443ad873b075a0c5c2f58f1294773efc79949eb80f601f44258e8114b921560b78f090f2615840868e0d09b2135c2dc839f0f2e1ef43ce86ed0f2a3bbc74687911d6a3b447fe866510aa1a3c4f5807b00fa212c7408a4493eb149c52248558d020df40a782fb1d6a3ccc15080d310aa12cc34786b70cae03c432c86790c3201ec03e8fc50bd927a6527897b13d229a451f810d0ac2293c34789f51475296e3ba8a579d6a1ada51dca4f147527d6186884b027a27d4379877502ba01f452b8a5a947719ec347813d1dee057a4f4c561021a3c243c98e8d031e3c243c88eb50a7240c44f48561021a3c243c98e0d0f2a3bbc779815d00f601f44258a57147540c629c8f0913ea1e42724c6091c9140be7028f08a05b0c1c0af502b814e08d278ccf190de540a602287c4a04f0e942a8502580fe03c280fc3a708c540563ce86ed01e1400606e84729fff15542bc497b82de1b140b786c312f6262a782c67b1e093fee3368ec092f726344c48a4f11da37ac3c98e0d1ffa25ec3c88eb502de3fec340868f06fa053c17d82a11eb225fa7fdcdeb0f223ad44be8fcf8d1e3c1a7dac55106863cfe30980b104691cc60c287309dc701240ec45f78bee0ed42064e4f8a6e10f252bc07102ae4052177c7951dde1e4478c813d02be058c081807105ba088414981db05dd29460ea800d03d1293e52789190a2a2992527c5110a1a246a521c75b0e2128e61ef850a945b19b408a8cc48513185c1d3846882df0a240d0816e93033b5c2bd43ed81460322141c3d3090905be52b828902de) (ReplayFast.packedGroup 6 0x477e44891dd828e1a0487c50418ab215f23dbc51d0f6d061e24890408203061c080455d8a1e1572058c61301613c4e28b8f129963132c65846dd806e1b72872c31321c9476e2108614a3b317e420951d789de1ada8ccc5592331475607780b51a45474e1a182ff23a3177c72c47298e521e728e7c20d051d4736848868aa11f12bc8474e0f8222383a8e5c311060e2ada8e4c49b0af9471e34791c586063baa89bc26f226e09a28e1d0210445470603e8a1ca37f01340ec51bd8c1218ea8a5d14b03b146ee34f86a12042386433f868aa3730e941d08468a36f1a3c35449e793ce058a8dac4d1099e0ad282ec6bd09de41728d9c68f0d7546c603887e0a35f0f6424351ad9c26191a175c30d05d5449620f9124a32f12b48cb51ab8a4e1a2a8d1c07b234546a628e8ee0a34b149c2fc91a4a34f149c8d2c3d3096a10528d1c30d02c51e2633286690f1146862e381c10c79409e2669026844305b411050d3816a434a8cfc46908ca107c260410185560402889c1b52225467620f8488a33718dc35a51999c061aa28b0c41f22c212328b8c6230d513e3e1df84de8f5712bc03e8f8e8eab1d543d54fcd874e45c2691c41f096a3f342334d0d80fe2fd2609c41f096a0a0a4b3c5a91c32259a0f9cc131a1a07cc691519789362bba8cac3d90a15464e027840ea323240c4d144d9821a13628c7c013004a04aa8c6c3592285462e76f84e50a361bc28c4c4ad094e2bb28c3cea9230b45f41c4518381f64606026813287570eac7cd498193021d3287ec11d21f93ae675c8deaa2ff06d40d88300a2fb1d1c7468f4ca2f7072c134517981a637ea8bbc1b503660cf28bac5c51db145ce023812ca2e3185c230516f9e4a1aa28b6c5970c7545ae62482411a591df62af877c8c5301ac314516980be00a27a9c38b1ea606428b3c02f037943f60c390fc90cb219423150c78092029c12790c70469459625780f0822f03d408b5163895e03ca8a5c3bd09c91ca678b838a822f045c3944785817606421ddd14b086d014e1dd87c3209a417c02947698c42159c05e84ab03221c0438287690fba1e127f9c41b1fe610e28b0c4ff0aa1457e1de8cbaa2bb15642bd515b88ee142a3ecc7bd0fb13dde3428f76a2b3023c70851579e7609fa8aac2250641454e29083d30972103a732c3a31cc9454625280f29de712e41e985211de6443a8a7c5e5043d453625580bf0c4a10f25e2c07d094a16145e2514b874e32ea3bec1110ef907ae60a81ea8f9308643e48222a1d3166c1d185a1074a43a28a4c14705fd451e125863ea0330bfc17b8683056d0c9603f8908835b014480c41ab835606b41925145809a44b28a1c1c105c1335666a82daa28303ec15b500da01a0224111513f83ca079c0368c14a27b3ad448140b1816208e289dc609046d10fe0d781b304d110ee21d852d087d44e6149832293e307044f846078c0e17142a886a10c713e5e1ff8f968c0f17143038638a26f171c0eb44fb89f613f417d513580be024288ac21b222a088a899c5c509c944c62c8859f0c7144be1eb8414a25b171c0ec512b845a0d0a894c61704dd449e0f18220a24b0f6c2464e5d87a63972891c76708714486111900d007e27c2806d00d0445447e03e8abca23b072c139511ba1b60704806d00d012540462099011082144661128342a06317148185117891212341e984c2a22b018c0f65113835e0b62888c2270641443e29084b91d4936de2c28db6a21b040c17047858f0a1aa252cc7b90f763ad43b386b90f0b14bc52c46438d0a0f64715461f8a4212e41e9840d082a0114321461b8c3e186c3c2510b8b0a35b2884c5851b8d441e2c28da2a20b1dac3e05103846e163c0ec51018746133428550ff8c4a195a87ec2a7020143ee6748d8d047e34d2080c141020143e60da81b105f9427628084cf056e0bf27e2cd6b1aea135465348418fc63c6c18f483f907e21040144e1d9046207c014455d8aba3f126afce1d1abd40e62b190389eab15947aa4a45827a291284bc49b212d41ee020907a920719ec4814e0f8aaa383a32ec2cd21391326264865ca1ef1a3c7584e0b884e382a6cac0431b2943d605582308e630dfc3984ffd8a223ff20ddc1a7037543ce1498323044a09bc168826ca0bb417435d504f891612241ed904e9cbb132c72e503d892a40f27e5c551015a3f2a878c08f0f0d1e9620d85630f4943be0c2869d0ae61542876c07d01e143ae34b90169ba736946e982cb1a091df6336877c997714642b48ed8993b325465d82bd193943a6323848ca1cf08440ea50e580f63bc219ac3350aa1438e11f8d62a113422413550e18a5a11c25f0cbe117ea338c0f98d1a90af084c42b50df8426430a7c1c52b099a0e8c34081470a153cb67c18e051e594376088810b1081436e0e082850445230e46183a911953ebe2558faea1b3003409550218be240823d0c5110f41435e2e9860b0b5143563118656878f012c2e283c6a1a701c40794a518bb208142e18a50a1a30b541a050cf836a06cc1a24255814e0952866c0630121432e2cb8234a193004c06750c78b1e0752862c0a70461430e2e190c18092075285fc6b10d8d42f62ec81e6a177170c10a804303a942e636d870ea16f165c31e50b580c607aa859c06903c942c603181e4a15f018c856c5d903d142ae2898af0a153082c03185df03d1)) (q (ReplayFast.packedGroup 6 0xa5475e487390e63e24534819f02de37ac3ce8f171d9921ce0cf887290eb4abc8fa48739f1229a4533898d0ab64b0c52e887510e64b140818125023e381453083b30ade4b243c98e8d0316063c7a680b50a6e3f1c25a901714c53f1e7e39224a5933e2453492c78ab63bda702c0bd23ea38140c552c594ce2634962836302864b0c52e872f1c222984066808f017a0a4462552c59f1229a44c6814325862974093872f1c22298403884a923ea41e483b52c39f1229a4847879d1e2e3b347a0c19f02dd3b367c48a691e823b3452652c1824e138a7a0c98d07063d041bf8f5f06c60dbc1468d689e83156c52092c1146a0c0c7a052c194820dac3948deb23ea299c53092bb824e46a2750cea113193e264c685230d8a05bc0d0891d25764b041858315062229044258a350d02053c7af8a4d06be05ec1b38ecd0e8a1d1c39e8e8d07323d347aa8a67063e29848d482930d163e2416d52c1a5823bbc3a492b907194b0695d815b00e201f403d8a5d109617e48878a6325724afe1c492bda0ba1d1295dc103021a3a0c533505d9d6a1db424f905ca5731b141b7816ea56f034c79952b58fd23a5a727c6210956393a959cf1f0d753c4628b8f10a3f3158479b47b58f6a47e2958c6810a154abe7028f54867f0cfc1a352ad841e42ba767cecf02b90bae09e82ea90af215c16d409b8082026a6a5c0311a953d3e03e83cb01ba12640788f4f08e53dbe0408f6ea557345c63d82771a5d4aa628a92a7827a468a74ac07b0f31058674a8160a0d7145403d849d01ba03c437186e90eda1e5c83552a58582196a7cbc4511f2d39e60258e789cc3147c76c403b80763982830c56f20c14a8e00b80c8a1cf010c87350a78b9a429a3d6c5ed0f5a020a05fc0bf13a94a8611d863ea53f08ec066529d87c2024a94dce3f09c54a667928ed0a52f049c741506f8ab605ec05d906f0af94a562de83af1487290c0dd407980d2038a039c07900e541860289060a5273ecc28552918796126423947738d2e1aea392c7250ee54a3e7a686b8a06f159c81b528d821a135a945c527081d3a1e74386a889b3158426c4fad8ef214e47d65289802e032a943c4b708c54a162b0810d03194a0e2fc926c9a7f34fc7ef4f6b821a156c28a8f6b0af14a0679a8edea4ff15c42a8527d87061b1a787d1f509523c3a8b0c57322c13c86790848ca4f7037477d5279811605ca8b7c61722dd44463f18f1b222149de2eb85faa4eb01c480d5273a42215f2765c0d31d96067291fc0bb01e5458e03e91629d733ae491f52718a4e3db2937ce8d1da521862b9863710c149b62938414a4d711ec32551eb85aa3b5217bc1b503620bda6a5c5b123d50026004800505ce0a7c2c481a89a4b352c13b8d24a4d349a466681fb03e549a60db820103e5499e1d9926708c6180c133863aa4cf15bc1d98460a4cb38ec30480d1046d498e25f8e770981498615e8d9ca4bf006c01080e2a2db133c15b40ad815a038a367c6cf0185333e1208ccea2cf16348b650338b76459a751c5d50bae100c6e7c51d07891f1e2fd86810f8d369e6e48dcf0ca237426c7ccdf206634ba67cc0cd0ae6379265acda7196933b667c82c1059633b267cccf9058a363a6d3cea31b4d497610983848bff15cc31b85fea4b716a470c82a914a51d5601685af07d213541d787550bd9496612b8d94a4af0cac15b485d81ba217435b4e4f8ace02f48db87db0e061dac7278190a4ab127c3478faf0f72494e3b68eb523ae3e2a928c68105f5493e0a382faa49b159c8b8524b8bb21a2a924ce992071210634b8373052a210474b511182f644426f8c6931be1491e1818388a48b3c24921d13d0f213c2e785838aa48326041c54eff86de1a3c2ac8efea47f0da41c4523d82060a4c16f523b8382408410d4eeb8d1e3baa91ccfbb0b5148de25b919c9d671a0475951878cf60db48c352359ec21fac78b8ecca46701bc0f452318f3a3c5c7724eeb86163baa917c50309ee05ca8e0c0c52267031c0145009a266139476f845d0a3640224aac5d90e350c96192807b23810c961928954a45b17041e2463d847618f2915c601045548a600b800f0121196e32d829e837b16cc0de522783e206f26ebc5851bad057e185815e9e1b145c78652258a5239940148087081d488e02f904a8bc30a847c082fb0bc21c6a7f9c5651d0632ec08183a71fe6062a734c23f1cd1487e90f9011098548861ea8412a43f149c29184c2a43b006400f80e2a26f003c89b521b8aaa155c2ad89d4a26f02ac89b5219835e06c410c521784d61ad46fa869b0471485625480bf242747d4908d07901dd483e7028ed0a41b1f6c76b8ffea417010c904c5c303ad481e26884cb026548160558238a1a3017c04984f1801e038a276c4ed09e20fc216bc2d721a1014e28d80529b33184411b4d079b32341c15e8da69df71db475a8efaa4071bec768920182063a0a8ffc1dd050147f63048605068547ee718801703d1325e64b82c71a0147e660a8a38a3ef184411947af896a1eba8eacdfb01a647528fac557095215f261cc41b092603742388f4f187147ce07c812aa3e341340638138a1db12c487651ef895e43b277dc47308e213bc77d51ed8022003c195824d046e167c15b51eb87d20eb28f4c2b1056600642cc81eca3cf1dc448151e5896612c457951e3822a309a8f0c6091cf5) (ReplayFast.packedGroup 6 0x161466347f19d321aa22bbd2991f2912561b492b286af05fc7cd42ed80fa0bb429388be85db0e841d1807100fa476445f41ed85da125463b81ed0d86204a0f6c15f11be31dc0f6849d0a2a15fc3c88eb51d2e0bb424a86c3002a007445192c906fa053c293925101260d5c42842ed83da15640af8c77092a127417686970aee1fbc0bd906f23921dc43f887910f261fe439e8e8d0fa60df40a781910d52494405a8617073a43ca2bbc1ed0ab2057c1768495093a0c6c00a85a5004e008c00e85770ee21e4c746883d057238748378ed110b6040c912483d83da057c24e88df18ee125400a801d25920df40a7852724a2024c41e883500fa21462608278907b0a4c2ac85770f221cf4703449582be07b424e88dd18ee200c41e88d30ab21dc424a483d83da31dc46e880302be12741d0909511963ffc3c88eb51d2e125624a88929017155c4704357902601f446c41ed91ba237c63b82ed06ae07b44564357901e21144678015004e008c00e851d0a4e2394096809311ae043403e8bd306a604e406480bb177d07b618d85a5004e07b2176c15f11ba237c63b8357002a009c44b812b05da127442887f70fde1cfc7fd87f9107a202a428c0270636169415b877110b2220c428887690b30e847fd8c1111110bb6407888d108a05ec176879b11421bfc3bc8ffd107a23921abc8dd11be0d5c46786c311d10d5e0af88df18ee12741ab888f1026225c796884886af057c24e8c77074242541ab87f7101615543f7817b022a32021abc15f093a237c46e889706ae220c796883286af12741d09095111215dc3c98e8d13ce206c0bd9285021a3c9c05a8859110a0d5c43049e7893a15dc3c88eb51e5a437470789e709e63cba4f3c5770f2a3bbc28a83a121ca3c444f38817236220d2444c015004e008c00e883f1e5a222251dca3b192a0b041628c96892b053c9648efd0a4e22fc24a88331ed6232a640ce8f1ffd31de18d80270b4a34040f6c2e30572057c2d080230b3600740f680e30c9e03746408c8505ce31da676cced1a0d1dc63b88e969a0314ac46e819f2592224a456d2c91141225e45688450ace158444b48ad8ab222b2470c41b21d5237e0d088dd0d8a148c40192c907c620cc44988cb0a2204f408683a10d82234c76886ff1dde3c440ae91a3117e01c43f0884e91bb0da40af88c7a57a0e2a456c55b0aaa221a44bc3a111d242544724887874200540138023003a20fc84a884887c70e8465d415f82be0f8c81348058d3a34021f1c15f1ed220141f188c70a463bac965477d8a221df20afcf69100a0f8c46388df0a2a057c470915d0f221e4c75a8e8d21ee225c75c8887220223747af920b115944061f188c702be23847b4880511be14548ae87911d6a43dc41e88969dfb147434091009d73057c47083e3118e3da440288df0a2a45743c88eb521ee225c3c98e0d1ffa237441ec51d25910e661888eb882bf3da440283e3118e237c28a883d1e121e4c3ca879d1d1a3bbc78b8399115a1a74680857111ba04340af88970e623ab444343999ed220141d083991df9482e1cc883ca04f1b044704f699ed2068446f4f699f06225c7b488dd248637aa7b4c3e3118e0e8484a88e1238e32744434efda12a2372680c185204d27c61a989f0993b147c9604a3b992a327415f82c31a010f8e36183e290a30df40a79250842b085490543e3947623741f1888711c21b1446f850d027620f21f1c83d07c6214445648d59ed21bea428ca3b11ba1b0c36288e111be12cc95f87910f263ad47468e971da2225c08692c287c7067c1a4883d1476237400a8027100a04b41f186c511bd0f8e288810d0ac2131c1d08f090f221e4c3ca8e0d1dde0b7494682a1112e19ec09e8efd0f020574428807107c61f8446a4a3b8742425428e88e1258a20f465d8ed909c6237c0818127100a145478487931d1a3b444568a3b1e0a225a965c89725931a0496452c5833e147496252c9829e4402962c3a1002a009c09584e2a5873e0c40252bf91ba3ffc46f52af8a8e142a61fcc2f187e08fc62e52a9a42215e283cd07923dd3fde0ba8ff6a463105c76d5033859640ca3d2c3cb07521e92634cf09021631a2881c24d05a20cac881520d809a07527fdc559241a3fea912c35305b94126259906e82c3143c0b0855c89e304cc00684f0a02f3b5c8204fc7a2ba13ac7d84f9d8a2a0be27c4d04903ad3b963f289029d9b175c3454919843224641114ebd8ae63a72533c30b1dc929761b9867b14ce3a5a526c36d257d290675a8ee6946b05443e1809093d707c46b0498d8d820bba23bc4770c95247634b92b285df0bbc52e48738a9a1182177c2ef148228d45268f3301a621cc48e898d1e121e7437689eb1d4312cc07849eb90e60bbc52089eb123929a600781d8946b26344398f6712390bbe52e8873123a0bbc51a8307027a3a82533c72d0529298e7848a61861648c252ecf8914d10bbe439891d1f1229a428a813d131a156c78487930f2a383477792a910960bbc533810d251a3c440ae83a723622972177c873123a3e24534898d1e121e5477787911d6a04f428e82ef061605bc74b8a4d0692298452e8f1102063b847ce84e294c33e24534855b1cee298425491e685df21cc48e8a69131a3c243ca8eef2552212c3c88eb50a2a04f43d58a5d0bf239fc33a8e97149a0bbc0d24295827a)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc29c8e8708791e2e0bd87688f13415c09747618e7a0c8a3acc39b1b411d5632e914119d91ce628c90568e2b0fb4006904a8e1b042c1898e948dfb078c17f46ef8292415a36dc11502162532368c00f1fb10c0660a83008ce306bc2e486cd1eee16a232dc0d321d9173e08889c48b9b170476c45bb8ab640ba2c4d0790b1116be00880948b13156c4f641178ab63c2a07ac0f50066045c32d45879da228c46f844c5898a1a2a27ac68b02e6131610a865c8867159c2a08e8d0dfa063a218c9d123aa276218ecd53063a34ba1c8c4d122d90d261878d5a853f1ed417f41bf837e2ed45dc429d886a2e9a115c31b1c5d07de84385a8837f10c421941a98b7606fa0d3c3e10bf50566338822a82370e7414741198a021a2a000c00116cd00b626584d1230100060008b59023200045ac850109ee2dec016811b02ab084c345411b80022d64026850109ee075402cc5c30d1500b65b5811b164a2d1c016800116b2132c28184f702ae05cc0aa81ef040a084c5b18b7500b217342d7875516e21b341f087ac82ab046c592815700022d642658e3f16e2135448481f704062d8c5288b74823700045ac811900022d6428084f721761a2a08cc25716d900ee1f08098800300045b5402b8eb21e22000cb6d16ce000412e839705190006004802b164a2ccc5b3800116c61c2c0728b42805700045b1802b16cd00e62c284c2805742a45bc40098a0213dc3454003808e481a000c1db0002000c15d82bd053a32545b6832716d1000e0158003166600045b68b67072209741464003800600e45b8803d0e1e1c3437787070e4e1b4c00081f1034e0d245b68071073e1d6426784c509a2161c5a38009064e0ae45bd82e31c8a135405e8431023604640aa8159000e06a40ef85d10b9e13d43b083f1007500265b4800901ea1b4402d829e8b0f132c26880411ed10d262c4800081071514265853d069100e601c8b330db6132c0418587164a10041e2858d0b1e191c5bc45878b0e000236dc001008a1626592858781ca0a7e0cd8b42810700e459981f116e60a7c0228082853f2dcc59987110f161514265853d053e2dd42e685ed07c20d2643283c0853f132c848808381d62c9201cc7110f161c3c36d81f10996012c14f8b7300722dd4848922d164a0f840178059010627ac0a98f47168d0a7e02584cb1f2e11445ba83c10b9a399a01cc4cb078e19445bb40038056000a000c001005716ec5bd400180021c5438485010a06076c17f829d0007489c015802f00722c947b58b468003140428181db05fe0a745b782e903e2132c00187270e0e00040ef81a916ea161c913803d005e2dc48488b24800307c4265800100b2489c0de8b250b7a2dd48488b70853b0aec15e91b516d1000e0018f9b16cd000e5b68b6f05d207c42c3858906922da414f829d0006489c38683670e720c5a1a4c5010a06076c17f84cf09a20ae415a8349069a0a345b34f9b96da0e5c5b782e90a02140c0ed82ff03e2133c26881a9000e3e6c5b482b9056a0d341464f9b96de0ba49528b7a9f1f00fc26684d1014645a27b5c4cb09a23da60b6812c9e8f132c26891729e5f2d340ab8b2c96472c8c0ab8b449e5b13dc2a84f279ae2312c1208d2e9ac745ac6b14f1584760a3275cc2cb24c12ede0f7828e976b10d45da443388662eda662c65d064e28ea65ac529011e3a92586c4ab09662c3223fc4ff08fe154232eccb50cba32641658cc49d3342e404143378c06392a19ac33706690bd617a91e89d1f03ec096457fa33215fa624cc4919ba08f469643af87d20eba03cc0a308f601e273dc0a3226d1eae28b87aa837700f40dd47778a1a1dda734c03d25293926288928c8b6f16dc7344c9589a232521d8c5bd0761383e1288e489c0f07f48194d619ac2440a2dcc6031db5136628884d8807716e401d4d6185a247b2395c69f0e55346e874815e9a2b096486f47b78ade1eda683c71b0b2e39ea680c2852235002e1cf800a99c700348064ccb8ade452a64bc4ab21fd3256281909c8e571a0c39543b1807a0ec2640c6b71e2a4a4263bc4a9242530a605e8bd39d1a48040c54bbf807e0fb24f5c157010506ee2de8fa103751afe2b78f8e83f707ec35f8d1503f727ac5f581fb1ac127ae0fc81f717e907d64f581f519ba07e467149eb999634540ff8d1a83eb07d44f54a4d8b6e377a46dc14f2031231e1b791b2915b3b5c77b488f817603ba3fcc2d509c91dde086877683db15c4402415f915a07b40af83a5099a223c3fc88b5118e203c7c188a1108a2efc47490ef1872236a463c7f9111e0e0c44ec15303491fe61f185232592223c0af85a10b36191400a81a1004e04b424f883d113a1fe41b688c6913b2934411810d11392efe1b68f1f21ed29361858a4c911f2efc362815f093e005401381a110060f8c0968833119604342d0859b0b0a223a5dfc8ad119e22b4422819f101e00542d080270b3619146148bbf017a2f4c46d4c29908a067c4078015004e008c0658bd3910a2394096810d073a32b25dfc8ad02be127c422880f002a009c63684bf110a2394096810d1851279e77d8f4691c307fc5ed48df817a31b246ec383034923660cf86c691af149c20948ad8aea057c24e88970afa49ec3c8488f8c8a331a444cffd103522161d088778a3a15bc76c485b8ade139242cc49b1df521461bb8f9c907b) (ReplayFast.packedGroup 6 0x67c44c8ad48cd700cc33587a290a3031c88e47a38f463dfc08b8850915f0dbc5c0489b90120a3244cc36f1e15214634e8681028e156c0c28f3306fe034c17f81db096615f4939879101761c740b7827d06a24462404c3511aa9201e74589028f47045c2ad87a289eb14ac74684f48f47409c559466b833e00ca333ce8d0fa6064435485e3816a44a227ac18f020613d21f8c0c722f5041680b87da80671d3c019810513721cec47e86c31e6614544f1915d0f2e1ef43ce86ed0f22034c25990ed201e196407889cd13b6179425743258f3a3c5c58c41058e7604143a786c3064a2ba42f1851522ba1e5c3de879d0dda1e441f880d309661964876900f1de2179456d8ae5095f01c48d343f18a2a45743c88eb50eda0aec1c18fe707e212cc277900115c90fc628a915d0f2e1ef43ca875f0f223ad434788b1115e37ec8eb8adb095e01f41f885eb0f45178e01986c3064a2ba40828a7b06fa053c28a855b22ba31a43c9866b0cce3a343cd817502ee0674069851522ba1e7437687911d6a22c445784b31fce03c433c8aa6864b1b0c08280330e9e3d7c0978f33030a053c06983830a2a201c347915d0f261f4c192834b249a04e2192c51501a6201c8ae879d0dda0de434082ff22fe49440698809064a078c2f186470c16474a2f1cc130bc6042c66145e3a1da2a32192c06901a642840f48c130bc60c947d2848f01e1202603483790706057c8258b3301c60d0c3508809027202ec1ce8c4a90130ab440481e3050a16a40e2826890130e7473d48079bd212cc77885890f223bec038807b16222c748d28a24820b041439dc5750349041601986c312823d7c06cc9631252250479980d3029e0de440388090ab61a3c34082ff03b612cc82092730f221e4c05d80b70e3a3ad43e9890e80672c5c5388ee9006603645658eff1565036606c89e314c2271206cc85114c62c1a019cee920322b2c28a915d0f2e1ef43c987d30f223ad44d5889911360e0c15d868f006607bc92684b30f4628f432c8071050a07047c2403393561a3c28a915d0f223ad444c889b14061adc27986770cf214548ae87970f7a1e7437687951dde01ec2598ef101e6057432b80d901aa00cc082861d0e754066774901910a2278a80cd2451dd12b863c2853924992a9e78487970f7a12cc74a8657016e18640394a71962e3ba453889e310a226aa538cee9025e2c5c2ad8f090f263a343e99245159629c45538ae10f36042c29c9171147a40561a5903e9dd323f481789369d5b45c489e87d0962f1b0c58b8ead138a26ac4c0c36d06162602756cb17248a3c243ce8f1715662c661b7838a962f24dc4a68af98cf60db4774838a930314544c04ae19e121e7478b8ab31d5a29c255fc67b06da491c520ca410e892a4e92190a293ab02ec0c549599eca37a23a7c95915f2406458b89d515261d3c5704959957e067c4ac4abf93aa405455f837d029e406458b8a9315c205ec28a869724a20a4c3618b1922ba1e4439e8a4e9527406458b89d515262be408bc36f022d2a4e1cd903313aa2a4c0cf8959025e042c81fc39d194d40ce7af9019162e2afc81789d4a02b40649228b16930340541c6852f1301406680c86c515f140be2ad90278966479a530c51514c2457280cd00d0d822c6207ac17b1be2159c7ca8ed11eb23b7407a50159d620c2c753500d8d1e400e1b792b29ff743148454d51a0be400a521cf630fa114ce8028533200d0eee34785630c42106c9298765077511fe2b58e9c815b01ac27f855108fe02b236dcd7b033631fa1d8ca430761173e36d85cf11e934ee6528d67187f0b1c6a84b7396e634ec61f823d19fd3e767ce81929fc30b3c6ac43458d3a0d12242c3a3074a12140af4e4d854e39327ecc69d23ed08de05382369f97004c012812d22253ede01090c89f3b007c00880ce9f37132c93f45a78b4e1a0c01482af0cc53e5e00c800d026534b608a810b1281333e6968cdc987b147c6124c2b89460ea421d4c259f22424a534cc25048232aa119c2330462163c5344b7b96f630ac1218cce985730ac11f8c3c9f27007c00880c89efb3f940484cb3801e32ca5aec2c116b93dae0b6804102553da61678ca49e8f163c2c88f7d046d390e2e18e429e6b08241c24f2b847e32aa696d0e31a593bce795848c9de312cc80a8de88f4715647f3865709e619ec33c86770c3a186477887a3062d3a5625992111bd13a1e112827e9ccf192c4318ef291bf12ac46f4e0181be3802728c5991ca139169218de89c5f1ee432b4e09867a40fc1a14d558d3a35262b9919a9a631f6c381818a9a5f01348a0859103ad27fe1ba837713fd343e154866299cb03747db4c95a4923a5a5f1cf1b1be113c690e84f0887b12ac310843c8d23129c7c942298d2208a43544bb58a3a1f2a5bdcce51a6208f4627476b817a1c0c3b58fe11ea92de62b384ab017a188421e8f5496ef04bc74782da96eb08d479f8233031215425b9cc3f0482090c6694b719bca2f8a5b7cfcb03392db6318846896d32da45b68d59057a33a25b6c2cb0582336a5b5cc470582314a5b4cd6719ba0b146a84b679e6a1cba5b1c5011c263bb2353c5670d4d2d6665d8e211d052d1e704855c96870ba41738d54966702ac0714b258b1a42da528c57308cd28c628e850a93d7170c10985fa921315cc23147ad9a9231ac11e8d0e887b)) (q (ReplayFast.packedGroup 6 0x22be1d388ae94c312c4079490d89e63c42459c4fd1e6122be20c8460913f257c17f4751817a1d1a252c4a500fe41da3a3cb4703151b9e18a838e854b1b9c36082a48a73298479942a5854a158429c836f1a5a0dbc48e8e8b022a29f229cc2a51c4615841b78d2d06de050c29c868106fe3ccc17f80d303b617fe140871d0ea114e6486836f14e63c7c48142a5854a14342b08d7687e71a0492742a59c461b9c29585610706050c1b7891d0bfe22cc45a8e8b0206406c29c83590e8e463416e889f141a0a3c15286810d16195477c8add07e62b8a29cc36f123a292c457853920053be66a486370a8e1a6c2eb90210b520a3c0e690888bff15842ff4ecd895641da2ffc73106de400c1c585390e8a3d4c75a8903115e02f451f85ff15813ab64af82fc9c473b342b08ead1c4624344954ecd9d9a3ab477c8f67864a37aa77cd23512853b36373873115f215847568e2312713ac62ee8e1a913f0d64554889f114205ec1b48ecd1ea6352405e8ac08e8f15841b68d2d06b20db41c587450e8e3ad47468eb11d2e14e43468f551a922b8a766c3590a8e1a6c34c8cd5039a3ce47768ecc9cf70ea421c46e78dce49f480681a1246a3ab44a247eb9aaa119423383b51fb51b9e93e81a10fd50fce255850f00fe17ac1d490770dce0fca717c49f20ba38ba0f4c4b7083e426c0f483d90bbe3e924afc50b182a48ca3f5c7eb201a3ab47af892d121b04547454811896e192a26cc56109b11fae806927d0ac2134c756893b06da39ec4968ef9069a240c3f187e70fd6383437487210f7a3c5c0c28f43121a070458f895f1022257405e84ab01e6196403885e5221e255c886855c9023070440888130a4615ac25b8f670962255c2fc83d31bf617dc609819901be2d8c7b684d10c3d3d9e20f86570c2e119c0638b7705c13be61b6898d071622bc3a285391df13d262c28c048f4302ec698924c89b31e847d684d88d4f04543534f2580e24a0a78ccfbf0a153bfe1848ef786da3d22774c73f153d3ab60868e8b86de400c8be838a9cf7045418191869c4714346bbc36f24811a9e33686a696233a3478d8b109aab18d48524d2d8a1a490268bc56b19c312dc7ba4cbd9bde0ad2654c0dd23fd325e22284550aa128e600c8141147131a66ad8d6905d2345a5f1c10324e92c7e06e849f050203c432c81db00e2453a3cfc1150f3d2c762f58658962f129c32b4b119be248f47684ae581ba4a4256dc49f1bad2a9e2c28ca8951b325c882914c94f7192c41e4a71893e037432b847101de299630b8e22918f3ad44634a61815a142a52cc49715fd292621286149447051c1bc8eb2941707044f8906304d525ee31282ee92cf2f8c3f1496194b23eba019c19f00651fc631087f08c9f0f54327457f801a4a2206cc37714b2195a019c6c50d8603644f080330e9e23f428a89e30c42129c347857e92830c4c4f443539dde4a9a06cc6c301b22504774894101b23c243c88eb506a6240c565435380661d3c4a08f0906a61e5a4a0c0d900661d3c58f8ac906ee19ec7d887a38fce0d4e3de8fae81b30d4c18d8f5f0f4603644b047a380660d4c3d18f3301a624de3a788e5817a31da3d1c03306a63d7c3a780bd0aca2c7c54d810b03161c143ee868f2075116e05a89f087e3152c2a6834086a70d4c4f088fd0a2a26e44f080330e9e3d9483443538d861e8c47280330e9e2ba41a98a7b1a5a38121a9c74f0d1e250478487930fa640dc52483530f3a1bb428a83f1095225ec08182e10382116c50547a392ce1b0c4b180330e9e1e8c64a893692cf3d9c472c6c3163e2b9c0bd80330e9e40e43ed87031ea9238e9538f1905d5116e03d907687e314e425386210afd00ce362819f00650ec62b3868f1d5900ce216803312c227841f88ae707360e7436183b1025e2a6c0858ca687632c7c1bd818511ca238c2168f5f159219ec5308a6506ee35ec6ae8b811ca2192c431830d083e288c0e08ce1076235dc4b3845b08b227c24b3ce1312ce298e2ef923a94c31a3c9268a3d8fa2289675a8fe691330ddc6ae47d9a49a1f6486a43f187360fc2372c18b0dca03ca335c3950cd50fc6362842d00660fc444c4a038ace49347928784913327844948a6487e3067c1f88899085a00cc36186c512c227845648b1f1d2e0dcc3f187e51e363bd46f8829305b607041758a228ec3089489443f18d8a226434b842d006627843618b1f02f61a040a7837d24a20bfc14982a3073a280c081812d1da20fc437d82250ec1280e4b082e103960704511807b219a2fb244cc899025e10b401986c5072a25844f0810b06ea32f244cc42d00661b1454d40338e9e00cc44d8697140627141b48f610fd23ad476b84b31132428c4ed84e919c9280e4ac819f11f926ae0b789298d2e0dd48888f60921f14ac3458173255a0bfa458c8b11d1a3c6c3e9837501e922c63c987e306ea3f1a457c0bb1ea5226e7ae80328ee3156c25987708f473d841ba87e3029e0df478d9251052637c436189628cd70e746b440338e9e00cc33587a2913312cc37187910f72423c77b89cd0aa647523d1c9b9033e1e8c0a385750a560614799837f0d8e1a044e285730d3a226c05688af0a151e8e4d5819f138a0dac25987a313c61ca482047a3896615cc33d890323ce1f9c3f4852f0a5a1ba43de8ed710ba423c4ed91d5139919ae335855b0066) (ReplayFast.packedGroup 6 0x2adc8e5813d0216045c23c8afd017a062c37f8eef1e22056c57a807100f6286c2fc910f1606124c7f94479827a045c73b8af508673c4489e86f281ef10cc0a786811c56159c1f185690996148c08b80f7087a11e426e8f771cba2bdc3cd8ad102f6480c386905d14260d9477b479b822e23040c28f331c3202b223cc567087a053c3408e2b0792054c08b900115da01f4258846f15ee11e41ae8f4888f3053c799837f08f209e492840f79cee1edc340814f07c615a42658523022e1e6c45d80f715de27a45678a2d9ec6480a4f4c523030a1da207bc14f0996054c23680f68f37053c34084cb0216148c0a9807d09620ab41ae8a2d096e03de3da80f688df12c408586fd09e63c4437986f50eda3a343cd846e8dfb1a3c80286b70a6e3e1c3f142ad8d02053c1f1837f22fe0ab21ddc491077514ce1e5853288671a3c2b385690216148c08b86fd087a2abc33d873f060e2b440c288d915da10cc57b84b907a61adc3f28eef13d2056c7928a12886719ec347843291b319ec347851711b11bf637e835d1cee045c5e98aad0e7e2b3a5e9c10b02a601f42588a578b0a28b665f809b18091bf63db815307c615a4265810b022e061473b86fd08fe1a8434f8a2d1f76191c8c788bb096220f2516c523083e12dc0c2859d07b21da40cc84868dfb061434785690a46045c37e8aad15de19ec219cf07093e1f8c3f284331dde40142748a448dfb042c37e48d9948a295c37946fd896201f40a986ef8b0a192c663809b182d17fe288813a855b1edc340814f0ad2132c29181850bfd0a9637f87e5251d07de15286c3054a1b04377852b022e05bc54481430dfa2ad446c8b050ac204540fb8dbd15ad07de3408117119e233434e818506a23ccc1bf8f4b06860bfc8e982ad045a08bc03480e3175e2ba40fb895e91b31a040a1852b0996425451a868b15ae17942018f6123ca1f9c407c7bd0cb11bf608b8a890e7e2b5c37e8b0512061f8c7468115022e062c05e880915f51bf608b81850d3a42547cd83a7101210644818afb0fc6159405e84ab22451bbe08b86c3129d1a9e525817b20c511f623e850a854b045c152816f0d4e067c48d46a7854a045c42a466d8cda28da27ac11715b22a2c39f8ab6854b1bbc15286a7101e067c08b8ad706ba045c5848a890d0205ec2b3814709ea1bf2407c117129e250c4b28375029e0df492882931be2203678d86fd8fc63d82353c8d9022e253c4b2892b069606140a786a7006604bc51646a7822e253c1bc9251055a1a0417f8567101a203c265851d182a3eec21e895a854b068408b86a7054a1b1408b893d12a205ec2b383751ec21f8c7468f1b0fa637c476e8e88854b068408b82a50d4f068c49142a58d8a045c4a885670d1e0dfc21e89490d4e1adc275813b054a2532353c1170d4d1bbe37e8bd30dde067c6144dbd9ec249bc3f14c299e3e24e2377cbd30dfa0d2c0cf880f12722594495880d0cf6159c347837b030a0ddc7d88ba50fc61f4c74486a90cda00cc28e86211b7a256c32588630ade1bbc3b44bd38dfa1b1a06cc67b0c4212ac05e80d88dfb1b140d0811712a2248c498867b06ee3ec4353c7e30fce1a9c3b7894d0d1e2f4c05a85690ace1f4c3548617022e30a44a4908d19c22b944a546858d0a1bf2831ca3f14662104525505f823a0a8c05c504f96221f8a81dcbed01ca31ea81bc183033932c6066856f196105de00781769dc33b8437850338d1e493280cc933075224d20bbc42310c9002e0bb800a95cf3ce457347338e660d0a80bc41f15d23fb2800c09b1d05032e28c8569209a032c3688e829e5312148274b6d873619aa2d8c57316d90ebe2d883ae9a5f0b546974d0f8d3e343a724c5611c91271601989c49df315bc9334ea38b1a3a8a774d219238517861bc85e09dbf01c49344e659cca1052180c1850ad2146426582a1029e0dfc17b83010d3e3f0a754c02901be385a749c6d11596436407143018e721a141804e8b9f2232ea710c3b9197537be1698e829b573a5c75a92029b230a9c05c4cfb82521afa080c11f02012ba6342919493cf12744f3479b8a6e1e6a573c3590c5a3ca239cce19067e16a207bc5691d061ce482c80f705f92a766d58cfb058a364251ac51d0ae21a0434585cd23ba42541d086730e560d444048df51c4217bc316487590ea226a30ac61523b614fc7498ede854b14742b791a920ae416407b9250822f045c3608117153a0a924b1c4cb14690a96152811715d22a744b14acba43a37ba54ece8b1d05258e0d0900d12c62a746bb8aca953b258c7af8ea9153917fe1bf8769053d045e15285ff24fa045c77c8ae695933ba457548dd8a3a4a022ffc2a524fa3be42ff4539830a14e22ffcaf911ba40040a18ac90d020dfc79980d305fe076c1b785fea003226c19291f49fb7303c70945398d0214e27e3cc151f77132c3db856f1f5b386491c4f858aca10f45664f538cfe3bb470c8fba8867132c29b8419086615427a2cb631c36177428547699d3a1a8470c8eed232910f605e843d0ed13a6e74d85cd0f952ba6806923515d13c7e4a1873f12553be674586729def1a0428e84cb1d020a7a463c8c70f213aa6085831106de46141c44e8b82063a2a711c31107133aa41c484f309d63d12573d23515cd35de1858ef69a5b132c8ba846a968f121c0af4b178c422c5a571c4170c75))) (q (q (ReplayFast.packedGroup 6 0x3e6c20c8a8c8d4f1e6c2e78117129e002c3538573022e2a2458281150176062c37d8eb5101a1d647b08ad68eb3045c295814304761a74146890316fe1d62406c1170a5602ec0a1823b06b61ab43b089031f262ad40c9868106fe243a3b0c28d12062cd43acc53915691a9e2e78117129e1e6c005823b017639dc57981170a3e309454487610d4e30c43ac8c648ec3132c08b835b21de138420f810316021d840c5479b8b9e1b1a3b0c75b0df5173e36285ce8eb71db457247598596316a3a8cd05057a365a39fc23b022e1cfa3a0c0fb0325173e00581a10b9d1cfe06680bb0c7e318c399c6230c4a2bf2386c4b12211199e146908a8b9f045c4918667129a173c08b892313aa1c143ee866d0d822542333c6c1022e08ec4a883630ace1a3c3338703887a2522333c11712a215a4265823b0f6e188c50187a102ea040c571872f0cce442237ec28d18951bd611d80cd01763192353cc251f2632c434c869d056e33b2333c4b1128d18e67888aa28297416482b814b24a1161e25a840e8aef39540148e192255137621e8ad084bf04542ae41f78ad6097c12e8ce08017002c36181f700161b0444e44d980fa01ec508446f8eb63d5204dc1951bed002e0fb800b0d8a026c519888b111a2a7c237814f06fa136426e82850d0a35a41ba8a7d1ae6061439588630a6513761be814f0d020bfc92882930d1e15dc53e837509b915de79990a1073a35ca299ce190e651366237837d029e2a7c3478a33069629f40bd92510526136226ec17b063e161c3a083d10e063d5454a446f953e13745198a730a6611bc14283771ad111be53989fd061a11ba299c68f0ace0d941bd841d14fa1f8c3f2817b1e363bd419082eb044a27f4142866689bb28cc1a58a7314fa3a5c3f18e8d02f63b447aa8a9507a3040c08691a90065026e0fb800b0d8a026c17783d106fa13742bb8aeb0a660a141ba8d688a67289c18985328aef0df4340814f11ce23a40c285330626289c14286851ae6218c70c91d28a670e746ad44dd87a21a041be814f05f60a4c1a58aeb02f61a5c26cc375101a0c7a1e8cacd15920c1c1a5837b07a1026e0fb800b0d8a026a23cc0b50ec1026e04d810b08f2292c3538493829e0df434082fb05260dd42c3447990da21bc347877d006614742b3837b030a11e40a786810e560bfc065843d14bd11e61bd8a3f060e11be1bb875887a30ddc6d0409b8d1e1df401983d101360df41cd8681029e0bfc265851d0a1601bc17d82f72592042c0a9839d1ab60c4c2378ca70da2450407d802920b2421c2cf81c30ade18e4844446f8ace10f451084338ade416204dc39b073a0f44347877d0066356c28e810b02a60c1c554857705823e14560856f1cee46a482c809b157601f45fc43d18d1e1df4019851d0996042c0a9834b06f60f440a7868125923ccc39582ff05f60aac1ce84331cba3a4c23c443392be01a42859177030a1ed42d580df0052070c6618f6b008e3ba48fe827287a30d2c1ce837b030a45dc347877d0066147426581531ab60c1c1e888a11f0a2b043db856f1ea610cc55d8ec90e5e17e41d986d11aa21ebc5658028886722842378ac523763a721e8c313060e2812156cfd11e21032e2658fc6801707dc363811702de032c08b8a8b0ace002c21e8a828017045c2918153001629b40a78681055a04bc543810d07a23a044fd807b0866127c54286fd1ed910ce25d8cbf16a62a9c5eb8ec904be3df21e8c11715160ab4543810d02a604bc0a7856b1102220c2918a8100fa12c452b835d030a3ccc06983d1150a12dc0708bd716a6024c7f286350ed10f46258868f201e3204379890c855b39dc08b8153150201f42588e8302060ab41ae8a568017045c2b58a8b0d1e159c43f88811106148c0a98493025e2a1c08684d90cd210cc1f0800b150a304c1e98dfb10c6066c0ca819906ee2d8c5a7850a8017043428884c71e0e401c3f183d11d1a38340c5818f00163922219c13d022e10cc54044939cee04f408b8a811d06040c21940f78a2e19ec29940cb8196045c0b780f7160e144408584dd156e124c57e80bd0ea2062c57a87010dd23a0450d807b1d99124e08b816f019603dc583851109ba2adc340814f11a2234c0a9812f0216148c2b586ef096e107c2498f6d1bf6134406f80e1005247c47bd4493896e045c2b58681029e2344469852302a62bd403e84b114ae2f5c5a9835d02a2124a377c1171606127c53d44dd821619ec52286f30dea3ad47468f4d0d6d11e63258cc281ef1a3c3be856708f203dc340814f0d1e1df40a9812f0216148c2b584dd09761bbc7b68e810dfb0a3c5a446ef822e053c57f849f197e2d4c41e835d1eee061470d44dd8d1e1df408b856b029e23244658153025e042c578807d0962295c1ae8f3308de2bfc25b80e117ae2d4c249c09313d218d47f2446f879611ba07bc68f0efa045c559856702a604bc07b8479887a1d3a07bc68f0efa045c39f8ad5030a2324465810b0a4615ac46c8af101ee2bfc6098dfb10c6066c0cc876906ee2d3a07bc67b0d1e127c78386fd0fca13a47778a44819703dc23c8681029e38ac1e4810b022e137457e80bd03161bec3b680cb1cba2c0c2498f8a8197045c57e80bd02a62bd480080cb1789137673b81170f6e053c468815307c615a4265810b15ea01f42588a5706ba27a43774479822e) (ReplayFast.packedGroup 6 0x1cc0bf8617148646da039c5110abe131c4d8868f105a20c44d188af0cf604f474b8f1d0fc61f9414c82971e361f4c3c18eef1dea1d8c19091b702c60bc42e8860101421874039417f905e20cc3408c850a92060c0c088671d9244ca0bec34d02ea32144d8817f02fa14442af84c7105a20c44d188af0cf604f474b87e30fca1f4c7778ef50ec646dc760816305e2174430e86190cca01ca663c4b100fa3002642ccc7033637ec4e1864b01ba3212663c14f0d020bfc0ce80690f9639fc8564cc3821a41c4720453b8a763cda650cca10d8a307c64a87038ace06843814ca18d8a307c64a8cc3069a328465f4cc38d4a05bc31f80cd0c4602ec62e4cbf8ace10f45688aaf027a3a5c3f28eb51dde480c720870c99433d7c64cce4f15a23d843f18eb51d1a480c768810d0e9d325636289c110fe1f4475a91911ebe31967b089b085a70b4c17d4c5b876e4a2a62bc14f0d02148c2658e831d360b4c73f8eac983f403460f4c29896201f47de487f8c4221fa60fc1a10d82045c60f8c2918ae0c44185899f1ebe26ba62bc117071e1d1438e8af9135e1a040a78f3306fe034c1b7828103b60bfa618c49f1df530a608b8c27a46a26f260fc6c11201300e49e8dab126114ee37f87050ef214ea5fcc3cb06ea3392585c0eb183d29865308c2301d63232530c0e901ca31b238bca6116150ebe3018716806300c41d74b47968e210a5e9c0fd05612c2e6e28c0507d236fa331cf390cc618b2251cb0b09452f165e28c4a968f045c46643a587460e945a34bc598f6039c6b649158c122f143c64017802e24520b4c0110561020e20280450bf6020c0b48ea2978b1a745ba4b538412170c036c06d21792d3e6b78d5b04062fb2100ccdf17da08046b74a3394662fb25a6cf9714a901b62ec90ad00de01b259ac5df23f52cce2288dc2963700349514b0f814e093c4384a33946635b2586c2591dc52b261f084c28f7f01843df4ac584760322560c065252521ce2a1887295173cfc3258e591fa62a2a55dc51d0a4e1b32553c5411c69219e2a188669547050c0ce4a9b889239aa327c52724da3a94327406d80da1f1a54ac52701312a3e2e187a6951b3cbc5cd460b8c16191a306c5d30c96191c431860d1f921e9a545c5dd090d29f61658dca94f712c45864a7380d2412a530ca611b820fac6014a6187ca0f9c60341e783ce07942c6800d03a9296e0f281e7002e432a033c067209528c62658a3094af40ec6254a3381d231ea0b8c17102d6142a50fcfb3033927ee10d85df222927a602190cc92f70124028846892cf2ec45d384d516990f0e1f083c292b7183c4ad46df92ce1b7c84c4967806a398a4adc249205524ae0348b328d9f171c12d90e6875b00dc36783ac921f23ac03e8970921b0ba40ef48e7956a077450c48d988f63892445c07b11150a4611d8290919303744e148af915e26c41b889a291070dbc44148af86ce0dac4d044a3a12e2c3c2518b14913b251c03f8906911701f450f488386ea26c2406c80d161121fe2b191b690df02c472347e18fc225ec58d483d93ca18844eb480d8c422bea3f0c6230c42297a3cdc5910b3e18ea308c6110d45159608b85650ace2bf23b0cc931e56327a3acccbb07660e9c57a84b105591cbe24892528e1b045c3a78c9515650ab603e85170ebe3bbc156453b898e3924457853a8513131c2b386fb0dfe1c143a187790fba106472482890d511bf633d8a5a8ddf3a5c1b989668d7f3a5c1b9904e8ccf08ec6fa86b51b32363a0e8c1d10016054c27ac6c10d860692005c5cf03a2002c27a8667153e1a3c37786bf15351bbe00581d10b9e13d43338a9f0d1e1bbc08187a08ddf002c0e885cf09ea199c54f868f249a1f6c3758567017610f454a872f151e01f453046678cce074408585cf02a61bbc097903e8ddf199c0e8810b0016173c0a9903f04761b447ee839d0dde1edc31f80bb1ab6422c632804d058204ac07d8c568ddf08ec8df908b237a40d2333c1d10016173c36384f58d8a045c27a8a8b0d1e199c54386bf821a1e82333c4f5022e2a2c347823b099615a439f87b70c461e84501810302ea1cbc571870d150113d636281170216199c0a9812f09ea053c3408523169a161465f80bb03161c143ee90330dde12c47b68af48ccf1b140a98e830da208ec7ee80bb0df913d636284f50216045c05d818b0dfe1c1477787dd20662adc8e58f5b160d13d6362810b0cce13d434787a08ccf042c0a9818504763a2c28c856909961cfc3db8ae30d7e1b447ee86668d7f326466086bf048608fc6538c271c4e32823a3c68f0ef9173e1cd81d102a6002c2e781a48cdb148c29cc14f0a71173e11d86c106c507460e8819f03a21b0c2e7866d12b6393c4b2466d8b9e002c05d892b03a21b0c4b2874700660454698866c8e8f15bc2e7851d03a21d1c614837d02951d1e2e787b70ade132c0e8800b030a259411d8ae30deb188c353c39b073a35c20e8c00b0d4e173c08b894f0f361d6458281171512045411d80cd15f603043a3818b15e61bec75a876106b61bd48f18f91009a05b43f081d08ec314ac0a18117018208ec34e8c3912062c0455a83d30d02142c29e87608eb31e6c2e78117129e1a9c005823b0a3e30943ac86f58476033408b8afb01822a241ad8c3118b60b2c37a47598f36173c08b86a715f61594005869d030a)) (q (ReplayFast.packedGroup 6 0x195404c40758ace10f44a4856b127a1a3c40083730de624c460187e30dde25343e98299098e28dc8db82f10cd2186424784b70976252c03a8946827f185c3d94113a1221f2a084cca51ace0b3c66e40db822e159c26e40d788c2099c23140759d2e1f943af87e31e361fa433d83cb00ea401429b81aa8167230408b883680eb143c33d84c7079632047a886d507de036c06b85e7027e0eaa039c073183e1b1403a81a111ea02cc36089c9192a264c1ae83070e8e268c4e28681099615a47a5832f0cd902ce03a8c1f0d8a01cc0d088f5105e20cc36089c90166264c1ae830706261d1c0c289a312de27140a7837f0e561a147dd40b380ea1b1460f8523016601cc0d088f5069a044c0a786810b0a05fc4df81a91d020ec424f8109138506a603d8e8112dd05fe1f0807d09622cbc13c82fd17e607dc3da4113934622bc186896f0b0a070408989bf0bf24a0c70a821e822701f42588e32816701d460f86c500e6068447a86c113920d8c1af868f1ebe268c186896f0b0a30a44df8e77250627141e484c70a22401a03ac0b3183e1b142ba81d100ea0d347af86c100e6044c55b830d143616146148dfd15e9044e60f86c50aea074403a834d02de05fc059cc1f0d8a15d40e880751ebe0684360895100ef0c8449840758d8a1b041af823b054a01d40a78c1f00ee2b642b3843d15a2161434085230f9602cc5678e81141201ec1d8849f15a604260fb8b271ed902ce03e84b1165e09e475682fd041a2fca03bc17b0d8a1b041af823b054a01d460f8077016611bc57e40b38d2e05ec3608c1f0ad616140598b071d06040c7b087590fc902ce2638561021a14ec0c782670df61bfc3a187790832407c72440778d8a1b041af823b054a01d460f8c990aea07440398c1f0b0a1a5c0bd814f0d0243e429192c90f9601dc2658e831bde480c5188e7719f6175c09082d305fa1cf4037802907be0d940cb819b084e03148aa80b280ef1a5c2b581630d02053c42f810302ae01dc258849f15e22bfc74081e880ef015413c82de80eb0b8c2ba81d103420aec3608073183e254449e83190d1e1c0c39a87370e12161403a8a2d129901d629187cb0bca15ac40087fd0d02053c0d48113021201dc4a38e81120e01d424f894b03d337ec0f4819b05fd01d61148f59016e1b2403a83b1965e09e47564229901e1c0203bc4b100ed06a676883b10df613ac51240778212044c15d87cb0bca08a47ac80b70d9201dc5ef81a9183108a628784c702f6159c37d86ff0e0a1d7c3ee8f950452199433484d5079a162a1d8c4c702f6159c76886fb0dfe1c143a187790fba106426b8fcd236d0a963608c1f07621b040398c1f0df23a0c65d8103074e16140c88ad91542159c21e867b15a239dc567807d09622fec15682a4832305ec2388e7709a61bf4258819115e911c62b284708dfb32ec1d384d30dfa2adc3ac902c8dfb3b440c882ad0dfd1be62ba81d10d8201cc60f85850b021be456c8aa115aa1a3c09e830d0cf6043450486fd1c920e9c3e68acf00fa12c47888bfb1dde0a9617282a48df31be414bc297160e2acc18686bf0382285a14bc69702f615840b1810d052e2ada37cc6f90e1a2c1a37cc56502f60434238c18f0df63ad474b8ab70f162aba1d8c57503a206844a88703076212ec25b84708de724f474b89308c031b044e44373927a0dcc49840738c02307c36281a111ea01cc4c986c106ba2724347877d138a1b044e485810b06161447a8185198e26fc73b89c11a5a18842558dae8c0301cc2ba85ce852f23540c7407380e6307c36286c1139206844a88297069a2b643008b070ad232ec1d38585198e2bd473b856515fa315c255876b256a2ada300c17b0ac204340c787990df601ec03e8eb514362bd474b8e81156d0a5e4e4816f06be02ec7af8ab7027a330c5838e830206062c37f87590c7e03343998c5c80e71b1403940a194b22bc2039c0731942028414b4471834224c44a3894b0d1e19ec06e8c80852f307c2c28297076315ac0d08931064224f460182f1098e2532190c34d076205ba178c68f0ace05ec74b87e31d1a1f4c3c18f5914ca46da14bc6810a461a940d08f5f06be24f414b89470962300403f890703820b461ba904f1ec10a5e0d0814f052e252c24f8db0852f07dc5be8f6c81ef2a8456780f715a5028603986a5183e02841af828982de05fe7af868f20661e843e88103021a3ad4741817d92062aca050c58500e6328460f80a1183e0d3434785850ad605f40bf8cc7159e06465568dab15e105fe1a68163198e2b3a0bec34d0ace15ac73b817d15aa2acc0bd867b027a3a5c1b987e30fca1f9c7468f1b0fa63bd43b78191064246dc17880b50c2e33842338aff0832127c13b847082fb131c288816315421bf433d813d1c9239041d386f31fae4a2a050c68f069a15ac66380a1159e058c5168af082c705ec2b3810d02c50286340814f0a460d3473b80a1069a2b541ba8f610fc62c4412b81c105a22df475640a18ace15ac0868e7f014205ec0b1ced10a76099c14440a1941201ec6008beb093e07dc56940739942307c03981a111e901ce60f86a50b0a01cc0b7835f0c463d7c61489a3137e19ec09e8e77138a131c2af8511236e1f443ed87810df20f24953928312dd01ce2918c1f0b0a01cc4e28e77198e26fa039c55f069a26c466389bf02fa) (ReplayFast.packedGroup 6 0x70404f8e8105c23f7c6f990da869f0df40a7868105fe06ac019837d029e1a0417f92511ebe0b8c08b839d069d0d5e78487970f7a1e5477787911d6a3d842598faf0cb23f9c52385e509e60f443458f1113e907de1be814f0d020bfc92882a31ebe0b8c0c5835f073a0d5c0e0809f06b21fec25992c70f2e1ef47d78657127e185c4f8826b018e07da1abc11706ad0d7e489835986ea2db21aacdfb1585079e1ac835f03ce0dec0c883730a2a3c243c8879d1d6a1bb405d84b306aa03cc0698f310a12240c73f911e86e7156c813893a86bf40bc1af435983ce1a041be809f05ee08ec0bc814f073a156c1ac85151e121e743cb86ed0f7a0a2482480bb09664aa445b80d301e6196470b80710bca071c1114359a09206444a243558ab602ec25992a883cf08ec0c5828b06b2079c1bd835516fe31a485988b3227d0d561b98f090f261e743e986ed2066281c259835486e7064449d41e786b208ec145818b06be0e545b68c6913fe42c485e81e704010d7e494819115550d6611d828b022e0b8c1be814f02f21a0492882ff06af06ac1a7803286ab01ec91f434f8356062c15d8b7f1ab6257c2938689013235d45a78bed062e1cdc3848e0719be34bc3668fc483170a941ab801703160d544e3834f246a26ea1abc017054a0d540c5834f022e2b5c1ac89aa82c714a40b1418b86ae0a947ab818b069e0dcc08b835f07150dce1b7818a86bf1d143a68eb51dae37ac7b089b885a7037413f418b854a062c1af8f5705a627121afc18b054a0d541af89c1069e155c47a8515094e15e43c88eb518c90d7e152834f06aa062c4d8835f138a39dc4df8f65211d0d7e152818b05a70d541a782d31361062e15283571eae0d3c1aa835f15aa14340a1855b06b205bc05d84b30af21e4c3ce8e8d0dda062c5f180f286bf05ec1ab82a51eae0b4c43a4357854a0d541a6c01703490cbe13f872508e50c864fc8e96863f211408b88ce86332ad408b89ac85e743d481b823085e3455c35d42998a1a043414c42df9eca27b2169cf651bd50a961cd82968533483c8ae4297802e1b1a144cf091c0640ca133ccab1b0213546c642298a1a42aa0fbc1b310d2385a0f4c081095a17ac78941ab899614744af41918ace06420d4c78b1495064696387931d1a1f4c57041879562061c0bfc0dd1561058e0a38123011a05ca083c107121e01fc47b41139e6632f2087c10f11de0c0c478410f86160c444c7410782a601ec48740f78d1e1a5c4de40db80fa454206bc9df022e2c0a058c5eb17b102861f7875b0eb901d67fc8fd480cb019471440738d761af434786970cf62aaa02ec67f0c8d005e05886c10d8a0d7402e8117034201cc038807501ae02844238849133e3ccc18880d3071e1d243a58eef0dd2056c07881110956278c00b89d881af045c06b40b18d82017408b80b11ebe035e8068af9135d02c602e8117184e0286806805c80ef17943e540758342017408b900d12010176362805d0c0215d42e7805d03421b1403980710d82254446988d100ea2b641a68f5f02de2adc05d813d00ee2c1c741801702062bf425586e480ef14440868ecf031501d636286c112a2148c0398075160e15a46f78e8302060644340814f05fa1f2c107896280eb05ec058895080bb1a940d086c500e601d4417883311ea01744c9835d0e8e271400b89c1200221fc1dd87d113863ad48c88681029e397200bc5690a461f0c26581850f6e39dc7a980171582024a02ec0750d8a148c0d08833105e01cc64a856b00ba0d340c28f5f02de268c3118077138a132c3e18e831cee1edc7ef80171ea62b0203bc67b0abe28f48db405d80ea1b1464a856b0d1e148c0d086a500e626c41af805d0b0a3d843f3876f0dd21ef453889c3083e035c08984d31cee028202ec6c50d4a0d7c03a89b1192a068447a807300e2268c09e8e970fca3bbc02e89c51d0639dc0818f11137d01764d889a31d2e1f9477a8eef0fc61f4c78d867b027a22bc347882d1062131c2af85110ec646dc744815d254e187430c86650206043c083896f03820b7c14982f3063e174402e835680eb15d42e7807700ea1b141a6828881633d844fb91f880ef01d403b86c519321b14352852306be0684039856b0162026425d814f0f9610142f785f307f6035c2a287c6816315ac36286a50d02148c1af81a100e6421c07b85851d02053c45588a70d02005c56780db0962473406b85450a9a107c05887b51e8a43446928c8c81ef1b14352835f0ad6148c34781a100e616140b18e8101431a0400b80db239a028420f80d681b71a040a790f92592132c0a888dc81432bc40508bf915fd01de03a85670d8a01dc06d8cbf087a2abc1868a1281b701cc0d0807701321a94362868f06be01c42b584bb1cee036c5508a0915aa144447140db8d4a0a5c0b18ab3027a3a5c17887e509ce1bda03bc6a50d8a0d7c2b381c100ee036c21e86bf155d01de36286a506be0704347807300e215ac2c2838100ee2a8407b837703ee107c6bc8d7b01ae12c443189fb159e3be484840f7954204f4569849f1e0e03dc3f28e771dde2b5407ac511021a057203bc56b03821b1435286bf02c62acc7418103032101d60d086c500ea3d7c03b407583421b14352835f0d8a24f4291807300e201d41718681029e1a2c1ba8f610fc63a3478d87d316223b4407a82570382))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d40658191021625043c98e8d13aa0bbc1a58515148a0dec3cb87bd0f3a1bb413e851d051212cc4518a07050a0e3c0e1829906423cc406990ed11ca3bc455e8ac300e20ecc1e98586864345dc0c2814902b23eca14cc64b159604ac65642898a3a0dec1a591772592063a13ec0b71e121e54777810b12821e4c74689d505de0d2c28a8a450f2e1ef470687910e3a00ac019812f1c920e9c13e8a07050a3f1213ec37b0696053c799868101a609f417f41919e121e5c3de879d0dda1e4475a855b0966196448185e514ea3ccc06989e721da23947788a99152212bc54b4159845a3822065c135016e3c243cb87bd0f223ad406585ff00661474259815881970dec05b8f090f2e1ef428a802b05123c140658faf064229ba065c51d06f606140a78efd0d020bfc39582f70196063c0c88faf145d063e1a5851d09960dec0c2814f0d020bfc39581ab182a063a144c0b71e121e4c3e98515005600cc097810d1e0a0a24819901514510a2605b8f090f260dec3cb87bd1d1a1e4438e814f1e661a0435480d305fe0d2c13ec1db096609f474a8657044a0e742f1418fa10e14ca09ac4b3026a02dc78487970f7a0a2432c85e50b763c243ca8eef0a2a29145558681029e042c3ce86ed0f263a343c88eb50ab61a2c2938adf23de034c0c74289826a02dc2ff80330a3a3c2425987970f7a1e4475a81598cb23eac7f34135816e00ac379837d005602dc09a803302b200ac05b86f3029e1a0417f81ab03de1474265850b00de494414982f71dfa12cc78487970f7a1e7437687930fa63a343c88eb50e7a156c1448299050a0e6c191887d10f219647f3865706be16b433b86790c32070c2c58e170f52034c2c485ec85333d8451541358de61a0409a815992b229fa09ac10d09663c243cb87bd0f2a3bbc3c88eb5053219647f385e509e61a2c788852714f102de36180b706e602dc0ac879f026a00ca190c51d0ade0c840129056826b4b1c3c88eb51c9e064409a837b0056156c1ac834b22ee0c8448189348643147426581850ade1edc442905702921da45654159816e00ac817891e816f04d41bd8185029e3ccc34080d30e560bdc17f80b702b2204c190851d019623944ae4321806614342ad80b7022a04d46f587931c1a135c1d387970f7a1e743768e8d005604bc340837b029e0bfc79980d3022e12cc19081390696197407886590c2a17941f487d50dc905663cf8033096604d482087931d1a053c265868106f60bfc28e8c150e563bf417b8185019606445bc8917069614cc843895e820b041443f40b78d0204d41bd814f05fe0bdc3958f3301a6061401587f7125a02dc019851d0196239449340b7826a1a041bd814f05fe076c6f587970f7a1e4475a871d0a1a00ac34787f50fe63ccc069831b0ab612cc0c886b72552195c13e86770cf202dc30e861902b104ee0d582fe826b3d7409a813b205e24ba190c7851fee223a09dc14f06fa00ac28e86c324a225147278433127d04d619080330a1a04d409d86c3128904d619081150ab604d4769432180560c844908771123d0c86171802b0642248436188b112590c8601586f9123e1434490855b06411be60a7837d005624842ad850d0af61e4439e869702f649441498a4e8def1064484418f831e3d340ba8f9f0d751bce78487911d6a240c7b08a6a8dcb249409d89568dab30c455846c98b1e3ba2015c02b0e751afe0ee83771a311aa608b8033027204344ea447983f607d491481cb226a287a191c17b1eb21a4c354847906451a860c58cd48ce3005c884466d802e441a1d2c3a520a119a60c58f98821f045c08745cf8316173a32ac18b228518e60c58fca8c2b081c4f446019eae30f22f3c18b1d8517860c5925685bb062c16e42e183160b8216cc18b05b10d860c5836086c7062c1b1435b83160d6a1aec18b06b9174634c8a528007062c00145a7831649622d2c18b222515962808f528a77062c505450f874219c2273c58f0c29131615d84c489bb062c42b42db83160b6a238c4d114710cfe350833e88df0b2c7b4445b8cfe492a21ec0171b6d109e1c88fda87a30ddc65443cd8a3a3a6a1e4c5a50b4d0eae00b910a873f343c810868a86bf12cc1c7402b8d8600aa1aac18b221907de1ba866a83cf053c2f08f328057079c01582ef03ee0dcc2598f090f2e1ef43ce86ed0f223ad40c5890306aa281c14281c1071d0d5678487970f7a12cc32c87911d6a240c3ce86ed00f641ac2f58ef120ee2b1c55e80d306a907de7af868103ee3c243c8879d0f2e3ad437687bd1ec212cc32c86570bca185c345852715be01f42f580f308b6283a0fbcf5d128900ae0f381f706be0eac1bd8f090f2e1ef43ce86ed0f2638343c88eb50a2a1a3c78286b70cea19e458b84b30cb2195c2f286190d1613f428e85271e6200cc0698e490eee03c42c4839f1a96225401543b186f6070414289190f920d3a1d5cf090f2e1ef43ca8eef0f223ad428a868f1ec23c1435b867509e612cc32c8faf0bca2a9434583d10a4e18e21afc1e703ee0d7a1c7c6590cae179430b822321a609ca1afc55b06b2409c347818b09664b1c3c887971d6a1ef435b86590cae19d42f2861706be0f842f5890503820a14890435fa35624ca1acd02712210d5e79d91fe83cb42cc0f2834f829a3cc20fbc18b06fa3d7c34081f71e121e5c3de8357069e) (ReplayFast.packedGroup 6 0x28347d7818506f6108c0f28a21073a04f40a98d5d1a3235ec5a1864b09be165c2e982a901ea2fbc0198e7701310aa6038888b096a193a0f3c063095225da05bc1a300c602dc0c8c19f0196242a05bc063033e23aa031c39b0d8a018a039cd5506b1018e039837d029e02dc09d803303ce116c086807b073a0df40a7868105fe49440cf8063164e06445e8895f1a5e1a245ed81ff17e9079e06581e703a101ce05b82a90196067c23c8965159a14e4175872d00e511e6065845b083a07dc55442a9816e108c1ce819f01960dec0f29177030a156c49c88a100f6157c15484790ba617bc04c8bf68abf218c0e68d651a3a07c467342a986f645dc70c8533055241122adc37b03ca1afa26fc2a922ee14cc6aa8fbb039a0d64035406380c62f9c30a92291ee6420a22dc0cb033e07dc4a144238196074205bc6c5016d06461ce8bea816f108c0cf845b0322240405b895901a63ccc4de445b86fa053c34082ff11fe01ec22d84df1375116e1be814f0d020bfc7998f5f214226741ce83131ac906461be814f027600cc2af868105fe37ac3c887971d6a1ef422d84c50321137e1ba839d0ab62a545f741919ec206447d788f3136e26cc4da9179016d116e2af8681029e3ccc069871b08b613dc05b84de8d5312cc820455b9702257a211c1a3033e156c21185590d2223c48358de9016e06444d4879701a626943de8dfb0d51108e480851508451aa67d789a68d23156481342878cb20a1c7f345e386ea3cf47b044df89be149c4af45bb9d1a3aec16e435786ee0d5a254c9790ab212a2246c863091916be258902484fb09f493b416982d23e222c3c02b03a1156e2ad897686a73a5c1a987e48aff26bc4cf8a5d1201156e4f289ad083a23fa29ccaeb06e22b3229ac54d0a86118c132846089c3240c4c744df832223da254c96b204e25da0acc189003e056220ec2eb06ee1cb420e4423935e238c48044198ca235ba09dc681027508a6093851f06e6061c8ac85091cfd061e170818705b907b616a8ee109c5061e16a929a82ff118412a846282fb129c3489081208104162538104829714740a54135803216ba091cf010af504060c58e4c81db010c02082e080d73a3c170402b81da00ac03585290de6032c2ad8117026a04042b8869d099639dc29c817e820300ac8fa84a9017a13843c940ed8de603b4080889b23ea1e4475a80cb022e24dc95b817c820304040c384a91bd61e5c3de879d0dda1e4c706850d01da00ac03585290de6032c2ad8575022e409c32c85e511ca41dc06980711e66404453683a7022a135a080c187095237ac3cb87bd0f3a1bb43c88eb502021bcc09a869d005601ac29481850196156c08b818b219e050c813865902461794798868b06ca19d435e4187819603b408b86f300560404035855b204e1b9455741018196156c08b858701da1bcc2ad8deb0f221db426280cb022e2bdc05e84a90ab615d425f864b18da409c2bf818720963cca076c06b0de60614065802b022e10b444d8deb0f223ad409a869d0ae6201407686a91206477a076c55b098a10b444d81350ae61bcc065802b022e409c55887310bc60454542406b8de6061401580cb0ab6045c03580ed0a3e08a48c4857d0f261d9c09a869d0ae23e6c20c8101017a10e41d384df02063812080c0ed026a00ac37981ed00d608a408b80cb0ab623048138101155d08a6265841f21de04d20bfd027155d03b6379802b02fe045c2ad80cb01da3ccc211857523ca050c7988365045215ec3cb87bd0f261d9c3c88eb50b7602f475b86bb0cf614d473d8ab28847409c55640ed819600ac0bf80d30846156c08b82290af61e74376857523ca1e5c3de8143126e16ec2508be301d916ee29590270cb201dc55744858b36168432384848847045c4728aec82ff045c065806b0de604d42b9869d030a3a740bf8501083e3cb42ad82290af61e5c3de8fea82ff15d48f2406b8de6032c08b9197026a1a742ad857d0f221db40c28575098205fc7cd841900d6231481e88ba80d71bcc0c281350d3a3e6c2b8855b0afa1e4c0af802b0286032c08b864b212a19cc1d38103009e047c0b6900b182e01ac2628af680d7108c3db844900521594530806b146105fe2ba84c10196045c8cb86f30056050c3258bbb0a5605fc340837f053d05fe06581170452465c379802b0286156c36a80d302fe3cc433d83650b751b5608b855b0afa1e4481386d489c3147c270909302060e9c7f146f39eba032c08b81350df22b5484a8673074e040c3798acf1cee3c3c56846f39eba032c08b802b0ab61bcc4f646f99bd600ac7ae80cb022e1bce25987970f7a1e4475a852b1206196403b8aa08dcb14ac0a18f330d020dfc17f80e11cfe42b434546a987a615cc25a8dfb1d3a038406f84d10052023462d45e38d3a14ac799853909e2192c5ab435786ae240a2ddd1971d6d16267c181008b0f131457f41018a56050c799868106fe040407080df05fe00a40d5812524f1048e7af889321fa050c06980e101be00a4091901b00e202348b28aac898b03744f344af87a23cec7834433820613140b94373824e327495d86f105c10d660c5885086470374078432189964254201868a853306d40d782da84fb1a1c74f419193da12b42f58f00826b3dfc065c19f00571cec361802a816f01ec778402b816e3c243ca8eef0056)) (q (ReplayFast.packedGroup 6 0x150c2a084e302064254177856709a604f47e787e30fca3a343b38eef1dea3b440c68f11064a14dc1bd82d7095610e417583771cd230ca1cfd095051a00ac005828c864b00ac525428d87de0a344c183b1131601bc0b78325211d0a361d8898b073e0f4c2118479028628c41ac850d051a2a4c4be428d8a4e0ec44c5845b075e1e7437687970f7a0e7c23c842307a6050c285853d096647541468b850f223ad45c590431e663d844bf44798762069422dc3b1131601bc4be819f1c8a23b2211c68107df25f492183af8762262c25983ae87632154806898c875f3ffc84791f506b2260c73b8984873f261c1d7839f11d90ebe24f80dd0762262c1d78efb0dc61ee41f78c810d6e21744c187e708361dbc4c2856b097629c21f7c0dd0762262c1d784ef257233921d8c49d0a2a3bec7c643af8a5e1a3c4c684c513150e7e7a081a113160e3e24e836f098a14bc2968ce509de21721afc49907960dbc3478ce486b300cc0b7811713110d3e312834b95f6045c4eb4317822e274a17bc5710b9a0ef42e542d1919a0aa6015882e8547220408b88188513213408b881483e736246c386511b15048e76f81f31ce22f7a037c6c3051201bc015812313790a26361802b00de018c177837909660e6c0cf89011bd21e443ce87970dda1ef479980d31d2a21648f79215016a277c4e889d91a4612d46098a8b20a901be144806f00c60e0c14ac19f02710a2603780331bd61e5c3de84b321a905f68458bcd1b1d052e7fd8d8e82773e4476c40cb80c60a2a037c19f06fa032c037851d0d02018c09d868b029617942b7817d130904ee0a7837d00de1a9409d837d0d02053c17f819f0a3a018c345814b1e6a08342a0856f196218fc1cd908a80df147434084cb176a0a641be814f2592494417f850b054601bc09d8b531dee0b840948ea8850b15bc730420f89221cbc3dc8652831f17c489341598a8e175c79c40638d86018a085c7a31ec1035631084ab06ee19ec4b0407386aa1282031c6c500e605640318285021603547af802b03822bac340818b029e0df417f83751af60ebc8e8826a81ab1b140398159031e00ac031810b033e07044b28355159a04f457582851d2e1f947778f11162617e486d8ce301a9063e362815900c6042c0e0818b00e60a141bd80cb030a23a4566917706ee35ec728886313f6174c29941598d8a01cc0ac89bd13ca048e0cf812282b31b140858f5f00e627944d7819f1c8a2402085c6c500e6083c0cf810b00e600ac4de812392b22402085c28900e6018c142834b06f20bdc0cf8185029e1cac342812313ca2a7c47489650a66042c2c7818f0c8e04bc656412385120de4031814f0d0a0bdc039802b10921a04928818f013e0aac019834b00e6018c142802b1bd621243ce879702460562144c073033e0a241bd807300c60a1415480cb153e2b3414a8964855326bc4cf8901052b0c1c44c4289841e00ac2bf89bc841f07444f241f7933e00ac54f41e790de08e20f2cced1daa1972039c6c500e5070e1f8817f067906ae1d183a108190646044912e80e701cc0e181e500c6067c0a7837d0b0e064486d8e8101da34020c8c2850382062c015868105fe159c2fc820f05c2040c0d58add0322250a0e1c1e51ebe070a06ac06303820b8416d80ed1fbe035474741ab8d2606ac8b78ed083cb018c03981e50056070c0e0818b05a22aa41bb866a83cb018c0e181c106960a140cf837b076245dc0f282e101da3f7c7f7834e83cb149c2fc91150b2e166c33f839e8387070c0e88072838700ac03941ab8d2605ec0e0818b050a27c413580b5044a3d6437d82db0e7a44e20c8c07d17d9035603181c1050a1a8473b91310a7502de17080fb05b501ce0318285016e06441be814f05ee1a1406a884513760dd47b08d7b0fce39443de868124a23ebc04f82ff13ae076c2f180d3213e385c03982b681ab02dc0c884b3033e018c17181ef04760e0c35487910f2a1e743cb8eb50ebe3bbc37687bd1ec23f9c32c8faf0cae20a441288f309e613ac27786790cee186430e858b0e6a1ea42f690ed00fa458c3d58f1101aa0fbc36e8316832302dc031828506960de48bb8681013e053c7a581850e563ccc7af819f05121a1415580d3006604bc0c8884511fe2674299811110c632b20c8cdeb0f261e7470686ed035606440388ea0835722243f74191a2ee14cc09186c882b31bb43de835e824745dc0e281c30aed02de0318285016e26b433d890306ee1f943f38ef50f7a3ebc4eb819f11fe048c4dd8295133a062c0e081590cb2195c2f28617222a165c84441598962127c4e789dd0bf227ec609412386ee210c422828506960dec0c28d7b1aba394443183070a6626742cb8a62816f018c34880b7134225640cf88f0816f12cc40e88211046207c2ac828503de0d2c1bd8185033e23c46f485150f221e743cb81231d6a1bb43de8fe70cae0e3c33c86770c3218740e081c30b1605643d48a1f0cb617b2031c6c500c602dc4bc802b144d02de36280b700c60794065837d029e1a0417f85cf0d02053c0658191035600cc2ff81f713fa3d7c50641e580c625dc0cf88eb03ca25644b641e580c602dc0cf88eb12ee12cc82087931c1a3d7c14489691ffa00ca05bc063016e25e401581a3144d02de3628063016e079c0658a050b9e214c48183770fca1f9c0fb8eef0f7a) (ReplayFast.packedGroup 6 0x43d230ec23b1cb5185611d8e3e8bff08ec71d43b1876203322f1c62f0199099613280cc84b7096c06641cb839603320ecc23b03b1095e12b80cc84c7098c066435186a20332127c24f0199094e12980cc84b30964066425d84ba0332130c2610199031e06380cc84a30944066424d849a0332122c2450199092e12580cc84930924066422f845e0332123c2470199031606280cc8383070406641d584760752145c23b051508c611d82308b9f08ec32040cf8476033a139c273019909b613680cc8b9b18d406645cb8c6603320e2c1c5019907360e680cc84d309a406645bd847618ea1b0c23b06c10d8e11d836286b708ec1ad422d845a03322ddcd49019916a631b80cc8b43053c7bb40c99636032421c80a70685166e22d859389421a2a2bfc667014e058216bc4f90a0e1414756426b85ae334466c82c119a508d601588ee82b309ac11a4015802a05622bec0150fd515e600a91c08aef00548334565802a198a2afc0152525156e00a8a1e8a670054299453b802a3eb229bc0150e7114b600a8ae689c7005480b4301802a0c0226fc0151aa9133600a88dc898b00542b244a9802a1da2250c0151dd9127600a8b62893300545b34493802a3eca248c01524b5121600a91ba88f3005430f446f802a435a22dc015204110fe00a8fec8873005472a4423802a3ce21f7c0151c310f8e00a8e168763005431643af802a16a2014c01500510e8e87d8ccf058233da1d0c0592419052e031814b01990e7e095812f009e424a1ccc017217d0a9635882a487270aec0e843598576197467680fb06b204aa1beca7d1a050dee55b8621155d0d660b3865c868f1f8441e8063022e2032192d19715e6125c5804305864a25bc18289a2864b0c3c181896a863f0c7c5af8ba3058a2e3a18fc31f16ba2d8218fc2bd05962e6217cd0b503e90bbe295868a85db0bb462f82c518a90bb615e82cb18b106f65c18f03169100f62de803d03fe0f947d081bc85af0b5c69e82bd1a710b5e16582c51a6d04e6624813908de0b3464942c79ac634ac1208b6a8553358c6ab82c11b190a8e312862315850a5616690fa851b0b2c1678cb884d7090c6c682c51aad08d662982c5188d06ae6778d13058233f20afc0630d8618fa0aec49f095612cc58a41399c7a33a2012c0412325004e0ae8013055206aa010c117104d004e0ae81ab1efe045c0d981b50026057c41381850d3a0d1c1bf8abf103d004e0ae82a30272045c0d580250026008400d812b0fda19cc1cc883e8273045c8ee8139103d089e76390a283570574113882f03561b040054227835605741518117004a004c01081b1036a006c1138e1d029e1a0417e4227822e471c3608846835705745a341a9836606bc21f9035019905861358d8f0199057e151815d873605740d781b519d9057603180cd02ba21ec2d181b30b3a191c11383751a8d057603180cd0b4606cc0d785950d8618ec1c98d8e82b7202406641379c26139a058c541208d009e00a81b310d1008e8a086610d69007654481171339005611a81a9002a200c08b87ee802b08d40d480150a46069200ac235002a0074419802302ba1e7478b92c914ce208a011c235002a007441986c110924b247758822803b040c1d08117021a30444654015846a06a40af83a1002a009c2cd8593003a008c04881371066205c18a807b02b63bbc3ca815d07c6454c09688350bf602c20aec31f112e3aaa09bc01d002a06a40118091046a045c427807b02c1008e11a81a902be005426683a3003a008c03880930a4e17e40d5848f09720c7c44b85150af21e54777815d026e04f428586811046045c4494023846a008c08b82ed02c30584015831e82c308d40d4815f0742005401383e322a604b445f8bd50962230c25b8bd6804708d40d4815f074200540138023003a20cc0d283e30a46454c964812d107e20d4411807d09620c2c09e8bd702c212dc41c42358d86164c03185a10c761b14146859300c616840118235002a032414a90e703aa084c0ec818b090a346c06683a1243e46e416382d706ea066c63042d7905600ac45a42c786f64152146c5a100c6008c11a85930d8618ec03180150046032414a839705190a5603180cd002a164c1378b7b031607620d4c52b1f06005426680270746008c00e81430342067c285831f0cea00ac70e883306da06a444389f31bd506a600a8023003a3e0c013802b1c3a0db41d082f9238e14340d48c9d107d0a362d08023046a05e2137cf2704de0332138ccdb19d20b1c6494229a43615f20d4c88d0056206a0bcc271188203320b7c05905c10546340815082731a5c8e240cd851a045c0b786c305de05e41d8828d03a2045c0b781a9064a067c7af891b147e033420e884a819b05e414681d1076206a4192811702de067c09c851d099606141bd85cf10da03341d08e4f14be1edc2b791bb1f6906a6146856702f20ec40e8817b035228fc74b86ef0fc60a4c2dd41a982f20a340e880cd022e05bc340837d029e0bfc0d48355157638fc10487ca83530a3408b849302dd04e61d88179027228fc1ac891b051a03341d38e49031b44f43ba4139851a045c0b78a23027105e6015828c819b0a3408b816f052a425417783b1051a045c0b7839f10ee00ac52f80cd031a28fc0bc81a8831b0a3401583b110ee297c05e811702de08a448d851d1db2))) (q (q (ReplayFast.packedGroup 6 0x1b0c7074335a53e2b1422f80a51bca1aac39b42318b8e01340ea40d18ca60cd4329866301a208c23fbc38313251e8e0198a868f3f115c94f473d8e7a16446f0477b83a226723aac3151edd16262ae877b18550e0e08b8383131e16244778755130226723aac1170b120e0c477898f022e1b04775899e8b13045c1c1898f0342267425990271526240c1c785530aae144c3f38999132e265437487bd23a90e0e08b87a31e661d540a783830d0216240d2852306de1e7c3fb84b1132a49c45c08e81051d1fde6eb926b09062ecc285479f9332192c56d4589829e1d5434082ff03b6045c3d181a1133a3ccc0698013071e0dbc4cc82810b121e7c391475587060dfc91a879a817302e401446df93c219cc4f24485853212120f2c0b703c910fe2c7843e899f0a64267423d847a1b7a2c9c2990b25199e15d87548647127c19142c383160b0a32dc1f912190bde31882f68c2319843084069836201a231cc639002509b65bd826c84d340d413442998532004a2d2c5a50025172e333865a8acb172c2b24533a2ee14ca26ec29909b90e261b48697062204441c44273a11609ca214c3ef08520eba3facaef022e272a3dac75907c5041e3da8117020d0b0e16185fe80eb107c2b5807480170aec00547f39bca1c123f7c0170cba33b409780fb20b51ed626c889c8c230cec3084799801626fa157c2af00aa1ed45e442c385420fc2157c799058507963aa81e5055e33b230fc0ab0c82187a3f5c5a908c91f76015896e8ebb085c1474069814601a40144735970e1542388c18506b51b5e34082ee8b6f1cd438a433f956a00ac4d1433186620cfa278cb6909e233b41cb8f1489e313c43e687dd19d913c636b8cf519da005c36b82a50b6e33c46798651035628ec15d84f08b6f33b436b801714760aec2db8cf509e3018c2788c7301ca1c42278c47b24c613c22dbc6d719da0a942db80b504da28ec3ae81aa8107170404147e19c260eba3aec0eb01ce2f74639821700be41ea388c7c917b916de2db8cec8daf33b416582bd0eba1f841ae8d390b6f091c5b4435d8f9a33b415e82cb002e28ec1ae8bfd00c61f221aec09d054a3ae403182bd0596005c0fe8a4d0e0e1c446f186d724560c6c07280eb1906366c1ae86a50b6e10b48218d9e8fc333b43ae87dd84ba2da23aecb6905960af43ee875d1d7208fc69c895b1b3d1cd62b887348fbb0af416587cd04861d746ce47cd85da1f323aec2a519d9024e2b583e102a6107c25b875d00eb019403a809280cb017c03247db80c61f561a886c68fa3053c5e9409787c2025a3e6cc2d058230da3e4c16d03491f1e031835c8f8714ac09847b581ce2f023ccc0e90f310b0e5858c7c84e309c41618ca3058a32ba161c2c31fc1114e1c8831e8887114c22142b183160cb407f82b08f571eac64d8d13059a33f23d5c7ab19920b2c65b47ab85920b3c6d946ff895647942598afb18261e0218bc4a709360c5c37f47818966127c5804325864a045c3c046ff894e126c57b45cf808601640ec4559882e17142e7436d822e2682082c11f005100760c58017020a0e6c00e410580560e6c082818b1325041608b818b0dfe267c1b68559132a39dc08289968ab3062c08b86ff133e156446389ec8dff062c1c187ab030a0d4434e836d099615c428e90950dfe3e6c35886bf1e2a194c5bd47ab83161e8e08b923513211e7e76b8deb13350db63d1802b0f560db43cf850d0316263c782899e86db1554286802b0316263c1b692408f5700ac0c5899a8f4700ac0c5899b0056062c7b3806f13251e7e0c586c313251e6e4c8811714ed1e6663e80e518991e3656b811713751e162e385bc821f043c47a8993060e268a381c37115ad0cfe19f87028ed3171c3b447818f02277424b89ce8f0312b424d89ca8efb34d46c6824118a51de64e2802b16091dde2a887758306060401444cf89ee133c2cd47719b223e9c1c043dd87ba1dc221fc597084210fa3b8c4a114611db608b802b161108ee33e867f08460ec435a41ed8a560bbc3e59012830f14740c382dd05c217e40f640c98476032211bc23b046d1dae11d8fd88ed308ec72b457d847641d21d0c23b07410bce11d82f2819b15f4066413b847604ea0bec23b02f914d629a80cc8af315e406641878476061a031c06301991d8e11d91668cdf08ec337475d847630a23adc23b166915962b280cc8eb308ec58d474b847624523a4c23b21811d1e11d8a5a8e8708ec3cd473d847646fa300c23b0c011cee11d8fdc8a6714cc06646558caa0332296c52d01991ce651a80cc89bf137c066473784762b8a0b2c23b02c91cd611d8f9c8e6708ec7db472d84763d1a395c23b16491c9611d8cf88e2b08ec5b8470d847641ca384c23b1c851c1611d8870846708ec119470384762dd2380c23b177d1bfe11d8c248dfb08ec7c946fba31a033237cc23b24c91bce11d8eda8ddf08ec38a46e58476341a36ec23b22751b5611d9230870b08ec1c246c9847647822dcc23b0b711afe11d8e788d5308ec7c844dd84761372348c86101991a1611d925c8cef08ec771466b84763662331c23b23ed196e90b80cc8ca708ec79f464f8476332a320c23b1c3d18fe11d912c8c7708ec8a2463784761e3231ac23b217518ce11d90c28c5f08ec7e9462d847638c21f6c23b07d9189611d8d9483a708ec0e9461f8476) (ReplayFast.packedGroup 6 0x3e1cd8109003a062c34283630e12076433b86b1001e06f46b081e9848634ea0dec01d047e358a09ac2950ec104261cd82b5059a17042df85c30b221a242fa85f30212164400e818b002e1b1c84a83a116d1042600b83a90d8e1ab40a78c11003a28ec0c5801703d204241a68975058a25c40b984ad026a1eac15b85e1037a130c1968c9704d90426187810883d3007400b89c712de26fc4e2855513da1e543ce875f1dde1bb41d688f503d23aba1d6c9bf12de053c00e8a3b031605cc09a85af056e034c6628f308753062c2c343a1a2821d04195826c856b00742e1818b0b220ad46f082cd16d10ad62c885c30316007451d82b3056a0b342e185bf003a28ec195826d002e1bf43ed41dd83ba268a166c39d0bea0a3a107c68f0c42083a165c7fd022e1e0215fc2cb0582204a121c243059a0afc6ac4243995e0b04651423f8efa0b345348c9e84071eb411f8243040508fe61a8c6b047e310a162ca19022e25da146c69d003a062c5d08cff0d6636d414682c51b260cac07d832d16e61afc2db8193050a39b2198c32906560cc21cbc6050d4500be0178e991bbd0d866ad82c11aa5008e6fa8022861706bc0d98160860f127c558429d893e12c4577424586c21f1a120c69d0cd508c603f8054840b1f7450c420399ae090461a41bf870a358a0abc60f0c0605820aac847022e2342088c05f005100e6711801c80631a040a3852b0aaa14346f587931c1a10cc26b4009810a00a2000c4cb000200cc40c853d09960464366800100121514234874f007200c2060c205051d00c60df8b3d168210bc59f40098012096c0188111173d00c63678b2b099604643668b9d00020fa457881171399002606086cf0002132c08c86cd02aa0024101823102ae2d441f48031143a2bc43a9820506161b4c8538b2284631b3c91780010996205a004c0090d9e2cb20aac0091756096c088c2130521030612d850109ee055411840098316096c28084f70d0a1a2a000c001070a096a000c4cb09a2000400483970c65002602682d5026500060008ba1172e002400e82c1177900265d680018002046400485d913d5000626584d101820134000818b026500060888819053a091426581190d9a00042a2853d08d20eb45968ba702320fa45d58baf04262a3a14ec1110a02140c17e85450a7a132c08c86cd103211a45b28b9117360b9c59d8ba717622cb421a82c1157229bc1f484dd1755044606085010a8a14f426581190d9a206423484f704220e842d38211053a132c08c86cd00c6091400083ad0752140428182fd02210a7626581190d9a2e9a060c8190182169c14e411197362e445b2811105ce1892088c97313820c244d340c18a8a14f426581190d9a206423480c104ae2cec40c85450a7a132c08c86cd08d2030412b8a8d0a7a018c9178545099604643668469174e10d447c81171291030691785010a060bf426581190d9a03040c5801d0d0a0c1c5ce8b3916562d2c5cf843507d204444a9430790360c1c410881f166d208615f82e71689207e26581190d9a2e4c5948b95086a0fa44a9481b89960464366881b103e044415f90191725207e26581190d9a2d445aa8b21086a0fa455c481b899604643668b3d1662044480c40c1a45e140428182fd16ca2e445cd82e7151a132c08c86cd11e224d480c80c11679206668a8008872f005c2d3922f072e0692319c4cb02321b344b3462780662b5214ec53d09960464366854508d20a7208cc1190c66206431386ca9033046430a81d28c67140473f4385873a3c5208cc385031604645bf43ad80c6140428182fd174e2e6c5c88b3b16ca16d404e843505ce0eb4312c117155d04661c28119026307040e941198c4a13dc1c2813105aa046426ec5c309b9173e1048632826318942e78131253e0962312c6270709173e1c286270c4a132c01984f709fe173c2098213051d173e1c285cf0d9e189e0c58b7e853b2eb4265829d12ce1d3a2e7c3850262062c2e781c100c6132c312874f053a0a3c5c4429d853a2cea312c3850316259a2e7c5470a7a1ad42e7896709961d3c4f186271759173e26589670e9e030459d43858a0213dc1c285cf09ee0e1402185010c4a023c02c81d68c4b018c27f84f7070a08547fa840c870b00b42818e11070a132c4b38a8d102d0e1627b84ff082600b41c28063002e140c70881a4870b17e41c2428b96fa2d241668b8c83a7018c14741318996134427f84f7103212ec40d828b03a601242be86770b86104c312808f026206f401981a483a70a2c40d854509fe14f427b84690c7e074c02191d88517206c2a284ff0a7a13dc0c5881f08d20a2c20986cf16fd0a2e0c58b7f04260a2a40fc18b1036207c319821316fd207e0c5881b09fe13dc2098b7f103b0844145481b8a8a14f440d846904b60a945bf481b84c609645bf48198a8a13fc29e84f708c2118c207840d0c6a099240bc033129a045c47e481580de0ad2404c38312450be617c88088f9b18dc03142ed8f9a0bb46174165a0fa0592409c4f119d5203e7e28032901b03fc07c82dc8ff7165c2c687fa9013080c47047379012105c39b863d0d5639d2404c6af08be4a82402c269201209a401983c71f89200e15d8ced1cde19720e7c41f039d20062d18646839f121c8ce85dd039d1ff6259849f13b91fee28e85928cc712cc2558a208ca7)) (q (ReplayFast.packedGroup 6 0x1c3476c83ed0a9e3f0209bc39500ce057c089856f00c604dc0a48ed909fa04e20a4c063026e057c2b784cb088e154419d87cc82731b240ce4113833e1b14033839d00c6000c3618743022604e413488030dfa45cc17088150ef504e6361806300ce1d8c09b861102be0e740018b7f1d3a386c6b9411380ce057c22f839d00c6000c134819f072a059403180670d8618242de874305c21cb43648112826f153c2a4854306721be209ac2cf194d019e1ce800304e6018c033857f0ae64a7a033c003073a05840338339067609cc05380630e76000c1ce806316fe09cc09a853f0d7e13943628033000619741708063073a07dc3118266826b0b84001865d073a2dfc2a885530b0204d40cf877b046a14542bd87911d6a00ac270413580de1dea033c39d0006052a01cc6d1050a32ca001c39b000500b6021863e803b0fbc2ee92ae802f149c9388066801f38e42ac4003802e1b1c1d480390d86005c007833f00060d4436189b1002e271c016801c801f003c09b4039826a0dbc35286c300060d4401c8117003a247447983110a2a089a01cc117003a005c3c688ff0d2e0da41c4803902061b7a09ac1350271003e00786d68273000c1a886c3001e007400b878d06d21b5c18c83031d4e3a5a09bc6c3069904d608b800306a21b0c00786d7115e00de785838b0a5e1d143a68eb51dae428c27586b8805b210474b8531115a1fa2001c13902d21b0c35886ad0d66000c016826d003a00dc1d181370d7e04d2016c13902d21ac400e818b005a05640a4818b0d52425409741498c02460c0a482a882b31acc35881690272000c35687f2805b1acc35881690272000c35687f30379000e001818b005a0a2c00e4003803a09b487d80030ec20b3c5ad413982d21b0c358801d031604e41ad832b0326000c016815916b5064e36186ad0d660cc41ad41398316064c1198193036e05a409c86ad0d660cc20c9c1690d8600741ad832b04e105a63618f1482cf0dbc1ba8ad682930b1c0df82c10ef904e600e818b16b600b41454137865a0d6a09ac18b0e8239847374125821226c41b5812509d61454286851311e626e44d98143148204244d8838d1e860c0c4b690f10fed049608489b106d61ca485141098d8a26ec03789a1033e3914479410591ea00ac4a7409f840a239c01581dc813b0494082400f8736003c0a1834c806f04d4667400f8736005c363809d006e1a1c344800f07361ac435986ad02120d4410485f90be2062c00e80170a1604dc07d91411daa0e7c2cf8647013e15440568aa305ea3dac10c825d0292458423a8a7b0271052600e8017064a130409cca610e31027e09c83df032e027a09cc1830a9a0f6c1e48047009e467c0ca9116826f0d44104850b0bf217c40c58013069a29540b983df011604dc07f8183005104de00e80170aa23af423a8a7b0f55042600b835b06560c9c7988109026e05cc0d24137803a085c380813882130d6c196832b02d23c54136409d806e17e42f88687001e0e6c084818b0026007451d831f013a0a5c35886b30d5a174422d813706b61c440c58013002e154429d8613084a128c25e8715040504de0c58297003a0d442c38149115e04dc1c08a9c826f007415f84f1057a0e0409b4149803a0bf41068b68826f0bec4578d0a813b00740078a3b0d120e6c0c5801702921acc36340378d12062c09b82450d66064c0a4800f026e08240c9810907361a2434382450d661ab40b386a506b60a9400e818b002e161c0ec85fb064232cc13e92710806101c1658719006e45043a0859f047e06545304037854a062c0098a53075e17f401b825323b6377201bc01d03560a941768b69048e09ac1ae809d1b5a00dc6d74209803a062c22941d9803a062c2cc85d722820c7a0c9c109001e1a243438137003a062c00b8a3b0722064c2c385d70bf649c420387fd0f55064e00e8a3b03161f420b3c01d0316174c3d3816714760e440c982090fa20762104c01d1476062c21341938316007451d8391181e19143e8927082cf1e9c2e9818b041203e43c48215032e0fcc0b380f90a9209141ad801d0316005c1908403080e49c40c987eb0b0e057445783051b5108562a4818b0562303c0a392710c8908260c5821501f608243c442158316004c00e831f14a61f82104c39122823b542cf814703b104de1cd80170d8e0d4435686b307321a1c344800f0212062c009801d0e22161c1048305051a04dc51d831f14a605242eb850b0bf614dc29d83d3080e0ca438a834f062e080a0a4c14902861e22104cf33029e0dfc4aa82fe82d3062c00187410d7e425209bc32b0522333a007c39b0316005c10a800f026e0824904804d04861a240b981470faa05a2121c0170736069211fc46525160f4c2154209826e003c12b82630736005c2fc823f0d121a1c36386ad06a2062c1c88209042a005c0a7850b05fe0d343d881970486130475e84c28487062c07d88db03360aba11fc18b026e003c10a839b002e1b1c1a891eb17a6406c1a641d98c8a11f42a8413787360a5c0c581d9009a4824903800f04ae098c152824d042a004c35986ad0d121a1c52985f10bf2116c09b81430a1608fc2d58477055d08fe2738a4908e204ca09bd20723e604dc0974037806e16d421a875683b3003c12b81d9194a007412b824283b3007412b824304ae359c12b8c3f0039) (ReplayFast.packedGroup 6 0xe00181388357000c0d542e980061c5a089c00302250b9e0018d7485cb000c1b042e380060c2a018c0030061008e001802282af000c0ab42cf800628ca0f2c00303c90b36001861e8477000c11d40c980060322165c0031f890b260018690858f000c2dd42c180060d6215fc00306f906a600181a8857b000c333417d800605f20e1c00303850ad60018bc48403000c10042b18006295a155c0031ee10aa60018532854b000c5bb42a380060d22137c00304dd0a6e0018da6852f000c2e54295800637d2139c00304e50a460018640851b000c8bb428b8006433a142c00320a909a6001826884fb000c7914275800636e2138c0031ad509b600186b484d7000c643426780063722131c0031ae509760018c0a82f3000c0bc41618006058212bc00316fd094e0018ba8849b000c5d2424780060d0a122c0030681090e0018c06847f000c6b742378006347a11ac0031a0508ce0018c04844f000c6d142198006312a10ac00317d90826001833c83bf000c6a041bf8006356a0dec00317fd057e0018c7a82b3000c01980630d52460c7e2406f80c61b0c037813b00661aa40ac8003015e1a9c1ca8f2307e211a41a3406f800604ec01986c300c61aa4057806f02be06fc1ca8f2307e211a40de41bf82b2018a0afc00300c61aa439e8fc482b3000c354863b1f8904ee0af86c300c61a9c09d806f02b206fc1c989e4827704ec031873d00c61aa4608413b8006018c1ca80af1e46147409d41bd8006018c6ad86a716da077c17282a282bf018c354815f0c76216a0aec003194d052e0ae81d8826f188c0024109826e08da057c395015e018c0de8108815f000c084814b015e0e74185839504de012403183ed029e1ed2084c6c3015e0824001839d015e0e546b486c3021200ac0df85388213000c1ce83951ad20dc40844209837e26bc0158acc83bf000c6a941bf8dea018a0dec14f05e5052e001839d015e052a0acc623153d03060018cec815f1b0c05780030182018c3b48baf01fd03060608003073a018c05d8c4a8183000c1ce80890b8e018c0b283951ad20c7408440af800602241ce815f00c602bc134845f0dfa067c16d8e6d100902be044839d0d86057c03186dd015e15bc22c800300660b6c6598fc4815f000c03186dd015e0e745bf85ff0aa21d0c1cb4035806a015c060808905b500d6001801b02b2006c02b80350d560b8439d86310c5606f439284cf052106e6579802b137d053608b802b160104d67ef821e806b000c01a81608187149c2f78e728147107c8d7405780ae006c2b980c10d56028c061800319be04d46ba40c3800606fc13440c180060584051c6c30069015e361801b1e2a000c36086c304d2058422b8d6d070612cc54440359e2a006e0018057003600d4031865500f2068401e40798006197202dca09022e25b201ac0630d82069200dc0030b5205e401a801b0006004c2bc80c700f216ea00dc0030b52058403185bb02b61a6c34c801b05321a8436b845b051d006e00185a90b761a6434d803502f2031c096805b077a006c14c85788037006c0a683dd0a5901e634d81331cda147c17b814507ba108a02bc5a900c6015a02dc0c710ee04b202bc28f02c100d63608034807b1fdc1c1802b151100d600180f901f60d1403185d1034a04742c386670fed00be84891a92109009e00192aa801343f4004400780060124063862f02c100160018d71073a000c0038c090eba00146e640078006374402d8c8900ae318c075926b1b8d0016001805b19123744935800300b6322402f802f1a422edc6e88f1500ae318c6e3819b1b7603046828179006a3e8c32687070e1e0c6c36987270dc2369417480a30cb600f400280071b860a6c0228d97004e0a9c1558a6d0956045c061405b80063c5402b8c63005e348402d80e5181201e4060c211051d01e60018c631a0a05e401a8bb7051e085c6e68da503721c1c369865b03be36ec17182e71b2e0ccc1c04057800637444ad8d43005e348413a8dbb033609dc644403d895600f2017c0031ba242a4604839d070a082406080791912039463180031ba242a460480c100f2322402b8d05239e37342d9828f03de08540d28153005e0f841f48b3309850856247867080f3000c2ef807911b205e2104c003073a37448548c090bbe2eb46e380eb01d2318c6448a730e361c2c0ca8dcd07d608242c091ac8413000c6e381a5196a12cc8f28203822e273a051c00300be341415d87510592004c660804101f6009c05181788373000c6828dd3037107de02583ec83bb000c39f41d9800635b2007c003001e0e5479141bf80062dfc38641bd800602945bf8e74836f000c5d74111a45219ba051c03f014604420d5c5990b22108c2dd41939f860eba0c5c19b191905a630486f30f95059630485bc82b33c541344149915e045c0158703067d0346068806282730fc42ff41378b1e1d22089c4191ad903fe02485c706690226361800f80c6011c0898615026e0b540af800f23523a04366400f8006011c09b839d00c6044c30a805102be113c22c82d5036a1e143a1860516fe003c07f82b9031210e40288abb23521b3404485f91cc9044e09b804705aa057c089856f0ff104de0af804700c618fc830863b0d52044e1ce80678006203a023c06702be0e7403180030226132c2b78395026e09a422e9009008e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f417b437991f2045c17b429d869e37ec1a5400380060a720a4c003029100f6001803c82cf000c0b3409f8006027a082c00302090dc60018808860f000c183415580060552083c003020d024e001809286d3000c464433f80060cfa1b1c0030fed0d8600187c886bb000c3b8435b80061de21acc0030f190d46001879a869f000c3c0410f8006043a1a6c0030dfd0d2e00191e48693000c1bd434780062d1a1a2c00306950d0e001834e8633000c18c40d78006035a059c00301650d060018882867b000c846433b8006231219cc00314310cd6001882e8663000c3ff432d80062ada195c00311210ca60018af6864f000c541432580062aba190c00315f50c7e00189c2863b000c57f43178006252a185c00315610c160018b0085ff000c55942fd80062c1217cc00315f90bde001894885eb000c4a842f38006253a176c00312610ba600189b085b3000c45442d180062292166c00315410b160018ad08587000c49e42918006229a147c003138d0a2600189a2850b000c4e0427d800623d2126c003139108760018a88840b000c363420380062b620fdcbe1043a016a0fac6c904d1047e08f856f013a15e43d940f981f245ca0f9c2e308ba06a20eec5271b9d072e26581190d99072600182d0838f0ba40dcc411006d069600189b7022e2b4a0d1c08f006d067e35e86bb09d640a2029c02500a5061e0c2837f054209120b4c41f050600da0aec1f500b5053625b807504650356790848a81a3000c0a689c2813307040bc406f80060e0201bc06f013203441b7803681331b040378117201a2742019c4ff0a8a00cc5d9406f800601bc2ba80990d821e6204cc00300de035414e809901ba3bec3dc86570cb216b42f2819f15e222f445c85230d822bd434790d50c3205743f187e70ede11cc27783cf0f962ab42578a110bda07043d482db0b160a4c33284c882bb000c4818f61034503560018187137e067c03780d50ad6107c0ae80b50176219423181cb009e0b820aec00300de26fc3608af503421a3c4a3815d02d22ab47af8acf1ec227dc7ac4169800626fc0cf8af100de15ac0d08947021a14442b0867b11c61dfc5088e4903820e9c05b82e122e6118a06ac003137e2bb405e816915ea042c06a81a3959e3d7c556419f800601bc2ba89bf0ad205a457a800b1502067c0d184b715da0f3405e80d51559068e001819f02d226fc037857500162a042b484cb11763a0c09481210aee0e9479481971ca2218c7098b5901460eba0cfc18700060a743258266830f161403741698d8201ba0aec00315ea07743d08103021a46a457840d18006080c57940cb92563e0204cc0030fe9018e00181a480b7016c03180030196045c04c82c512061fa476b8deb211e47d4068405b8006016c04c81a480b7000c065815d246a016a0aec0cb0d0214ac0a7836f06fe093444f40d192e625c473b89748197000c10280998006032c08b86c11436026406884b90976285492a8a1281a3000c065811701a2285424f811082b31f8c3f28e0d1dde04ee09e84c70a22392407a8e85200d034600180990a42032c08b828901a215ac6098dfb033606540cc90a11c6e0a3c4318a01093a0ddc5c08f6c81a3000c36080cb022e286c7278a128133161400180cb022e04ec0688153013213641478bf28277000c2588a108223000c147864b1b0d034600180cb022e068448340cb8d82000c4b7900d12f103260ec821507ce09c2057c03f008609ca044c0030eda2722037c0030371019e001849f1385018e001896b022e2802026c003138200ac1a54047828204740b9403980060c92019c19b090d003e0608de100f1000e362839d009a1b0c01980af0006003c1ca80470411003e03187630c121bcc12b800f01a2011c01c9114809b000c1ce816104e6029c0318033015e1d64337891906f20614023829080671b0c05780cb030a000c0318395008e082413e82450a8e00cc0df82730ec6030436a82db047e00e417c858712d100e627d81688067000c0238063019602bc1ca8209014e1cec16c8a3b033e04443bd8215005623bc03d896880070e7401c80630006170c0ea80670d8a0132001c033007201bc06480630c2a194c1ca86c5011202bc001827d08d10326064806f006600e4031813b03f61d6c0ac86e5006600e40338063072a1b1404482c31de604e20acc03900c600cc064813b0e8e07ea09dc0c90072018c30a86c5243e198c0ec40c980de00e403381af00860e543628089015e0b740b68185226a48a42ad406f806600e4863403380c600e41ca86c500de1d241ce8067015e082416a815d05ce185414287f9006613544318d8280df02bc044820880cf018c362857d00dd0136024804d01120b7201cc39500721b14057403980c604ec01c804907da07240d780670191052e22d84a105dd019e79884fd090900e609d8049073a018c3548705253e00e432780668277018c0d180af0112061410482cd034602bc09d869f00de07240d78f3109fa14240a5846f0d15052e1ce826282770e7404480af0412018c12281890c5a098a09cc4bf0295022603782d500c60e74044826f0272072409d81870a3a164c3078262827701bc16a839d011202bc13783390272071c0e481af00660b2c0d683c51cfe17e426284a1089a183c0f9413980c61854608806680df0e7409d815900dd) (ReplayFast.packedGroup 6 0x2d40bc81c10b0d024e0158117096a1ebc65a83a707660bcc724835a80eb045c19f86c1022e0cfc03681a105da01d418583070c9649547a78325006e12ec1334075822e01b419f81a105da01d41928349017a12ac7d787bb0f821d9c375843b01e6036c1d3807122a600da03ac117067e04e41ba82cd030a0d9403681a105da1a3c291832b0ad612dc20f80751cee37ec60982ff0332218c728810d098a12a43d0801d09a20aa41238577018601140bf4075896e00dc03a84b100fa024c13c8c1717e60824122895b04962a9a09cc11700da0cfc0d082ed0d1e1aec3f187e71d1a1dbc37487210f7a3ebc1928113061604e401b84b100fa053209cc117067e15ac291832b1cee0f4c6fd8c1305fe034c0ca81990336218c086827f093a4abc7688225048e0b32089c56b1e9e29c407fc4bb006d03ae0758bc301ce2f2a075c0e901d63082072cc8b18ce039460640af805a108c1d8826c811f044c002406b80d601440478ff10d95023e0d680510b9241b48c5806b0de206bc01682d5011e09b411d85ef0ac9023e378806b0b9206bc0aa406b835e17240d6805120da1bc428d802d04761a2a02ec06b05b500e606082c11e3100b601683850272001c1c2802d015e05f4360805d005a0e14003863504da0a5434c82e709ea1b5c37e816d05720b9416e803c805b00b410c8636805b1aac1c280ff0306076413485c7000e010c0ea802d04ae01740bb880d082e15448d0841f0d82018c047803882ef1b041c280ff0306076413485c7000e010c0ea81a900ba088c014806301121804047817684470e1407f82690b8e001c02181d5010a018a0c1c0ff070a09a42e38007008607540168257035201740c186ab0446203401480850b0a018a111c417088646820c1c6ab070a095c11181830885088e07f838504d2171c003804303aa00b412b805d2342060c20b4219870a017434e82190b8e088c12b8ebf1cfa18f2111c2190b8e001c02181d5005a0e1407f81a9001213d210cc385043203fe12a8007070a017494f803508ae117422580ff0c6a046401b85490a8e2e0c5c283e50e69080e3558aa6836715140e58460832302fc134404b882200dc0c881b300962fca0d9c3e507d62fc20c8c411006e36145fa83e71afd05562f78422827309bc02e876b04d904460d781b30069035e24f84ab0446045c19440bf8c6a001a05dc50505dd017602e856d0ae6022625584b30689017602e80b50d5e02241c28272811302242b88573035a01742b68007017602fc1b082ca81132074003405d8ae64a7c2b683850d5e018c627826f189a154c29f853d0272130c1a1852924e6034c88b81430c1e01748ad406d849a045c0448053849a045c08882f900a630e406b4053840612e41e9824d022e044417c852300a637e414180d30a8a055475292830be601b40c8805a82ab419446f4053840612e408885230aea09340aa886300a6397c6fb853f0a8a1534212849d0c8e49c42f78e7300c2399c26681d080a7218c10184b907a60444291815505ea399c265856900a6065424e80df0abd0bd60698203049a045c2fc805b214206461ab832d027f066c0cc8e368223080c29181550ad604446098dfb10c606540cc849d060a13442bb83b70f5e0cdc2044111840612ec2b5852301ae127c06e864b02223bec64685f903221ee4071904b027e195a101c2f5049a045c75a8f610406240c19685751ebe074217ac03709620c8c06b824d022e1b8c3dc86570c2e0e7417a80f2873b045c05a80bd1a2e0be2191c037049a045c24b80dd1df61b8c19182f580fa068417a4387897200da126c24d070e0e744d781a113ca0e3c06b89031526409c25987e70a26154c2ab86e90f7a10c21cec38703420e7401b89e5211e1e7478b8b1904990e761c381a113ca051c1268681073a49c41c780d6873b0e1c0d089e5049a132c7b389e2870f0e1c4d789011aee09321c3c39d120209341b78f3301a606141bf814f1d660d8c188838d070e1d14346871d1d0e091a1cecc2704990e562c28232860b142c7b68eb0859f03ec167868b0f963efa167c51d0f8509c62948036844712ac24f89d283eb088c100805a82bb02dc79440cf84360572054c8d7006d00260458008814b15547dc404b9afa0fa46c240278c960a6a003c38503ea001c013804b08ba17141e38733019e029405492a10e56108c7cd41f7882600da024c305022e2772013c1f5004e071c00385bf059e095c0ca8736804f001c3cf81f4800f01240fa81f704ae009c2e78271006e001c1ca8455096a12ec3828063014a14a49108e1b04c50e5694f81f48093001c0fa8451253d009e0fa81f700922c3c1f6802683ef05840fa80c98c3a098a003c1f5059e032494f83ed000e304c37740c9806e0b3c0fa81f701910ac625881d88483108c2b9826c84331abc1ca41f5843207d4120825705620e74355819508850e7610c839b8b0a0812120c1f50562086413780ab0b0a08142b9824104d907d615881f504de18bc13141f5856207d412b92a10b8e0ac431e86af032a105a1ccc69d040909c610a8271047d086610a81d901d60862138c3e904e10e5e0ec823f07ca09c21cac26904ae1d2a1c9c25b08c90e2e0e082da871313442af438387a600da1c0c7b7030a14642b484cb1a2e12a482680c509250df6290803686f712ac259832085ef)) (q (ReplayFast.packedGroup 6 0x3b44942878300da02d437b40939ec202267af81a480eb002c026801b0b0e00248af8301034a05ec360806d0ace045c94b8cbb1d0639dc18b83a7020600dc00182ad1d2100962b480250799013600d80750b02013203ac5850035013600d80090b0e009401b84b1029e1a0487c8523009a068403a819d01120d9402c803315d2024c8d684888127152c2128192811300dc258814f0d0243e40ce836500662ba48d6848902ba152c2128fc30f96116c07681070cd101d600d80090b0e009401b84b10d02148c0a782670906094c2854025829e1a0487c852307a612e47b684d10a8a04646fb8577004a0b82026c01b0342006c03a8037030206140268103012603e40968d3f009e026425886c100da022404d80bd0c42162204dc11705ee0e5204cc54d0a864a1a049c01b00ea150c2c38009029e190c09483cd096e065c0ca83a5100248da044c1170e9e1e2c313404d803601d4026806d0d1e00dc25881750b0e0eac5018655023501d62a6809a809b1b0400dc587022e081401580090e620d647b087e70f7a006c1a586590bca00f636b8062803700f408b802b040a002439883591ec21f8c746800b009237ec00d8320807b00f408b802b040a002439883591ec21f9c3de87210fc63a340bd8167005a0724005804901a6037c070847b09020a040ed804d01260bcc03a80890b52294424c80b5250a0bf2049d05f02c615da03ac11700560d647b087e70f7a1c8437487e302ce0bcc435809300b501360168009022e00dc1a58b1d0cb2016c2f28074807b045c015820500121cc41ac8f610fce1ef439086e902ce00b40058049069a19642f2803d01a6038414081db009a00dc58e805b00eb1b5c37d81c1026901360158117182637b4190403d822e00ac10280090e620d647b087e70f7a0d3432c85e50e421ba43f18167001601240a7804d0236024c2f2803c809b2e2c3409271007b035427c87ca801700ac236800900163ccc1bf81d10196179a005c00b022e11b41a780dd18621ee432b86170dc603bc05a888f0c9600ac1ac81670b0e1a5c17886db044a026408d40178bf200da005cc390012002c00b8037092e053c236864b01ba148c34085851776062c14f4017829e11b4325856b0976148424f80dd1b0e2eec6468385031616840ca925f0d02005c28582fb019a1984056400b808615d42368009022e1a9429186810c96002c193814f1ebe0b1449483750ee606dc3f1850b1e3637c4149838b05ad0026004803d00871b04036403d801201d408b803d02a604f4021804d006e01f42588f4f12061f943f38eef0dd203d483b831d029a1d3a026c043007a01342b3807512061f9c3de8faf01661d3a026c043007a159c0048075009a01bc1bb8903083a1f8c02d87d30bf210f48db865104e9013635285750016148425d809f009902ce0868511027a1f8c3f28e0d1dde135c95380f5074e46c402d409f830a12ec2b5852102a6045c481868f083a1f8c3f287e700b63834777876f0dd21ef42fc813b022618e418e83d31bf6304c2fb81990336037c24e801d020211e2026c1170f46240c3478158808700f40048075008606140268e770ad2132c35285750016045c04f8e2112060ddc20e87e30fce016c3e986e90e421ef48198faf038217e40598b1f016e39fc3fd832908f219f4214404d806e12c4741804d1975027e08b80d9064d013608183a7055a3b92021c00900ea01bc1bb80431cee00dc258843c808736ac08b80d9058900f60048075008600240d080090a4610b43528575001600f403a8117102e0cc41b88e8319f6240c3478121067a1f9c258876f0f7a1f6432b8ae50c2e0c5c25b83810aee01bc1d2403d801201d408b8523007a00dc026856b0976068419889030fce1dbc37487bd14e20c5c6fd8c1301be034c0cc819510c60d5c24e805b1eda17e42688478809b002403a80438342013201ec075008600f4026c0d906f1010e00484d300ea06842b584b10d4a15d4005811706e219ec48182870d1e1f9c2f587d90ede1ef402d81c115ca195c17080b7062e185c8b98ce0807b0684004401b82f63d52004c02b00ea045c48183770fca1f9c77a86e90e421ef40048339013e0bac1ab827b020a034c112852b02360f44068801b053a37ec58e80368037045c026837b094a3ebc32c865720ee00dc03685e50c2e01c4808806b02c1002603a89030fce1ef439086e90fca3bbc3f187d31c1a0ddc04980090036045c02680370056161c01e835b06aa157201ec037022e0dcc17982e1027a040c788401b822e013401b802b0de2006c016909503820d6c12f803c8037045c03690330016070410e400980ea045c1bb89030fc61f9c37487210f7a024c1a586590cae179430b801b0012161c00381c08013010c108820700c601c40048f7904dd0026042814300e200ac08b81c9044a09fc06983e3044201bc199923f03d208b4004821c803701d408b890306ee1f8c3f386e90e421ef4049834b0cae185c32c85e50392030c1c2801b02f2089413f827b01a6076c10f80630286022c04283e306c201bc199822d0171006e124801b0409030e0b0822504f6076c10d40938bf2149c7068117012601341bd8c391f5e41dc068806d00e23a9490f83a700d6402c081867305c20d6c08a803c8127045c015809300920d3c06e8e2f05a6223c0778617044a) (ReplayFast.packedGroup 6 0xdf428c8128817b000c1b180790006014c008805706c6003c02780c1015f004c07d812b0266047c042821e801f16640f1800e80a700440298057826e01b2029c1d304c6174c047403d817a0462011c02d033d0046008800306c61b04016801302ca05640a6869b08b6018c0f6814b038a0302008c00300a60d8c008857302720534011803d0161014e008813900a61b2c058814c80a7000c03c8362806b408c031401f84e2147c0944011803e00d4008815902121b2c0ad4011800600440608362807b1b2c06040358d82000c009816500220d8c060814d0d3600b40e2814b00c5007e0088573027200b40098035003e00f40b2814d01aa1a6c4bd8057038a04a40ad82590296014a02bc573027200d406a897b003e00b40eb92090d9616c412c805b0bd608fa029c00306c604bc0f4403d8a3a00d409c814d21261a6c22885c90d9609bc1098592803f02f408980350272004c0b2814d01aa1a6c00f869b005a004c0e2859a803f15cc09c803512f600b40eb86cb0b1a16c4322825904c500460018573005a004c0b28159056e0acc00c801106c600f405e801f015e0774295815b057a075c12c929d031d00f6009816502b20adc07e82b307221b0402986810a16036401e40538272004c0b28159056e03f4159839105561b0400f80530269007e00183630022007c00c815900ae170c0f24057805a015c0e2805b012a01fc2f5824280af053434d81590472015a046c08d01d505ae283816b006d06960f58e53010e00da0cfc24904b200d20cec41f1eea173423180450251057e0838cba824b024401b40eb810e00a2074c1390555039e0168165029a1a8434d81cd002a164a06ac53f0a9609b2053c145033900fe25880d5023600fc00b80a6807f039c06a8385049203ac08d80e9007e049460e8651183504961068be904ee2f9206ac15f01d200fc5fb40a781ce323c3288c7f01d6324201fc0e7007e098c08d8385041603ac12480a70ca2349c13b8d4c814f34a413b8d4e807f03dc25884ab033e00fc09280a7158a03546c1824f19ce06ec0f790af1a3a07c46b24125971634cc0b08b530249067e0758262824b09dc68e40eb870a0982073c12501d6067c0738c5102360e141058217187631bc328827718e2092c622419f8006049407584ab184631fc08d8385042207bc10b8c75191e19442d98c91047a092c63c4125891e2982075cbc701ce2f3a072c0eb01c9045e22783c281ef085c08d40ad80060a3a04dc16108ba09a204bc0cb0f7e00da049c0030479020e041802e8103000c142407580060d8a039c7bf012d01761048020806700ec1c191350122121c2a287be80570c443364021833e081403a8033033e06a4092809b00421a04015851d0ce642543e59087009e0f0c2f881768057024c03a819f0352049404d8681005a0d640158153035602041888351038201cc02e82e1015a013c063815a8127067c1ac8033211e1e4475a81a9022e13cc1a086bc8103067c1ac8033211e1e547778f0d005501d6015819f06b206a4019805b0102423c25685eb0f2a1d7c77784ed0ea900ce0cf83590066069424d8074806706a408b83410706024c0cf8359006602f40cf81a9024a026c0a792b0806712cc0194093891e01d60cf83590056379c3cb87bd0f3a3c5c3c88eb50352045c03a809306de1aec07b81b70d1a053405641b786de1aec37386951dce196432b86790b5a186c762417f883e05fa0cfcc1f0351027e28c856900fa041c76c402b813e00ac0d083588057027c01583410aea0ba4092809b0dae179425986590f721f0475a8ed7033d06ce3ba8eca835726e408b8626813b147c04e89ee8353000c174419d8196142a092c359022e04920ccc3830231064e06181188317005c05e8183870600da039c1c100e602f400b868a82ff0e0c243414b8532052a0bec2bb0fdd05ee0c0835c814b14340524177827209020bac5a3087d059e29e81b2821304241274165805a06aa0b1c02d02c90576016876882b700b41644159805a056a0aac02d2541053601682c6827b00b43b1413b805a16e209cc02d0b5102561f08094826b0f84260412987c20f12090c3e1078100de20a80368233103401b4115881e00da089c4b5006d04461ff8036821b100401b4107876600da082c3f7006d04061fa803681f30ee401b40f5876a00da079c5ef006d03be1fd803681bf102c01b40db8be600da06cc3f9006d0356202803681a30ff401b4087810e00da046c08d006d033628d803681970f5c01b40c387aa00da05ec527006d02e600983ae816b0c9408b89a681670bb408b88f0815b0b1408b89b4813f0b0c08b88f281370db41664099862e045c47d409385a2045c41240898662045c3f6402180420a4203bc33b022e20ea03ac2d9022e20a2029c11109c501360e5850e808f00b411d401b841e014a005c02d0e71002602380288007002c0048587009a02240058117009a000c194801b06ea1dcc3f187d32072010a001c04d0036002c004811700ea0c740498099034a3d8449487e30fce3a3470687bd01360c5c292800300ee196204dce49074e04340bd8ed1250a01b405a82c88133161c7af80088127002c026811700ea0c7400d856b0b0e002425d81a1062e024c3f18e0d1c920e9c04c81a506fe0a840e140999c1a39241d38e8d021a1584263817b0d2e))) (q (q (ReplayFast.packedGroup 6 0x17ac0828091088a031c0048b87012a02cc0708aa30a561f2c03740878022161404180290042016c082845705c6024406380c5026a021c04b8008810f488c043808d005e0f8c08e817a820b008408d40918042046c010812f0076016c048806280431614102802900220704041802308ae115406282968017002c0104101830e008207fc31b0291007600e802081f70c6c08f40e78552008206ecd0f0041035e18d920481a30c6c35040cd9ebe0082061c49100410306146802081770a2c01040b98c0e0082059d0ef004102ae7998020814f0fbc01040a58d3a0082050c1850041027e123802080df0c6c037409d854e008204cc37f0041025e07980db02ed002600880290122018c00980090bd609c405d81f6801300a4041809100c6115c17180c7018a004c686827103ee032c0044091818603fa041c5850052004c0ad820480ff175c0d340798bd2024a014c385005a081425b802880e700141c94067845e0082030c2a500bd0126024846480a308b40104049800a09ca01cc7bf253900d61a28169009100be03081430121004e2c280128053192c131401380260444080810d01a200141d3802f006a016c03180290286014480d821f1bfe040c02780a500aa019c08e803902260e3c07d4067969a481c958905280ab013c0938075059e0302028c0510632044436b4051868e00a40a18101021a123c1d3836b2036040c403838d060601d4093811d017a00e408980510092089406e82d3065e1c7c39184e91c1a1b6487084d68073013c25f87c50aee081406a848c8053040408680d1005202b40a183a702e6040c02780a500ae132c093803900e900a605681090222040408680d1074e27bc0a38103009e087c05281e100ae02743ba84cb01f2041c02a850b097e1a0c0148e0080730aec01c8078806b004c068810d006a040400284cb00c6050c3c3850b00ea1a04060865f1bc2406a01ac013089e0434818803480ab136c02f4051889e11440bc402f805e0014009810d02220802017c1ef0235004e2c2800500aa019c0948595024217044318135005e11440bc8441089a018c028877500e602ac2bb84d100261dda039c0bb2039019e02780670b0a00d202ac5851592019c2c2806302861e1c02a40678b0a018c002816d00bf01e4170807480ab00441024051959204d40709124805f171408b402b8156009602f80e2801f02641e580dd06de0cba002c3a70b92014401286cb005e01ac0368067001e123c00283c3096e00ac02a821100e601f41af809880e7204412e4055891e0eaa015c05301fa145c03e83cb01410016007848f00ce0094017807500d603fc1c381ad00da006402a80050c4200ac1bc405584b60eaa00cc081077603f2007c5c900a2019c06c806b004a00bc36581cb0b02003c82d81810032041c00b846b176a043c02a82111abd015600b87cf006d0066033806b004a003c82d8019005e01b402885c907864a742588055013e4034029400f80a20094365806b0b9204a400b8067035a160406c85930f96167c2f1810f001e09646af406b8342019a007c00f08ce108405c4067804a0814017c01100d50096012801f005d009600f81ad252e0092017c06b0409009600f806b040a007c0d681c100d601b402d802f0cda00941dd8081062a0de2012c1ad00b600bc2e48051078603340e5802500a603f403d830d070e19a40578151012100960d683150612026401280b2805f01ac03681ad0956035c04083791dd6009405a40299c26176c1d7401f80ce1b04036801f00ce00bc0e0805b020e172402880d9005200840e5807300a6015c2888353015e1a040a7804c80e71a4c24a402f80ce172402880d9003e07040e5807f034e1754039805b0b0a00ba03fc01f0382016c2f5803b00fe090a033c01f00c5013634581050a15007e0d0801e805f12c4118401f80ce153c0178029035e007c2848145028215e4102820302220bba00fc107040a1724028801f039606bc0b28175009a039a033c14d040900be2e48051257604a2014c1c10236025c0d7805121fa072c033814b005207042e4801f005e020c1178131024a12840534131835e014401485c9003e072c098402f80b643f40d7805100521144099816d011a00bc0ac41338b92014400f81cb024a029c0658687006d020e0e0805b012e06bc02890fd0396019c0a580290b92007c13785e3089e020c09982ae810702340418159896217ac6c2414b831203141168e3904dd04c625087be812f04c404b8067038201442e481cb035e049409780630ad6036475f81851d3a15442108449055e038c099c4a10c5104be07f8062824b016c061c07f0429025e0e0811b038200ec08680510122017c0bf864b007e361a033c12f0b9206bc1f780670186153c2a081c100a2072c1cc837d098a03cc04b850b02d60492097c0670d3a03fc102406780ce070434e820500b601fc25885850cd1019e0e085c900a204a495d803a8007000c033412b80060da2087c003021d047e00183408213000c19a40fd80060c7a07dc00313b502f600189e0815f000c144405780062712029c00304f9004e1cc81e6801f004c0478003017a11940088057018e0d8c00980530b1a2c34007800306c6030405780788027166402980130b2e116a05ec0530b32165c009845b0b2e163405e8abb0b2503ae1c4802881b3) (ReplayFast.packedGroup 6 0x18c295801900c6050c0068017004e05cc00a81c700c6050c00b8007211e1e5c3de8df2804f001c0318143002e423c3ce86ed1e2e12cc038808502da022c07885a5036500660318143006a005a000c00100bd0036016800d00d9001e0318007029e006400b8035004e12ac91a852b0d0202648a481d9041a1f2a00cc05b0236006415180748033001c01384ab019a3d843f387bd0031001e18c80071dfe016a003c06302860c6401384ab002e00d4003816d03b2084402f400780c6005c80d8007002a040c013802f017a06342ae402fa12a081200ac04f00d6005402a802e802f14ac00b81a3000e00cc01b81b90a0a13fc02640338066004c1c180a880333fa436b40038006006201ac003159100ce00184be805f000c090402b800602d2014c0030451009e0018344804b000c5b740238006451a010c0030171007e001907e802b000c7f8401180060202007c07100fa062a006c00302aa04da002c003095612cc1a28c1f0101000e00280030236098a004c1a10409000e008802100c600240f7800d001e000c2c180370a0a0092007c009000a018c00a801f0962003c68b919d1f4a17342f18195033613fc1ec847f004e08cc06b807d00460d9c02940278182029a007c4b1000a0054004842d004e17a46888c6d182e024c03e800f00a5009e2588005000600246ec40218022018c00880050ad6009c0328020804f004400680250012005400f86810cfe19f402f817d0532137c020807502f2219c05b82db01a200ac028878f0ab5009600185230d15008600a801f0012107c0b4819d08c60efc94e400d800a005400f800900e6098a002c00d0c9600140048015039e345a002c0210ad6002400a841f08c6007c68b85cd000a011406c80650bc6120c11586470b3a176c70580ea8043005468b80050042120c0cd856b0012005420f8463003e345c2e6804501b201942f180c1094203ac0288e0a804300240e7400580120084051819b003e005468b8003001215ac20f8463000a00842ef8027096200a40fd824b02460174012827900fa06841b78052805315ac0048021003e005420f8463000a009c25880030bbe048c0518d170456066c07d8024804f000c004837d0305009600f8009002a15ac20f8463000a000c072802309060df401b4023802a000c004842d096237546338d4500f23422010c01f002a345c2f18646802b007c001800900420054025800503e9005600f800d0046031c00a864b00ca068494e4015801a15ac011801f000600241be8015000a09940b385350326102470d4015801a0df40118021003e031406380030012055c0139223090600540f980f509420092013c0210046055c001800902fe19242ef80ce804b124c7c787128047098c010c00d0342003400f80c7001200840118e29246e05fc05184f90a0a13fc2588039004a0e94119807d011100960cb860b08fd008e00f800904c2000c0134021803e008c0108259018a000c08d8025043d008e006801f04c2031406380090812008c2c6859d07b203640148fa509a2176c2af4023803e031c01184d1099600a409685a48047007c130800d0812000c004819500462a6a014c01f018e15da010c00d003e098406280c7000600240d88a7300d2124c20484d103022a6c01080238c160a6a010c58d01b2305200fc3850012000c047801f0012000c22e813d072e098c01083831c59008600180090079007e0018009011e0024131815d04d218bc15a4003800600460d0800d80220812001c01f0012008402d800d00a601ec0de8313061a01d405786690962000c0bf8169214204fa006d2350019008600f800d002201b4349801709620024119807d2006014a00fc01f004212c410b80228043005c00fc05b003e03dc010803b01de1a1c01482a304ae01d428580ed005d00a607b802100c6003401d815f0d0e007c008806d0012015c02987d700ea03b489a80330c1a04ac01f8c7c804303dc01080ef04ae1a1c0b8402181ee0024158401f81be14ac01d400d8052007c2588009001a05fc325400d804200a4006801f0962002401a833710e6001402c809a806b174c4318e510336039a014c01f001a12c424f800902d201dc01f80a10336027c06d80f3014d0036010801f0962127c2598009085a01440248067005205a401f80e3004a0034065803506fa068408a810700c1019e004800504a2119202cc01702350126010805100ce007c1248e4b0962127c2598009085a05a45c5803f006a038c1be86870c5100a601080671c95008600f802900420e14064402180520084258800908ca041c8488006805300a41c28190805300a41c280bf02c100a609d80070e0200fa00fc009003e0e140ec40218b7e058a00fc0210046096400f807505b600840da802304b2007c03a809d0af200241298235044e09240ef86890d0e1efc314866904d607f413b805b041a08da00fc009003d0086010802380120762010c00900e6007c01080750d0e0a6406e85e308b6046a010c0090092119400281790236019c2e08aa710ce02ec2f880c300ea007e15f8226802300242b981390022008c06a8466802b0df408c4011805a002409c8049018a15cc008829704da007c05840098736020c014810508ae0b8c0488455018a00242958687052e09b402c81430029002607480830052008402d80870226)) (q (ReplayFast.packedGroup 4 0x11a008c00300a6050c003800b001202b400680fd001e0e0c2538f610fd23b5c3408a311ffe015a007c00700160024056855705bd003640580068017001c00480ad094e155c0018053000a02948fa91e70f2e0cfc3de800b020202ac32b805700ea034c63b84350061002600286a500850016001800900a5000e0a98063001a03f400184f90a0a1b040038fa90035000e003800d01fa106c00285230b0a1b04036801b0c42158c34780030bca1cbc02b87650f4a10dc1d38118801b003400285850b0616040038d8702362eec360800f00da305c310810b1f5e03dc1058ddb01421f0401080230dd6066469290ec801b1614002800710c6042429186c100da007c310868f1772160400686bb1f9e1adc7b08365015e19d4050814f003a0092006c0070ac61fc2003c0110003307c00081bf002a046a000c01500b600040ff81f90bd61794031852b061e01d400384b3001a005c0098c9d00521e4475a868b0cea3b9a00bc52b0286003417785010a0a1a040d2811900d63332000c063002a016c295830f00ea0c240a180070966003400c816d002e009c0b7800102e200ac08d8d84805701fc077400180022e12013c4b30d0200ac78091f4802f12cc0098c9d002d0066031801500b614ac18780750286001c2598173024e005e7808028802b) (ReplayFast.packedGroup 1 0x800700160024056800d01fa003c1c184a70aae0014084800300a6050c00880af01fe19ec3ef850d00ae15c484a8a3101f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29199 : (runProg 6 (evenMask 217) (s29199,get4 s29199 0) p29199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h56 h63 h64 h78 h79 h80 h87 h92 h122 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z5353,Z1005,Z1005⟩,⟨Z1876,(R Z6842 u92 92),Z1876,Z1876⟩,(R u49 Z2688 49)⟩,⟨⟨Z161,Z4430,Z161,Z161⟩,⟨(R (R (R u23 Z1173 23) u24 24) u55 55),Z5608,(R (R (R u23 Z1173 23) u24 24) u55 55),(R (R (R u23 Z1173 23) u24 24) u55 55)⟩,⟨Z2038,(R Z7125 u55 55),Z2038,Z2038⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z455,(R Z4919 u78 78),Z455,Z455⟩,⟨Z1412,Z5769,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R (R Z7451 u92 92) u122 122),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3455⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z5092 u78 78),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6462 u24 24),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7669 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4143 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u92 92),Z5392,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1924 109),Z6893,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u1 Z213 1),Z4496,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1281,Z5653,Z1281,Z1281⟩,⟨Z2060,(R Z7218 u30 30),Z2060,Z2060⟩,(R u109 Z3151 109)⟩,⟨⟨Z495,Z4980,Z495,Z495⟩,⟨(R Z1490 u30 30),Z5962,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2273 107),(R Z7535 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3540⟩,⟨⟨(R u80 (R u79 Z810 79) 80),(R Z5127 u78 78),(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6554 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4168 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5452,Z1105,Z1105⟩,⟨Z1970,(R Z6962 u30 30),Z1970,Z1970⟩,Z2785⟩,⟨⟨Z267,Z4558,Z267,Z267⟩,⟨Z1311,Z5682,Z1311,Z1311⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z7261 u30 30),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u107 Z542 107),Z5006,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1515,Z6086,Z1515,Z1515⟩,⟨(R u109 Z2316 109),(R Z7599 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3595⟩,⟨⟨Z920,(R Z5149 u78 78),Z920,Z920⟩,⟨Z1779,(R Z6719 u24 24),Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z7777 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4329,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,Z5486,Z1137,Z1137⟩,⟨Z1990,(R Z7001 u30 30),Z1990,Z1990⟩,(R u113 Z2937 113)⟩,⟨⟨(R u79 Z344 79),Z4668,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5726,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R Z2204 u122 122),(R Z7426 u24 24),(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3378⟩,⟨⟨Z589,Z5042,Z589,Z589⟩,⟨(R Z1570 u78 78),(R Z6342 u122 122),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2336 45),(R (R Z7647 u24 24) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3656⟩,⟨⟨Z970,(R Z5178 u78 78),Z970,Z970⟩,⟨Z1837,(R Z6794 u24 24),Z1837,Z1837⟩,(R u113 Z2616 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4099,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1019,Z5363,Z1019,Z1019⟩,⟨Z1882,(R Z6852 u30 30),Z1882,Z1882⟩,(R u113 Z2714 113)⟩,⟨⟨Z177,Z4448,Z177,Z177⟩,⟨(R (R Z1249 u87 87) u120 120),Z5612,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2046 u111 111),(R Z7141 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z466,Z4946,Z466,Z466⟩,⟨Z1418,Z5781,Z1418,Z1418⟩,⟨(R u107 Z2240 107),Z7462,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3489⟩,⟨⟨(R u109 Z664 109),(R Z5096 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6478 u24 24),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z7679 u24 24) u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4147 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1057 23),Z5431,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1936 109),(R Z6914 u55 55),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2759⟩,⟨⟨(R u65 Z227 65),Z4515,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z5658,Z1287,Z1287⟩,⟨(R u8 Z2064 8),(R Z7232 u24 24),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z505,Z4985,Z505,Z505⟩,⟨Z1494,Z5986,Z1494,Z1494⟩,⟨(R u107 Z2277 107),(R Z7561 u55 55),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5131 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z6578 u30 30),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z7742 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4184 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z5458,Z1124,Z1124⟩,⟨Z1976,(R (R Z6972 u24 24) u92 92),Z1976,Z1976⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4566,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1321,Z5693,Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7281 u122 122),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3317⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5013,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1546,(R Z6186 u24 24),Z1546,Z1546⟩,⟨(R u109 Z2324 109),Z7619,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3616⟩,⟨⟨Z924,(R Z5155 u78 78),Z924,Z924⟩,⟨Z1784,(R Z6736 u24 24),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R (R Z7784 u30 30) u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4345,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z5501,Z1142,Z1142⟩,⟨Z1994,Z7016,Z1994,Z1994⟩,Z2963⟩,⟨⟨(R u8 Z360 8),Z4704,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1365,Z5741,Z1365,Z1365⟩,⟨(R u43 Z2212 43),(R (R Z7432 u24 24) u122 122),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨Z593,(R Z5075 u78 78),Z593,Z593⟩,⟨(R u63 Z1576 63),Z6406,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2356 109),(R (R Z7652 u24 24) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3675⟩,⟨⟨(R Z985 u87 87),Z5315,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,(R Z6815 u55 55),Z1853,Z1853⟩,(R u56 Z2640 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5373,Z1027,Z1027⟩,⟨Z1886,(R Z6866 u55 55),Z1886,Z1886⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z188 u72 72),Z4474,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5623,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 Z2052 56),(R Z7167 u55 55),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3113 45)⟩,⟨⟨Z475,Z4954,Z475,Z475⟩,⟨Z1425,Z5805,Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R Z7476 u55 55),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3496⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5116 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1653,(R Z6498 u30 30),Z1653,Z1653⟩,⟨(R u113 Z2508 113),(R Z7689 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4151 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),Z5437,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1956,(R Z6937 u30 30),Z1956,Z1956⟩,Z2777⟩,⟨⟨(R u65 Z239 65),Z4531,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1301,Z5665,Z1301,Z1301⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z7238 u92 92),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,(R u128 Z3199 128)⟩,⟨⟨Z509,Z4992,Z509,Z509⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨(R u45 Z2301 45),(R Z7574 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z6594 u30 30) u122 122),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z7756 u55 55) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5465,Z1128,Z1128⟩,⟨Z1982,(R (R Z6979 u24 24) u55 55),Z1982,Z1982⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4582,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1338,Z5709,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7412,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3325⟩,⟨⟨(R u107 Z558 107),Z5019,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1554,Z6206,Z1554,Z1554⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7633 u24 24) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3620⟩,⟨⟨Z930,(R Z5163 u78 78),Z930,Z930⟩,⟨(R u43 Z1802 43),(R Z6752 u24 24),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2591 49),(R (R Z7791 u30 30) u55 55),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4361,Z141,Z141⟩,⟨Z1146,Z5592,Z1146,Z1146⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z7031 u55 55),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4909 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1385,Z5755,Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z7439,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3418⟩,⟨⟨(R u80 Z609 80),(R Z5079 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u23 Z1583 23),Z6422,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2361 109),(R (R Z7656 u24 24) u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3686⟩,⟨⟨Z991,Z5319,Z991,Z991⟩,⟨Z1862,(R Z6822 u24 24),Z1862,Z1862⟩,(R u124 Z2663 124),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4138 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u92 92),Z5377,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1890,(R Z6872 u122 122),Z1890,Z1890⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z192 u72 72),Z4489,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1267,Z5636,Z1267,Z1267⟩,⟨(R u8 Z2056 8),(R Z7193 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u109 Z3137 109)⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R Z1436 u60 60),Z5826,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2269 107),(R Z7504 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3521⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5120 u78 78),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u128 Z1666 128),(R Z6526 u122 122),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2512 113),(R (R Z7703 u30 30) u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4160 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1094 u87 87),Z5444,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1965,(R Z6947 u24 24),Z1965,Z1965⟩,(R Z2781 u120 120)⟩,⟨⟨(R u8 Z258 8),Z4553,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1306,Z5672,Z1306,Z1306⟩,⟨Z2080,(R Z7253 u92 92),Z2080,Z2080⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4997,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,(R Z6062 u92 92),Z1509,Z1509⟩,⟨(R u45 Z2311 45),(R Z7586 u122 122),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3585⟩,⟨⟨Z904,(R Z5142 u78 78),Z904,Z904⟩,⟨Z1771,Z6658,Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z7771 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4320,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5471,Z1133,Z1133⟩,⟨Z1986,(R Z6990 u122 122),Z1986,Z1986⟩,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z4616,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R Z1354 u92 92),Z5715,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2178,(R Z7421 u122 122),Z2178,Z2178⟩,Z3337⟩,⟨⟨Z581,Z5030,Z581,Z581⟩,⟨Z1563,Z6298,Z1563,Z1563⟩,⟨(R u45 Z2332 45),(R (R Z7641 u24 24) u122 122),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3639⟩,⟨⟨Z934,(R Z5170 u78 78),Z934,Z934⟩,⟨(R u107 Z1827 107),Z6759,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7834 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4425,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u23 Z1162 23),Z5599,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2029,(R Z7104 u55 55),Z2029,Z2029⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4913 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),Z5762,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z7444 u30 30) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3437⟩,⟨⟨(R u45 Z627 45),(R Z5086 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1599,(R Z6438 u55 55),Z1599,Z1599⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7661 u24 24),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3710⟩,⟨⟨Z998,Z5325,Z998,Z998⟩,⟨Z1869,(R Z6830 u30 30),Z1869,Z1869⟩,(R u124 Z2674 124),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,Z5357,Z1009,Z1009⟩,⟨Z1877,(R Z6849 u30 30),Z1877,Z1877⟩,(R u113 Z2708 113)⟩,⟨⟨Z165,Z4432,Z165,Z165⟩,⟨(R (R u23 Z1174 23) u55 55),Z5609,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z2041,(R Z7126 u122 122),Z2041,Z2041⟩,(R u107 Z3041 107)⟩,⟨⟨Z459,Z4937,Z459,Z459⟩,⟨Z1414,Z5772,Z1414,Z1414⟩,⟨(R u107 Z2234 107),(R Z7455 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3456⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z5093 u78 78),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1625,(R Z6466 u24 24),Z1625,Z1625⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7670 u24 24) u55 55),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u92 92),Z5403,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1925 109),(R Z6898 u55 55),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z221 65),Z4508,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,Z5654,Z1283,Z1283⟩,⟨(R u56 Z2061 56),(R Z7227 u24 24),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z3153 u127 127)⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R Z1491 u30 30),Z5974,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7552,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3542⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z5128 u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6562 u92 92) u122 122),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨Z1972,Z6965,Z1972,Z1972⟩,(R Z2786 u120 120)⟩,⟨⟨Z272,Z4560,Z272,Z272⟩,⟨Z1315,Z5685,Z1315,Z1315⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z7262 u30 30) u55 55),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z5007,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1516,Z6118,Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R Z7601 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3613⟩,⟨⟨Z921,(R Z5150 u78 78),Z921,Z921⟩,⟨Z1780,Z6723,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z7778 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5492,Z1138,Z1138⟩,⟨Z1991,(R Z7005 u30 30),Z1991,Z1991⟩,(R Z2942 u122 122)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4674,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1360,Z5727,Z1360,Z1360⟩,⟨(R Z2205 u122 122),(R Z7429 u24 24),(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3392⟩,⟨⟨(R Z590 u16 16),Z5045,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1571 u78 78),Z6350,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2337 45),(R (R Z7648 u24 24) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3670⟩,⟨⟨Z971,(R Z5181 u78 78),Z971,Z971⟩,⟨Z1841,Z6800,Z1841,Z1841⟩,(R u113 Z2617 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,Z5367,Z1021,Z1021⟩,⟨Z1883,(R (R Z6853 u30 30) u55 55),Z1883,Z1883⟩,(R u113 Z2718 113)⟩,⟨⟨Z181,Z4450,Z181,Z181⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z5615,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R Z2047 u111 111),Z7146,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z471,Z4947,Z471,Z471⟩,⟨Z1419,Z5789,Z1419,Z1419⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7466 u122 122),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3491⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5097 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z6482 u24 24) u55 55),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7682 u24 24) u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4148 u78 78),Z35,Z35⟩,⟨Z1067,Z5432,Z1067,Z1067⟩,⟨Z1939,(R Z6934 u24 24),Z1939,Z1939⟩,Z2768⟩,⟨⟨(R u65 Z232 65),Z4516,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,Z5661,Z1292,Z1292⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z7234 u24 24),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z506 u78 78),Z4986,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1497,(R Z5990 u92 92),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7567 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5132 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1746,(R Z6582 u30 30),Z1746,Z1746⟩,⟨Z2522,(R (R Z7746 u92 92) u122 122),Z2522,Z2522⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4254,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5459,Z1125,Z1125⟩,⟨Z1979,(R (R Z6973 u24 24) u30 30),Z1979,Z1979⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4568,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7399 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3318⟩,⟨⟨(R u107 Z554 107),Z5014,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1547,(R Z6194 u92 92),Z1547,Z1547⟩,⟨(R u109 Z2325 109),(R Z7620 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3617⟩,⟨⟨Z926,(R Z5158 u78 78),Z926,Z926⟩,⟨(R u43 Z1789 43),Z6740,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2574 u122 122),(R (R Z7785 u30 30) u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4347,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,Z5587,Z1143,Z1143⟩,⟨Z1995,Z7023,Z1995,Z1995⟩,Z2964⟩,⟨⟨(R u8 Z366 8),(R Z4905 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1382,Z5745,Z1382,Z1382⟩,⟨(R u43 Z2213 43),(R Z7434 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3397⟩,⟨⟨(R u80 Z596 80),(R Z5076 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u23 Z1577 23),(R Z6410 u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2357 109),(R (R Z7653 u24 24) u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3677⟩,⟨⟨Z986,Z5316,Z986,Z986⟩,⟨Z1856,(R (R Z6819 u24 24) u92 92),Z1856,Z1856⟩,(R u56 Z2647 56),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,Z5374,Z1028,Z1028⟩,⟨Z1887,Z6869,Z1887,Z1887⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z189 u72 72),Z4476,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1254,Z5626,Z1254,Z1254⟩,⟨(R u8 Z2053 8),(R Z7190 u24 24),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u45 Z3115 45)⟩,⟨⟨Z477,Z4955,Z477,Z477⟩,⟨Z1427,Z5809,Z1427,Z1427⟩,⟨(R u43 Z2247 43),(R Z7477 u122 122),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3498⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5117 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u80 Z1659 80),Z6506,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2509 113),(R Z7693 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1090 u87 87),Z5438,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1959,Z6938,Z1959,Z1959⟩,Z2778⟩,⟨⟨Z244,Z4534,Z244,Z244⟩,⟨Z1302,Z5666,Z1302,Z1302⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z7246 u122 122),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z510 u78 78),Z4993,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1503,Z6050,Z1503,Z1503⟩,⟨(R u45 Z2306 45),(R (R Z7575 u24 24) u55 55),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z6606,Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R (R Z7757 u92 92) u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3816⟩⟩,⟨⟨⟨Z87,Z4296,Z87,Z87⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z1983,(R (R Z6980 u24 24) u122 122),Z1983,Z1983⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨Z300,Z4584,Z300,Z300⟩,⟨Z1339,Z5710,Z1339,Z1339⟩,⟨Z2155,(R Z7413 u92 92),Z2155,Z2155⟩,Z3326⟩,⟨⟨Z565,Z5021,Z565,Z565⟩,⟨Z1556,Z6210,Z1556,Z1556⟩,⟨Z2329,(R (R Z7634 u24 24) u30 30),Z2329,Z2329⟩,Z3632⟩,⟨⟨Z931,(R Z5165 u78 78),Z931,Z931⟩,⟨(R u107 Z1815 107),(R Z6755 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R Z7792 u30 30) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4362,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1147,Z5593,Z1147,Z1147⟩,⟨(R (R Z2021 u47 47) u55 55),Z7071,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R Z2972 u60 60)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4910 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1386,Z5756,Z1386,Z1386⟩,⟨(R u43 Z2224 43),Z7440,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3432⟩,⟨⟨(R Z615 u92 92),(R Z5080 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u63 Z1585 63),Z6426,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2363 109),(R (R (R Z7657 u24 24) u30 30) u55 55),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3688⟩,⟨⟨Z992,Z5320,Z992,Z992⟩,⟨Z1863,(R Z6823 u24 24),Z1863,Z1863⟩,(R u124 Z2668 124),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4140 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u92 92),Z5380,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z1892 45),(R Z6875 u55 55),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2737 56)⟩,⟨⟨(R Z193 u72 72),Z4491,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1275,Z5638,Z1275,Z1275⟩,⟨(R u56 Z2057 56),Z7196,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u109 Z3139 109)⟩,⟨⟨Z485,Z4961,Z485,Z485⟩,⟨Z1466,Z5830,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z7507 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3525⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5121 u78 78),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R (R Z6534 u30 30) u92 92),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2513 113),(R Z7721 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5445,Z1095,Z1095⟩,⟨Z1966,(R Z6956 u55 55),Z1966,Z1966⟩,(R Z2782 u120 120)⟩,⟨⟨(R u8 Z261 8),Z4554,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1307,Z5675,Z1307,Z1307⟩,⟨Z2086,(R (R Z7255 u92 92) u122 122),Z2086,Z2086⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u43 Z521 43),Z5000,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1510,(R Z6066 u30 30),Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7593 u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3586⟩,⟨⟨Z906,(R Z5143 u78 78),Z906,Z906⟩,⟨Z1772,(R Z6662 u55 55),Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z7772 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4324,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨Z1987,(R (R Z6992 u30 30) u92 92),Z1987,Z1987⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z307 8),Z4632,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5719,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨Z2199,(R Z7423 u24 24),Z2199,Z2199⟩,Z3357⟩,⟨⟨(R Z586 u16 16),Z5031,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1566 u78 78),(R Z6302 u24 24),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2333 45),(R (R (R Z7643 u24 24) u30 30) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3641⟩,⟨⟨Z936,(R Z5172 u78 78),Z936,Z936⟩,⟨(R u107 Z1828 107),(R Z6781 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z7837 u55 55),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4426,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R (R u23 Z1170 23) u24 24) u55 55),Z5602,(R (R (R u23 Z1170 23) u24 24) u55 55),(R (R (R u23 Z1170 23) u24 24) u55 55)⟩,⟨Z2032,(R (R Z7109 u24 24) u30 30),Z2032,Z2032⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4914 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),Z5763,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),(R Z7445 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3451⟩,⟨⟨(R u45 Z628 45),(R Z5089 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u79 Z1601 79),(R Z6442 u122 122),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7664 u24 24) u55 55),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3712⟩,⟨⟨Z999,Z5342,Z999,Z999⟩,⟨Z1873,Z6833,Z1873,Z1873⟩,(R Z2677 u120 120),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z5358,Z1016,Z1016⟩,⟨Z1879,(R Z6850 u30 30),Z1879,Z1879⟩,(R u113 Z2712 113)⟩,⟨⟨Z175,Z4440,Z175,Z175⟩,⟨Z1238,Z5610,Z1238,Z1238⟩,⟨(R Z2043 u111 111),(R (R Z7134 u55 55) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨Z460,Z4940,Z460,Z460⟩,⟨Z1415,Z5774,Z1415,Z1415⟩,⟨(R u107 Z2238 107),(R Z7457 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3458⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R Z5094 u78 78),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6470 u24 24),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7673 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4145 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z5406,Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6905 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z225 65),Z4513,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1284,Z5655,Z1284,Z1284⟩,⟨(R u8 Z2062 8),(R (R Z7228 u24 24) u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z3158⟩,⟨⟨Z500,Z4982,Z500,Z500⟩,⟨Z1492,Z5978,Z1492,Z1492⟩,⟨(R u107 Z2275 107),(R Z7554 u55 55),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3543⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),(R Z5129 u78 78),(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6570 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5455,Z1122,Z1122⟩,⟨Z1973,(R Z6968 u55 55),Z1973,Z1973⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z283,Z4562,Z283,Z283⟩,⟨Z1316,Z5688,Z1316,Z1316⟩,⟨Z2102,(R (R Z7263 u30 30) u122 122),Z2102,Z2102⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u107 Z547 107),Z5010,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1517,Z6178,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z7606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩,⟨⟨Z922,(R Z5151 u78 78),Z922,Z922⟩,⟨Z1781,Z6725,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z7782 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4331,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5494,Z1140,Z1140⟩,⟨Z1992,(R (R Z7007 u30 30) u122 122),Z1992,Z1992⟩,Z2952⟩,⟨⟨(R u8 Z354 8),Z4676,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1361,Z5732,Z1361,Z1361⟩,⟨(R Z2206 u122 122),(R Z7430 u24 24),(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3393⟩,⟨⟨(R Z591 u16 16),Z5049,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R Z6366 u30 30),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R (R (R Z7649 u24 24) u55 55) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3671⟩,⟨⟨(R Z983 u87 87),(R Z5185 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1849,(R Z6803 u55 55),Z1849,Z1849⟩,Z2628,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5368,Z1022,Z1022⟩,⟨Z1884,Z6857,Z1884,Z1884⟩,(R u113 Z2719 113)⟩,⟨⟨Z182,Z4452,Z182,Z182⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),Z5619,(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R Z2048 u111 111),(R Z7160 u55 55),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3105⟩,⟨⟨Z472,Z4950,Z472,Z472⟩,⟨Z1421,Z5791,Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z7474,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3493⟩,⟨⟨(R Z693 u16 16),(R Z5100 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6486 u24 24) u122 122),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7683 u24 24) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4149 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5433,Z1076,Z1076⟩,⟨Z1943,Z6935,Z1943,Z1943⟩,Z2769⟩,⟨⟨(R u65 Z233 65),Z4528,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,Z5663,Z1293,Z1293⟩,⟨(R u56 Z2066 56),(R (R Z7235 u24 24) u55 55),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z507 u78 78),Z4989,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1498,(R Z5994 u30 30),Z1498,Z1498⟩,⟨(R u45 Z2299 45),(R (R Z7568 u24 24) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z6586 u30 30),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z7748 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z5462,Z1126,Z1126⟩,⟨Z1980,(R Z6976 u24 24),Z1980,Z1980⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4570,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1323,Z5700,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7405,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3320⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z5015,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1550,(R Z6198 u30 30),Z1550,Z1550⟩,⟨(R u109 Z2326 109),(R Z7624 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3618⟩,⟨⟨Z927,(R Z5159 u78 78),Z927,Z927⟩,⟨(R u43 Z1792 43),Z6742,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R Z7787 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,Z5588,Z1144,Z1144⟩,⟨Z1996,(R Z7024 u55 55),Z1996,Z1996⟩,Z2965⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4906 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,Z5753,Z1383,Z1383⟩,⟨(R u43 Z2214 43),(R Z7435 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3399⟩,⟨⟨(R u80 Z602 80),(R Z5077 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u63 Z1579 63),(R Z6414 u30 30),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2358 109),(R (R Z7654 u24 24) u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3680⟩,⟨⟨(R Z988 u87 87),Z5317,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1858,(R (R Z6820 u24 24) u30 30),Z1858,Z1858⟩,(R Z2652 u60 60),(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z5375,Z1031,Z1031⟩,⟨Z1888,Z6870,Z1888,Z1888⟩,Z2731⟩,⟨⟨(R Z190 u72 72),Z4477,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1255,Z5627,Z1255,Z1255⟩,⟨Z2054,Z7191,Z2054,Z2054⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨Z1430,Z5818,Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R (R Z7502 u24 24) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3500⟩,⟨⟨(R u80 (R u79 Z752 79) 80),(R Z5118 u78 78),(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6514,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2510 113),(R (R Z7695 u92 92) u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4156 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),Z5441,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1962,Z6940,Z1962,Z1962⟩,Z2779⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨Z1304,Z5667,Z1304,Z1304⟩,⟨Z2076,(R (R Z7248 u30 30) u92 92),Z2076,Z2076⟩,(R Z3209 u122 122)⟩,⟨⟨(R Z511 u78 78),Z4994,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1506,(R Z6054 u24 24),Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R (R Z7576 u24 24) u122 122),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5140 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z6630,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R (R Z7764 u92 92) u122 122),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3817⟩⟩,⟨⟨⟨Z88,Z4317,Z88,Z88⟩,⟨Z1131,Z5467,Z1131,Z1131⟩,⟨Z1984,(R Z6982 u92 92),Z1984,Z1984⟩,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4596,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1341,Z5711,Z1341,Z1341⟩,⟨Z2175,(R Z7414 u30 30),Z2175,Z2175⟩,Z3327⟩,⟨⟨Z568,Z5023,Z568,Z568⟩,⟨Z1558,Z6214,Z1558,Z1558⟩,⟨(R u45 Z2330 45),(R Z7635 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩,⟨⟨Z932,(R Z5166 u78 78),Z932,Z932⟩,⟨(R u107 Z1818 107),Z6757,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z7803,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4364,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u23 Z1159 23),Z5596,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2023,(R Z7079 u55 55),Z2023,Z2023⟩,Z2999⟩,⟨⟨(R u1 Z414 1),(R Z4911 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z5759,Z1397,Z1397⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7441 u55 55),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3433⟩,⟨⟨Z618,(R Z5082 u78 78),Z618,Z618⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6430,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨Z2435,(R (R (R Z7658 u24 24) u30 30) u122 122),Z2435,Z2435⟩,Z3707⟩,⟨⟨Z993,Z5321,Z993,Z993⟩,⟨Z1864,(R Z6824 u24 24),Z1864,Z1864⟩,(R u124 Z2669 124),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4141 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5384,Z1038,Z1038⟩,⟨Z1913,(R Z6878 u55 55),Z1913,Z1913⟩,(R u56 Z2745 56)⟩,⟨⟨(R u1 Z200 1),Z4492,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1276,Z5641,Z1276,Z1276⟩,⟨(R u8 Z2058 8),(R Z7200 u122 122),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u109 Z3141 109)⟩,⟨⟨Z488,Z4964,Z488,Z488⟩,⟨Z1477,Z5841,Z1477,Z1477⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7509 u24 24) u55 55),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3536⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R Z5122 u78 78),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z6542 u92 92),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2514 113),(R Z7728 u122 122),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4164 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5448,Z1101,Z1101⟩,⟨Z1967,(R Z6959 u24 24),Z1967,Z1967⟩,(R Z2783 u120 120)⟩,⟨⟨(R u8 Z262 8),Z4555,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1309,Z5678,Z1309,Z1309⟩,⟨(R Z2096 u120 120),(R Z7257 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u43 Z522 43),Z5002,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1513,Z6074,Z1513,Z1513⟩,⟨(R u109 Z2314 109),(R (R Z7595 u92 92) u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨Z907,(R Z5146 u78 78),Z907,Z907⟩,⟨Z1774,(R Z6694 u122 122),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R (R Z7773 u30 30) u55 55),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,Z5479,Z1135,Z1135⟩,⟨Z1988,(R Z6997 u92 92),Z1988,Z1988⟩,Z2916⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4652,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5720,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R Z2202 u122 122),(R (R Z7424 u24 24) u92 92),(R Z2202 u122 122),(R Z2202 u122 122)⟩,Z3372⟩,⟨⟨(R Z587 u16 16),Z5034,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1568 u78 78),Z6306,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2334 45),(R (R Z7644 u24 24) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3652⟩,⟨⟨(R u23 Z941 23),(R Z5173 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1830 107),Z6782,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2613 113),Z3879⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4427,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R (R u23 Z1171 23) u24 24) u55 55),Z5603,(R (R (R u23 Z1171 23) u24 24) u55 55),(R (R (R u23 Z1171 23) u24 24) u55 55)⟩,⟨Z2034,(R Z7112 u24 24),Z2034,Z2034⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z446 65),(R Z4915 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),Z5766,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),(R Z7447 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3452⟩,⟨⟨(R u45 Z637 45),(R Z5090 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u79 Z1604 79),(R (R Z6454 u24 24) u92 92),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7667 u24 24),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3713⟩,⟨⟨Z1003,Z5347,Z1003,Z1003⟩,⟨Z1874,(R Z6837 u122 122),Z1874,Z1874⟩,Z2681,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z5361,Z1018,Z1018⟩,⟨Z1880,(R Z6851 u30 30),Z1880,Z1880⟩,(R u113 Z2713 113)⟩,⟨⟨Z176,Z4444,Z176,Z176⟩,⟨(R (R Z1248 u72 72) u87 87),Z5611,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R Z2044 u111 111),(R Z7139 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z463,Z4942,Z463,Z463⟩,⟨Z1416,Z5777,Z1416,Z1416⟩,⟨(R u107 Z2239 107),(R (R Z7459 u30 30) u122 122),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3488⟩,⟨⟨(R u109 Z663 109),(R Z5095 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6474 u24 24),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7675 u24 24) u55 55),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1044 23),Z5410,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1931 109),(R Z6908 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2754⟩,⟨⟨(R u65 Z226 65),Z4514,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z5657,Z1286,Z1286⟩,⟨(R u56 Z2063 56),(R (R Z7229 u24 24) u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z501,Z4983,Z501,Z501⟩,⟨Z1493,(R Z5982 u24 24),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7558 u55 55),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z6574 u30 30),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R (R Z7739 u30 30) u92 92) u122 122),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4182 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,Z5456,Z1123,Z1123⟩,⟨Z1975,(R Z6971 u24 24),Z1975,Z1975⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z292,Z4564,Z292,Z292⟩,⟨Z1317,Z5691,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7280 u55 55),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u107 Z548 107),Z5012,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1518,Z6182,Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R Z7609 u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3615⟩,⟨⟨Z923,(R Z5152 u78 78),Z923,Z923⟩,⟨Z1782,(R Z6728 u55 55),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z7783 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,Z5497,Z1141,Z1141⟩,⟨Z1993,Z7010,Z1993,Z1993⟩,Z2953⟩,⟨⟨(R u8 Z357 8),Z4702,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨(R u43 Z2210 43),(R (R Z7431 u24 24) u55 55),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3394⟩,⟨⟨(R u80 Z592 80),(R Z5073 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 Z1574 23),(R Z6402 u24 24),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2339 45),(R (R (R Z7650 u24 24) u92 92) u122 122),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3672⟩,⟨⟨(R Z984 u87 87),Z5314,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1850,Z6812,Z1850,Z1850⟩,(R u56 Z2634 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5371,Z1025,Z1025⟩,⟨Z1885,Z6863,Z1885,Z1885⟩,(R u113 Z2720 113)⟩,⟨⟨Z187,Z4464,Z187,Z187⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z5620,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z2049,(R Z7164 u55 55),Z2049,Z2049⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z474,Z4953,Z474,Z474⟩,⟨Z1424,Z5797,Z1424,Z1424⟩,⟨(R u43 Z2244 43),Z7475,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3495⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5115 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6494 u92 92),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4150 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5435,Z1077,Z1077⟩,⟨Z1955,(R Z6936 u92 92),Z1955,Z1955⟩,Z2770⟩,⟨⟨(R u65 Z237 65),Z4529,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,Z5664,Z1296,Z1296⟩,⟨(R u8 Z2067 8),(R (R Z7236 u24 24) u122 122),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z508 u78 78),Z4991,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨(R u45 Z2300 45),(R (R Z7569 u24 24) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z6590 u30 30) u55 55),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z7755 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,Z5464,Z1127,Z1127⟩,⟨Z1981,(R Z6978 u24 24),Z1981,Z1981⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z298 u78 78),Z4572,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,Z5708,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7411 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3322⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z5016,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1552,Z6202,Z1552,Z1552⟩,⟨(R u109 Z2327 109),(R Z7627 u55 55),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3619⟩,⟨⟨Z929,(R Z5160 u78 78),Z929,Z929⟩,⟨(R u43 Z1801 43),(R Z6745 u55 55),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2590 49),(R (R Z7788 u30 30) u55 55),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z5590,Z1145,Z1145⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z7028 u55 55),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4908 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1384,Z5754,Z1384,Z1384⟩,⟨(R u43 Z2222 43),Z7438,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3417⟩,⟨⟨(R u80 Z604 80),(R Z5078 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6418,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2360 109),(R (R Z7655 u24 24) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3684⟩,⟨⟨Z989,Z5318,Z989,Z989⟩,⟨Z1859,(R Z6821 u24 24),Z1859,Z1859⟩,(R u124 Z2662 124),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,Z5376,Z1034,Z1034⟩,⟨Z1889,(R Z6871 u55 55),Z1889,Z1889⟩,Z2734⟩,⟨⟨Z191,Z4488,Z191,Z191⟩,⟨Z1266,Z5630,Z1266,Z1266⟩,⟨(R u56 Z2055 56),(R Z7192 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z483,Z4958,Z483,Z483⟩,⟨(R Z1435 u60 60),Z5823,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2251 43),(R (R Z7503 u24 24) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3517⟩,⟨⟨(R u80 (R u79 Z753 79) 80),(R Z5119 u78 78),(R u80 (R u79 Z753 79) 80),(R u80 (R u79 Z753 79) 80)⟩,⟨(R u80 Z1665 80),Z6518,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2511 113),(R Z7701 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4158 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,Z5443,Z1093,Z1093⟩,⟨Z1964,(R Z6944 u122 122),Z1964,Z1964⟩,Z2780⟩,⟨⟨(R u8 Z249 8),Z4548,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1305,Z5670,Z1305,Z1305⟩,⟨Z2077,(R Z7251 u92 92),Z2077,Z2077⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨Z512,Z4996,Z512,Z512⟩,⟨Z1507,Z6058,Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z7578 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3582⟩,⟨⟨Z883,(R Z5141 u78 78),Z883,Z883⟩,⟨Z1770,Z6638,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z7770 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,Z5468,Z1132,Z1132⟩,⟨Z1985,(R Z6983 u30 30),Z1985,Z1985⟩,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩,⟨⟨(R u8 Z304 8),Z4604,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1350,Z5712,Z1350,Z1350⟩,⟨Z2177,Z7417,Z2177,Z2177⟩,Z3328⟩,⟨⟨Z579,Z5027,Z579,Z579⟩,⟨Z1560,(R Z6222 u55 55),Z1560,Z1560⟩,⟨(R u45 Z2331 45),(R Z7639 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3635⟩,⟨⟨Z933,(R Z5167 u78 78),Z933,Z933⟩,⟨(R u107 Z1819 107),Z6758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7805 u55 55),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4424,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u23 Z1160 23),Z5598,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2028,(R Z7092 u55 55),Z2028,Z2028⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4912 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z5761,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),(R Z7442 u122 122),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3434⟩,⟨⟨(R u45 Z625 45),(R Z5083 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z6434,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7660 u24 24),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3708⟩,⟨⟨Z997,Z5322,Z997,Z997⟩,⟨Z1866,(R (R Z6826 u24 24) u55 55),Z1866,Z1866⟩,Z2670,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4142 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),Z5385,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1918 109),(R Z6889 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2746 56)⟩,⟨⟨(R u1 Z206 1),Z4494,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1278,Z5645,Z1278,Z1278⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z7215 u24 24),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u109 Z3150 109)⟩,⟨⟨Z489,Z4979,Z489,Z489⟩,⟨(R Z1489 u30 30),Z5855,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2272 107),(R Z7533 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3538⟩,⟨⟨(R u80 (R u79 Z809 79) 80),(R Z5125 u78 78),(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6550 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7730 u55 55) u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4166 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z5449,Z1102,Z1102⟩,⟨Z1969,(R Z6961 u92 92),Z1969,Z1969⟩,(R Z2784 u120 120)⟩,⟨⟨(R u8 Z263 8),Z4556,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1310,Z5681,Z1310,Z1310⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z7259 u30 30),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨(R u43 Z528 43),Z5004,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1514,Z6078,Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R Z7597 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨Z908,(R Z5148 u78 78),Z908,Z908⟩,⟨Z1775,Z6714,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z7776 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,Z5483,Z1136,Z1136⟩,⟨Z1989,(R (R Z6999 u92 92) u122 122),Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨(R u79 Z341 79),Z4656,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5723,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨Z2203,(R (R Z7425 u24 24) u30 30),Z2203,Z2203⟩,Z3375⟩,⟨⟨(R Z588 u16 16),Z5040,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1569 u78 78),(R Z6310 u92 92),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2335 45),(R (R Z7646 u24 24) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3654⟩,⟨⟨Z960,(R Z5176 u78 78),Z960,Z960⟩,⟨Z1833,Z6787,Z1833,Z1833⟩,(R u113 Z2614 113),Z3880⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4429,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R (R u23 Z1172 23) u24 24) u55 55),Z5606,(R (R (R u23 Z1172 23) u24 24) u55 55),(R (R (R u23 Z1172 23) u24 24) u55 55)⟩,⟨Z2035,(R (R Z7115 u24 24) u55 55),Z2035,Z2035⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z449 65),(R Z4916 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1411 u92 92),Z5768,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),(R Z7449 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3454⟩,⟨⟨(R u45 Z638 45),(R Z5091 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u79 Z1610 79),(R (R Z6458 u24 24) u30 30),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7668 u24 24),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3715⟩,⟨⟨Z1004,Z5352,Z1004,Z1004⟩,⟨Z1875,(R (R Z6839 u30 30) u92 92),Z1875,Z1875⟩,(R u49 Z2687 49),Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29199 ok29199)
