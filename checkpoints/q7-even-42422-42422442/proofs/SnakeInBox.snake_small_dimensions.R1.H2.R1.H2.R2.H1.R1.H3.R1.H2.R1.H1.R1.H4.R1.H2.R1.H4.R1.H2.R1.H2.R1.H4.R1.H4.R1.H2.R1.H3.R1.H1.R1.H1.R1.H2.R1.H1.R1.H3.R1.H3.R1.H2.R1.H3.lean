import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918841536568459288) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 1008906378532012060) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939109294114947140) (lf 8781442889593360089100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944113)) (node (node (lf 10268778629) (lf 1144021519816441908) (lf 10268778629) (lf 10268778629)) (node (lf 4362477613) (lf 7600959365160463040542) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 1392682) (lf 6510223377) (lf 6510223377)) (lf 16846332141)) (node (node (lf 1187857) (lf 7526983229984559317008) (lf 1187857) (lf 1187857)) (node (lf 1581237) (lf 7379517383576880857140) (lf 1581237) (lf 1581237)) (node (lf 1007691) (lf 8781532981377116962864) (lf 1007691) (lf 1007691)) (lf 3260709)) (node (node (lf 3691241495) (lf 109961363914776) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3424599))) (node (node (node (lf 1597587) (lf 116559171977244) (lf 1597587) (lf 1597587)) (node (lf 1450149) (lf 927851479636181020) (lf 1450149) (lf 1450149)) (node (lf 121510062301325) (lf 130851414065166) (lf 121510062301325) (lf 121510062301325)) (lf 16846315699)) (node (node (lf 10403045515) (lf 1144016570873266234) (lf 10403045515) (lf 10403045515)) (node (lf 133603213615283) (lf 8265096202707324796972) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 1933420) (lf 1744981) (lf 1744981)) (lf 2089185)) (node (node (lf 114908697059465) (lf 7084360451406527102992) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001260109995) (lf 9371846808334429126708) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 127557308317776) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 1261056275853246472) (lf 7822257240352062128152) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6912811079) (lf 6493893499862860808200) (lf 6912811079) (lf 6912811079)) (lf 9076870068535266164902) (lf 3244397))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204834) (lf 109961766567966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920481182758551566) (lf 90169885884436) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023543)) (node (node (lf 81000834017453136196747268) (lf 918844288233209928) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148170917) (lf 116560447045686) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 96768029491236) (lf 729111) (lf 729111)) (lf 3293449)) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 9371864823832450269238) (lf 69823216705567) (lf 69823216705567)) (lf 123709823844560) (lf 3506497)) (node (node (lf 1279038238836817932) (lf 864777994168942620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874249) (lf 127552476479496) (lf 57729796874249) (lf 57729796874249)) (lf 16846282987) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 7379517371482252951582) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523155985) (lf 129752305074196) (lf 44535523155985) (lf 44535523155985)) (lf 206715971502168)) (node (node (lf 43432789811215) (lf 9663905808) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544503480342) (lf 112163608428616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 8560081977201117233194) (lf 6510288969) (lf 6510288969)) (lf 3490073)) (node (node (lf 117108257235077) (lf 954846689523630104) (lf 117108257235077) (lf 117108257235077)) (node (lf 175926223028272) (lf 9371900854828492554298) (lf 175926223028272) (lf 175926223028272)) (lf 1990819) (lf 3457357)) (node (node (lf 855771350710796430) (lf 14227767324) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262142083443769480) (lf 1146892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906480301) (lf 878301992559493136)))) (node (node (node (node (lf 1138821) (lf 107213926793244) (lf 1138821) (lf 1138821)) (node (lf 1324087979878400006) (lf 918836583665713180) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344827939107644646129676) (lf 129751768203276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315529777)) (node (node (lf 13490135177) (lf 900819985864613942) (lf 13490135177) (lf 13490135177)) (node (lf 11879686289) (lf 98967589650476) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 130853293113386) (lf 123709085573321) (lf 123709085573321)) (lf 137455329968348)) (node (node (lf 26939175854089) (lf 6862963493724590800912) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 8707908134668730171440) (lf 1810635) (lf 1810635)) (lf 3211559)) (node (node (lf 12282175639) (lf 123155503644696) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 9371873840927309676616) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3318163))) (node (node (node (lf 2483101701) (lf 139648916504604) (lf 2483101701) (lf 2483101701)) (node (lf 1908901) (lf 927853678659469340) (lf 1908901) (lf 1908901)) (node (lf 130306960629901) (lf 91268994875406) (lf 130306960629901) (lf 130306960629901)) (lf 7852679221)) (node (node (lf 13624500363) (lf 900825483422752832) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 105565196386356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711230484) (lf 127556100358206) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3162371)) (node (node (lf 114910844559501) (lf 6863008529720864587792) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004372998013082) (lf 7084387493895012302902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843421) (lf 130857453863016) (lf 1843421) (lf 1843421)) (lf 3408183)) (node (node (lf 972861642219094152) (lf 7527136356769936703512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503794375) (lf 1114120) (lf 15503794375) (lf 15503794375)) (lf 860233) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 13087719478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 104463537258516) (lf 131405666967695) (lf 131405666967695)) (lf 974903)) (node (node (lf 95117487743109) (lf 954875284275494988) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573461) (lf 109963645616186) (lf 134702322573461) (lf 134702322573461)) (node (lf 1540295949652901910) (lf 104464611000356) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3244301)) (node (node (lf 15944596496403) (lf 9371864802941729341456) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115691372703) (lf 9371954895824997842998) (lf 106115691372703) (lf 106115691372703)) (lf 1925349) (lf 3260741)) (node (node (lf 10478164980977407000588) (lf 954849988058529820) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455614661) (lf 78074720927756) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 17046683683) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 9371765731446508404766) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 1343524) (lf 6510223439) (lf 6510223439)) (lf 8523833403)) (node (node (lf 113809185431691) (lf 864770297587531792) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388723) (lf 113263388508236) (lf 16577388723) (lf 16577388723)) (node (lf 5973286937) (lf 129753781469226) (lf 5973286937) (lf 5973286937)) (lf 3440925)) (node (node (lf 954846693886673028) (lf 6641539518842936737816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369008) (lf 7822320312737077985344) (lf 21475369008) (lf 21475369008)) (lf 7047258149) (lf 3440975)) (node (node (lf 417827) (lf 837768490630152220) (lf 417827) (lf 417827)) (node (lf 5167996939) (lf 129751768203276) (lf 5167996939) (lf 5167996939)) (lf 8523735119) (lf 900827137522073616)))) (node (node (node (node (lf 1138823) (lf 100066497314844) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 1144016568389681180) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 81373390077966) (lf 114912724082829) (lf 114912724082829)) (lf 1657385143260282928)) (node (node (lf 2885787659) (lf 1144014369366392867) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 127555160834096) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884832075838)) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909034) (lf 9371783757939645825076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1663131) (lf 107764085456946) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 12282224791) (lf 6863008534118911098904) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 5239505895649074839560) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463) (lf 3473761))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 1144027563506122780) (lf 15637815433) (lf 15637815433)) (node (lf 8707854109071898132620) (lf 97866064740366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13724904574675183108148)) (node (node (lf 42333143932939) (lf 927847087293972544) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929061901273685835922) (lf 116560312827956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 127556503011396) (lf 134704470204565) (lf 134704470204565)) (lf 3285391)) (node (node (lf 936845489248256140) (lf 7084387473004291375120) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 8781695118660283990078) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 3959660571) (lf 9371810764144247308312) (lf 3959660571) (lf 3959660571)) (node (lf 15503777927) (lf 6125057697579801018376) (lf 15503777927) (lf 15503777927)) (lf 7449976939) (lf 3506545))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 7084360459103108497438) (lf 24741897609229) (lf 24741897609229)) (node (lf 936862535504150670) (lf 130851816718356) (lf 936862535504150670) (lf 936862535504150670)) (lf 17114783975)) (node (node (lf 774698310208405636) (lf 1008922877850550356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 123157785346106) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 130852890460196) (lf 2023623) (lf 2023623)) (lf 3408145)) (node (node (lf 46732801155093) (lf 10200776728) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833759) (lf 7822284280641524072506) (lf 140200551833759) (lf 140200551833759)) (lf 1925351) (lf 3408201)) (node (node (lf 1288063580369010710) (lf 900814488306286620) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 119311039013061) (lf 78074720927756) (lf 119311039013061) (lf 119311039013061)) (lf 7315693645) (lf 3408255))) (node (node (node (lf 9731907719) (lf 819754092724666420) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 7600896314765679738910) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 127554355527716) (lf 5436448841) (lf 5436448841)) (lf 2056427)) (node (node (lf 113810124955787) (lf 1008885487810871312) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 116562057658446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 8560090987698906873904) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 7822338327135587500096) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3375445)) (node (node (lf 1466531) (lf 927840484519739420) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 90169349013516) (lf 15772262603) (lf 15772262603)) (lf 139654017663206) (lf 1144021517400522768)))) (node (node (node (node (lf 1204363) (lf 105564055535644) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 954868679756480540) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 104463134605326) (lf 121510062301381) (lf 121510062301381)) (lf 8255332403)) (node (node (lf 9597722763) (lf 918841538850160698) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 123156845821996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 941365585509941392) (lf 1556542) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783983)) (node (node (lf 10035389090457605750796) (lf 116557896908816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015911276715) (lf 7822284277342989189172) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 127556100358206) (lf 6510321749) (lf 6510321749)) (lf 3391789)) (node (node (lf 10330573011789929414664) (lf 8264961083723387158552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 7231754255613330292744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911047) (lf 3162467))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 98966650126366) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 8781505941087655018510) (lf 61028331806735) (lf 61028331806735)) (lf 16443547829)) (node (node (lf 42333143965709) (lf 1008911880586788928) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 105565330604086) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070629994644) (lf 129757942218856) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3514795)) (node (node (lf 3422724115) (lf 9371783738148436525072) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556802128) (lf 8781713142954398154832) (lf 193520556802128) (lf 193520556802128)) (lf 3375425)) (node (node (lf 12550660251) (lf 9371864807339775852568) (lf 12550660251) (lf 12550660251)) (node (lf 57729259986953) (lf 96766150443016) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 3375481))) (node (node (node (lf 10134610055) (lf 13423370312) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 7822230222052832739358) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 97866467393556) (lf 1712209) (lf 1712209)) (lf 1693418338862825560)) (node (node (lf 918828891447050372) (lf 83572547584016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437260579116744491030) (lf 113262583201856) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288981) (lf 96768163708966) (lf 6510288981) (lf 6510288981)) (lf 3375385)) (node (node (lf 99516071190675) (lf 864774695634042904) (lf 99516071190675) (lf 99516071190675)) (node (lf 1144019871287689374) (lf 9371846811632964010042) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1990891) (lf 3342667)) (node (node (lf 87421510402190) (lf 12885426204) (lf 87421510402190) (lf 87421510402190)) (node (lf 8560262142083443769540) (lf 81373255860236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093) (lf 3539327))) (node (node (node (lf 13490004103) (lf 900827139937992756) (lf 13490004103) (lf 13490004103)) (node (lf 1062944631225090188) (lf 7600923336363444011038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448785) (lf 104464745218086) (lf 5436448785) (lf 5436448785)) (lf 16846315707)) (node (node (lf 927820697673220230) (lf 6715326490739862650896) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282405017) (lf 139652204838996) (lf 12282405017) (lf 12282405017)) (node (lf 1008925627771322520) (lf 129754184122416) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3490079)) (node (node (lf 3691192343) (lf 98966247473176) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 3490133)) (node (node (lf 10773348923200854310916) (lf 900819985864507420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 91268860657676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976937) (lf 878304192119652376))))) (node (node (node (node (node (lf 90119) (lf 1008913529116033048) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 1144014369366392860) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344237589254090412032012) (lf 104463000387596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449747505)) (node (node (lf 10268844169) (lf 864791194952532022) (lf 10268844169) (lf 10268844169)) (node (lf 3288702993) (lf 9371846796239801221150) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 104465013653546) (lf 114912858317001) (lf 114912858317001)) (lf 2007277)) (node (node (lf 9346855575561) (lf 7600770206279531741200) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482905) (lf 7527091336166825705524) (lf 1482905) (lf 1482905)) (node (lf 614427) (lf 8560226095687728234544) (lf 614427) (lf 614427)) (lf 3309861)) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 116561319460892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 954873077803057180) (lf 11879620745) (lf 11879620745)) (node (lf 130306155323533) (lf 6125057700878335901710) (lf 130306155323533) (lf 130306155323533)) (lf 1126035163149394098)) (node (node (lf 11476787339) (lf 1144021520219095098) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 9371954890327439704108) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1949806) (lf 64327135043605) (lf 64327135043605)) (lf 2089153)) (node (node (lf 114910844559503) (lf 7379508356586416799760) (lf 114910844559503) (lf 114910844559503)) (node (lf 855786745484361882) (lf 9371864822732938641460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 129756331606096) (lf 6241755165) (lf 6241755165)) (lf 3506485)) (node (node (lf 10268893333) (lf 8264979098121896673304) (lf 10268893333) (lf 10268893333)) (node (lf 4899528711) (lf 78074452492296) (lf 4899528711) (lf 4899528711)) (lf 1908841) (lf 3342701))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 112160789856286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920481182758518798) (lf 91269397528596) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 974963)) (node (node (lf 95117487743115) (lf 954873085252239432) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170901) (lf 123157516910646) (lf 12148170901) (lf 12148170901)) (node (lf 974919) (lf 7231916400593078714404) (lf 974919) (lf 974919)) (lf 3326217)) (node (node (lf 12013756563) (lf 9371810759746200797200) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 9371873831031705026614) (lf 69823216672799) (lf 69823216672799)) (lf 876647) (lf 3522881)) (node (node (lf 10478164980977407000588) (lf 900806791724777500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 130851011411976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943819) (lf 3506553))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 7527091324072197799966) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 134150351650836) (lf 53331750412361) (lf 53331750412361)) (lf 2056315)) (node (node (lf 9961376916589078724614) (lf 810727101253779472) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819292339) (lf 116561655005256) (lf 12819292339) (lf 12819292339)) (node (lf 794713) (lf 104465013653546) (lf 794713) (lf 794713)) (lf 3522841)) (node (node (lf 117110136316053) (lf 1008889885857382424) (lf 117110136316053) (lf 117110136316053)) (node (lf 21475369022) (lf 9371954898024021098554) (lf 21475369022) (lf 21475369022)) (lf 8929278100447367282850) (lf 3490125)) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 104463000387596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1067481769849749676) (lf 878304191582781456)))) (node (node (node (node (lf 1204357) (lf 1335324) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140578) (lf 927843783054671900) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827939109294114897932) (lf 130851279847436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7047094321)) (node (node (lf 7379382255801213173892) (lf 900827140072210486) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858284177) (lf 1441840) (lf 114912858284177) (lf 114912858284177)) (lf 2089087)) (node (node (lf 44531361898505) (lf 98965710602256) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638576115755) (lf 7379535397975390371892) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 8781695110963702595632) (lf 2056413) (lf 2056413)) (lf 3227943)) (node (node (lf 10671546515) (lf 139648178307096) (lf 10671546515) (lf 10671546515)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (lf 7047274567) (lf 3375457))) (node (node (node (lf 4630585349) (lf 139651063988252) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 1008918473160097820) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132676) (lf 96766553096206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564565)) (node (node (lf 1155085) (lf 900827140743299136) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 109963242962996) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134704738771093) (lf 129755123646526) (lf 134704738771093) (lf 134704738771093)) (lf 3227907)) (node (node (lf 792713258540826760) (lf 7084369458605781860368) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1126002723126591642) (lf 7379535399074901999670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 134155988795496) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 1269787) (lf 7600923333064909127704) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 104462731952136) (lf 13490512007) (lf 13490512007)) (lf 15638257865) (lf 3441009))) (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 139648580960286) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 114359142055956) (lf 113813078204559) (lf 113813078204559)) (lf 8523800631)) (node (node (lf 112709673787525) (lf 1008918479804039244) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056213) (lf 112162668904506) (lf 12148056213) (lf 12148056213)) (node (lf 1777863) (lf 114360215797796) (lf 1777863) (lf 1777863)) (lf 3162383)) (node (node (lf 15944596496389) (lf 9371873810140984098832) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911309471) (lf 7379562422871689527354) (lf 105015911309471) (lf 105015911309471)) (lf 1990885) (lf 3293509)) (node (node (lf 1279072873654419468) (lf 1008893184392282140) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147973) (lf 6051171644292049518604) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 17046986878) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 7084387480700872769566) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 104464611000356) (lf 53331750412305) (lf 53331750412305)) (lf 8255266875)) (node (node (lf 87420906365063) (lf 900799095143366672) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577454263) (lf 116561923440716) (lf 16577454263) (lf 16577454263)) (node (lf 729113) (lf 130853293113386) (lf 729113) (lf 729113)) (lf 3473693)) (node (node (lf 954862087250813074) (lf 6715326495137909162008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581247) (lf 8265042170506912530496) (lf 1581247) (lf 1581247)) (lf 7315693637) (lf 3457359)) (node (node (lf 1351843) (lf 864790088797028380) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 130851279847436) (lf 5302214667) (lf 5302214667)) (lf 140203773485263) (lf 918841536031588368)))) (node (node (node (node (lf 1204359) (lf 107214597963804) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 900825483422728220) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 90169483231246) (lf 130305886871749) (lf 130305886871749)) (lf 1657385142991847472)) (node (node (lf 5033271307) (lf 1144021519950659638) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 112161729380396) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085556881) (lf 129754184122416) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563640382)) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 7379562419573154644020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056347) (lf 114361155321906) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 12282159239) (lf 7084369463003828371480) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 76974940848136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3490145))) (node (node (node (lf 4630683653) (lf 954849988058570782) (lf 4630683653) (lf 4630683653)) (node (lf 1908873) (lf 1008922871206674460) (lf 1908873) (lf 1908873)) (node (lf 8707854107422429315212) (lf 107761669537806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662549)) (node (node (lf 42334217674763) (lf 954868679756480547) (lf 42334217674763) (lf 42334217674763)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716100) (lf 129755526299716) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3293443)) (node (node (lf 936845489248256136) (lf 7379535378184181071888) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35738356244511) (lf 7527136373262611120182) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323098192) (lf 8560226106682844512324) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391803)) (node (node (lf 3959676955) (lf 7527172385566955733016) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 90169080578056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763) (lf 3178869))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 7379508364282998194206) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416656526) (lf 90169885884436) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114783927)) (node (node (lf 918813498284261508) (lf 1144030866671910996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098977826827436180) (lf 139650460008506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 134151425392676) (lf 1630359) (lf 1630359)) (lf 3457297)) (node (node (lf 29139004465157) (lf 810731499300290584) (lf 29139004465157) (lf 29139004465157)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (lf 1990887) (lf 3424585)) (node (node (lf 1288063580369010702) (lf 12080021532) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128107132035269) (lf 7674485122781442850828) (lf 128107132035269) (lf 128107132035269)) (lf 7315693613) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 878301994975412276) (lf 110510650499207) (lf 110510650499207)) (node (lf 792728653582860428) (lf 9371783745845017919518) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388905489) (lf 129753378816036) (lf 44535388905489) (lf 44535388905489)) (lf 2056379)) (node (node (lf 113810124955783) (lf 1143993478645252112) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 123159127523406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 107763951239216) (lf 15101272265) (lf 15101272265)) (lf 3408159)) (node (node (lf 1677910035) (lf 9371657641756916432920) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (lf 15906709733) (lf 3391829)) (node (node (lf 1351717) (lf 1144013269854748700) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 7231862344203410636812) (lf 13758980235) (lf 13758980235)) (lf 131407344877774) (lf 107212584484888)))) (node (node (node (node (lf 1335435) (lf 107215269134364) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 1008911876090232860) (lf 1450151) (lf 1450151)) (node (lf 130306155323589) (lf 107761669537806) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691)) (node (node (lf 10403029131) (lf 927843788759089210) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 139649520484396) (lf 102816619602099) (lf 102816619602099)) (node (lf 1008921229322190992) (lf 1605700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783935)) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911211163) (lf 8265006135112823734324) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741)) (lf 3162419)) (node (node (lf 1261056275853262868) (lf 9371765728147973521432) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8412670172895966150788) (lf 78074452492296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3195235))) (node (node (node (lf 13221568645) (lf 878301994438541356) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 100066161770526) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556239) (lf 8781532962685419290638) (lf 61028197556239) (lf 61028197556239)) (lf 16443416757)) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 130857453863016) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3547567)) (node (node (lf 10134659219) (lf 7379562399781945344016) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 9371810780636921724982) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556769360) (lf 8781713156148537688168) (lf 193520556769360) (lf 193520556769360)) (lf 3408193)) (node (node (lf 12550627475) (lf 8265096191712208519192) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874309) (lf 8781442887394336833544) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 3408249))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 9371756724247253647390) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 104463537258516) (lf 44535523156041) (lf 44535523156041)) (lf 206716105818216)) (node (node (lf 918828891648401540) (lf 6715299469142098378768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512784544503578662) (lf 116561118134336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385289) (lf 107763280150566) (lf 5973385289) (lf 5973385289)) (lf 3408153)) (node (node (lf 117108257235091) (lf 900803493189877784) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287656606) (lf 7600977394952135344186) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1925315) (lf 3375437)) (node (node (lf 104464276209814) (lf 13422362652) (lf 104464276209814) (lf 104464276209814)) (node (lf 7969930299079227113608) (lf 90169349013516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061) (lf 878285499884830736))) (node (node (node (lf 84122371432581) (lf 918841538447507508) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693858444) (lf 7822284265248361283614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223433) (lf 114360350015526) (lf 6510223433) (lf 6510223433)) (lf 16846250171)) (node (node (lf 927828394321764490) (lf 6862900443329807499280) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1581239) (lf 139653010145376) (lf 1581239) (lf 1581239)) (node (lf 761931) (lf 130853695766576) (lf 761931) (lf 761931)) (lf 3522847)) (node (node (lf 2080563219) (lf 100065759117336) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 3539285)) (node (node (lf 88255274414894044026257412) (lf 918834384642424860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 93467883945996) (lf 1679437) (lf 1679437)) (lf 7449976913) (lf 864780748853870616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517937393688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 864793387331960860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827885064449117683724) (lf 107761535320076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726417)) (node (node (lf 110511187435657) (lf 878307492667850806) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362477585) (lf 9371873817837565493278) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 114360618450986) (lf 123709085573325) (lf 123709085573325)) (lf 2007261)) (node (node (lf 26939175854093) (lf 9371657637358869921808) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581209) (lf 8264961099116549947444) (lf 1581209) (lf 1581209)) (node (lf 1007643) (lf 8707800048277673082928) (lf 1007643) (lf 1007643)) (lf 3326245)) (node (node (lf 10671562903) (lf 113259898847256) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115943859833552900) (lf 9371864833728054919240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3359067))) (node (node (node (lf 872488965) (lf 123156241842204) (lf 872488965) (lf 872488965)) (node (lf 15637815461) (lf 1008916274136809500) (lf 15637815461) (lf 15637815461)) (node (lf 130306960629957) (lf 7231862345302922264590) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 13624270987) (lf 900825483422728227) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 100067638165556) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262711230532) (lf 1998964) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1843393)) (node (node (lf 97316510998665) (lf 7600869285471334072336) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004372998078634) (lf 8265096207105371308084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 130855843250256) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 10268876937) (lf 9371783742546483036184) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 8781289765007005958152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 860263) (lf 3285391))) (node (node (node (lf 13221666949) (lf 12214255651) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 113260301500446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920480632667160590) (lf 93468420816916) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1040503)) (node (node (lf 112709673787531) (lf 1008916280780783688) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154611) (lf 139650191573046) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 8781442902787499622436) (lf 581655) (lf 581655)) (lf 3178765)) (node (node (lf 801725406134829203) (lf 9371846788543219826704) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11732696719070832541726) (lf 8265096208204882935862) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 106994141370981130044981282) (lf 3547567)) (node (node (lf 1279072873654468628) (lf 918821190502694940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135164195684672269221896) (lf 8781505937789120135176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943787) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (node (lf 130304007577771) (lf 7600878300367170224158) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 91270471270436) (lf 5436465225) (lf 5436465225)) (lf 8523833459)) (node (node (lf 9961593089371192508422) (lf 819734300642738192) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388647) (lf 123158724870216) (lf 12282388647) (lf 12282388647)) (node (lf 6510288921) (lf 114360618450986) (lf 6510288921) (lf 6510288921)) (lf 3375389)) (node (node (lf 117110136283269) (lf 1143997876691763224) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028272) (lf 7527172407557188288576) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3359055)) (node (node (lf 319523) (lf 17046683676) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 864780748316999696)))) (node (node (node (node (lf 1335429) (lf 1597468) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 954865381221548060) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724082885) (lf 134149814779916) (lf 114912724082885) (lf 114912724082885)) (lf 1657385143260479568)) (node (node (lf 1138699) (lf 918841538581725238) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 102266124582956) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573265) (lf 104465416306736) (lf 123709085573265) (lf 123709085573265)) (lf 1720444884832141422)) (node (node (lf 44533509398543) (lf 100065222246416) (lf 44533509398543) (lf 44533509398543)) (node (lf 67623924949035) (lf 7600896326860307644468) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810587) (lf 8781713125362212110384) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 12282159251) (lf 7084360455804573614104) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 9371900862525073948744) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3408225))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (node (lf 1450121) (lf 1144026463994478620) (lf 1450121) (lf 1450121)) (node (lf 8117504253868195217548) (lf 7674638246268285353998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852564533)) (node (node (lf 15944059559947) (lf 918839888039215168) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 130854635290686) (lf 134705007206597) (lf 134705007206597)) (lf 3252619)) (node (node (lf 936828446616682632) (lf 7527091316375616405520) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227823600260169882) (lf 7527109351664846848054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 130857722298476) (lf 1810645) (lf 1810645)) (lf 3506487)) (node (node (lf 2080612379) (lf 7822284261949826400280) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 114358336749576) (lf 15503843527) (lf 15503843527)) (lf 15638241481) (lf 3457393))) (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 6715425577628246376478) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717199) (lf 127553281785876) (lf 131405532717199) (lf 131405532717199)) (lf 17114783987)) (node (node (lf 112711552868493) (lf 1144026468625399884) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154597) (lf 113262180548666) (lf 16443154597) (lf 16443154597)) (node (lf 2023641) (lf 127554355527716) (lf 2023641) (lf 2023641)) (lf 3293455)) (node (node (lf 29139004497941) (lf 9371954874934276915216) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866551) (lf 7527136375461634375738) (lf 140200551866551) (lf 140200551866551)) (lf 1876163) (lf 3342661)) (node (node (lf 1302559) (lf 11543085084) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 6124958620587021942796) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 3359103))) (node (node (node (lf 9740205143286557491204) (lf 17047249022) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 7379535385880762466334) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 107763145932836) (lf 5436465169) (lf 5436465169)) (lf 2089211)) (node (node (lf 113809185431687) (lf 918813493921284112) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282290327) (lf 123158993305676) (lf 12282290327) (lf 12282290327)) (node (lf 15101272277) (lf 134151828045866) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 954862087049461892) (lf 6862900447727854010392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581233) (lf 9371846814931498893376) (lf 1581233) (lf 1581233)) (lf 7315693605) (lf 3490127)) (node (node (lf 1368227) (lf 900818886352863260) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 134149814779916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452495) (lf 1008913528579162128)))) (node (node (node (node (lf 1335431) (lf 102265520603164) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 918839882200645660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 96766553096206) (lf 112713566560397) (lf 112713566560397)) (lf 1657384043480219696)) (node (node (lf 2885804043) (lf 864793393975787578) (lf 2885804043) (lf 2885804043)) (node (lf 63225610018867) (lf 113261241024556) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085524113) (lf 130853695766576) (lf 123709085524113) (lf 123709085524113)) (lf 14093884496544902529086)) (node (node (lf 44533509398537) (lf 112159850332176) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 7527136372163099492404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 137453719077018) (lf 134152364916786) (lf 137453719077018) (lf 137453719077018)) (lf 3244331)) (node (node (lf 1253401) (lf 7527091320773662916632) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 6051162634893771505672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 3514795))) (node (node (node (lf 4630814725) (lf 954849988058832926) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881714614408) (lf 1144037459110920220) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8707854109071898083468) (lf 127552879132686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662517)) (node (node (lf 15944059559941) (lf 954868679756505152) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679573102740) (lf 127557308317776) (lf 990910679573102740) (lf 990910679573102740)) (lf 3326211)) (node (node (lf 936845489248239752) (lf 7527109330774125920272) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823350956091) (lf 7600923349557583544374) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401323098192) (lf 8707908152260916215888) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244351)) (node (node (lf 10671579283) (lf 8265042148516679974936) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 7231862342004387381256) (lf 1646665) (lf 1646665)) (lf 8255299691) (lf 3195253))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 7527082316872943042590) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071971074416623758) (lf 93468420816916) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 1144037463741677664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 8781532974780047196196) (lf 2023575) (lf 2023575)) (lf 3522833)) (node (node (lf 46732801187861) (lf 819738698689249304) (lf 46732801187861) (lf 46732801187861)) (node (lf 1144019871287689398) (lf 9371810782835944980538) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1892547) (lf 3457353)) (node (node (lf 1288063580368977934) (lf 12214255644) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 114912455598217) (lf 8781289767206029213708) (lf 114912455598217) (lf 114912455598217)) (lf 7315497005) (lf 3473791))) (node (node (node (lf 10268778631) (lf 878304193998700596) (lf 10268778631) (lf 10268778631)) (node (lf 1062946280693907620) (lf 7379562407478526738462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223437) (lf 130852890460196) (lf 6510223437) (lf 6510223437)) (lf 17114816755)) (node (node (lf 711647915559436422) (lf 86871082516496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953510069) (lf 139651802185806) (lf 12953510069) (lf 12953510069)) (node (lf 15101272217) (lf 114361021104176) (lf 15101272217) (lf 15101272217)) (lf 3440927)) (node (node (lf 2080579607) (lf 94568200896536) (lf 2080579607) (lf 2080579607)) (node (lf 1614019) (lf 9371864829330008408128) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 3424597)) (node (node (lf 10773132750418740527108) (lf 837769590141796380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772278987) (lf 8560027917512914272268) (lf 15772278987) (lf 15772278987)) (lf 139654017663182) (lf 13087473688)))) (node (node (node (node (lf 1597579) (lf 109964249595932) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 1144019866924613660) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 114358739402766) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515)) (node (node (lf 11476770955) (lf 954870335869190202) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 7527109346167288709164) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322158224) (lf 1704016) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114718399)) (node (node (lf 97316511015053) (lf 139647641436176) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001528610987) (lf 9371810779537410097204) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693)) (lf 3195187)) (node (node (lf 10330573011789929414664) (lf 7379535382582227583000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 6051171642093026263048) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1008913530458210348) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 102265185058846) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920481182758551622) (lf 8560226076996030562318) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 1144019869408149568) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 112162400469046) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 729159) (lf 130857722298476) (lf 729159) (lf 729159)) (lf 3178761)) (node (node (lf 10403094675) (lf 7527136352371890192400) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 7527172402059630149686) (lf 34638576148511) (lf 34638576148511)) (lf 15101305041) (lf 3440961)) (node (node (lf 12550627467) (lf 10603446300) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3424633))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 114359142055956) (lf 53331750412365) (lf 53331750412365)) (lf 206716105818200)) (node (node (lf 1171471) (lf 9371630615761105649680) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 123158187999296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729173) (lf 8781587019075087368230) (lf 729173) (lf 729173)) (lf 3424537)) (node (node (lf 117110136283283) (lf 918817891967795224) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 9371873833230728282170) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3391821)) (node (node (lf 104464276209806) (lf 13690830876) (lf 104464276209806) (lf 104464276209806)) (node (lf 8560226109437932765320) (lf 93467883945996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941) (lf 107212047613968))) (node (node (node (lf 9731907717) (lf 1008913530995081268) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 130853024677926) (lf 53331750363153) (lf 53331750363153)) (lf 2056437)) (node (node (lf 927828394321764486) (lf 7084261372214724771856) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953510041) (lf 6863008549512073887796) (lf 12953510041) (lf 12953510041)) (node (lf 1007709) (lf 134152230699056) (lf 1007709) (lf 1007709)) (lf 3178789)) (node (node (lf 3691175955) (lf 102264782405656) (lf 3691175955) (lf 3691175955)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 3359063)) (node (node (lf 12148121765) (lf 927841584031383580) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 96766418878476) (lf 42336231399437) (lf 42336231399437)) (lf 7449976881) (lf 878307490654584856))))) (node (node (node (node (node (lf 1106053) (lf 107212987154460) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 900822184887795740) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 127552744914956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315726385)) (node (node (lf 13490069641) (lf 900819985864507427) (lf 13490069641) (lf 13490069641)) (node (lf 12953460909) (lf 8265096195010743402526) (lf 12953460909) (lf 12953460909)) (node (lf 114912858316945) (lf 129753781469226) (lf 114912858316945) (lf 114912858316945)) (lf 1941725)) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 105565331554456) (lf 9371765743541136310324) (lf 105565331554456) (lf 105565331554456)) (node (lf 1558312547454107674) (lf 8781587024572645507120) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3162407)) (node (node (lf 10268893319) (lf 116558433779736) (lf 10268893319) (lf 10268893319)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (lf 9003074085041038983332) (lf 3391835))) (node (node (node (lf 1409359877) (lf 123158389325852) (lf 1409359877) (lf 1409359877)) (node (lf 1351817) (lf 1144024264971190300) (lf 1351817) (lf 1351817)) (node (lf 130305886822541) (lf 8781388847497343172622) (lf 130305886822541) (lf 130305886822541)) (lf 7852679253)) (node (node (lf 11476885643) (lf 900825489529700416) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 102266661453876) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544200349672429617172) (lf 114361960628286) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 17047486656)) (node (node (lf 114908697043081) (lf 9371756716550672252944) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004372998078618) (lf 9371954894725486215220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 129757942218856) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 14563877013) (lf 7379562404179991855128) (lf 14563877013) (lf 14563877013)) (node (lf 13893181639) (lf 96766150443016) (lf 13893181639) (lf 13893181639)) (lf 860261) (lf 3375473))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 116558836432926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 1212436) (lf 114912858300559) (lf 114912858300559)) (lf 974951)) (node (node (lf 112711552835723) (lf 1144024269602144328) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 105565599039546) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 97867541135396) (lf 974871) (lf 974871)) (lf 3195149)) (node (node (lf 1220629) (lf 8265060158517142978576) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 9371900852629469298742) (lf 106115691405471) (lf 106115691405471)) (lf 1892581) (lf 3195205)) (node (node (lf 1279072873654468620) (lf 927828389891653660) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 8560226073697495678984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250155) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 15033983072) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119232770189) (lf 7822239229252087496734) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 96768029491236) (lf 44535523123217) (lf 44535523123217)) (lf 8523833451)) (node (node (lf 87420906365067) (lf 837748699420655632) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388631) (lf 139651399532616) (lf 12282388631) (lf 12282388631)) (node (lf 729161) (lf 127554758180906) (lf 729161) (lf 729161)) (lf 3391773)) (node (node (lf 810731505810817156) (lf 86871619387416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 7600959383852160712768) (lf 175926223028272) (lf 175926223028272)) (lf 7047258181) (lf 3408207)) (node (node (lf 352291) (lf 819754091852234780) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 114358605185036) (lf 5302231115) (lf 5302231115)) (lf 8523735147) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 107214463729692) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 1008908577555300380) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323595) (lf 8560226075896518934540) (lf 130306155323595) (lf 130306155323595)) (lf 1657385143260479536)) (node (node (lf 1006739467) (lf 1008913531129298998) (lf 1006739467) (lf 1006739467)) (node (lf 105564995944592) (lf 105564659515436) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 107763951239216) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884832141374)) (node (node (lf 26939175837705) (lf 102264245534736) (lf 26939175837705) (lf 26939175837705)) (node (lf 11584834533905444192282) (lf 8264979113515059462196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056395) (lf 104465550524466) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 10671546503) (lf 9371756720948718764056) (lf 10671546503) (lf 10671546503)) (node (lf 125908377247941) (lf 9371954912317672259668) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3440993))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 1908913) (lf 1008919572671741980) (lf 1908913) (lf 1908913)) (node (lf 8707800064226900869260) (lf 8560081961807954444302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852433461)) (node (node (lf 24740957888523) (lf 918841539252813888) (lf 24740957888523) (lf 24740957888523)) (node (lf 8929061900174174208146) (lf 113261777895476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510330671253) (lf 114362363281476) (lf 121510330671253) (lf 121510330671253)) (lf 3260675)) (node (node (lf 7674638247921714299016) (lf 9371765723749927010320) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 8781532989073698357310) (lf 1810637) (lf 1810637)) (lf 3522871)) (node (node (lf 1946378251) (lf 8265006119719660945432) (lf 1946378251) (lf 1946378251)) (node (lf 13893165191) (lf 130851011411976) (lf 13893165191) (lf 13893165191)) (lf 128108541542600) (lf 3482023))) (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 6862999530218191224862) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071971074416656582) (lf 129752305074196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577880247)) (node (node (lf 112711552835717) (lf 1008919579315667022) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443154581) (lf 116560715481146) (lf 16443154581) (lf 16443154581)) (node (lf 1777815) (lf 129753378816036) (lf 1777815) (lf 1777815)) (lf 3375377)) (node (node (lf 46731190542357) (lf 711652306021744664) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551866527) (lf 7600923351756606799930) (lf 140200551866527) (lf 140200551866527)) (lf 1876131) (lf 3162439)) (node (node (lf 1288046537603203086) (lf 837764092583575580) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 114912455614601) (lf 6493893502061884063756) (lf 114912455614601) (lf 114912455614601)) (lf 7315742765) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 819754091852234787) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577741) (lf 7527109338470707314718) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 114360215797796) (lf 53331750395977) (lf 53331750395977)) (lf 2056435)) (node (node (lf 113810124972175) (lf 927820693310242832) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 139651667968076) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 8781587021274110623786) (lf 14564368585) (lf 14564368585)) (lf 3522845)) (node (node (lf 954862087250813060) (lf 7084261376612771282968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 565315) (lf 7600977398250670227520) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3539279)) (node (node (lf 1400995) (lf 918833285130780700) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 6125057699778824273932) (lf 13893214411) (lf 13893214411)) (lf 1144045712696983758) (lf 1144003925214478352)))) (node (node (node (node (lf 1597575) (lf 107214866432028) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 927847081589604380) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871693) (lf 1163278) (lf 130305886871693) (lf 130305886871693)) (lf 7852679219)) (node (node (lf 5033517067) (lf 900827140340645946) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 116559775957036) (lf 63225878470707) (lf 63225878470707)) (node (lf 1008921229322191048) (lf 1458226) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816703)) (node (node (lf 10035389073414974177288) (lf 113259361976336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124557991190806554) (lf 7600923348458071916596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 8781587025672157134898) (lf 1810525) (lf 1810525)) (lf 3326251)) (node (node (lf 1261021641035644936) (lf 7822239225953552613400) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577847527) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1144001175226703902) (lf 9463472261) (lf 9463472261)) (node (lf 10994520700901422022666) (lf 94568603549726) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1695823) (lf 134149948997646) (lf 1695823) (lf 1695823)) (lf 16443547861)) (node (node (lf 24740957921293) (lf 954870336271843392) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 102266795671606) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716052) (lf 129756331606096) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3350935)) (node (node (lf 1204243) (lf 7600896307069098344464) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556802136) (lf 8781695128555888640080) (lf 193520556802136) (lf 193520556802136)) (lf 3350935)) (node (node (lf 10671579275) (lf 9371846792941266337816) (lf 10671579275) (lf 10671579275)) (node (lf 40136939708425) (lf 8781388844198808289288) (lf 40136939708425) (lf 40136939708425)) (lf 7181262891) (lf 3252619))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 7600869293167915466782) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 96766955749396) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1144050111280365750)) (node (node (lf 918828891648401546) (lf 684626310076760080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307680295) (lf 112163071557696) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254427353238) (lf 8781587017975575740452) (lf 135254427353238) (lf 135254427353238)) (lf 3277077)) (node (node (lf 83418980840616371454885892) (lf 837753097467166744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9371810785588751548574) (lf 7600959380553625829434) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1892515) (lf 3490121)) (node (node (lf 105014032031887) (lf 12482723868) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906181) (lf 81373255860236) (lf 128107668906181) (lf 128107668906181)) (lf 13429720636300764741676) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 878307492533633076) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907596) (lf 7527136360068471586846) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395921) (lf 1359910) (lf 53331750395921) (lf 53331750395921)) (lf 17114816699)) (node (node (lf 7600770206283894702214) (lf 6641539514444890226704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499317) (lf 123159530176596) (lf 1499317) (lf 1499317)) (node (lf 14564270233) (lf 127555160834096) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 1677910023) (lf 7822194189957278826520) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 3473749)) (node (node (lf 10773348927599370608674) (lf 864791188308672540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13893197963) (lf 8781388846397831544844) (lf 13893197963) (lf 13893197963)) (lf 139654017630414) (lf 878301993096364056)))) (node (node (node (node (lf 1335443) (lf 112163272884252) (lf 1335443) (lf 1335443)) (node (lf 1908903) (lf 918844280247222300) (lf 1908903) (lf 1908903)) (node (lf 130306960662733) (lf 127552879132686) (lf 130306960662733) (lf 130306960662733)) (lf 16577880243)) (node (node (lf 13624254603) (lf 1008913531397734458) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 7822257251347178405932) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229187940496) (lf 1900648) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1148555360443678910)) (node (node (lf 114908697059469) (lf 6862999522521609830416) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816351084699) (lf 7600959377255090946100) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 130855037943876) (lf 6241820749) (lf 6241820749)) (lf 3277107)) (node (node (lf 1261056275853262856) (lf 7527109335172172431384) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5302198343) (lf 6124958618387998687240) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 3342691))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 105563719991326) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12322785372643846045710) (lf 8781695092272004923406) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1103514964915290292)) (node (node (lf 80999653353768227677749252) (lf 1144021520621748288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461703188) (lf 113261912113206) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 974937) (lf 93469494558756) (lf 974937) (lf 974937)) (lf 3211529)) (node (node (lf 12013707411) (lf 7600923328666862616592) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 9371846809433940754486) (lf 69823216705591) (lf 69823216705591)) (lf 15101272273) (lf 3473729)) (node (node (lf 837756402512576650) (lf 819741997224149020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259970569) (lf 114358336749576) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 3449251))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 11068532859376786243596) (lf 7084369466302363254814) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465229) (lf 127553281785876) (lf 5436465229) (lf 5436465229)) (lf 206716105719896)) (node (node (lf 17043571204107) (lf 711647907975233552) (lf 17043571204107) (lf 17043571204107)) (node (lf 11437512780695877238806) (lf 139650862661696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385241) (lf 96768432144426) (lf 5973385241) (lf 5973385241)) (lf 3473689)) (node (node (lf 99516071190661) (lf 927825091356753944) (lf 99516071190661) (lf 99516071190661)) (node (lf 175926223028272) (lf 8265096210403906191418) (lf 175926223028272) (lf 175926223028272)) (lf 1990851) (lf 3440973)) (node (node (lf 104464276177038) (lf 13825064988) (lf 104464276177038) (lf 104464276177038)) (node (lf 8560262138234951729288) (lf 96766418878476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676909) (lf 13087408144))) (node (node (node (lf 110510650499205) (lf 1144013269854748707) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416605713) (lf 9371810767442782191646) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436416017) (lf 96768432144426) (lf 5436416017) (lf 5436416017)) (lf 2056429)) (node (node (lf 927828394254614662) (lf 7379409277394614468624) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499289) (lf 7084369478396991160372) (lf 1499289) (lf 1499289)) (node (lf 761883) (lf 8707746005082144538672) (lf 761883) (lf 761883)) (lf 3227941)) (node (node (lf 2080563207) (lf 105563317338136) (lf 2080563207) (lf 2080563207)) (node (lf 55530505183301) (lf 9371900858127027437632) (lf 55530505183301) (lf 55530505183301)) (lf 15906676901) (lf 3408215)) (node (node (lf 11611185285) (lf 954863182198259740) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 7674638245168773726220) (lf 59928551661581) (lf 59928551661581)) (lf 7449944145) (lf 900827138058944536))))))
set_option maxRecDepth 524288 in
private def p26522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd046b74ebf89d63afa6c0c52301721b746c081c29dab12a4769ceb10cb93b460b2815d00453b3e0c881b903c13b360d88e7e9d9714b43444ec98172070a763c3ef0a293b1628884329d8718cc2b14e0589c635443178e049d8314143474ebf833637b432e4ebd82aa148431787749d773a0432c4d6f9ade074275cc50b0a1a0c9a75bc5a90c253ad632283351c353ace37c81d09bf737ec1b24e4f81ba393a71bc50d1c6d3ac66c387ba80df01ec03780229d5f18bc32e47298e521cce3e5873281ab00dc06a47278f9e1c9a756ce290f713aae1cf877d8f9e1df42644ea98c9a19442b14ea79c5e0d9a710c5051c413a9627884b69d47189432e4ea18c02197a3a1c7450e853a7e3ea876b8f5e1daa6a5cd4b0a06071a74ec069033d3a6e0a7819a9d3319246ae4e9789c63a5628e85369d271924334833f0d1e3a4671585369d1f0cc41b14d6b852635aa746c34f1abd3a2e0b184b69d13139c743c5a90cbd14ce270847b0a653a160778d7a9d07350c0114e8189860f1a73fc14d038939a67348d4c9cfb0d1c6af4e7b8f9e1f347124e798a3a387271fc7390e821f3c3ca86f10f2638fc0e84e779c3a05d43cb81d10df71d1437d4e758a4e124c2a0472b8f7e1caa739c51d1ce3139470e8e6f833639b63c78e6b8f7e1b72734c7d71c4137fe6ff81d09ccf11641e34e6585220c9a731c7390e821f3c3ca86f10f260744730c4ff0a6d37ee6fd87cc9cbf1ce41b04e399c721bc272ec4490be538b601e81670032036233ac6750c451be637c8e2d06c9396e33b834f0d3d396607784509caf0e7426b4e55870e12ca729c0dd1ca3071c727c0ab025539363ca87929c9704fc1544e499c6214da723c1b1038939160e28e438dce1b6a6fcc1ad02ea37e40e84d719ae2066a720c1751c2538fe26085369c7b0a6c1914e3b85360c9a71cc7cf0f1538de0c881da9c6b14dc3c587cf0de21f346be4e33836e039c0ec4e0d89be3832397c7450e5d38c61b18e2f8f2638b63ca87409c571e2c714c7cf0f99389e08181c29c4b192c19c868e9c4706e46af8327031606441564e218c960d0c3474e1f869606446af4e1d89ca14da70dc68f0f9a1f3c70cc73906c5385e1d383e09c2b36242544e13866606cc0e847738ee61d463e587509c2312a4707cd891aa13836254819b1c171dcc3e586da9afb35f40e8477589521dd43df86e9038938263ca86f89c0f35e40e246e78f961b9a702c65d1c071e4c3ca87c29c030cdc6b18dff86c637f63788dfb8f9e1ce26fcc1c50de21f3c3724df7830a357a0fcc03503f137d62958387096937ce275819e8e0f02746dd459f80d61c1c3e386bc8b3b167c2ce84d69be317142f84def8ab215740a182ae9bdb1f0c370c7950dc1036e053851481af035c00480da9bd716fc12043cb8aee0f2c2d74de983e204fc1648dbc9bcf025411c4de58a4a12da6f1c0a304851d2e3c4874a9bc31c2c37e4ddf81b210a620b84290a29377609f8ddb807a059a6ecc5b30bad375e1d58022818302440604dd583e215442ac821500260ac26e9c1f10022006410a8553056137460478105017d373e27784d69b9b0114258816c9b1b01146c64dcb837a06ec01146c78f921b1a38ac7150d5a36da354c6a9000937262e3851487370dd4213839a8e370dbc2b784a30709109627784b68827109420985148dc71f1c38d46bb8d761b8a3d1c3750735017e02f84d68f37151438487c90f351ade35b87a28e171f1c38346ad8d5a1c2a38bc7170f3f151435b879e8b7716ec2de85149b8f006411d82ae8e271c243e487128e3f16fc12146b18d621c7a6e2c375008e16141cb4dc38d3a1a9a6e0c375008e16141cc47118f8e1c426dfc5bf0bc51c7638484358f921c72217c4350a1210ba6dec61d055d1e863d086ff8f6e1bfa6ddc5c5048536e629284ed0a8136de0f38053041936d63678db38f9e1bc26d8c5910b5d36be2bb85ae81fb132437a87bf0f0103ee07d801101f90b1e30e82c70c7d36b616282e3060d317e66682bb18bd36ae027858d041936a605485149b4f028c2df82469b4b191432f8da386ce36863de87bf0e79367e3e08d9d8f5e1d526cdc4f3092a15026ccc5a914a5365e27684d69b2b12141ebc3ef08a10f2e1eb83cb09ad364e2e285f29b23171c121467b8cf619e42b14d8f9ad207841f1c1b700450f761f184cb07b936361ba84b10b020e6a6c5c69b0d4d17062e185c10a2936263c68d878f961dca6c2c521094e070c6c1c7751b031efc3744d7f8a3a070c29a8d798dce1f2c3c6476d87ce100a35cc6b90ed935d62798489074e35d46bc83e107ea16442f84d7d898e1a3a6bdc3a707de120c2284d79891235de1d384549aeb0e9c24484509ae719cc34445f78b8a091a2fac5f70aa217d26b8c6f10f9e1b626b7c68f0faf1be43ca87d69adb135c32a85629ad706c418943258b921452191c3250a260c8a6b4c18b036a07826b3c5d90bba158a6b2c28508f202e408c4d63835a355a6b0c5db0bbe158a6afc1b903b5357614982dc9ab70a4c15f4d5989d619726abc3371a9935562ff85fb1a4d354e04181a89aa3136428c85369a9f076c0da81669a9b06040e84d4b8a3611dc2014d498902351e272853a9a8b13942994d438136027c28a4d41827e0ab269fc1e303f12e6669f802d00522e6269fcbf3004a2ed269ec03d01a5) (q (ReplayFast.packedGroup 6 0xe5a7e6c6211a813f2e21e8e9f0d193f262638d449e9b0e7c0708fc91e99379e6f384a89f931d4c1e34f8b89d2189425d837b078b3e2c1e24fc78a1e10ca7e2c2110caa16827e1c0ab08653f0632983510d3d3efe06e81e09d473a8c25b46eb8ec21baa7d8c6451f613ef60458fbb8026059a7dcc76b0ded3ede79585149f6b066c7d9c4c70cb93ec62f4868c9f5f0dec2154fad885601041cc4fab8a461b9c39b81c31f53140c2014fa7807a03427d2c3f10ac53b4e773862f1da53e8e6b38fa187e210aa14ec64f053a188a7cfc43d1f3b14043464f9b9b6638a4710ce211de53e6631781511d7d3e5e31284b69f2b19143464f938642145235ac3e107ba0e741bd86b51b0e12927c8cf7b1bda3c627c7c01902cd3e360518dba9e9b1bd43b48f4c9f1713140cf4f89898a0f127c3c6691f0b19143474f8386f610ba796c6251e5911362e0844d07f13e061d384509eff19b43534f7d87e610b27bdc179033d3de601d83949d7716a475d478983261e22781ce55070e3c0a7bbcd8909493dd628e8537035a1e2c6d981ce9ee70df425384011ee31d843bb4f6f8a3218bc70a4f6d840e08d27b5c0dd08813da62538d870f1a14d23b9c51f06fa1dcc25346b9887a183435c87b09ecf10fc72784068ea30f0c3a884009ecb062c0114f6383be3d860ec81b906a90ede26483b7094d3d7e2c083969ebb02ac06e812c9eb73ac42524f5987de113a70ace150a693c2e0c581448f4b148c0a78e9b06fa1e923bfc6b30efd3a4e2bb83969c1717e421e4deb9cd61d742758f0b1d35379e70581988f971f2c32c47bf8eba1efc3e4837b0c4a12ea6e3c0470b0a08123e7ce030a751f2e26183c28f9316a433047c79b661e2c29d47bf8ea61d742d487bd8786130c32f47b787ce10f23dac4b3096e05941cb47af808a0e5a3d2ce0b094d1e762f4843c8f3315dc1c94795807200ec25a4789831a008a3adc401087a1d943ad47758a421dd23c3c4e31d2507e62b881f88f0b07bc6f5478383ca379a3a2c01b1b8d08260f28208853307a414c420d83ca0832105c1e5041508e60f38238846f079c11b438186de0e021c1c36f07050e161b7838483ef078c0fb41fb83c607ea0fac1e303e91c963a287248e9f1e543a746ed8f2a1bb23abc7950ead1aae3db86aa8f031f243da47478f921d1a3b0c7af0ec11b4e3d786d289931efc264475d8f7e1ef23acc7cb0eb11cde3e5875c8e431f2c39047198f961c62283c7cf0a0d1cc63e7873087db1cdc1f6474d8e6e1d32366c7890d991b063c486c08daf1e9436b45458f8e15121d2c7c707491aa63e386a88d971f1c36545458f3215123bfc79d0a89141e3c285068eb31e1c28344c98f0213223a7c78309911ad63bf84c887db1d641f643a58e9e0e92002c6b500091abe35780048d571aac0024ed78c8a19a40d98ed69eaf0b1430e814105ce0ab272ac4ef0a5639527aac18503b53c8e3248d589dbb14b476e4e4b89ee3c8a38dc1f11c9500ce019871a9bc707bc6f1470783de1c1a6d3c1ef1b4d0b1e2c182c69b7b07c46de4f538b36364a6c8c1ef1b2117de0f785f6840b07ac102439386ea0e4a1ccc375073108560f68214847f07bc11f43f986f20fe21cac375072934f604d8d3c872f0dd41cb43b386ee0eca123c1ef048d09060f78240848b07bc122424383de090a157c1f1055d0ac60f882b0855b07c415642a983e20aa2155c1f1055535060f88d409e7b13cc79e4ecf86963b3a33ac64d0ce93d460c181a89e9f0ea426b4f4d839e3d2e281843e9e930e9c24583e09e8f0f9c2004d4589ca067c7368d449e8b0fbc2184f439d5a197271bc3511c6d3d060bc82e09dbb18dc76e4f0d82a23c3279fc3a709ad3cf6293848f0a811d8e3ca87628ea31d443ae47738ee60f0a79dc37b0c4a12ca3aac7af09861d541e34f3981ce03ac0114f37830a3a32722ce45032d3cd61bd814709693cce0cf8ded0cbd3cc60ba81d09e5f14840a78e469e5b051c25b4f2b8ce219bc2b14f298a1a144c34447538f7e1d4a793ce6d032d0d7e1af8ee9033d1b7636e87bf0e7a0d8a792c7971c8e1bbe3a286ee9e47061404281a89d6b19a475a4f218cbe1ee43e6c7cf0f9a1a3a78fce030cbd3c76334833f0c961a3a71ac51d0cd206c41a08e35098212fc6b74f1b8cd20cfc6b54be781722f9a72cc3a70916396278cc6490cbd3a2e2788e8a9e2f032c0114f158172071a1c5c4b31caa0e2c2f14f13829a3c4677583689e1f05342908f0d8c5e3832378c7cf0f7e1bc43de81d11e17131c32f4f098dce1cea783c39f078d3b262918ec89e0b18543de87bf0f553c0e341842e8eeb05543ba4f0186fa0f0a77fc2b903893bf63128ea48d6700143c486b29df714740d68e769d1718ec7454ef9864606f46ddc1ef1b753bde0ba819a9d4b14b47524ef5828e0712779c3431a993bc626981a89ddf367436f47798f2a1de236ac7450da91d963e787649c7719cc71d471f806e03420d0c1ef0e3d065e0d084c1032d3bb628284fd03893bae0cd8ee99cd61cf2773c4dd02aa18bc29084a89dcb02e423081189dc71d0c1b44ee186720d8a718ce311d2d1eb63d787ac9dbf05e47394edd871612ca212c52d0c76109274dc4df1d353a2e2968e8a8f271e4c3ca874106d13b6e7538e969c27053c0e24dfd866605d41b18dfd1c253b66721819a9daf) (ReplayFast.packedGroup 6 0x139404983011e5a01440138f7b1cd63882028c1791ce6274a013c1010942274c013864902f2139428e8a4d1cf205243c5878d0f1e1c9c3ae90d90cbe159426483710b1601441dc806b0d7a1afc1d286a90f0206bc1f587590cca18c2796c30115693bce0c0864909c60d0c8328e65a09e14da710c78f1cf2274a591c2fb06022a941b6836b0d4a433404983010c9242543e78c8b21ae3f7c0c086490a5a1a8c5918b2116160d0c81f8ef30ce60b740d58e649647060427184ef0ef237d43e9878f1c4214dc28d8b229beb1d747358f2c8f9f138c23d87cf1d0d1de62778e551bea18940a38778a1b307940f482dea1af138c37a8db30eba1e2c32f860b0a7543560de8242a1a713ac0cd4f9189d63e42796c4eb1e5a3c8a21ec501087943463ae8e88a19f0e7c3924f2d9e5a066a3bcc6490ef1432625990c9096d43361808ab2a19712dc259813f219301140b34ea38a1614341944d718c9213ac7ef81b30dea35c43ae81471d451f5e1a187d7203d3ab632e8ead0d19431e3368514a18b13bc6fa45bd8b7a0fe2861c5510b5d430601e804109693ce68558f389f9b0ca47e683229e733ce485fd0ab03be07740c783e2a17b01f40388022a177026407c50b9842a08d284ac305060225e2049c305212a0c040498978a16f19a43e650b58a1e10aa701c1b903b92bf626784d307bd024e18080930d4a42545594a4d9e46380c73c40938602024c84a8ab08127139484a830105f6146485a886f13ce053c7038a4d0d462c1c3228e271cf205c40b981770f161e343738d87094e39f40498afca16b05e484a83011c4e274a859c3af01da1142856c08707b53db62d18f6ca14b15a469f8de10419425685283050d4a26ec85690950c5e14640a884a91b0e1eec3bd86bb1f69425685290ad060a425417d8fe912a942c62ac863ea15f325c62382b518d142b684a89e0a15706d40c581da9c23146470850a9a0520e02785c1b51e15429e0c58e7ca14b4254352830512c6425435282fb146642940bc8a00a14b3e64351906ea14705d482b40b58bc210ca056c0b50159425684a909705f60c143528987137618bc29081551daa1a8c83847239dce05541498722a14305e482b4ed99db23b3284fc4490935427622e8ed387ce1102704c4dd1da51cb6704872d1fbd426e3398326a13317a43495097829a311a7b9c62105593d960c78f648f3b11c41f3839f0f39382e23883e71c163dca78dcf1b0e661f4478e474f8c92191450147258e9e197a15fc725057d312e2468c4aa12713cc24a83e09c130604849472d9c121cb284ac305060205aa849c33d1d3135c60c08d711a991c8e39182be8dff1bfc364508da11a42548498cdea12b092c12b8bfaa12709445fe508d9982423465f509184960964674508f84a633e2846c24d17e1422e2a9863ea113010c843c583040926ee27189baa10b05d46b88f30a10701143d149bb89ba13ac4dd45958b2a164c26b4f718a3e101c7b884a8a10341a465247cd8f9a14d283fc6450c9224ba83ec1791d3141ee0bc819aa0f3137483bc62f0a3e3b5283ac37d094d41ce32e8e030a6941c63228649133541be3228649169141b6275875d1cd6197c263819aa0d70c9c6c88322a0d3325c15b8c68a0cf09ac0d0506589fe13f46b75063850e09ea7a1c23d0ac51cbe39787d88ef305e475f47258e4a1f12391c7790e451ca60bc8293067e192c78d872905b930563248f431e392e6e5e48b9b021e3052830c4810a713ff628e8ffca0bf0cdc0c08e6306c5417628e8e971af23ff2826d04d07b136260a6819a8f9b1f343c5416f9b123b9a0b5c16f001605aa82dc477017235fa713c14f1ce5379e004808a8ddf05d40d684df029e14846f384a90ee21dec6d986ef1c4e073a82cc4db1ee5415e0a68e72815b02e4056838107fb1d3400243ed807e0342049c36f1c5214840d886690386141c346802f01260ff41f645e78146008a1f6c5e90bce0fb2703c14f0a4206b47038e78a0ab35e473c50538c3a18fa828c09d0485413e7cd878aa09b00ec3d1504b86f21452824c5190a691f5e3eb8692a08f0fbc219504589aa07827c8c0690b523e42821c33d03661e2c6d98d4ca08317240548242a07f1cb43958e09207b1f4c710503b837238ea81cc57f206f00fc10250358c8a19722d6c5ab0b5a158a819c29b206319dc1934fdd81c23f74220502f81c2073a816c20705bd40ae0fd90298e9a1c12813c5ed0bd6158a812c57d072d408e0db80f103b140862d484e70c8a0f9c1cf85e9087a40643b4501f835a3bca80ec3b309ad406e2528eb10cb13e7e3b487d31f3d40663ae865e8e9f1d3c3e14fe58dca36cc3b28fe5039d3b9677285fd080d405e1f98432a02b1bec3e250139ffa40466bc8536a01f393429b500d81320342805c75d0cb9402633b869ea00f122c802c3a7089d400e03a81870351400628084069fff1d743a987ca9ffb06b40e24ffb899a13540d44ff98b020e627fbc39f0f6d3da628c84d908de0df47b44ff580b608527f9cfc70d113fc671c85349fdf0a9431143ed87da00127f6c3ef08ad3fae2c287a29fd319247024fe78ed61e427f2c4c5087d3f8e2f28fe188ba1eda7efc33d036635327eec503039d3f6e2f2869e9fb316e42f14fd781723eaa7eac1791d353f4e1a881da9fa3143c34447d58ed61f543494fcf8082))) (q (ReplayFast.packedGroup 6 0xcec6ff85051c351a3e3d387a91c521cdc34784fd2001464615782f29e1b147c786518f867646367c285051e6137ee19a8dfb22b5462e6d98e2903a614147c2518989d6197a799c4eb1e65406e2d484e70a3e0df4317901aa30f0f9c1cf916ca30b19243228b3aa30709142a48204a3030ddc26b45578a9e155c2d78e20a2ff14b43368d42a2fb030c06480229ea313c40ad8f509eb713747ad4145853e060c0a2517b830e0182778c4cb1de145e61d5806092130ccc48451778aee1e8a8bac4f7011206a2757c4dd1d5d45ce3e887330625208628f87589023208441180228ba3204c408802286ff11c42e8837f0801196e32d84bf0cc145c6322916f8bd21a4c74f8ed29eb73d6c3304afd86f62bf203bc18700ee06a27c0c48b1f0145b632286690bd23f2a8b5c28106c145a627984890a8141de275815120ed459e19a83311405459626585409b3f12dc844862506f619846cf83c2a2c712342a084cb099e114428881d8a2c3147c83a490986620cd453440bb8176242278ac5231e2936260bc8d889d0f1384743444d8a1211327b7c4e31edd1dce26d87728f9313843e451118672444270ac5191c29062e0c581d8a11f092c8475033869a40ca8afc4eb1e313dee2758f7a8623160418850db813a436a8aec0a3047d3f4e0c88fd2a0770d2c81d41f983c607e2899c1851cf94226276913285a30b448444edd89de3b728adc669066a3e128acc2a10ce9455e2f4843d0d211be637c81d28a6714cc23d87910f5a18528aac515089b0294226475b87ce1d6a8a9c1b90ce614bc28a515183720762877c3e721dd42b61ba837709de42b28a7c4ed0a4a12ca8a5c3790ab60ddc2aa848d229545361ba837709e612548565145892244f269bc089228934d669a8d030bfa34da8a5c5f1089d45262f88456a28f0374031812a939f146c4e7514586ea0ddc27b83de9afb0d046be5143898e074218dc31b0a2945061bb91398ca644e289fc6730a2944f61ba8377010a13dc1ed513b8a323f2482451398312135a89bc8cd118e0df4469513581d20fdc2284e0b873e148c274837d029e129c3b987710eca382a899c52509690c462588398861f0c44282830e9ae30cf46b851319cf238ac78e512f8302073a896c5391c72074a73bc4fd0a0a39da895c39908550e6e020857d073544a60f881ef0655419e04e90669b5707946d54e639cc60d9a893c00d01b1378630b829884133784104512583663cc2891c06b22431b04381510b8aa2178a53fd10b14fd447e1a08b289e6705d4799511d8bd2277a88dc2c1064d446651f8ad901c2244288bc33b06862ae288ac3b5092d444e19d8339066a297205fc6ff017d44461a1833f14d5443e5638a3f06822b7a886c04f21fd442e19e8b54a2131524123510786ba1a9a882c10101f5440e08080d2a203014c87fc58f041943f6029858d041943ee05185f6a1f306b428e81c2a1ef138c29d504989b2412216dc0a300b603fa16cc2db098e0b6287ac0291a7d39762dc859b1cb943ce0168d3ea1e313d473a50ef873e118c21f50ed8c3a0ab2437c037023621ba7dbc52f1f6d43ae270853aa1d3016c028434983220d240ef50e789ce16a47ff50e58bd21e7432587d480f713c403d81610351392628e8e4899f32ff4660825d19f1438e1208247013a09ea870c5bf0afe09a42f150df997a437664a86071975436e133803f01b13ab63228eaca1af14b429787a2a0ab0ed42d74ce98016034a5fdcce920aa2fec1298bf0a0ab095482a4ce99812333c1288ce8a19b04740948450953b001c0098168939f138c23a9072921324244e780b9153923162d488c4a12b005400b8ea8919f233c23d84751181233e4628465119d385626c8e14a0cb1b543cb40bb817602f405b89348177239c05d8a08a0ab097465f4ff19fe2073a7facd431f4d3f266bc81c69f1341547664f1f803205b26a5cd4321820342591c4dd1d792c0e01e816c93db148c05e81c88397166c7fa41c1838213fc0e545938b26195a471c68b20e11e061ec823307b5019e1808027860a25e403386a5219a024c18082fb004e238c4f38f2d02f23c7c4f687810f1d295628d85348973146c23a853480cf009c180806712150ff607980f10045019e35290cd09ca39e43c78e6b00ce05e40cf80691646024c18083fd149a139473c878f1cd605e40cf80691ce6051c3c687370dce294c277877909722952438c04110df026406943fd82f239e43c7851d0a5a37d426784ef1cfa2c2c3c386a31641019e35290cd1cf21e3439b86e70a3a024c18082fb09023e2458180b91a96128428e8e790f1a1e3c43788711f122c0c03381470eba14b41fe406781721b9c0338fd69f1339e43c78e6b0ea61d7428e84e50a563e241fe814721a6065c26380690cba2c043128e549f1313941bd8387160201a47c48d4487fb139425a84bb09de1894580865d00d23f22033ce6b21a6070c836819702e605dc0d7856700ce01a41fe504f813a034a25cc0b90a3a189425c8d4b86f6352a796c4e508fa01a429d8e6d1ef50ff61fe83829e3f139473c85370a76238c28d847d13de1de44f64e2183da07ac11a4afd8b462bf23c0c4ef0a5a37d22c5c043008e12d22b2c5550ab617ca1f5cf1f0a690ee62a485f2804f1a8c01343a58c4a2932028c2150ca2166c34f402786020bec55286a5219a) (q (ReplayFast.packedGroup 6 0x276c82b8aaa936b26d44c0817513a2389c4ed49d1a51639840ba89d1035a3a5c77d8e730f161e3c19b81471b6639ac0e7819f01ba018c571863b0a5a12ec6b989f90836109c09649f99b8a4a2455d49d182ea288c513863b0a5a35cc94685e10bb2274414090d513f20cdc73150d5853640cc1a690d506454a36296863b1ae6173450f91950a3611d43c5878d0f1e36cc39b8e6b1dee051c25d837b1b8a100494485031aae27e2945cdfd159104ce06e8132936b138c27589b4a5130a6c16952878f1a1b9c7fe518da166372a7adcef11eb60f6a783cf51004515ee2be857b09653bbe0a38ffc9ca706b43dc87bb1b661b9c72981ce833b06747778f06876f463479886d90ee21bd41db8198a50b00f40b4476f8ede1bec0e752838eba457a940ce431ded3be61a6903305363be4804527f83fa0a2413d472589d6192439243d7890e0f5a93ec12b017a0a24547527b8cba49e63248ab8a4ef192491f5275872210b283ac47120e93c162738f04a1ff0d9478481c68f371e6c87f527381720df46c2414583760512938c523038949be39e84c721a149b62498db88a8b15143d9526b8a4602f40e35135890e44d2934c3331c9136d66da81d2a4cf3804561522b82ea48aa932c38f0975498e1f78487086149860a3906c9eb70dec7ad525f84760caa92ec27f06c9496e7748368a4b302dc0e3525785020da292ac33713a9494e86080d2a4a30e343ca90c10b1601227fbc45b1fed1bae3758402a49f0a6c819832303de372a730c4e3067619140ba918f1cee1e2c7308d6ea017071c0e783690156402a926cda30cb5492e0668134a493051c82e51658a4e12148b28f588df30a1407086f8a48f12142a05245892a36e2921c4f50a8149061c7914ea47f138c839523d8eba196a91dc6490302433a771cee30f8948e62d48c9ea46f1d0c3bd51b7892646da7d9c4c11f6548068008285240148d6800873ca467131c80c4d9f89ce149427686611b3d3f9607083e71fca071a918c285121947ee14288d89b3f367c3748ef48b13148c2c450018b52139c3ae866109863a222c4c0b9038e05fe373873b2419054e0a984c123f505ee0a381a882a7148c0d68645067640048fd83631c3618a4316817b02fe1ce439d873d0cce38a4373875d0d2607140e3865f0b12054c91847cb88e21f2a918c0b10efd1dd626e862f0ee948be4e9814f12f148b619d8ab48eeb06b43ba522b8c920cdc14c522986660d8a82fc4e320bd489e8108b76a23f0d0c88f47cb8a3e0df42d487caa44b07f4169522389ba147c25252218f8a1d0c1b1521f830e471a90ed2110a293d3e32a8f4ea40b194c1a690088f97139c3e5500b81ba4812800c33b0c8a40041b184c120161cf290dc6390c6a158a90cc1b3066648242608dfea4130ccc0d983631bfe482439e51f9874e1224279904d07b216048fc86888d93189432d46ad8d5a1b2290bd20713591f2e25287771b0e36743dd87caa42b368c32e52138676262a908c67723320ca4907c5c907f148361428368a4171d4c1e152098eba3eca903c37d0f31481613e812aa40716a48af42e785ce135a900c73d06d137962768de49baf0ddc6eb50758a3e16a483a87731b0e130c3dd8e888d9f1b3c08c51ff89da43048e651fd8f723a228fdc6452001413624483a709e6413470b51f98afa15cc1ec51f78f12474479f4f3b8d8e1afa330c75d0ea6198479d83c2a3eb1cf41b341e989d6191419d81e8a3e717542034db59b6a04623ccccaf0f3232d23aacf330eaa1b7a8f8c48d216547be2468db8a3db16a45b351eb96123b5c58e472b8ae616ba30bc73d05331d74735872b22be3c8c8698df305ba0b8430b8139053147a619d83371691167e6d5804f0b3d1c761408a9885330a6438e8daa886b1c2421a8298a3cf0cdc0ba8b8106c5479619b8ac2a3c718dc2ef8688a31b36cc714918c9703192427587390e7a1c9c3ae8e6b05ba3c8c15c819a96c72e045a9833b16c52e0619983411701478609a84490255477e56e91dd86662b428edc5550abe195c8c051d98a9a15542d751d78b2a16ba8a4c55506ee156c1bc9148a3ab137476a4feb9c521a4a760c0471fd520861f388210fa10c5e81f834305b907a632e87b91b6638a47608f3083cf079c0f483168087010c8d651d3827e0aba8e8c6550c9e3582782c4711e09473e2a7855d0bc547362768de51ebe42228e5c78909ad47260548246a38f0eac6e751c583d607bc139440b86862b0a202c40509f6102a7c2ce291f093a4e1e98e92a38704fc16182aca38304fc19351bf888e14528dec5bf048d46ee1d5807907bd46e60ba8ebea36f12341fc51b581c210fa8d9c1750c8a3afa8d8c57b0afa12ea8d7c4dd09ce2e2a52ac45d14a946b62bf8204a35708ec19451a995f60d04568503d8dea40f222bc3af08ad469e1d38dcea34b14442284f7789c6146c3178f7696572cac03489288407080c13d51a386823e1a8d0c5470429467e27185370f1e1d747358fb4a33b0e9c89a519b8c9219727bbc46f06fa3ddc29a51998cee36a419450b18a9242c28cbc62f09510e2e277838aa32b146c70e4e6d9cda38728c9c6250d11444e3ca81a88d1f1a3c30a50778b524062539c33706662cba484d113121229ca786d077098e3c3270bc4f30912385a782cf050cbd386619d8e19231f36cc714918ea003) (ReplayFast.packedGroup 6 0x14bc24880871caa0e1c31983dd0b563e8c2d644c98f3a0e7c26487688efb12dc25d84ef1b89199e28c81510c5e467a1d0ccb50267073c1178132852b11ec23a8b64846715f43d1417b84a632020a9c9d90263054c2d4823302620a540d684e70742199c0bd852921e213d42a08459091a1df419d8b3c8efb38040d68b0716822d0c3ba8523073e367c5a343a1852a054c2d48131035a139c33686a105fe0e848f28b3c8de313c480184b50722008a0bdce01010606b43788dff06c605c426387411c9a3a5c5828b4909e205ec28046f19c0206b419d91e9160e147474b905d0eea1e2c3c68797028e2d1c6d986e70e8613c4805466785fe04c2280ce1b074738ec1b14233860604c61198295035a054c273922b242616a41d181ad09ce05d49168f13029a09f477b906d0dbe1aec37a86e91b3a1f140e781c102623a221d1c33b066e0bdc562437f8e1608320fbc56d03ed08ce350823302a619b414a83a106fe0e8c9198998874706b45068ac287431f3c32083a084671a840a982950cda194c1d0898902a60a543368653074216a40d684e702ea0bdc5598f13029a09f483686f50dd2327c0e781c10466393a098c0dd0156130c095813100c6399a1d0c5a9035a139c28e8e9708f61f3c3c5878d0f1e1e4437884c7098636cc37387530f5a0cbc0e783c70d3e037403185e513a2184a1bfcdfd1c02266214ac15309ce3f6c875922113ce278c29490f109ea0bfc2a0919508b212344f781810c923a243dc872705ba0a541bf8eab14510dfe0c086491d121ee439382e121b21eec39b8e290b52139c4f88b010efa1a4c27e85010cce0dc41d183a106fe1e6a4f8c5a91e41279e0a98fdb21d64884946852921e213d417f8541232a123494789e693df280c4fd902113f9279e4f989e713de43944f8528f86063f6a946d0eb0d4e488635089e2a1d73f6c0a984e7244216a43e7847b2512130c3c7875d21d61f2431789e0a4433f6c0a987cf0c92275417c89d2a1d7139c296866189e21982188c04506213f6e4a881531fb622244f24fdb82a64884350895113c616a423d90eb0f1e41b40a38fdb251711ec273852d0f7d492623d92489df3194c77c522182a64a2c17b928d0c920cdc9108e88a51b1a84500528b85ee1f3c32489d4a51311ec29d52719bda3a22931c4cb08a1492e7798954a4931e2c87552338c92358c80ad0151d1148ae2d48b3ca3fb14c4353518f828e391a807c4b51ebe12da378c78b0de21e3a59ecb3d06c53c862738a03247628c25a2d00f0e812cf66ff92330e792c063228f20944714bc06685e124c52226322918f23f9221e14e81d19ace1a220a9c1d1168a14a487886a11b360bfc9158a232492380459e8889110e054c58052499c022cfa915cb450a52366c4ed4b499c022d225c6c35b193105160ac8144968b2e340e8922b05fe499a582cb450eea2c12915cb8d13c548260a38d7ea32b0cdc19d8a02971b07445c691951d2e1e2c6d987970e861e34373851d249206b427b80852017354c0b8900aa32b074417f9194a3cf13dc0b09250a32b417c4ea4b8d971a2b9286acef5096d2e365c689db1d2e1e2c6d98d6315753f8e0f881ed05e53b2e095813501ba116421f4e3f86c6191470d8e3b8e7638e63738eec971b0bfc0e84b85866e2ada571cd631c723a5a539c33b14e5288e18181d183a214a46cd898103a214a46cd8ae30d4238645114ae389d607442948d9b0d422e144ed81ad210a051c0a78a0915c52e1619d8ae6944713ac5908a27029a1dd40d68ef7171a1b6c6dc86e7092607142918b84941318ec6f249b58c4a37920e8c1d1131207444da84eb141205d44f18ab3035a3c4c0a6871d04fa3bdc0438a230db6387657686e724e1282650481d10612278c0d68a0d05ee2b0a504c1d1131207448ef81751bfa28246ff4d578c663fba504c1ad141d07464da8a0903a225e44a88e970eea41743c78797130e051c3ae87430a5a13bc25b83690c4a1a0c32d89538c0e32820e8c953141226d43538e1d0f1636cc6ab81d112f6358c4a841d185360d3471d8653064606ac288900903a2074c0b880dd05e63e047a94d5785ee0cdc4bd4953941226d4765897d066606cc271926912a648a49048e3f0c4a18bc28d8d5712c13b2e70e878b0f1a1e5c6d986e70e8625f40d9833303a6037404389510a3a27441b24e61841e45e270ec4e31d2e354429b89610a3618ec6abce5512b928264da8e611412355c70e89e502ea415c55a4e1d89c63b2c70e91951d2e354429d84ff13c211648568edd0ce60c2440589dd141a11a472a89d513be18cc329834d204e1a7a765c17509c61e3c7358ef71d963f6c82b8e2715613f6e4e9815113c13b2e27181750f1e39ac0cf80631dee051c3ae878b0eca19cc29684ef1bea431425b86250cba196c32084c30b463d2476590571df60cbc34f8aad1fc62aba765c78b0eca27544ee89df069a3f6c7f04e6383e207bc1914d57936a355c5044e518f1e46526abcd57232a3a5c6a889e11cc627726abc2b3061205d4271878f1cd63bdc0a3842524560bdc5608e2713a928266fe8a0902ea275c82b8aa6941b355c37a91e7245528266fe8e51232a3a5c6a88a09141a398e31d8e549ca305d4271878f1cd63bdc0a3842513ae389c5674a238922492a4fcc63b1d95274613e8e50936b2b944c089b502ea)))) (q (q (ReplayFast.packedGroup 6 0x54c29486609427061c74149e783120664098852d09e228344f38a1316e62ccc3508db916ea1164246834320022dbc3b487d3073e455a509c9e70262284c3538db908b2123456f902115b12bf61d684d6945327b45474a13826206243508adc93cf04c429681530cc3366c56a418982620624506866113ce2ccc7f48b7093cf19840c4853102a604c44f3416f82de3542506c2ff0331279e7bb8ada831314c40a981310312279c59986490f9d279e271851b0a62054c2378535026206243c7875d0b5249e432f466182620fa4554418982620664298815323fa14b4278818909c6194c26b839d0b52279c50a851d0a6e1e3c23d866093cf138c237851b0a6a19843c747d58bd21f543db4153876e04c40cc8153010a2b520a9c15302622b5a0a9c4e307d20664098851b05fe054c50689e7035a14dc3c5878d1b661b9c509814721f202ac05e8a8f051204d4095845901ba44bc57e4a138a36138c29b878f0eba06640989175142619245548eaf15b5279e1f4813108ea28a40a389e714312bf657f8f6f166d28a6271851b08ea14d43c7875d033204c48ba8a130c9227ac7578a1894271e3c3ae878d1b0e2bfc59b862f24462bf432d4a0d96262cc45b486490c5e273a0a9c13103320bfc28d84e3141a284c0a38153035a14dc3c5878d1b661d9437390f9015602f45478289026a04ac24580dd039e13140c08b3507ce3b2a509c1990a5a13c428d84e3026212dc31285370f1e1d7493d4a0d89e214b428d84e31662192414a89cf0a6a18943c684b70dce3bbc50949e79ede27aa4d4cf6f15510fa61818198876f04c456e4159830605640d4419993ce06640a9813107d2124c6dc83b715b61e6455443b787d206642498db90d4214bc6cd8153035a04c456a8adb0a42053c17b89a9222e0eda4f9d2711d3526a659d85a91faa37b48af43b78c8a13ac0ba83b68953053c254460d815607021f4c6a702ea054c09883e90c1a26a43cc8e0716351e660ba8f0e8c1b04c456e813102a61e641f4860d1cf21e343c786e70eba16a48af89a7166d18361f4879902a60664098865313e22a3c77c860d16fa14844f9460d8cda06b428e8e791df61e343c8832f0dce1eb434f85e50b5211ec306861304b6071a4d3c14f1ff90fa61f4813102a6283456e43e98262054c0cc87990a5e18ec4f883e91df235cc56e85dd0bb217343368e791df61e3c3c8832f0eba1eb42d4847b22be183444288830bca3aa434f43e982621e644d383e916a62ce432490151fbd0fa60a983e90f31269e098819902a61e644d38adc93e31784066927e934f194c31d866d0a5e39e477d8791065e1eb434f85e50b5211ec30685cd0d111e660cc815302621e6456a8491010e04c44f889a71cf22b724f8c13115b526a65be90571631269e0a7852102ea06b43c5878d1b661b9c0e78f5d03851e660cc813115aa12448628e55215a18ec2d6819d801a007c0b34199826206642948d9b033a26a44d384710b521a844d88799135612346dc92168f33191427385a908e20f9c1cf85e90f3a1ae47e587690b9a198c3ae91930cb106760988ad70262054c0cc85291b361a840ce8ad509d605d423885a913e219142648b0514520bdc583848d0f320df459b928320792c1e27587a516ed28a60b58b19162e053c62549f188e22dfc1be8e0b0f3212345bd419d82a6066435081750a52366c09884ed13e206745ba86451dae2d345828a2916292c16275814d24e23bda0cec9f1033213b40a986a10a52366c583819d145318ec8a78d730afa1ed20cec13102ea13ac6dc848d02a614a46cd819d162e47b45bd814d0c8a3bdc5148f32833b04c40ba84eb1b72054c22c85a9033a2c1458e419d89d605d40ce4b079b72123427686a109d605d42948131167a2c1c8c284c916aa35c459d4b3d96f63b5c5a74b07826205d435085a909d636e422c82f723d606760a68ef7033a28a60318a28960b191426449f1833214a46cd89ef82622b524f3c13112fd0666098897f03321a9a3decd4301b10e0e0a38424833313ac0ba8153035a04c41c187bd13ce2dcc5be814f06fa45846c287710ef602ac05e8db30d762a3c0e781990512451a4f3c13113e11ef6275817502620fa45b987bd1636053477b86df0d7628a46ce87c500c616a42388e811d111ef609883e90f7a16a45b988bb09d605d40d689e71dee421435d8a29065e1f14038807d22be493c59c49e782622dcc2d4863b0a5a35cc2e68523076a05d40a384bb05ee46c459c83970c92457c01d8f0504fa394a3dec13107d22dcc29189ef0c7614b427581ad028e12ec1bd91df1e621bd43ae87530b5211c43de43e99cf21e3c0ba8e73028e4a2a1c1c4eb02ea054c09889e707062dcc5b58b7d010e053c582438389d605d40a981ad0262040473c878b1b66073c73c878f1cd61e3439b851d1c4e39cc0cf8b71116622d40a58149009a11d403586bd0d7e1aa43a380b107d2100c203856b0705279e27581750262279c5b98b6b010e2c1c58d814d16092c1e04384eb02ea10940a38b059dee28a629181ad0db21b6c6d986e7039e070c06e8a2893cf04c456a89e7141928a6055927c941b05d482b8aa893cf39e43c686e713cd27ce0a789ee93e339e43c686e71ffa053c56d49efa3be37e24f3c51d035a3bd421249d18c4a40d24ccc14f1ed11e6e3738ecc8b5b) (q (ReplayFast.packedGroup 6 0x3502810c013003203e280ec45f22e1406e09e81bea033146c1f55015a24207e2809c2750d1235cc338824687d7138c1f54ff1835a138c28e8ff08e27138c7ba4237835a44b208cd0650231082e11b87130415404627881612225402e30e82aa8e8f0134012810300d51c262b38dab07021d1c3844fff8146091a7fec10f175133e67688de497e333e45f84fef869e06e433b921c9fd7130426283c69f3306e433b8e5b1f1a0ca2799c05121d2063c0f049f389de4942444ca95151e3ccc5488889146e27cc4e64f338d1614a43eaca8f1b3645a43ea4a958d161a9a4f9c6451d6a2a3470f8a8b067205e44f98a9702622a6473c90570d2927ce0bc8e271f3227cc54c8299152214a439e8d9b06ce0a1448341319b721a2c3528a8f02622a4424a84890fab241c14782850fa904c63528a8f1b72116427685250c8a139c2d48feb12ea40043e9915b151a19cc54a8a3702620cec48382851b492a560c281b91e66454428a8693088e17a454a4feb9b72116427685250c8a22248008a370fa6456c5468e1f15160ce434985e9152a12347c889069fd308c464f4f0f95322a2c7878a369fbf171c1224e2ba1ee38ac8ad4fdd8eca38a422049b5828e26d27edc44f08a60ebc07a4cf99fb633e412b8c089fb7097412c8bfc97e3333c5f88cf89f73167480e4fb58c960b827d1c5c704813e7e28d84770a713e7609e81669ec306147b08f5c9dcb022470b4e8386ba03a2740c067060d1106221844109863e723b7c0ef22c61424286845109a6076234ac78b1c52456c3c7864502f20ce414c43b788d60edc3c58e811d0507560ea81d3098a131c2818505088a3a7c34a41cf87ce11840708523017206b40e7876f0de61bdc39b86d31dc93d760c281de9e970efc1c04eb382022ddc23f8b6a9abf05545ec4a93866e06040d68eb28fab3d2c54d44c98a521a8454d8a931b362a4423885a91f3e25d42648a95091a3d72264c4e708e219148c3839f09922a343ea817102ea0cbc6af8a369f3f366c54884f51d7615042468a949ebb2a445498db9240e2a5a7adc2850f2641827a5ca950bea17a464a4f33865e0cd46af8a8c9bc716fc6f14f0f9de63c3a798c14f21093c8628e87869e1f1a8c54d4f058676462a1dbc7651b660eda741c5390a7613ec7414e779bda1e2c73b47c78f8e4492539c093060d24265398908889b14442264a0d89b22832777c64f1fdd3b5e27191ae9bab136c8b0407789ee01da0c5c1b50315374e2e491c885e30bc418c8dd31baa091a76ac4e720313aee22f90208f7f139c3df4eb189d63ed2757c4e71ffd1e9626f87a49c47398c7114e0b88be382a755c3f10b9535f60d98e291b6619a46be4df18b3637c273bc0e108d639dc29d84ff09f612f40e98fb923693a0e260876e9d0313fc29c476f81c21dbc22043a181c211ac73b8539065e1e2c34f8db30eca17941d04e7788d614e46f6878a9cdf39bc29d46919b6638a434886930a0a450a5f8c25b17e139ce3c585389ccf0b4402186889ca7421c9328204985b0de41ba843297a72f4c0878c2c9c9f1a4c26191569c770fbc22b46b588f61ad2717c4e502ea0d0c3258e651cee13fc6b74ded8eca36cc07081d503a613147a54b1989c62c626cfce2f0a7535c62cb86569897122c8ce4887910e18d42b18639110d2e16240853a96fb3fac3c54b7788f6120449d4b718b3217ca5b4c48716930fbc2294b3d8bc21a2259bc62f23352c6e8598022963314648cb4b05885e10c42588fd095ff05d486947498dae1d22506c519094927be1998b8487230e4425a46f189c616a4944847b0f1e49843df43a187421bc240cc3f104851bc62358fdc876f03841db43e980d23aea1dbcfdd07431314221415387de120c80240e98332020c07441338c5e3b9c758865a81d306640a990f1076e03a450683e90266139c0a981310b521bc423d8487103206b428e85350f9e1e2c2638db30741206650c89f713d6146431792768de316a4378881902de1f3c3248b369033139c4fb923b142d1bc62738aff24762c5a074ca0d0266054c0cc81311ea21bc40b08b05103620644f7848707de42cc01180c501d12c1609881530266139c0cc8a0d0de2051c23d851d250e14d24f7c4e713ee285c0c089ee81d303a409646f19ea213c42978ef11aa612d40b8837508f62c6428e8819160a44d43784b1989ce2c1e29a928b0f1d2c1627389f7142e27be32485a9219d279e28e90128cc316a429941898a3a404487c41338332054c8788131031227bc042849107d228340998b1b16722df431784dd23361eec6c38ee70cc104ce50683e902a627bc2488199010a0624878813109c619840d6851d0a6e1e2c3c68db30dce3bbc27b808522ea3bc40b8813307c11ad62348b668cc313dc4f589f71432286c31781810c92137428c8ed50d6a051c2d18f5a831306640a990f1026213c450689ef010a45142488e55070e18941ed85ad074e22e444188b11032138c32484690a3a41ca0a9c199026206240a984e70cc22dcc29484f50d4215045ba8459091a19145b7839f0bd241dc7cf466182a6279c0cc8131141a198429484f50d4215048c28459091a2c1c80d8b04960f066433084f502a61a84294854108b212340988b0720420c0c58b4b0786062c72582d22716fd19860a989e7031204c41f48b1b16fa18bc3e541538262) (ReplayFast.packedGroup 6 0x14bc18483790042007441581bf218d30b693288268cc3215c93288670a4206c4297885d08c644ec0558c2d0b9a17843309279850220e243cc87d0de221e2932c6a124c91c960bc8724a4ef0dd400780212112453c938c63b02cd49962ad85550bde217493285e91945499646385a923b2327a3b6c7370ed93ade2328eb6983f32ec60f85e901c21fc2930c0e9105d49461bb84f12271493e29684b4a48f156c2aa85f322e548ee84482d1229d48ce1ba800f06f20074293848f245b10b421585e101a148ae0a7885e9f7303847dc4ee989d63a3c774907aa44f19cc8ca522389e212d28cac1b920951cd68ca8c688d571aac39a5221a502070290ec52d09653d360ba8f4c9727194c35347618606242a082c1051725100e3b084029ce305e4738472995861ca457d52178d4a2bea3cfc6a5156507960f2858f0f3d1ca64c48ab30e52278a835d06b04861564156472f867e192c3978f1ca42707642888e58a40f16a4580420b8b1a082a7f5cfeb0e7947d614283391cbf393c72f461782f2192419c8dfb0c2e0d9a8a3c14d228d10f61cf84650bd210f47ca51ed80d216a423f8e890f821f0c6ce86e11be943a60a6852121d147ae0a68e3ea3d303746b251e7a0021da214ec63505393e7e2d48cba9abb1444215472f8e5e35722a2c5450c6135760bc8d5c8de71bcc7cf503f830240fc7da41d588da0752727ce290eca17a42368e4ea3bf06b46ff41d586760752220c7590fa107562f4844101c207528e4c33506c9073e0ba81cea35f03746da4fb981722f227a6c4e900d23d32709c5211c25017e02f8fb89af300340ce91cc8de735e478a432da03e46bc3794325864a0cb2164c61d05913ef601c8fbc8e4718bc39151bf82f246d67978e439c863a6a2b3c02b0acd46be3738f149fb701141ca4f31835a137c7984db789ca36226a7c1a70346135a366c15116310e3627784b3096e0e346a744618a461182071ce4320f5014e0298db701c61b34386425583ae02847ed80fa82f705ec63491af1902093c2e6824904aa326c6458225193e46d43028c9ca36b04a420e80d6a36313c425951af9902093c0bd8c691916088c11282171752327c63b91ab877e00ac2ea8708a33b0044068519782520a3a09cc1391bc101b63a686c300d9095612a8be0a32b05ec650519381ae2f828c5c03b20493a76640825118d1095665082551901321e6458be1049a320263fc24901ad2f765ee825b04aa31fa5eecc87049a324a5c0cbdf17d2093c5ee475582ea13ac2d4847f00d21d5474e46179702185a7f5c64917020a627e4c06908fe16a41b3873d0ea639ac6facfeb1d392e060bc8b808ed705e46fa46f78a3a06c405b8fc90a71110637d87d90dee1dac07085e9088140a681481f8a30f016c07c460d828e18328b0d1611ba945ce7e985131f8145c6290814f066637e28b7cf6509ad110e1cf846708850a76337829c894f053c253516386763bea5becb7d1cf145863b887651fed3e4e18f8f92895314842545157829a455c0e086e90dce39ac39d8197022a0da28abc1130222451e1b48ee9032d44863dd87c30f8a1b9c3708743029a070489081969ee3140c7b851438c6619cc6a08326a26b00dc045801101a544be290814f03853e2e7c58147032d44b62968514a24b14bc7635073830a38cc839806e9fcb046429c4461835a02e42308fe4a243043c1b44fbf82e23efa2e1c5c307f1444e73591f49fe714bc2f08ff2816b14bc05a4f4b883a21c23c1c4490be9159e2b38f4a8e2306e433b834f0651150e38587111b6e150c3c14c3f987e30ec1df8ba4a1f319143494b9980562e62875c64521d13c9e7938536a1d318bc8ea50d9828e3792867c015003603e2856c58d0b6615ba848c1f103de0cb2847c22d035141160c281d8974f029407c49ef97be040c5d343cf93de28ec1988a3c867b0f3c02b83b286172b1c51f833d15710b5e18582d7156d2dc626b85c116e1284e0c18a129533075c8df488982622a623eac47f0b52340a264c28506cd04c609889750d421a944448a9a8263132448385290261132687884c882630bfc54586a5151e1a8454d833902621f54548502b81ba3d82098c28502622a5c26e8fcf8b5236926aac33106c1333e6678d551a4217e46914ccf9a4a34a43028d2c997f32fc848908f19bd32fe6608ccf049e32fa76cc0ef06913a460db81d89b3f00d481583809a2b008c6e591aa99a706148a84c598a4e491a5a2c669067e0a4c8b98f1c8f2b2d141b245018c960ce4280474b89c63a448ad474989ca367c1b14715a08a1a7a380c14d1db10fb604e83ec8daf1e5480746a9818e033c011456f8e2a1e0a0fdd1b1097612dc21384ef1f9d078e34e85f482af09242f140b399320c2c640403384a600ca058c0d101360762057c0af18a6334c15c8cc6815f02bc62c82b718c502be15d82b51a2900ce2b681fb0dfa1c442d98782800b0aec25181e30ade0dbc05881fb015e0014357874d0dae00cc05e8156815f02bc059874902ad02c6251836f0dfa1c0438186a90dae1d2c0ab80b100654056015901500d541de438886f07b53a762748e9ca0e704840da81d88edf12343b74187830e03ac0ec4f7d810a13dc2958387218a12448f383db02b6375c0628f7c862f192c18b506588be45ba6ecc2531bb11d263a4838485530b8c15442c98592))) (q (q (ReplayFast.packedGroup 6 0x3a48ec8c1f0b52231c0ea87e887432124779886c816b1d2405a87e10ff2205c330889f24ee22740a7800f004205a442e86a11146156c2aa85ef07411f863f087f68fe74224167914e8fc320bc0dc87e08e9320bc0c287490fe61fdc27a8e1f23b51fde33088668fe720bc79b8749905e198405a889f0d4214a442e80b5114617a42ad85550bde061427a91810abe195c1ba87f30e92205c84482f9113a21d4290815521d51fce0c284f523020bac0ed47498e92225c8ec8f9e8fc71da43e9843c8e93366c79e87e31a7a1d245f54661905e198429983471c3e06e4180855f00420ab484d47ed829a467a3f5c14f1c21198641785330cc21c5629692268cc3489c42b837922a61c5428b866110ba1fac42d864509c621740078021003a005c52a878b0eca1fb44248ecf01ba43bc3f987f710211fce81d87f30fea217c87488428fe713dc42c47ed90ba138c52a87970e863b823f5c37922a6138c46988cd10560f9c22e8a550f161e343c787650e6e361c3ae8e6b1dce220481d88930c923f5432f880509ee44dc46384010bf23fda38ac66109c6217438a87eb11a6233452a878d0f1e361c735882b1dce220481d91db112606147ea88048fd71c54330885d0c8a138c0078021003a005c3f587ed103e204452a878f0eba1fdc8ed8813030a2cdc34a87f28fef40ec702880e8fdb217c74b878d1b0e3b9c3c78e6b0fda40ec42147eda3b605c40c28e9b0fe91fae27188af103622dc52a878d0f1e361c7358ee710ee40ec8ed8171030a3a6c3fe471586f2454a330c677232a138c1bc91530a5a1c5440f88c91d2e1e343c78d870eba39ac773887b207622343248fd51d0e197c400866111811c5633b834f0372156c2aa87eb0be61c523f5c85d09c629543c5876508ba037476985e509ab396c26a8e8c8fc30de4294913e8fb7496c83d4749902e02e444c456588ba146c25f84c30a6a3f9c3db449782d2125a299c0b5109d125e2f48c5124561fd2122c68317e102d64068245016a147442e84e308d214d43c58e2908c61a8c43643db89ee0dd41bb808907b5118e3348fb0848b091443343a18bd23142122c6a5016905fe277852d06ea003c0108463096902d6122885710ba003c0108377003a005c05a817f074211a424b85d10a661fcc27b91391c5620aa299c00f0042217442b8245016a05fc1d0801d002e11a424b85d109c614ec715878b105636cc7209247100d125e19884970e921fca28cc1fd0469125e324837506ee13dc042914507be207c2d190188743138c0d88e970f1a1e5c37387431d1e0e8475e8f2f092e1fdc1818872892f0bfc3fa43a190be14740d88e970f1a1b9c0e2814706ea14620bfc245016a453443340b5848a215c42e83a1092e15940d880b50fda1a843f892330cd2456c41087ea816b159429081b106ea0de4299828502fe37ec40188d509ee4504447833121fe02ac05c80b7119602d441e45338aca003c00e828508da14cc0698dfb0d4211ac3a5c0b917c105fe0bf8f2e8def0cc487f4565904e1f7414285648cc3168c69b45659bf61a8441544978742215c42e8497104e1f7414286a110560cd472f44978742215c24b891911a20a146fd86a111a514ce279837506ee123c1ec83db046233d224bc24510ae0e8400784ef06ea14b425a8021096618ec0b38625028e007475a849711aa1fc423592330172034c5f0449786ee1a8489c8497111e1c8439d8e8e892f0ddc350913910fa356c447446b91aa48cc57743a1848a215c42e8375074211ac74b851d0f1a1b9c7238147092e1466277924e892f3a5c3cb8743241a2462235c4e310461f742778469170a38ac3c7882b0eba138c1ba800f00420ddc00e80170a5a12d425986250c76466c0b391390ba10e8642b824510ba003c010801d002e146423587dd08d20a143a5853910561e5c3a1866d074235542e843a18ca6217428c83a1100e15947e0446b8a320ddc0d88e970e961e343cb86e70e863cbc0e38e8f08d61f6c3f885330fc111ae0558e970f2e1d0c747837708d61bdc05c8497107219845778533100119861ba8379016914ce27b9138892f0dd41bc888d016a20ea231d2710965091642e8857048a14b41ba846309e23a2c25a84b3028e189424b84e308d214cc8cd865b0b52222c9288e2b118d14ce0078021003a005c3dc87bb0f8638a43908e4d22b63a5c415880f24a2356c2e84497848a14b41ba846309e212cc31284b5028e3a2c93288c510fa1a9c928865b111e1eec3908d5a88c74994122886710ba138c234853b10ba11a43c686e7061a051c231843b0fe5118e29686f1103a10ee28e8e46861b1e3c29683750976189431d843b0f7e1e3c735875d0a5a3ac4186881c88774a2c3ff430d829a21e2122d265048a233c24b91d910b20dd42d48d3310b60df442f4245a4ca1a9c42b92650a5e091446888c30b520dd400783790042007400b866d209620440d58e970a3a1e3437381c70a663f0a122c85924ca215c76b91d910ba1984616851908c614d43c587910f5a431c89d8e2922b62174297830906ea0de42ad855f004200742d48533086610ac0668129023e20ac40482450cda0a04923904b1d6e338461782b1035610ec678830d0a0d14ce2e685e124f214ca89dc52f06ea003c1bc801d093a48b2863c85724ca217461684631dae14d43c58e2922b6) (ReplayFast.packedGroup 6 0x25d440688889183003400f816c917f05547738d8313d9227644e901a917711c41be84048fbb48bc55840b1806e1f7405848b7847e4574457c0a703b112ee29684ba9147050c0df489f8016050c6ef40d18032002c068489d80123c7a44cc583206d225e0a684eb2441147e1f3851e912709f408a810917a5223e2f784968233120408c8d488e1b0064674420b86463dcc19440018002082a359c6730d6314bc59e46af8a2206ec6e684328b5f0cc46b585af06c504e63248a4d22be05247bd804d0d5e1acc358870d027236ac16f485b89ee3d222abc2ff0aae1a841044557a1e213d42ab85290d4a216a2abc01711263d542868d9b0106155c3f0830305fe43c4350889d112e226427a8083030a06a418282ff111e0cd419f8ab8913b2b2c5778abd13ba3c6c55648978d42005c4498f550a1a366c04185570fc20c0c17f889711332b4c56289e5156a1c8c57c48979eba037427a8083060606140d4876f05fe223c80e89df155e3c6c55f489389ea224c7aa8f5d0a1a048c2a04893851a43c427a852910b71a8442d8d9b0a8212340748a41148a3aec525488f85fe2adc325830521e22b2c4268017028e0c0c55380e920f228f4446c7e1159d222e0a78d811d3504b6288850d0196121c077842d007604b2443c4a30a06070a3b1c4c521a51bb605c86ed0ec63ea478a48858b5211fc30948818a3a3c946a8487d9dc6197a43dc5fb0c06324a120c243208209040de851490f32f745c047af8482200c121456ba2aa0782274d14f0f5e37921e2c4e90ea639ac1e24021869e00821c0c56b005e0e0243bcae70676290243ac5691a7d21ce23a896290db151c88548678a5e10c22cfc0250b3d217e2958ec690bb14a48b4485b95ae3a0c521485990b211ec570485988de11dc489485789da4322059c0b3192d213e0038fba909306c4591484380123e3a41dc59d05e520be3b5878e903f15dc2ba84b2901b14747c4480989ca0cc472447f5866238c23efc28512151c264b3833312f91b561ae83068d5b053440445af8e621ce22adc48507de3eb47a245558612369a2a6c6ad21f914f601d8232889f0efc384444b809a0424035437984920a3a12ac44f04aa0dd21bbc5470a9217c21bac44b0a290c76009801901e90c6e35b85d6861b0c7418d4117850a246a010c1b92061005e00b86a1022d005e08b80170d4a215a00bc30d0da61cfc08b881d10da003c1bb83790ab615542f8844f002e007440f80f50a7a489c010884e861b045c40e800f06ee0de42ad85550be2113c242885b0fbe207c06e8d651019045e00783790ab60ddc2aa8867022e0dd442b830d0be2207c436844f01ba03bc245882f10b23c14924430d801e045c18680ef06ea4982186c11706ea215c9308867001e0de47c088590ffe1e5c3a1837708a2121c42d851b08b220342a687f5061a213c38a899910bd0c363fa886710b21ffc3c686e71c8e3cbc0a3830d10bd153679b8185109e077c747835110910dd608b8867001e0de41ba882f0a9a122c7c0913d01ba1fd427281751eea20322a6c375105e045c2aa855b10ce003c1bc837710b211ec27086a30be2207c436844f01ba121c42d851b1cca21244068ff105fa05d43fa4375822e003c07786d4822f15542a6811710b216bc91c41178fbe20ec433848106ea045c06e86d58d46207a1bac5390a3a203208bc83b022e13bc049411790ce210c42d851b0f2e1b543ef883b09020dd41bb880d0172045c03183df0b461a8c436864507d5210e41d85550ab6003c0a986a30be120f628e8f5a9077219c3ef848121ee1e5c3a1883b06d2215a41dc857050a1f7a41cc099023e11248c3430b879e0c2a002c03100091d261a78f988e1300ac3844035806a1d223f5c4d90fd520ae275907a894f137c25348278ada3762411c25721e50e162b8838482730ae409c482180c62e623fcc11f1e9512a626f84a88cf319e43fc47f783261fda40fd149001d20768a5800e903702a490748178a5e221a1f4c4e707d1204e284921086df14a48fc40ad86de02b23dfc47b0f7d203e2968b04901313ac842480789ba41d2402c52b1ca50c5e0c08316900706f48cc451f8a3e4162400c4dd166d1ffe27092888ffb139477b47f98c9e355a3fbc0791cc11fa629291fe8fcf0cec88f4385806a0e12221c68d1d3e110a3f0c18500f63ce23eec03720191e0e33c8eee8e9315c485481f884130dac1aa4001800600041048d3e8d971a743c143918a560e42362c1ef0012007405190be8cc326544ae899f1e3626e2299c56d21e9125e86f846b88d617f43008cb888d7324c2fc8c9087671b2c36243a1876a0eca19bd26d0a4e3cf48954237995632b42fd8ca682ff147411b40b5868e03bc7014021866a0d8a007c533001e1a8c23580b510ba03a401088bb10361f9c27183b701c23dd42f28181240a2212010c533001e1a8c23580b50ab603a442e85550fbe11b42f9920510ce39dc19b8848801f217405a846b0ab615542f7880d10da219c007802109c63a543c587651c5210f41d0885905fe05fc24b446b8ab6155435085ef08d602d40e6885d003a005c35288bf0bd203a407b87e701c23082235c0b510ba11ac1ae882b01d207543ee446b816a0d742ad85550bde14c40e6885d001e007400b80e901ee198491980d30e921fc47dc846a8e9307543ef466186ba)) (q (ReplayFast.packedGroup 6 0x44a40c28e330ede003c0374ce18b463b9265cc4851f5d325e70f830680df01bc011815f173111be2378f00959f2b3c5624c9186722b0a628c3391219312612e8be097cf21ac5c7c01700452dfe51c8b7f154e35f439c4b8b81de334a5bfc7df23922a9a5b4c35d0672445c51d47d78c961f5a5afcf4f1ac12c960d6833b12ed156e293855a92ef25dc0984af995262b121b2c33902620d944bb87390a0a39ea57bc33922263f52578c33515a12b3e1988ad295630ce44bd4aa183261e246e5925e81fb192c80f818101f91e960bc87a4952f053c26f863089b7136c9394a878c6a4562533c8b719011dce1cf845b0ee529662938a47890a3d124ddc66d0d3d063e0c79178915f17dc87d88ae930f104421085148d2b128434a48338f42209a40bc50d03b11ece198897c8dbb03bc5b443d781de0f5a34ac1550fb918c636e907a8aaf408c07980228233046404988b50d2a13d431887b30aae24644198a471ec2037457c8ac1102e13248fa873f15e21b4c62c8d6515d520ce35086948aaf13d42ab848d101314a42a045578f66155c8788aeb15f22bc45238817205640722abca471e6e155a3d9c0e912320a145498ac08def06b419990fe8d2b22d408c863115ee1a5474b878b1b662b046b18a471e6e20ca34acac10fea2b3a332c0eb00c118c617f8118868b06c437b41af869e380a0cdcf09038104664c381af116a04640cd8309068a1a84324817915f20ce430b91eb05320a143e9891921f21dbc5bf43459c02291a0d7c987033606bc70f8ac0835f22d40d7811883bb495c784926a835f1a8457c8e19148d066e45a81190d42312457c4119930e066c45a81af068a24641428f91017211e454986170c6207744d68119065e03747018a4683bb24641fd8b8b150e2e3c0dc84d51d1a0d3c0ee84cf09a6427c83b8be68c6324642c48ace868b066c32488b502f20b540d7852313760d14184867315ee39e423a90571a8a0fac82f878f0f2e1a5414c80630b461d0c1979257148e06e457c8a9715623ccc1448664868b0d144048ace868b19240bc852316be3a3c1988ee90e021ce439d873d028e2c9439386e70eba0b745718f2305222a8431292248337261c45a81af15ee066c48c85231eb5066e57b81af0c62066c5608ecf01ba03bc1a285e5240a2dfa1a2ce790f161d9484e8af08337024c57b8631068a024c0748a6706121a2c1a682f702d6066c52c46318c62261a2c4c1b10b1118c65608af7159e203417b8ab088831b6436d8e290dce3bb47d8437f8cd2110214bc7390e7a1c9c3ae8e6b05c20b748cd915f1ef6013c14b85a50b4e18c41bf87b298933ad456745cb87ea172a617d04f04e92e9e00b8f3896ff2be42f48af096fb143c288832696c302f48f94ae3836249aa221c5e908852a7e32285a9174d06be57b81af13c126b62718c2e85eb410c5c241af85ea0bfc0d749a18d3a328a4cbc51d20c125de05b827f21fd06be0d78ac10fea22d60498ada906b157401143a58362496217ac1af15d60bd44c3880d1cf21e5c3a18adb1562495c9068a9713e2246217ac3a5035e261c40682f515611aae3fb8d8e874b06bc1d28ac10d56261a1d2c6a307491aae4048ada874b2b044c3913115f106be4f08acf035e0e9435588348407033c1014835a3fa3cdc523483395f238c440bc33915811aae1d281af05fe2b6c5718ac0874b06bc17e83a50d462be21d2d133148e3bcc56041af93c206bc567434592ee2be20d7c3a51c3e19cc45a8987074a14c457581af1cf21e2c6d986a7240a0d348198e631c7a06ac2e28a4702ea005c0748817123217b48178af0835f22d44c383a505aa05ac8fe868b069a2ac40cdce790f1e39ac3c686e709ca14740a68c490382066c7938ef7038a0d14012817302ee20d441981af0d5525de56d9163148d25862348fdc916b261c1d288b51c3e2b3a45ac2f5148e428c55848b3818a3c5a3d7c27d00c6168c332d11b046910d620e827a874b2bac0498c5113c225845608e790f2e1d0c297843516a2495c54f85e10cca2d8433683a50d1119961598694886b39e43cb8743086a495c52686250d662a5a21ac2b3086a14bc5bf8665069e1c4452686251ae61acc2ec87ae8ccb22d445981791cf21e3c735875d0f161c9c2728a7b1eea2bfc074814b1232037c09c443582f239e43c78e6b0f1638a439384e50c962b6c83d8339029338945be819f1f6a052416e8665086a44324b0c53112c2265c4d089ad0a3a26ec29b878f0f2e1d743a1919b24ae1894359897698a327844c38ac11cf21e3c7358db7156130be5c282851d4d30b6142879290b7021442d4c1f9a4e333412e8c0697bb40043e94ba79daa1f8a5a3c5a9073e1c925a1c6690a46110623183e708812d065018b3f16862d047058b46973313d40c281a89703149c763437580ba14541ba8ba6870b40a41c24b3d83e207ac057499fa1660fbc4cf4b3789ca3c9a582c64907d5291667e824b19d91b5e27881a50dad27b630d8656933f001c00880d8933342f411a4995899613342d048d58ce60caa469c3bf0b3d23466348c810496322a150c2a114e5233e3398fa2919b27147798a2c9197210c00c80090a5a432425d84ef2049232671681fa918f06b40ba8e43225d193e00d91268ac346a452442a78ac2193c01182a70c4523162a986552321230e5468a89139a) (ReplayFast.packedGroup 6 0x1b2607b86a115dd0afe2d7814d09d614941e28d9b1dba03dc93b84ed037219cc36491eb106a0cbc84888f7057e243247bc5af01ee0f1436491eb065e191429286730372145427691211ab218948658b7c8d9314943508d9b09da2bbc376891c8b5f14941e28d9b01ee149427689830dda236215fc1911e9e19e419282912196189415f9034878b16bc36483c5122607a451c45af8d920f1407b88f712261a2c3228eb50b5e47b4744891f0eba1dbc3f18b0c92271b2441d48f79076191447b876f1c3e2abc5558aad19e22a9247bcaab10ef47b4485483b8d422ad2364c3c5107647ac34586c910ee20ec32283c5029a13ac27685a91d1236dc3e087c30e7a1ba43e98d9d0dc20da477690d30d1a131430185fd078632841bd8683243920ee35086c9078a05343ce880f89d639ac6db8ef70b522a0a3cec0f715de148c0a686e910760712364c3c509d603dc27685250d921dbc4078eb523d60cbc85590c90c4a18cc33e90351c461ee43b28acb15921e74566480f9b72116427686a1078a03dc2928aef0a46203c47b900115cd23de3748ecd15a5203e70f86d48d930f1407b86a10d92191475a880f1063243c8f68ac8901f0f1407b86a10d9235e493b84ed0a4a203c48986ed15c1203e41a8645029a13b42d4892d1b6e243439e86e90fa61f8c0c8867924ae0da4776891715fa04c43468d610bfa3282364c4ed0a4a2bbc37689450b5236dc4b843c594a60f1449289811b7211643b784ed0a4a4004356c7e313090f1607b88d909da149449686ed136503de93b84ed0a4a03dc2478edd218a39541c38f031086213c0ce86330d0610ac860802307e204ec1e240f792461a8407b927716421ab44ce86c9156a3ad40f48a4f1b3220c43398db716be1f8c52b46c991ee07a449346ad9642248c35086c909261ab48f588770c8a053427585a91d1236dc3e087c30e7a1ba43e98d9d0dc2495c1b481c11dda434c09880ab0d1a13142f086031f060f0a356c6c91642248c350880f150606b443b86ac901f124c0a686a10b5236dc39e86e924ae070409880ab1446178457a880f08ca3172364cb2109da248c07b85251b72316422c86c91c3223fc6d589028d9303dc49186a11642053493b87ef120a25140d68dfd0d5a1bd457f85a912720cbc49786bb0f061f143644b219246294e49284c112cd2496350898a92471a8429280f724da23645298923124e16a475a8db7123e1f8c0dc86731d8e2492529c0f724da244c29280f724da23640a685a920da1cf43749257038204c405585e1148e294c3f1891694a705342d4906d12e31cf43aac67b06d103de79e80f6878b158c1d4859507b103de1e286a112e203dc4ce875523da191452d499d94a607a459040f789da04041e28c591b7214946aa84b3096e432c20e8843109e3ef407b8105044242024b8cdb908b225c4260892d136d0f1636a86a117360f1449685af96163ad459043c5933a053436a8b9b09d60644350927709da14948ab8d55096612dc920885706f606740da85af078a0a1490691471e221ce439d84c50eca38a437381c11dda040c6ab8eb51f622d5a6abcb591712355c76645af87de2bf47db43c5820201a41e2873d06c60cbc2d74d55a24213ac3128fb3050a3c4a4cec6a11aaa2674496c47f125926764ce8eb5136d355636a8b9b8322040493b84ed0a4a06e43398ecf069619e48a990911aaa1e0a4a4c9491d6a24d23f4c4ed0a4a430406988430fd121d61a1903e9027144440943ff805221d21c0c3ff0701129e29084a6904715a44114a19812628621c8c4f107210a660bc829895e318ec8a143e988fe0fa219bc493066d02565788afa80a7025402949ef850a3f22233c4671e99017e79e8c5900bd04165cd89ef02120412712c5a91fd125c64968970881302e42044e1b9bae0f82708c0e11b6936066a192528deb1494276876b0dea358a1b2c3390c8a0d9427e8e1a907706b452541e989d606b40f4833b0c4a436484247838a4a13b486588570f0649040dd818d064a195441d44c1867638fc1b191df028e1cf42608de50eba2742496c52509da4802480c92d1c022402499c9391266360449b4ddf8a4a13b46ef4e0ba452486439d86250dce463c6f24ddf8ed61cf47474dd98fbe0da21e7c3cf06c536de3ae906d136a196a6d5d0010fc5363e8138e5a9b0335b43f14d7d9b8e48ea6b6c52509da11948004d6b88be149427691e71fed038e0718e4686370c6c3824d5b8ce618ec4fc8413229d18f631e92408c1b123c862860d1e051bb605c84790a46483439d87410dce1bb479a81c08337066c92b4b5f892614941f78b8123e206ec45992751b952a863398aa116bd355e27d843e95fb195457e4d5586ea0fc431b8d6c8f271e4c73c4d53830a354a6a8cd6113f134f60a683a28cf70a1448e43258cf60c942b1488fa29e123424a849309d2409474985470a92223a1c8c161072134de8f281ad02ea37fa699c4791fad16be8108d6887470cc41d185ae99fb37bc2e04cf1867243920a4ce790f1e39ac3c58e290e4e1394325833902f2052476f4b8b8a1a06ac86a44bf8746386c1b184c7097e3baa41ac14d0a01061e0c28e33037219cc5c581870a2a20d41fc4acf86ba0d545678c9899db133c0ec4817902e15021b2c13104fe0d92674c28f1915051617c835480df051466981b901d6))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac31581c1094e065c1df80ac82671dd408c40e381760594071811902aa3b9c0998e090ef616a426386bb21a6066c29486490d420d846cd82ff167d0d8617f907e833714a40cd8d9b0d4226da0cdc6a111b9038e05d80e282cb02ec08c920d246e3b9a07bc0bb0231038e3228e09023102ee07b84c101ee3ad429280bb1b360594071890e8177066c07b816501c63ad405d88fb14de29b48f78ebb14e102ee07b8eb50d16038c05d8525030a40448e681471c7e0cbc487881d109a1f820cdc0f702ca1a2c07180bb1d6a43c42768c591265059607b80e309da149475a8165241a1bb439d86e70c1a2b2a0b2c0f71d6a038c4968ac881ef1a841ae819b01d2038c0b280f71272382c90c85230c4a39544a440f782ca13b4292920d0dda1cec07b8aee82cb0d740cd80e901c605944a28939066648a493791de8337066c1b085251b360f121b0c19b080207a405d84ed0a4a06143508db9202211648e6815b08121dbc3f789450fe240042ab873d1eba0cbc33d8360881302ec17f80bb030a36e424c8525202247340ad86a1030a38cc292901106ba3d840758be68803066c05d90f1078b1a8448e433d86620e8c74c81471f2e3eca071c0bb05fe038a14ec1ad155a2abc05c8479011246bc6ba429b8bd2184c3d387651c5210f20f4c6a11495066e14286a109da14941b486ed0e762bbc373860d0d4205964968ae681c70d7407180e902ca3804486416582ca038c1428a9309da14943768abc82cb038c1428a9306d224b439d86e70c1a2aea071c1e90c8a066c05d80e309da14940b28d9b11f20ce42808ee1028e1ce439e84b71c521d7431290990cb63384481416583d2066c0b280e309da149414d91ef1b72116414e8a6514c23aec531429d8c8a0ce477087390e7a38a4800909915010a6e48088f911fe3b84238923483d31a840cd81650176038c292890515de29a46cd91ef0a4619245418a8509ce16a4238839f07ce35b46b5808310fa1da43af827d0bfa3d9a0cdc4ed0a4a059407186ed1485059605d80e321e223d4071828506d224b439d86e70c1a290207bc6e70c19038e33980bb09da149438a81850372387c6fb8cd31e6e404428a8db9065e03743658a99014a0f9422c805d236e0fe41ba8f3d081a103c26b84b5243a051c31286330b26190424b827d06ce485439c84bd09ce1d9421f8e3f171101762a8855d0ab2195c26b805d067a3c1a05dc6c901c63ad40f4829b147a0a6c29284ed01ee28240a386c901c6100475a863b24ee059476e8e551b362adc0c88f4f053a04c405d819a853b0a7442682bf9e5635420b2c6c901c603dc5048165028e18ec93b82bf09d2153c1e28f39065e12fa1e2c29b0d92038c75a864510610afe14d86c901c63ad4322926d10610a6e36480e303d203dc5048165028e18ec93b84ed0a4a35cc15f83c508120a6c1c584bf0b7e0cbc71e440981ee0afc29284ed1412051c36480e3080207a451d44018c8a13ac30b83390ed641ec3e986bb0d261f14300918885370a6c14e882d15410f1615f852509da03dc31d84b31ae615f436480e303d21914504814724ee1ed4359813124ae12fc280873d065e1d747318e89078a298215fc0f70c7614946b985cd0ce61b24071864509da12cc1bd8a0902ca051c15f81b92076409428a8d9b07ca102448a890d18a2148c30b876b0fa61d7c3498603080110261428617157a11e47eb873b0db61b4426490d31aca0cbc7df40e38d9213ac07b8a09028e1624350870115de148c20480e31bfa0bdc534440988121a845694589881203dc5048165028e18ec93b84ed0a4a1a843808aef0a4616246cd87b51b72153c22c888f1e7209f419783670e761cf437390011c8e2d622c4c0f70d421c04577852308121b2429284ed0c7612cc1bd8a0902ca051c93b86f50b1224e472386e70e761d522c4c0b908f216247d588a10e761b6c36884c921a620ac6b2832f02e22cbc06e86aa8deb03dc35086f48e0303dc350863b1caa49b437ac2f70dea24bc4968b3e8deb102436486491bbe24e48f68b58881303dc50481650a4a13b431d84b31ae61a843808aef204a1024098838b03ba06ac2dd4409881203dc50481650c7614946b984ed09661c0481286a124ee2b1414e829b10d62a82204c4090d421b2437a8a4a8e03102407b86a10d9228240a3863b1caa1acc40781310e7a495a204c0f70c7614946b985cd0d4219cc36484ed09660dec5048165057e06e481d8aef204a14546cd83e5158a148c3b5875f08122472364c6c90e0224923b3d1fb1bf625f2380ceb512f91b2649284c112ce03dc31d85251ae6249427684b306f628240b2814720760afc8128d9b23f62ac41b3898311b234cc39d43c5853a28240b2863b09da14946b98d5b1ace06f46e586550762472a15fc1b91ab503de15f83c501ee14946cd84ed155a1bb448545af8c8a1d9a15fc2bf248a0f1215fc2bf0b5e149407b84ed0d92386452186ed11e91b262d7814d09d6149415f86a101ee13b43ce8aef1cd61bb477b8904857f0f1407b85251b360afc3648eb50e02243a3b3c3e70bd2117c22090d3098a1edc7e58e390ecd1c0675a84ed0a4a1bb456546c9857e16bc29283c51b361b2435084ed0a4a1bb4291814d09d624e40d88e470e02391437286e90dce131403187651b6e1cec2d183691c2e182c30087b71295) (q (ReplayFast.packedGroup 6 0x13c46a9417783ce07940248ac30092045c02a82390cda3a2c08c84dd0a42222448d8ad1068a05dc05c86250d622bb211cc6490092045c02a83690e721cf4393875d15662b44744880115ca046427b852d0679079e02a80491e6e2bea0f2c04915f50756024910680df260427790ca80ab01bc02a819b9d2e1e5c3a1925680ab25d402a80fd80921a2c88340978bd2258202ac09700de015407e8e8312cd03f68fd851d09c61c243ca40bb83fe09ca02ac09713160154329806f032245cc2f280bb05ee25e205dce970f1a361c373878b0eca1e3c28e8ee7023225f472381472516260486291a71b9e260c4c2839d1fc1015602a8097931602ec741806f1d2e1e5c3a180968177259c70f80bb00dd038e144899881773a5c3cb87430f1e1d74010834f037219dc79986d5053e1c4411d9129012e25ec27186490cbe0da400b85a304fa07f44cc4097a3f60da202ac05500df01244c440559d2e1e5c3a183630f6625ea024c35d009203a4037804901c602ec04b891900aa0cec798890d05f22362071c09701c6242a04bc04900de0cec05d8119050a3cc46fd809701fa0c0c4be40fd812e01bc02481cd01c62dfa04bc09705ee025c03780490176046402a833b1e620c0c4bd409780de012405d81190a422c94142833b1e62075407180970c8a1a2c2948979155a0a7405c8479155616a43e586251ae61734347409789ba0cec29485e10d661894557848507de291c21580cf06f63fe425281530ee217943484055867606b43eb83171cd216d430c805480df1a8404b80bb023201bc02480e3124e24e48b888dd1c020be449740978d4201bc02480bb02321484142809715de02e407e40ad86ee156a04bc0ad050a02ec08c852100de01240d6819b012e25da0cdc521009214a42f08a47015603f637b8ad2815b01bc57a8049035a1be404bc33315a501be1e280bb02321484024809700de02b4098406f81fa1a8405d811900de0be44c540978d42025a056c1ad24ae3c2492c409780920a1457c406f8092231c37780b90c4a1acc5774049812e0c0c04b804900de02ec08c80e312ce0a6417b8a3a812f01240f2806f8d1614a407180bb015a13d42a081190a4201bc0cd8d9b103a0b041b081b10cd2456c19a87d10e661d640f3831506e616dc04b915b0fb21d0c3e9875d066a1374322865f206a45ac2d385a504710d861818b0a858313742d482c10cd20cd458042c1a1e21dbc3228e890eba1f8c44d8b5b20e6201c0a38b98833702b4071819b0ec108e631387170471066e1428dfb00de02b4071819786062a9a037c0bb015a046429484f50c8a038c6fb8cd3065e03740cb8d9b0ede43c40378d53028e2ab44039065163d065e0cb80ad01c61d820cbc0ad19a603746fb832f0176046429084dd050a0dc47e782850c8a14a405d84c91b4a485439c873f0b46189472786d31ae61acc6b285df15d2413457040ad833614a475a80ad1b362b2429480ad1b36065c0cd80bb0232038c70f8299157502b616080bb0232065c75a884b121e0a1405642c1817604640cb80e3058240ec3ef890b107e02b2160c0e305820a6448642c1850a2bdc42280ac832f066c29481971b3626020cbc76723f619cc0cd80bb02321374071898112f2236481d897b15620d948fa81971b4a261431285a30d660dba0cdc19b0ede02ec08c83611d6a0b042d48deb0fc62b32160c0bb02320d840b98625029e066c3b785a9100e0b046f581310fc61acc574436183361dbc3228e890eba1ab20cdc0bb02321914294819b029e3ad40b9862508020d842d482c11d12201c6f581310f7624d43f18d870bc21ac449b84a70a1e32e21b0c401033602ec08c836102e618940a786b3100e2452200c20d03350a6e2d4829a86e304c44bb925d0a0a3e1439c42c18c8a0b020cdc767033640ec05d811909ba47ec5588fce8337066c32280e310ed0d86322813105833a246d09256841b19148f640498092038c3508303156901be339806e81ef3de47ed8b9880931a8452580f700921a842948d9b017604644c58f2f236a1ba426390d115cd012635080f70ede14a46cd820d009226945ac8b5d0b520e7c39282f7165d012681d80f70ede14a46cd80bb02320124577898b16821e94573404981ee39d4267915101d619cc29481b90a2a0fc471991290ede003c4f88131048205ec46a8ca1053e0b0c16084130852008c85e8048841b038c1ae8c97162103de35080f683cb038c51c40f781ee079410682f9159d07960f2891c83d3143c3388f4f0be240120f2c67b017604644c58869015905ce290817281ef03dc350867a81ef038c0f286a101ee387c17c8a5a81ef079435080f701c607a481d8973120a20dc05641e9931e21fc056892683cb07941ae8ce883cb07941b0832f1bee07a21b0c3c50d4203dc562852109ba19cc2948649242a0d9c312873b1ae61ac437387370b9a2bbc05c8479080e221c202420d81c62ad20f2c0f709ba24940a787db0d422244056892e81fb038c41d40558fae21d42c7903d0eba191426e865d01fa18ac1b8805503ca1c3c10642999d6a1374322833915ee3f5414c86bb0fa61f1475090f8828b05147aa419b81c625e20cbcda3233505ce0a7817282ef19240b241739c1a131c8ea41659dc61972056c14f0a4213747888369098e05cc0bb873b0e7a47543738d871cd6) (ReplayFast.packedGroup 6 0x1540ba81ad1bfe477407e80bb012a008477c40fd80aa0d74024805301d205d427581171e262aca05dc04900a60d7402a8175035a008427580e91bfe0cec5b18aa3129a02dc13f88c7112e3c4408c8b27028e14b431d8d7303f62f8204ac04900a634dc02ac0951d2e1e5c3a180550042059204ac19b00ab025402a8e970f2e1d0c92b80bb1d2e1e34373878f0a3a00840298a8d1e5e391c08c81470a5a10943df8a9081773a5c3cb874324ae06e474b878f1cd61d74010805301760d3c33b82f71e662a2c8af8f7b0f5e1e4a05dc309056600840298a9b029240ec5454055812a0acc01080530092015407e80bb10ca218456881b102e62b0c38e917306d217940ee873b0e7a1cfc57686e70eba1eb479781190c7639545728e890b52191c321860f0cb6174c2e7854482e70124568805309d609347478a970c621cf408c81470eba10949018ae481fb0154010805309d601240dc867705ee2b0c38e87110fb641040a7912d0231015602a804902e5015681d830900a601245618afb1922015205dc02111110256010809501763a5c3cb874302c902ee05d8e970f2e1d0c92b80fc8177014c82b8e31017605c419781ab03b5059692b8a3681fb008454440958042014c2758049012a22245598ad103621c7459181dd06d23c4c08c8aed0e7a131c3ae81651d1218940bb409583aa012407e8a490ca600843a48ece8043025417b8020812b0d7404a81c103ca03a451c41e58382079474b878f1cd61e2c6d9802103aa194c02984eb042206b493481751c0e3bec3fe8aa71be604641978147002e242c42080690a5a40bc555880313e62abc3c491a68423070404a8a388383079474b87970e861e34373878b0eca147401081d50ca619b4029809520ae199c8518e31029a203405d919f06d2131408c832f166e07040d585030c4a09f4296869f00c6043c05588f51d9647840958a710d6645520f2c049156601241ae809503ca03a452441e5812a014c2758049033605d408b8f12812b008417b80210322014c04a8e970f1a1b9c0ea917306a217940f28e1f052e084408c8f2f154d08460108191012a07541a891730bca079470f82970ca63f8c2968211035606dc0da8e970f1a1b9c28e8053038a051c3788aab1b9e27cc6eb42118a5a00840c8809503aa0d448b985e503ca387c14b86530cda3f8c74b878f03c2412c2e080ef22aa17cc2d6855304220bcc8e987bf15550a5e74b878b0eca014c82b880d017613140d5850303c2037407784451599079601081d5012a3a5c3cb87431fa606ac6ec80bb9d2e1e34373851d1cfe014a04ac04906ba2a54010809503ca194c8b983511c3e06447f18e33115e42ac0ef80ef01d6003c8be8023051202ea04ac02100a6012408b8e1f012a0da47e9873b03561b9c14b8e1302310a5e01080491c3e02541a881171fa614440d58e3722e62acc01081910092014c0ca81df01ba0da439e8e6b0eba1cec37387390eca1794275814d1e263ac40e2906d0382131431284fb0a4602ac1c684450b522e0c2f08b83170e112421841e795a6203455a40958092025457d805300923ad48f58b0e82e72b4475a8afa8043014c01081730a3a3a5c40687f50f1a2a943738f2f1c8e04640a3852d084a1bc455d417380922b0c010805309d6192469e8179237e3a3c198829681c7189431d87eb023101560bc8feb06c5008602980fd03aa008474b878f1cd6015455b80e30232389c70381711d1a28ea071c8470a5a079c3788a3b15760e0c57f40559d2e1e3c735875d0cda014c2758edf149a015478c8fd51ef6051c312832f0b46046403184bb084a1ac44fc8dc5204a001c028823504fa1e4a010c01701fa0754336805309d601245688ac310c63804524834f0e2206e401081e704763ccc14f81191faa05cc36f86bb0c4a1b4c3e286b303fa3c6457685a301c6012448d91e9035d079e38a8a870cda18ec29689f91aa21acc2ef86511b1e3fba07ec053032a1b5202ac0531d2e1e3c7358f7b00c613ac3ae8f190b4605e4324878b0e4e3b6c170827d040e1462029c05306060152029c1e7053a03f474b87970e86014c1e7429d81fa0a7482e814701fa3a5c3c58db31ac61e5c3a1878f0eba14742718055154a211c3ba8369158248c4278852d1d4a4a2c25a862515760dec32e865b1efa130c2d186010c16181c55e885b0eb62afa14ec0fd1d2e1e5c3a1805306c62da407e8e9700a61e346c38a4b14723b9c08c8a3b0a5a0154278805301fa3a5c3cb874306d20a143398363065e1e3c3ae878d0dce147427186492336197c31288f50b462e2c1408e870a2a28dc52086b310b6204a14cc5f90cbd066e0248a4882ef395457240fd80aa0bfc029804924ce2922029c0fd02ee066c029424d86622b4211cc07b1e0d014e0bb805503ca08e40c28f370606092445b817b020207345338ca10496322c10d822f044231dc64f8e9d0b1a2f84029811d182d092e124824b049a31a481c8be0847305dc024823906ba0924674423984fe246a0cbc0d70a56352a0bbc05502ee08e417f8e970f1a1b9c28e8055032e391c0a387f5107a361c4868303154a354c77384f11581065e41e890f032e213400b8e970f1a361c7188ee7065e223211cc0551e6e07520bbc17703cf0bfc02a417780922b0c02a817703ce0c0c0248ab315a21c8c1d18119028e))) (q (q (ReplayFast.packedGroup 6 0x21e45f88d911ccd0176029805501ee06540a6836d00b904ce6308683097607ec6e38bd904ae314a07bc14d032a03dc0b581190266315c0b28c61032f1a0c3178c6282cb092412c825b049e314c6af83ed18a903de0a68195049235f40b280f702ee04cc5f8418799423124634417789da14a433f86830af6453c42b813d08260772099c6a506f103de6f2868301ed03f686d8c54816f0684846405d849200844a080b7188e01745f040f798a6318412e8bd880bb210c7d3405580aa0c1402e405580aa262206bc62501a3051c75240b1890e0fbc8c68ec680bb03f402ac6a500aa014c058805d01d20344124919280bb017401081331551017693684ed0042017479e8c59041901762768249016e36e45f0841d00ba065a058c05500a6008402484f5030e14a42a0811908b202c406b8a5114ee055426e862f017a22fc2ea8f7081af014c02a80490162061c27a85290a82008406b848d058205da06bc1190492035c068802101ee2174160829c81ef092406b80d1004203dc60281e51abe18bc606828f05a209120f2cb1506fa2c4a068c021049902c627a8187049200848788f3d18b207940c2829b01a202c45818b98853b17d4605429ba1e213d462c80211e7a083405b824905060a3c5fe424d816e02f449e418789ea092401085251afa0934878881d23de49140f281851c66404416085f501b2403c0ad8187116e0a5e6688c0b04a233aa126c24d0492035c27a8d7d0a4a0a3c5f8908d0af636fa126c4f50492008479e8c59041a0a0c14782c1042317d467d420d927e2a7c49d41e594f22a7c53a41dd8b76178a0b2c4ed0a5203440cb867d10ad017633e914e80ab059457d4053911201543cf805300ba01540ee86a5041a05340e6856103c908360a68175035a46cc86986250db61acc70e41dda42e0156029805d00aa077407e8021155208343cc8118841b05340ba819500420794197864521a63afc220862515b208341a08ac6841b149442b800b003213b490e92770ce6398c3c1868923ee40920f2c175035a37e427e86451add07760ee805d841a014c02e821105fa2bec20581e4842301744c4420d80ba03f204ac2b905b9017602986a500ba0bfc024405d80aa008404a805d068607345c640958042093410682111666118404a420d9e7a0832126c6451d121ee47cd8ab8842306b4010832d15ad08360108ad483cb0dac64c41d581560dec6c2405d81d224aa029c0530d4a292402e80530d4a0bec0ca8a7303ca07520f4cffd17c1079629681950ce60d1c0dc8327038339f485384cf1eae4322029c053022d066e3f185a92415014e02e80fd00a607740cd8e1f0381066e01081dd0a5213b470f819b0ede366c9368db908b22b7c01082c10c8a2b5c2918ac7036219a41bf868d17ba2d9a0cdc021151e06540ee8e1f24ee13b40c8802103363b747a7820d03d224f44a187e51262148c2758f2b03ca189481a879b0f7507a614b84ed03223d3c76e814d004208440d88669049a12241d3878103d207942588c5d08f22b5a126c4eb032a49dc0a680210499084676e84ed03223d3c0ca9277029a008444a8211169a3cac24483a708f207943c084b118b9083676e92770a5217848628e55041a0674761429789da06447a78edd032a49dc294814d004222f45aa8f2b0362079431286330d06158c1068aef1e2a1ba43ae8e6b1d6108361c3848f1f41066e0108911029a0a5c10681951c3e00840cd829b0fd21d2c5b2429b89da31620cdc14d032a0a6c0cd4297832a00841708b6c838304640e0802110922d52126c24d0b5e3c5445886e91e561d744e881e4849b13ac0ca9277004222b45b78f2b0bd207943128eac842300845a785af169907960ca852910ae06d489683e524ee004c00c8de5229e0114153801f06f613b40c8814d0042084432281e5036219a41268b8115fa0fd42b18edd053a0a5c49e429d80420a748f68b64849b06c48a7837b0042093449f84630fa635b449d8e55168624f2126c1b10c8a0084126829d23da2dbc72a8b6683cb00840f28930842300845aa81b107ca453c1bd8de509da06540108943053a2dd472a8211081a2db47de85950b5211fc0348bc685c301a40cd42c18bd22b6214bc523052d0a7629180b91e2a11e4375429b829a00840348b4b16ce118c12687d109f61e6a14bc1b11d9a141c372424d88da11043b1916c842349047d241e5804219148f68b4b1dba3d3c72a8563169a0fd42d78b4e83bb065418341d5832a1ca456841c781f2062a0e0c64521d104ee09d90c883372ea47de8c4682ef17d465141499e3a1dac3e9405d80ba05240bb8a4905fa2acc57d819b22662b420cdcf1b158505de02e80fc8293262402ec05d029105ce2d484e708fe191422187e3073e0a6c3a98109078d025659a885d166101763528021147e01740b286a505fe00841aa8f550356025202ec6a50042059402e81190c8a00847048aa880bb37dc27a85290a82334c70f81b90ce6465422c81850d4a40448968a99014a01741fc848f15aa40043f18ad882cb1a9402a41498d4a012208bc021155103f60108adc8177262c4bd89791e3625f204acab9158e2d14554405580422b7a029c021147d01264bf802180a60d7402a8175035a0084024851d1d2e1e343c7879701d21b9c7358743038e37cc1b4810f24ae241a024c04900a6) (ReplayFast.packedGroup 6 0x361c3ae8e6b20ae1b3475884c516a2189429685190de22d2c72a84ef1e7e2d343db8b4e869307ec024420b81c6045c0fdc6a3012d07963c78e6b03f502d60718116812f079405a8e790f1e39ac272809701c6008455481fb9b122ae20f2ce1f01c6025c05a8021155202ee4068ac6816b00844bf80978176038c04b80b503ce39e43c78e6b09ca07ec4068d89156d02ee0718097017602d60dc83470ce602d4853820b1c460c9c362861d03ca1acc40d912d14e502ee07180bb012f038c70f83491db203741c181e71cf21e2c04b838b959a203455743838692037476c851d1316261423480971ce507ee5529131154d0796835820a81c70e2c18081e50aae40ec2ad80e30d6607ec274811883f72a1c1a781b90ce644a438a912d1aa2204c32885ed1cb507961808021158e0bdc1c583010a6206c42af85571cf21e3c735866d03ca07ec4158fd5149a051c08c8625084a1ac442c849f193907ee3368e790f1e1394010892b03f6046431d852d0d622ccc1f4905b07062cc20fdce790f1e39ac3c686e70fd6053c3128ec90d6215720f2c55f0cda155c73c878f1cd61d743c5872705ee0e2c18084e9023218ec29686b103ca05e4415864922be3dec0a385a300c61df41698291051240b411a41e58716157c18082f70362155c27481190c7619b435889f90a5a13940108b3308ea07ec0fe828903c907ee055920903f5157e17b83010ac239e43c78e6b0eba00842af8b3b24063f544158b6d070604622b0c30105ee147401089930f0e26c22afc02122622ae221fc1b1158d0e2e1c5855b069e10fa2aec0211faa2cca274ce790f1e39ac0108fd515710e2e2ad866d0602155c17b80e31cf21e3c3ae878d0dce00845478ac7157213a457192030a5a27e456b8ad50bb20e2a2adc30123f9155e18080488a8b005c768443f89aa10fc3884151894205422a1c02124a90d764cf835c8963024c2584139827220aa243c019113d095612a8452854f157c15341b789de1daa096c3ef090e42cc76381b7036a04b401145198a3211ec5a5451988d211d45a78e851699143619f897a8a0f29f401089ca8a03143476244fb90e62572274c9d9036239e43c686e71c262b6a1ebc0ef07ae134c0ef43e988fe01a43ae87531cd63e2c1f444dd8c923822263c5472115130618288d688071ddc2818402897f06cc50244139212104a25ec02113ad12ce01089d2896329ec01089c8894f24c401088e6894b23f401088de893329d401089c288cf24ec01088ea88c316a423344478bea2eba222c1ad14d5110e2a490c285830b0456f4441991a2f8c0878baa8827104c53f8b3a88271f9c209443f9f1a380a21ec4e7240d104e8888a5e881f481476785e51ed5102e3248f4081fb008407e440988da37b2200c02113b90fd63d5861487db16a4034847f1be90f3e01e89d8878f00844de4113821a044c5c8411182222f3a1e2c33b13790f0601089da874700a41e0912307fd0cb623a893c82eb05d42728f7485db0cb41d1424585da09121bfc37f104905463ee869502a225421d1cd21177e0efc68d438d9e56188c6b0437f804222e2120c5bf04821e121b9c0111bcd035604e80d4848319cc12043719992338c1288c0286df3a745f0435d800e4672121c2490485094e129835c86cb0e1c6d741098212322a1b1c3b5093d0d86488802111c10d762a186fd0a650d162868d5c804b013c01243438a163f1a1a0cadd0042278a19eccd104a633aa196c32d1a3a0f045de432d87760ef45e04317862e349a190c2e306a90c5618a8d22862f33341298ce6862b33941298cca861b43ec09542fd8a56207a17ccd1319960ad462e41e19eca0782177c09306022012084c109182d0b86190862105610ae605e89bc853b00fc0238432804b0094035429b888e0c347ff410982122ea2147c3b509310a361da839684bb040407a42578b8a095a060c0c10dfe43ca060c02d0181095e1319050849b00a405f83fe848b0bbc26b420d800601aa0f2c0b704e507762248d92832f065c8b38a11067227d20cbca05143a0cfc4fb417793b2275c19889d482cf276407ec9d7066a279207bd11d13c9036e2e38ffe817b238407089de816f16fc6e980db048d01766f7851480ab374c6e4405397ae2f942518bec807b00f455986a5022d010e1248d730d123f7c65f403d80a6015402e80bd01fa05dc0ca816b0a5a092407b867f0d06010c464803d082e3e7428a404381fa014c124805d00aa02f40bb80f70086065442180b68267059c7ce91c081ef01540ca816b0a5a210c029824901ee38b401e8f9d0266399c339918302cb05ec6504133849232fc40c8d91225903f6029805500ba02f40a6813303ba315c0a68119032e31840b2825904b6093c2978c5301fa357a0eec05300aa017405e817682670924296817718ae04cc124825904b6314c5ec8dc7113212ea0bbc28d0d4d02f60ca82490a521a9484b816b108605dc05e80f724da38b205ec19502d602f40948db8817b09240ca816b1afa210c05e824917f636ec6058c09045e17e460f40bd832a05ac1248d7d0a5202f41248bfb02d6210c010823f208236446b9912d0d5e2b5a0b2c24918c2096412d824f18a6357c62a803f113202746b9918280bb01540ca805d02d6425a02ec05300aa0654124852d212e210c7d3805d01ee010c05b40f78492)) (q (ReplayFast.packedGroup 6 0x1a9401c80b505f60c04033809313aa07ec406800f21462972049c067060202d404990a103f5024e03380b50072024c50786a3036f1cbc51a4093816a13ac049852d00ce0bec01c81b7038a14b43978f2d0d46289c6a484ef105d07160ca81c50d4623ca0dbc8e7170a1bc43c781b7140d02d6180803903a20bec033830503f6003c10588db12d6138c35180b48417003c4be8f210e5a1a8c4b941fb8d4600f20e8c4c105f6024c033830512c6255c4aa84e30c9212043518965067e305433487cd240e189428d895b1caa19820e2c1c511c90726011803c8387070c4ea41c58e5e235a0e1c9d7067e27920e0c2cb0ef905f620d843481c7187c8e1401d9cda1ff200cc01d0022002400c80e2826711a424088ee80731a9401c40f199920ad46874039812600e40dc83470a5a19cc09940398072278c01c89bd012614b43518039060a0bec07889d51c5e1bc451384ef0ef21dac72888cc81e3492c4b240398d4a00e4078817d068e29220bec0f1012614b43398039149206e4099c327060a0c040e0809280730dac35286a301e2019c17d8133029a00e4312906f237104ce0788305131103c6182806701e204cc31280230a3a1fb44b3413386d600e6049852d0ce60a1c182806706020bec01c40f186d6024c29686730d460a1c182806706020bec0be80399ae61ac401c90e101e100e62968d730ce6420486584ef0386213c8e181330aa600e439590b8838719cc358852d1ae612ec812918b000e002c1568553042a36bc11a417d8c4a138c74a878f0eba428c81a898a81e33a8c0ff877d1f3a3f32072c6050c1233da071ce631a29035e2159067085903464b4896b1e3625ca048c091134902ee011896d149e428452e40b58122269417a899a8123147471a8e65132101ee29781d080930ecc07240238092070c79b800f804202d456384e3036202d4024851d0042008c007838b00f602ec29a878d0f1e1b9c3ae80d101221bcc7238b33028e3bf48cd4091816a06c4011800f071601ec28e84e30042012405d85350f1a1b9c3c7875d125602448cd40d18a3a3bd4862407b869202d4010807b023102ee240832d218a0e440ad80f080f707ec554400f8046138c0d880b50092061428e80211c66392c04280bb028e003c1c580d10232035c29a878d0f1e1b9c3ae817d247e197c31285a31caa0724055807b1c4222b41448a2880f7392c0ad818500f602ec00780851c6608e407180eb043604aa0bec0850c8219248e388830471035e23a846911623df45b740d18692008c1c580491c96051c0c280bb016a00840688469135103460108b1709ba2cd2011c4e3016a1474010802316ee14d43c686e701a2051c21d40d181ae0464011838b01a214742718021016a2ddc58340d7804614741a480b50042138c5bb838281a314742718021016a2ddc29a878f0eba1e346c386e7069201245898b311dce466c08c862501a2391a048c0d70389008e1a484e3036202d402481850a3a0084719838b0106082c08c84f100f614b47a88d53028e0e9429a878b0f1a1e3c39387310dce1c843ae9001114a22a445588a716262cc401187e1233618a431682930c92012c19781c9057a0b7418982d9061e197c016817d0cd61634048877e874b116435a829508f60fbc45588a71635082e1a4820a87070e0c29a438b85fe0122105c021016a0e2c1059048871702d401083838f1a361c7738aa881e31f94234832d01e224fc0798d7a81e311642408469065a0f6c49f802301e235ea196c48106590d261818048841714c422c86b5052a03bc1f7845303cb370c1eb41c3816a47f20b8cc2f04f5038e0118dd70cc902ee0779212816b0c14024406f830a01ba04bc5f91a0d01be0ec917b07c50126010806f012e012473c80b509ca079205ac06f1c3e025c0248021017501260378048812f02d4037c6a300de038c04b83470372415c0b881da81c70bec0718e80812f0bec03784e5012e147473c878d0f1e1d7473581c3029a20346c489291d62024c59b8625165639542778b2d243a0dec23b8fd683cf35a415741c3841601bc07181e70692230c1c18e790f1a1b9c3c58e290f1e139428e8aa7036219a423181c320b63e541c580ab155a179429785e102a60fbc219906315560fa46e04383890239e43c687370f1638a43c784e5028e024c296875d154e19a432283e91f2a2aac27790c5096a12dc556837b0c4a02e420285f90cb10d2673c878d0dce14741d28aa68417025c071890a80df1a8c1a483470372038c339832705f601bc4cd84e320e23a5c049878f0a5a1d748cd8625219613bc3e789b680df082c17d8349068e06e4339832701c6238c4cb878f0eba024c29684e312f6466c3e7862500dd0d26351897d012614b40d8851d04161bcc1a489b91d2e1e343c786e71c8e051c86287bf136d0d261058093069214b428e89970f1a1e3c373875d1c8e051c25b862509c640d21a4c4ef130219143e7420b812e23620fdc1551101025e10581fb012e00841c18349029a203482b8edf02e23a34594438383f6025c336802103220d443298fc11fc60e0c0dc8ecf01ce03bc00780491cf21e2c3b2849f225a14b41f285c30b5a1ad420786f116cd127e0fd820b009239e43c68d87029a2c6408c4383812e19b47e085e50ca6064410581fb00420d240a68e79101a1e2c3c6878f0eca) (ReplayFast.packedGroup 6 0x197614182811221195e6b982768c9f07ac0f7819c8c8f11b423f8b668c871a0c13d41978392065a19ec33d1a59113e6798bb919ee113c66c45b98b8a16e40ce40bda232008405e463186da0de2317c4b3131918b623a848111d9188e340912c8b770b0c8e9456782c6488a0abc6870b76055c33f842886030c042b345f18d0e19fc2d64567804e0db400782b302f5114e2288453075a17c2056cf3d090a45946dc80ac80db0efc2b3802b00d904ce311813308da28ba315c5d515d918a66508c9f0c4f17e46514623826623c2310ccaf18f6113c65a40618996133c030461f896627aa301c60318e511be22e8f46822f206c2de819c804f009c08b425189c211ba060c25101810a2e339828a8573040415c461983fe2762177c2ef001d147e871819c88b7116c28f42d98bba0b622b1c243001d0f16846827281c70ba4071438d83e218741c840438086158a151c50d07190a7e00786a684f72fc413d411382d20b4a088c0cf0221042e14f82a3060d041e0858bbf0226041c5d041ff80420f144f2411183fe09ea085c10b0221174e27f842e86570f9419541138226224c5df41139126044a0d3cb39004627da0d1c58f025d045666a83bf176d04360d181a70b39041e0868107172d042e08585d282232f4c08a8110817f02fc69f43498ca60bca196c60f065a0d22307c47508f22502196c60f0c1a054c196460f96e6054c306c60d16f211b44a0460d890211a449f41c586d600840e2460398ea17ec637433f89c60cfa2f3c0211405178e0ad8b8e8bc300844b245df89ca1f1a2edc9e900422c222e9c89317a6040c5ff434b96a6008450741d191aa0ca41a590ec838b071451784651449071623d84691441025e04b81c50c0e07422e7c2f706a90e2e7078a0c849309241c545c38492233a098c249232d035e06b813085970b2c09842ad855a04c2049c0930261137626e81308407080c098417182e204c20bec17d0261006600c8130801f003c09845b7a44a04c22dad27f026116be124871e871b0e3409842418492090206ac24901a90bbe12482ee893f127c09842bf857e04c20d0c249034116b612487bc8b4f0924327435d84920d722d2c24910d916561248ff48b27092444c44878492121a2c7c2491bc516261248fd88b0f09246e3457b9fe604c22b1d0130261158612490868abf09248d6442d885a04c2207c40f026115761248dba8ab7092480642d184920b422abc2490e0d14d63a281308a5709246c843a5874a04c228cc5db026109c6138813083ff07fc098420584920812133c267026109b6136813084df09bc098426b84d604c2067c0cf026109a6134813084c30984098426584ca04c2131c263026108f611e8130818f031c09841fd83fa04c211fc249047d036612480d884f709ec098450d8bbe04c2139c27302610a2614481308187030c09840c9819204c211dc23b0261142e358813089ff178409840cd819a04c227ece91171d13ee294868889d3436c0b242599a46332c12c8cf48177328463482591915005e00b80ba855b005c15644dd802e1aa203dc01700f50ff600b83fc80df005c037412d802e04b21c6c017071902c600b80b08983005c8b741e1802e078211cc01704710c9600b8324893f005c6a842bf802e0afa23bc017116511ae00b921a88c7005c7b2443b802e284a21ac01719f110b600b91d0881f005c8be4405802e1e221f2c0171b950f8e00b90be87b7005c81343b9802e3caa1d9c0171d510e9600b8d608723005c2b1438f856600f21c5cdbb04f10e0e53b802113890dae35a8b6b08ca2de21a4cb771d6625021a3c4e3097109d60f781f104e90cfe6168b8481a3034419dc02110150346068885284eb06e446a419d84ea32fc09840d186da003c09881ef03d632fc8e781ef001e04c40f5908d197e109c4208683167a067406888c0864f1acc09843138a8e0ee2187c50b21690c3600b81ef0bcd045e08b89d284ef37a48e986210d11092e43c8277026105ee0bd8ca11902092c645427984f22fec0984305947a2b4c19d8ac685f70cc474782930e721d043988e4d061a14da098c9cd060a273417d813100423c3c54742fb939a008417d8a8e861b13fc27e8312860b008c44441c584fa07140e842f596e6008451542eb88d211d457442d98a5a18dc40f838f0b0d0b2e29691e2857b008440a8dfb10510ad617582e906450ab60f78f4285170ca417188d4850f0d0401189d284171a841ac41fb818a0fcc4334097812e340c68485fb1a15025e04b86050bfe343204bc0971a09074669a86030c1234ea0e2c6010c1634e20e1ccfd0be506de2bc8db0800315a400040d7837a08ec46a40d18a5646c205dc5951e55024e00d800d01a64712048c8ed0046251a033c6450c922b1202ac055048d00e65be80d70645003e352830500ce0c0417d8039001e024401181fa812307ec048880d012625ac71a86a31335024e40686a30e5a0342048c0bb0d460242007c00f0d4a0c1403382fb00721a8c0db89630126283a0dbc9d709c61d3c0db81c513f6280c28d8475038642da0e2c4e30e5e28b425c81c30f161c9c83e41b78e9e138c35284fb12ba259428d850d216d003e007828b019a17848318229036e125a05dd0a3017502464d1896d09c602420dbc00f051600e48318277044e0c3205ac5cd08d5024e0db8a00801f)))) (q (q (ReplayFast.packedGroup 6 0x270428384b10a4244647f240b3833a09e405583c700420cbc13e800f01660d84010827d001e02f40d980e11b6a074c09986fb0d421f648d18a3081c311b470840b3894e282c23680e108121b3a048c00100960244007820b001e1a9c336850b004e42bc171900a812303441978001009613fc13c80cd0156003c29780b30d4e02b41a784dd01e6024427f82790096000400780b3019a13fc35380ad069e0aa485741459b7a42ba079c4f5200502ce00786a10cda0d44143850b201642ba048c61f096624842ed862f03622c747c387d10fa61b9c8978119218a0fa458940758f1e1e5c3ae87430f920d9c4534001800200c602584ff07f631a415980310e0a1adc6508827190100c60fa81f70062313a036c6a10be90006339804b09fe09e4067852f01a2000400981bb06563b1c0a0806d04f20674066800f22ea423c27a82a480db19cc00081bb0652034427f8279019e004c1958327001e36b2000c0d1064e012c27f8279019a067426e806d00ea02440078625061208bc53980b305aa083c000815502a102ce30f862f0966248408c86ef14a1024617f83270096024203ac327009601d4048d0ed215e009a03ac4ff04f20c9c31986370096431406880cd001e01d4844841d1b7101d6353920507b60a92036c67303720742025c4ff04f202cc03a80f31bb6012c19381b911aa0bfc164404b81e613fc007807504f20674059804b050e033c0b68ddb019a01b417f809080db003c25f852f09fe09dc007828709420fec1a58a1b039219b417f850b034e37341498d11070a331a025c0d109ba012c0678ddb02da033c29792430822454c27880c701a2118c16c8f3d23ae107427f86a1015a065411682ff0d42003c1fd85f506aa058c1aa82c1032e2f14697806d1a6103ce03a80b309fe09e406780c7019a003c07986a10292118c26e82cf05860c9c794860d028a05a43f9863d09da0e1c15f841d076216746cb86551ae23d641aa816312220b043238cdd19de345c16b8cac82c7008407e80f71959052627f80f300ea02cc13c819d04ea003c35080cf01ea22f413a88950a5e0c0c17b81690ff6220c276814881eb1a8413e82bc81e70b3c233408b81e60f6c71d4075801e0a7c18284ff04f202cc04584dd053e033c0ce86ab059e05b46e6863309e2003c06680c709fe0c9403a82ff043608bc8dd80f5093a0ebc6a7917b02c6362c19140f5861e0d1442f80f482c714bc33e831c81eb23541a9408b89fe09e414f80b3011603d422c800f06fe034400a8147019e031c1ab816308ce189470a81ec88cf003c1824357819e003c35583059efe142a045c01509fe09e406680b3019e069435581691caa022a0f6c119102103d627f829f002a003c13c80cd018e03d4019c37f006611ec09984811af6119a019c0d1056607b465b8c8518de30745d6803318f50a7e27f827901660a7c1938305059e2c0a182c4ff04f2033c059829f064e1aac74586330d42003c19282ff06b60c8a129cbab18f2320c635825318310a7e27f827901660a7c17b82ff1bb5071e6dc9243250902ce27f81c701661a8405642f3807a187a019c02900650a7e350800f06ad02ce27f8279019a0d3c0e386a1001e04f409f88d50bea0d64059830513ae1a4465641c7827a04fc46a801f09fe09e406780c7019a0674007852f07f60a7c336850b224a261c28a8415038e08b4117821b059e0f741a9865305e60bfc34e816b0c0612841c28cb319621814657435386160d4c0e28ca6838f004c0e3435786ae104c64c46aba4e205a219ec279019a124c18b833d0bfe0c5206ac12701a907762cd883903ba09e2354c07b06c10c461da83108d4b15d41c646978042287a22fcaf308be2bb2152c49d02663272030c11d024a0182102c205193d0a8615282a08bd713c4860843a85a32e9c168431d863a03ec0df8ec68b9717ac2e5469588ba159491f469388c64542348c0210581193630e864c817f00b405f460d8aa6152c1dc850a8ac7050c28a42978bea0a5c160802101ed110624a8493072d0db608c860d096228cc82f8a188603069422042ef8c6618dc1c840e581ca34843038cf485a3156c1f1407b8d220c048338691060202740f7836d001e02ec86d82ef05a2158c2a885590b8e01ea177c69106020db400780bb21b600fc177469186da003c643800f06da096c007868f8d0e090212dcca11916096c5f0468b9d823cf46e046818576315a326c535048d00066208c43189a0004622456b89ca39ba1bac69706e90246048834082ab055408c415182a227821a7c0132176062a192d1c305fe3772048c021067e239432480910f9e119a048c5310d4e0cfc27b80910042239432484e305f638142538919069e06e4296921d15e2488a048c02111ca192427182b30cda14c4068818505f638142538919069e06e42968edd070e15ac048869f139e19343288625064a3504752467b92b2008c4d745e395ba12fe01189d8888b12fc0d88444897f12fc4e0416182c2178a102c03f0af208121a4c351069119ae09e8b028ccf141c23a838283cf3b3c0f3434983220d22332c11913c1183608c89fe826704cc010860c8b27164c12544db880a0d22254cb8f0807029c6d442f3880a0bca089c0b90a46136c6ea837d080500360f8800d003e044a139c4a91b0644ba05bc273016e09ea330c0032029) (q (ReplayFast.packedGroup 6 0xb8c67b8cd919be42b461542e38c0e327a05ac0b521b90b665d48c9f077e326a02bcbb900ae33da0e0c2cd038104ae09581050d510b5e2c690a483b30b4430481d885a333d42fe8d2483b317ec67d4057877e33ca025c18b0186049c01b840f08c601cc02b81d9234a012a167cbc31a3e0efc69442c5831613f2160ce2501650afe6dc868a857b09041e242bb83fa07b2158c3a70165038632c85cd01c10a4e2d185a91dca02ca0f2c4f30165078e14981e50902078a0e8c1d10042271a154ca5508ba1db43c641db946200840ed42a5880206aa0afc19d024a09e20accb9902b2057c5c7407b80f6199a150c07b0cf5042e03d810a853f01ec30f429780f60e0a14ac07b0a0d0a4e03d860e826301ec098428780f60bd2140c07b0c31066603d819884eb01ec160417780f605da0b3c07b02cd09ce03d8dc284ab01ec185425380f62e4a11cc07b1ec108de03d9184841f01ec6d6420b80f621520fac07b10a107c603d885283db01ec18341e780f62cea0f2c07b16e5078e03d893c83bb01ec50b41db80f62dea0e9c07b1355074603d8a78839301ec59a41c780f62de20e2c07b1361070e03d8a1a837701ec50a41b380f628720d5c07b15ad069e03d8adc832f01ec4bf418f80f6297a0bfc07b147d05ee03d896e82db01ec1ad416980f62b7a058c4730161058e09e928482ab01ec56c4153994a31a415d8c46829301ec7b14085810a02ca0a2c45b22c217e43b9413385da04b61ee80b282273cf405940fd87de401405940e980f603a207ac07b097a2b1a079ce5d03b903c67538d4681c3189427d40bd8666177a059c3c100f62b52058c14f022502b603d85e2812301ec55c406180f60a5423a847b0d2d012e03d81c4806301ec1a0401f80f61a9a006c07b13b1000603d80750bba003c00080310d0619fc025801f0846109c06580c500c2024472a83dd010a01cc0068b8e8123000400780750bba1a0c33f801f00c202440188423015a3274058847706ba0712030c06102ad02c61bf80e908f61262056c423193a07140f286dc812300c400f80c5019601d421384170846012c33f86830bba176400780010a5e43c4350914f001a150428a8061171e071c1ae82d3012206fc19082d081230a841c882130bea2652025c22f0095018609e848705a500c6000837911a1003e0138031012214c41c7800f21e20004013807b00c20f140ce80cb0d0619fc2148f9d01660a044ec4061800201ec00790f10926009c01880d1045e086c056811d1cea49b4265806102d6365423b85f5067a1a0c33f8487015d02b61838279052e1a0c6dc876f02d6186405782e306e1003e013807b000214bc05686830cfe003c058865d016733043408a44816316541e240ad833a003e03d800e812301ec01886a680eb1cd400040318d4600c2025c8d1000100c6018817b000100c600087350002003c117803101061a8433680d10a5e0dbc06280cb0252105c213843b193a0f7421481c506ba02c4866812d047222747784031860e086c007866d0a5e1a84018871106a23f040c8834921560f5c46281c28063000410d822d045e003c33680d10a5e007c06280cb0252047464e87350852109c1ee803106d602c45a488a30bca268426d403187ba008417689da803f0dbc000400f86f2000601880750cda142c350801f0002012c007809121560514143409180ea19b43508001009613fc13c80c7019a0674007852f07f6009c857821b045e08b445189871d8e145420a81330c422eb203ac01f0002003c03a80b3193101d627f82790096000400f80750a1619bc06780c701220b4c17b90ab0561024627f8f2901a2118c0ed4075809613fc13c80c7019a003c04880750d4e13d4056900301f101d603a863b056613fc312800104f202ac00780e1116a02f40b3897f087e09ca05ec01f09fe0fec05e40e180ea0acc27f801f00020fec07e80bd990631ac655883303ed01d604884ff0cfa007c000804b04f2031c066800f0a5e1a9c2988027079e03f403a8dbd063a40840da91248123012c0078091017a1a9c29890af05e502f627f819d003e000413c800f05ee1a9c10d822d017a033c00783e301ea214a05ec41304a632aa048c09109fe19f4312801f000209e406780c70156003c29781f1017a18ec64c80fd02ce25fc45a82730356078422240bd8c3a402c6de81e702863b1c2fa8987046e02ce07e910e812314bc27f8279019e19f40ce804b0002007c04881f10876003c35384f5211d0246181800f1eba0bfc185802700eb03c462d40338b620c6a00fc091016619b428586350c72189400784ff04f203340ce801f0d3a1a84197804b04fa14bc1628f0b00660fbc0a9825508b201d404584dc80eb0dfc03a90f6806702cc35084ff04f203340078091033a007c181804b0cda142c1628f0b043608b4117869d1d5627e434d80cf018e14bc01980bd031e13741bf8023101502f607c90cf0756168423540338d3612747fc84f9068a00cc1ba90cf098100ce0ec803308c502ce0488001001e173a00fc52f001e13fc000809104f2031c06680b306b219b434e85cb0a160c742978fed1d8e0eb40df801f08d502ce00784ff000202440ce8279019a02cc1ac800f088a078c197827d019a02ac27f86a10cda0cb44fc80bd01c22504474911902fd038619791191b6902f613e800f094a) (ReplayFast.packedGroup 6 0x3b9435485bd225a024c0dc80fa818b2ebc0878bea812706fc0eb8301007a059a044ce8b01d219cc06d867f049501e676081eb009600940b0822100f2030c438810880f304ac05180a1014a092c33f912c80a717ac0c184a904f1012e025808900963de429686d6809700ec113804b00a61e8c2c0816b02a6009a029c053044e00ec012809300f102ee6c0870d0cfa4322049c52d0096014c113803b010e0e5c7af854b1ae6009c84085bb02a5012e02982270076009404983971ebe3de42a782cb1e5214b433980bb02be0a242da8071013a10d402540bba26a0dcc02a8278816f094c26b409380a6089c01d8025012502d617482e68127021c03cc22d02e1014e113803b004a143429e918b21ae13bc1ea8053084a0b0c043809300f208b42a280d70a82007c336917f016d024e116809280a7462c1e6803b0a7a1a0c068802503da10b46e788cb080900de09d877c804b0354029825b016a027401280370b5d02d60b280538d1e04ca01bc03702ca00dc093805301aa436c05d4053816a035401b812700a602ec06282cd01a502d601b816480a7049c06a80cb006e0314029817b01a5014e093803701aa014c0ce85930b0e1a2405a830e82f7158405d4037824e00dc06281a1026700dc0128227000100de0938025006e17c2093c0d504b603540298241190d049620d823281ab00943188087058101860f581ef0001014e284852f0a52014c06a820500c2396401f40d58d0e14b429780d51d82014c22c85290d5231fc09280b304b6088c11283dc824b11f42398286823b1aa40f18479004218b414340d581aa1a1c05d40d58d0e014c294852f0a1218c422c820500c240147c08c4b023a0922030c0b300c211c4143405380a602ac343818701aa014c34380ab04b503561118024816b049c01240538a5e014c63f8687004a049409381a280a7035431880d504fa02d4294852d0a5e145c2848053143206ec0e190490baa1e343c887370f5a101c45d861107ce02cc2f2900703b9014e09985290a5a14bc31585d515d614b4297851709b205ec3438685028e014c760818682f7008c82481891afe1e3414b85030e6e2d8206ac68704b502d629780b50d5231fc13f8bfd0c6202d65f080b50252327205acbe10d0e14bc0bd8259033a035405a417b8a5e13a2099c68717d104c624480b282473cf427682fd23ad047e4dd801e81d30eac3fb917b03d903665fa8bcb21fa2fba04fc4f7016501ee4df8021031d01d60bd8021129d012e13d812700ea026c13d80bb019a21bc327804b00f5026e1688cb680eb09ec05d80cd10de049c0ce809d0192193c03a8c9d00f709ec05d80cd007d01d62318693115d00fe074807a80571a7c00f402580ea00fc012802b044a026a015c03f004a036412b809f02ca15cc01540d999462ea403a803f01b218c464d8025007e047460b8c9d077a10e40598d77020b277c010815481b30094098803e813f01d4012803f013704c40994025820a1a3c012402b80021622012c18700ea00fc04f8025044a04ca012c459007e09f40f980250b9a047c12f87190f522ea404d8bf9009e01d4602802b0202048c5e880d9180e0efc03586bd0e164404308411f807e2ea404d811f044a01d401f81330c6204040918c33186a234c614411f9752026c06c811f18ee040c2cf8c9e823f01d416c40259752026c03a80d9007e328409982d9004a301466d8d1d0c6204042cf40258c620404091811f07021d3436181b7004a30a20dbc3810e9a1b0c3a3411f980e46ac5fc40d9844a00fa04dc217007d01d604f809b007e06dc020812900ea36e415f80d90aee45dc20a833680eb00fc0db8129013601d41128ccf04ae059206ccca1199e095c18a8605062d01d601f81b7023a04a4020809b19420dec03a80d90c4a1a1408f81fb00021574121823f03de333c2a88693003e0d9490280e906da0e2c14a411f808216b203ac50f0cda19c42e1845300ea0c54175862a81b3010408f868901b214b486b9177072a151c2a48ccf189617ca0dbc03f0442061c04dc09b0d1e0416082836e81ef03dc0108274820b088401f409f8c6200fe08281b7007e026e02084270afa0e6c2d380d90136027c2d283b92259055e1ef80b2807f06dc082824f0afe00fc34381570a2616b421182290265093e0db810520ce2342102c2eb08bd071e0e38021145d06de1028105017600fc0db855a840b06dc084c1090d51080623f8cf482f70a840bd41d98772047a0dbc105194202d407281d90aae08020d1cca119ea096412790db19c902d60d18ca1016a04142ab8164834704140db82050922068a102c0d9013a0806114819c836f041401f80ba834704140db81a3033906de6458ca10bfa093c10081b719d5080608281a3813a110c121411f8a5e1a22082c25b190e04140d1811f083e090208fd0e10d0e0af2082c6a904b604142c78c8681a714bc29586888133026408f863104d9026608f8201046a00fc133827119420a0c67b8cd919be16342d9856f185602643fc820501a50a0e08f8201046a09c41718ca084031aa41418200840b0fec227420198fe0fec20e844e823f04a408f823505da0bcc1028201059a0bd424984210846007c182c66d0d110bd601f90db01b2026c17a815719410bd6127860719cd081601f855f12a60812179c12919150bb613382711942))) (q (q (ReplayFast.packedGroup 6 0x2440cb8b47020902b600c8db90231024e2a0850901de1144269881680ef053401081ab00ee00640108093028e02b2049c2f7060611e400c809306f61fcc03b8118812702e47d587bb0db6006401081970126024203bc14d054a148425082f7004211e405c81d509be02440bc81eb02d2222c32585030a0a01dc36c86db0d7638a439b87c50d1a0a6420341eb8d420062058c021032e22d405881aa83ab0c0c0d8c021032d053618182f700320084350823703d607c408c8521036206040cb814d03e506c600c830303d607c408c804705ee008407a81970362148401080190d4208dc0b584eb029e075401181f38c4a47520eac0190a4e10ac0ea843083e304bc3f941eb86060bdc01081971f2202420d3cf3701e9053600c8021028e053c056ca091169008e2848fd08033008c01081a7015a05fc0cb814d116a006407a8e8b05fe009c396809082df11a4082414d8042069c011819702de0c0c0134023806239e43c686e709ca008c010817f1df6279c4d3814d116a009c00c82f704a907a606f80b283cf1a3c13441e388360a320ecc1e91915026e04d887b192a182465e41d7a40a03d204ec09d2205052e0a5804b0165074e0f280470a81070620281c083a30ac4084845483370e7c23284e7033507260d18e92838b0094066818281cf039c16241c38b02056a0e0c0e109ad067e04f8085035103c6296818520223a2c2788ea523621c6c00f866d00ea19d40ba828d038200da031c4bd038600940cf80cd0662139417d84b302f20a9425c851b08ea03c46a2827d00c607f40e2419f89ca05e40e4819f1cd61e3c25c8d470a6e116423481d08393139419881c901e20d9c22c846908ea1d04726853703a3145c08282a502d63d120e4c06309ca0bec2598331004a09f40fe827b02d60a9425c81c58f161e3c393875d08163db48af41c38042120414280f10662275a0e0c0df011106fe031815683770ac4228410182020a3a0dbc10106c505960808164836b040424d40f9820203e209ac1350d51043e08786a882130424354407f80fe1aa2043c0870d5101ce03986a8810b021435440cd819a1aa20d1c4930d51068624686a8825304a4354412182421aa203ec07d0d51047614486a880e301c4354411b82361aa2075c0eb0d5103b607686a881df03bc35440e781ce1aa2061c0c30d51032606486a8807f00fc08e408b8a361a5200ac0150115066601282a2832705ac0ec418f8a3611ba00cc02300310636012860c831300942e94187804a15ea0c1c16b10cd0606012832682f700942854175804a0b2a0b8c0250a3105ae01284fe82cb0ed424e415f876a0e4a0adc3b5073105561da839481670f84059414b87b202ca09dc483016504e61e980b282670f54059412f870e02ca093c3890165043e24880b28213122c059407f80fe02ca083c3c90165021e04380b281f716ac05940e987a202ca039c0730165039627780b281c30eac05940df875202ca06ec1d30042257a06dc1c9004227f206bc5e10389034e2f381e681970cec0f8406f831601ba01cceb900710316012849e8033031428e802103e202440bf8181035a032c01390a3032e13c42718e970c923bcc389878b0f1a1e3c0b480dd1b661c9c373875d0cee00942968d4d2336197c19786251dfe16a400c8327236212dc16f80b30096058410380e8819700840bf820b03ea031404883091d16065c73c878f1cd61d743c5872702ea060428e8e710332052c35480df0271031605d80c50a62007a062c0250ce60b2c33c8021069a481417f8e630bca0f6c0aa8199076e1aa205dc02102fd02de0598d9b0d5102ae05984950d510286322839f0b52139c3f18fcb0d721d7433180e08107020c354409380ee3c8c4da882a80ef00847ea88b480eb009429784ff0609011e24780b2806f00941dc80da8057011c760858500ee371427781eb004a0aec0158679006e0ad414581bd07ca10148e3403783d60094156823b080a3d3a015c0c5004a01dc15d8ec1008e161486b82211b8a07ac02580370efa18cc05083b9074a032c0158253238d00ae02581eb008e3b046e2858521ae01dc0e08221004a0aec06280a1077200dc3be82ef0c660e9406584ef06f602dc26883a70792024c0558d4301762e3c0cc802b052a01d414b81d109ca146c154402b836a3c2c2e0820f0055024e125809308061724186805d1e1603fa05bc4ef016d032e0c980d281433b04023858521ae00dc3be82210452371427781eb00960ea47e28f4f080a064c0c680d70256032c22680a10c45035e023858521ae19f46a140c5804a01dc15d8ec1008e161486b82210452371427781eb0096035c01b877d018a3d3c0c9818d0d06032a062c6331c2e009417783a50d42092c2e280f7012e125435480c5192900de76080470b0a435c0e080771b8a13bc0f580251b1a210c42780371e9e0ee415380db874a1a2206bc5851d82371402390d700ee07041148221004a09c427780bb088203560728ca081a710140c68d430195024e0838079825e1aa203bc04b008e3b046e2858521ae01e404984ef0efa07ac03b8f5103520884065867d0bd5032e125830d0255024e341877c8113194426b40799d82056c6c68e8b008e161486b8dc509de07ac025802500f200441d58229043208840748e1b0ff202243448519243e425400f85312126) (ReplayFast.packedGroup 6 0xac0208279001214a408085490b0235cc1234101820200ac0208279008a00ec005827d08b20dec0af8a091bca189431985a91d5e1eac44285e502360ab41d6822f1f8a086c0f68ffb0b41046e01382af215d027613d819d00820272088c5a921ce0fd2086c23501cf3d4c24b402b83fa000401540118022039a05fc48108da071a00cc019017d03ee00c81508183006406040df80320ae206ac0190501033e00c824c817700640b340b180321742056c0191ba1026e00c89d4813300644a840898032279202fc0191379017633a801e807b016412e401583ca13b40ad400182d6000400a803d01a90156297818d00ea0ddc01b403d802a003c000852f02d6004c0c18f4507e2008c01e84c70be6333a01ec189025e16a423f8d20802b08bc00a40398b22026a00ac22902d6003c010800104f6080400a4021803200f200ac025018e14bc0b580430aea189408885a3001e000406880fb07720054858863f0a3e0e3430d8021079610ec20281ec804300e419780ac802b14bc0b582ef06ca3e82009c0250041003e0b58025019a003c08e822704f5003e0008025019a053409a400180aa003c0128001002a098c08e862500ba09f402f8099027611640b583fb045e08b404480b11b26131c09784ab002502c63138ca08113196c3e087ad0c2a184c2d88c71004a15b45e085d70f4214ca02fc6a1008e12142d480f7110a48f43d54015802a003e00c805d053e003c85740158a5e015402e816b04f6009408880cd018e10440be867d0002034428a866b1f3a18cc31b84ab02c217ac17f81a5002a007c0918235021a27b402f40158c4a00943508015055a0ec404440158032406c0bb801502ca03840ab85a3015b0034142924c813314bc0b581650622411a02ec0550c4a017408785a90cb60174087845903461f0c726807789ce14ec018405d844e0004012826704c2076202ac01902f6198c0c080f500ea005c0d18047090a01541428dfb13c9003600c800c80ab00640d9817303b900f6142800c803717d42d480f71a51004e06f80fb02ad00060008221000205ac12582190452089c04c400f807a04ec03b861d002614bc0b5802500ba133400f80e501d218fc163800f0a6a006c219851100aa0c4c056401b80ee00f402e80e5058e006c007405d80ee19f401e8013004a0174058898680bb01dc7ab816b0a5e017421983f1017609ec009800f00ee00f409d80cf09a2007c6e9851106322dc480440cf81a2135c00f83b30aea08b40ab405d80ee00f430e812f00b902ee01e80770a5e05ac05d80cf086604bc16340cf80ee160c01e861d002614bc068840d07e20fcc1c880df003e0b1c044858b096a101416440bb80ee19f401e8013004a1044058912d058d02c606780c701a2050c87684dd04a6070201ec077002614bc0b5802501a202c405d8511028636f487681bd063e003c14e83e5080a094c26b8221075e00f412540bb80ee19f405d840d225a01dc2c09052817702c403b801308b214bc08d84b505920bfc05d41418632388a08dc077002605ac01282c7224a261c0b28119823a09ea058c0770c3a004c22c80b10c7e13c405dc6250b52196c3e18e4d003225446a38030816301dc009867d099a187401285470a92160c00785350162050c18f8dbc816314bc892801f00aa17cc056c319137501de0098016807b0594066401780ea007a009c0190a5e05ac0688047090a00f40c6818102f6195c1578de50a7e16a4005829f0026061c0ad868b0aee01da009c2af0282004c1558657002e151c1d080b4802f006414f802501a200dc00b865509ae166403b826d092d01de62f8d2a807b14bc0b5803d00ee09dc6de90890286103433e912c80ef006401e84ed0c4a12140d186a10a5e01dc844813f0592387c056800f063217d407b82b90502441461c40ad8b160bfc3554077808e16a424286a108b214bc0b5837b083a10347578f930f56092c13e80f70c2500f630e803d00bb160431f403d858e14bc012800f007a0fc4338823d00b900f600c800f0c3a121402386a102d6009426386a50bde006c1a185a90c9a0c6407b8e23050234c200dc52f08223e4c33e85631b79006600d80190a621a8401e402184c609b4000401b860606c403b8195015a0fec05d80b10042006c0bf81ad00ee006429280ad01760fa43748ec9028e282205dc01900ee006c05680b9004205fc0e78104817304c423c8c9c815b006401080b900ee02b42308019004211fc64e8105090a06aa05cc113035502b600d80ba814317a40504077803202e401080770356006429480b7012311c464e40778032149c0e98c9d08ca04141f781c4803700640108077004a024408c801b0a4e03340e9842f0d4229641bd81690336041200dc0770232006c056802500320bdc01081d50192032c231811b032e053c0a286a10291051601081ab015a00640778105028a056629480b6823713d440b80eb023605620eac091004a07540f5c1fd04f5075603b814d804a047200dc0190022002400d80e7099e202208cc077003202e622c81a30156068400c802103561a8408283e7003200840b480f70141024603b8019017202ac27385a90342068c22c85cd05ee008404881ab020a148c1f3839f0ea20dec1be88b50a4a159c3928196817301dc00c82f7004214a43509243016e1504267814901de)) (q (ReplayFast.packedGroup 6 0x12c007828509d61a840f28015004a00e46fd809d09921ce402a839d098a00d41af800b037d01560ed876501ee1eda01dc1e5026200ea01cc00f00821a8402185a900aa01d401c809a80ab02e42fa80df220a03dc610404b801e009c7868665050a010435080430b52079402581ed016a0ac464580430b460094110822d01ee17d402e404b804e00540208025050a4834645873d04421d74735804b028e41a4758404ba112002c17c4043850a322c1178c9e80770ac401a4039807200ea01fc2910b6e009a01dc649050a00c429486a101120ce430b91f509920264082873d24861d74744813080730054298803b135a0cc419c8089193a00e4054844900a500ee16a8045135900060009114807300040da40378002440a01ac0010295008e000804a8043000401f401b8002363200bc00107f1005623c800e802701b406a400f80020a92003c2851915000600b822f02d6006c2978017002610c401183f31e8a0624007800108fe046c2d480070076303c5e3810301f230f2000c16b003614bc00b80131e8a003c05d800102d6006c2978017002610c4011806107e211ac0c481270b02005411681e8802f006c0b5802100720084012801b02d6005c063852f00c200d40218579032500d600d800f006e008401a905501fa044c05d403780c200040128036804305ac0308001004a006c04b8021006f015423581fd0b7100860b5801b012e009400b800f0042031c000820300c2165c2cc80bf0d4217d43ea8d9503ca00dc26b40bf82d6006c04b80bf0bda007a05fc01b001e02ee05f8c9c815f441406f80d502da03dc2fa8c38806703840ab401b80360084007401b804a00040fe801b00260acc21180af07f602ec24286a10bea03dc01980c1198902ee00d80250002108c06381fd0842004c02180350c6a0acc03080af001e0fec00f80bb02ca0f6c0198cc1018315c40fc87050d6e32842eb85b119f500ce67f8cc31a0207dc2b680328177000401281fd0036004c159801b0846009405783fb18ce324c647856d1b3d02be012800a815306bc07a40638612018a053c30901e1027618480ba80ef1c4407a4075a07603d2036cdf701e901a618485f680b319cc07a4047837203d201ac6390001006e00d801f004a002c0b583430a02449400d800f02ca14bc2199017000207f413c8dd3006a3a340d7805901f100d6012800b001e0fec88280df182600d460d401b8036011c0078069090a1a8407b802109ce16a444287ab0eba3c6404c82ff0135006e00d86a1090a03dc223401b82d61214023806d0d42006a036c22b046209ea007c025001e05ac066811d03d501960b7803080a308f407a4017802e10ba015c23b01e9005e015827a8017005c005813100da005c09c80510c51017604c8cbb18ea2ebc014806504360b5c63e4051802e002c098806d00a2099413785cd002e002c0558021026204e4099845900561a8407b8611191232ec63a8baf17d61e9c2b481030eca0304769810480a7135407a40518016005c055802102621a8407b8210808b150c02f400b801a002c020c33f006100f670f80f4806f118c01e400b802e043c09c8107026603a4015811d1c4208d400585811b1a00dc3d184ad008218ec33e824503da067c801805280831a0c00540378082190a005c017026600ac09c811d046a00dc17b804505a60174003800b00820f1417082f100a2007a02ec02b006e01141698017026604e408e8303046a0424074805d025601dc2be839b21ae12da02ec7f900b60f1413d830d0146042c8de4045806e005c09981390056047411a804500ba1fe402d83c504f60c340ae812480bb005c099802b0272047401b82c305ee0c0c11a8e210212043c09580c3022e011400f805d0cda01d409e8163171e084c0624075808a145489690d7153a468201bc017026600ac09c811d046a04240878107004e00dc03a815280ef039c0ce4075804e42046ee80e31a9d00de1e2827b0256206c2be8da705b6016c70f86730372085489685532106050405740178152029c00b8037051a05542a482470ce605d201bc017013a01d200bc5a9013a11641bd8037002e1894757878f00ed00de020809d005606dc08c809d222a00ec02080a9006e15f413285bf02be04ac296844905361a0c29684b7099a047a054c0a7013a00ac054804104f20f1420d81b7023902a6080819d04f204a420e9102814f027401580090202043406182790152029c00f80750cda44b40aa410d801202740db8075803e046c03a4037806e02741888016806f043401b80450202027401581b701860462086c045083212bc0aa4037862201140808d7300560114080809d006e06dc20e827903de091c2fb85c702ca3b1c09e901b171e0ff471d4037808a04040158037083a04a41469109033900de0228101062200ac13c81ef048e15242a88559006d04062be81e2813b00ac080817d0096044404e827b033a068406481c902190446015810102fa15f4146815f008201143218de4820311641bd827d020217342be816b051a057c0228de50c4a044208dc58103860a3431d800082030404350827d08b20dec08e811b0d4214a41468e930b0216a46b980bb001a27bc04c8d1905fe0822080c11d0d4209f422c837b0202046e000848509ce16a407b88850f621b843ab83c307da0e7c18180dc8203) (ReplayFast.packedGroup 6 0x18089000a017c020800080071a84001400580061a840448007000a000c00b80b7001200f404d804f020900260198010800f14a4001c01f000a00042758009000600c4000832f007200a43c5878f0e4e1d7404d8e710016466a001c0070006047c320803100720fac3e785a3010e003a001c009000e000c01885a900720052001c5e50012001c0228003006200e458283eb0096036a001c0310002002427580290f1e1d7404d919b000200a43c587270072004c30380091ce201640058ca1000601dc006400f804a133426880188017000401281470c4a19240bc82dd012a00fa004c0250002001c00d8c9d001600c4014878f0eba1d4c00487cf0b521f24261906d0c4a014c0a384bb0cc90026000800900720114082805f00ae00740eb81470bca0bdc00780fb0c4a12ea00dc03100020024014878f003616a4836814725160bdc017401b802619b47e085e50322194c0038045000200a43c7875d0f1a1cdc3c58765020a008c023800f0096039426291890cca15ac30384a300a9004e01880290f2e1d0c010400788b2001c0324009832a000604c803b000a000429486a12486068408280050a52490c0d080b70b5203dc02440018002017c0d3801e800300240098031030a001400080ef204641140c581df0a22006c01287ff0f1e1d742708005010616a478c812b019209cc002802b05fe02c200dc025000a0472000c0370001004e00482950ffe1e3c009802d0961004e1818043004d00261818005010a027c0688027006a14b417f804d00120614053819f2022006c0b080e101d6004c10f806e809b009c17f829500f6138c02840458212001a01ac031006a00e429c878f0eba0114258880105fe01ea022c035000a021404f81850352051c7b78664807700ec04c803105fe013404d403b800a016c27a80450075016e02d86a1000a20240d08105153e0222024ca9f09ce01243b4875d1e320bfc069403b80b600dc35080d701ba00ec050405b800a0562022c1a1000d0036022800c80b3018c0064057817a0032007c08b001d01560c7800e80a70944007405185f60032027c00f19e20032026d05f0019012e2b2800e80933fdc00740479fc2003a021cf77001d010670c800c80770f9c00740398a36003a01bc471001d00d623a800e80670cd4006402186d20032003c00d000e0082017c00f0062199407d8f68805b14b4278800f08e24002010c00f012200b401081bb0a1202dc1fb851103a20534019807900fe00ba019c02d004206ec28480b707ee14440e88025019200be13980cb03c100b6016805e804303bc010802d002e017a016c00f012200b40f288088043008464e402d993a0734010402b81da115a014c347001d008e00783470f161d9423a8e570f6d0066059800b02ad005e07780170a2206849318092802f06840778ced012500060008c9c802319a421e4009801206140084015960a026a009c07300650016003800c800700940118569000600d41358be08007005c3008015002604846108013004a005400b802300fa01c4090800b0ad209ac0f7802900562e3c09b8bd11866208c00c86830dfa000c61b86e3000a304409f802f186100a60098015004615a4090802504d62f2400c808d00d1004e0128015001600dc0098029077e30ca014c015006e2e8a009c02504d6005c3008023002a002c01b80390ad204247a9801317222e7c016801900060b5a009c56907fe00a438186c1002601ac0278bcc8073168c5d28c3b187e2f5433080ce806f009400580170c02079c13285a3014600ec11a8555059e016c055810901fe014c00f4015802a3272017c2b71bc1008e00a802303ce332a011c0370046079c6368039002e009413581e7008231940178bda8083079c01b8121182500e610e8037802e1804012826b03ce09942d18039006e002c08a803b00823d4c21b8bb3077e20845f98c25015a023c02680488083168c11a403b9cba08d201bc0170c02009413581e704ca00542d180368073005c300802504d6079c13280150b4600e401bc079006e335a01cc0170c02009413581e70b46002c084803900763d4c0208b9d176a2e545d8802f805e153405640418b4620840208bcb1846234c612404188961af435f870b0d8e02b406c403b8c0233545db8c2717ee00bc2258f3b015900e601281e704ca08d40798c74802f00940f3826519820094132801704d62f7a00bc02504ca005467a80170ad2009413285a300162ee402b8cf30cc2006200bc569004a005c01ac08f0031005e0128265002a30ac0908cf4802b182c00b8035004a099400a802319e5005601a802504d6079c132860b0bfe11642d1801500f200dc6008cc51776033c00183a2806f079c012826503de08d46f8859b03961a6434182e5033100d63028ca0802f00541dd84590b460dec043812c8027083400c4007850a010c003801300b1001e0218285000e004e6fd8088800f01040128007008600ec2948035050a0bfc1108013002e05c4028803704f1004e0098038802f490c11c806d008e2a6428a80a5002d004e197801280871a84020403b80821a8401a8081008214a4007803b030a0c0c5cc901105fe009c0a3806720f2199201dc1ff006a0104142803985fe02bc0b68293195208bc64640379a8600da01ac0990082010c2d185a90076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26522 : (runProg 6 (evenMask 217) (s26522,get4 s26522 0) p26522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s26522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z924 84),(R Z5133 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1964,Z6979,Z1964,Z1964⟩,(R u56 Z2847 56)⟩,⟨⟨(R u84 Z181 84),Z4468,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u56 Z1216 56),Z5278,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2069 56),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u126 Z3189 126)⟩,⟨⟨Z353,Z4776,Z353,Z353⟩,⟨(R u92 (R u84 Z1450 84) 92),Z5589,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u45 Z2309 45),Z7670,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩,⟨⟨(R u43 Z531 43),(R (R Z4970 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,(R u113 Z2556 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4166 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z5158 u78 78),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1984,(R (R Z7065 u16 16) u80 80),Z1984,Z1984⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z231 65),Z4550,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1287,Z5494,Z1287,Z1287⟩,⟨Z2155,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2155,Z2155⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z386,Z4828,Z386,Z386⟩,⟨Z1510,Z5624,Z1510,Z1510⟩,⟨(R u45 Z2336 45),(R (R Z7782 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3564⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5006,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u43 Z1792 43),Z6736,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2626,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4370 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1090 u87 87),(R (R Z5226 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2020 u47 47),(R (R Z7173 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2999⟩,⟨⟨Z272,Z4592,Z272,Z272⟩,⟨(R u92 Z1335 92),(R (R Z5526 u23 23) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2214 43),(R (R Z7425 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3357⟩,⟨⟨(R u65 Z446 65),Z4863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1588,Z5686,Z1588,Z1588⟩,(R (R Z2483 u80 80) u111 111),Z3618⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5063 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,(R (R Z6851 u30 30) u94 94),Z1856,Z1856⟩,(R u113 Z2718 113),Z3862⟩⟩,⟨⟨⟨Z139,(R (R Z4401 u23 23) u87 87),Z139,Z139⟩,⟨Z1122,Z5249,Z1122,Z1122⟩,⟨Z2053,(R (R Z7261 u30 30) u94 94),Z2053,Z2053⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z309,(R (R (R Z4754 u23 23) u78 78) u87 87),Z309,Z309⟩,⟨(R Z1385 u28 28),(R (R Z5551 u23 23) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2247 43),Z7573,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3437⟩,⟨⟨Z500,(R Z4915 u78 78),Z500,Z500⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5742,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2519 113),Z3675⟩,⟨⟨(R Z776 u111 111),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1888,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z1888,Z1888⟩,(R u126 Z2780 126),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4132 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5140 u78 78),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1968,(R (R Z7005 u30 30) u94 94),Z1968,Z1968⟩,(R u56 Z2856 56)⟩,⟨⟨(R u84 Z187 84),Z4479,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1239 84),(R (R Z5418 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2080,(R (R Z7329 u16 16) u80 80),Z2080,Z2080⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z359,Z4802,Z359,Z359⟩,⟨Z1466,Z5598,Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z7678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩,⟨⟨(R u107 Z548 107),(R (R Z4974 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1770,Z5801,Z1770,Z1770⟩,(R u49 Z2576 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4186 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5165 u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1989,(R (R Z7086 u30 30) u94 94),Z1989,Z1989⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z239 65),Z4555,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1301,(R (R Z5511 u23 23) u87 87),Z1301,Z1301⟩,⟨(R Z2178 u41 41),(R (R Z7372 u16 16) u80 80),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3317⟩,⟨⟨Z395,Z4838,Z395,Z395⟩,⟨(R Z1516 u94 94),Z5653,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7788 u30 30) u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3574⟩,⟨⟨(R Z613 u80 80),Z5013,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 (R u56 Z2645 56) 60),Z3827⟩⟩,⟨⟨⟨Z87,(R (R Z4376 u23 23) u87 87),Z87,Z87⟩,⟨Z1095,(R (R Z5230 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2032,(R (R Z7180 u16 16) u80 80),Z2032,Z2032⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z285,Z4628,Z285,Z285⟩,⟨Z1343,(R (R Z5533 u23 23) u87 87),Z1343,Z1343⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7453 u30 30) u94 94),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3375⟩,⟨⟨Z460,Z4882,Z460,Z460⟩,⟨Z1604,Z5701,Z1604,Z1604⟩,(R u113 Z2507 113),Z3637⟩,⟨⟨(R Z696 u30 30),(R Z5067 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1864,(R (R Z6885 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2726 113),Z3868⟩⟩,⟨⟨⟨Z159,(R (R Z4417 u23 23) u87 87),Z159,Z159⟩,⟨Z1128,Z5257,Z1128,Z1128⟩,⟨(R u56 Z2057 56),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z330,(R Z4758 u78 78),Z330,Z330⟩,⟨(R u92 Z1390 92),(R (R Z5559 u23 23) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2251 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3454⟩,⟨⟨(R Z507 u78 78),Z4924,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5755,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3683⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1899 45),(R (R Z6928 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2795 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R Z5147 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1973,(R (R Z7044 u30 30) u94 94),Z1973,Z1973⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u1 Z200 1),Z4509,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R (R Z5422 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2088,(R (R Z7338 u16 16) u80 80),Z2088,Z2088⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z366,(R (R Z4816 u23 23) u87 87),Z366,Z366⟩,⟨(R Z1488 u30 30),Z5607,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2326 109),(R (R Z7698 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R u107 Z557 107),Z4991,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1775,Z6713,Z1775,Z1775⟩,(R u113 Z2602 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1034 84),(R Z5177 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1993,(R (R Z7119 u30 30) u94 94),Z1993,Z1993⟩,(R Z2971 u62 62)⟩,⟨⟨Z256,Z4562,Z256,Z256⟩,⟨Z1306,(R (R Z5515 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2201,(R (R Z7378 u16 16) u80 80),Z2201,Z2201⟩,Z3324⟩,⟨⟨(R Z403 u80 80),Z4849,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1573,Z5663,Z1573,Z1573⟩,⟨Z2435,Z7809,Z2435,Z2435⟩,Z3589⟩,⟨⟨(R u45 Z628 45),Z5020,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1830 107),Z6779,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2682 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4381 u23 23) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,Z5237,Z1101,Z1101⟩,⟨(R Z2044 u111 111),(R (R Z7185 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z294 u78 78),Z4676,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,(R (R Z5537 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R (R Z7458 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3393⟩,⟨⟨Z475,(R (R (R Z4907 u23 23) u78 78) u87 87),Z475,Z475⟩,⟨Z1617,Z5711,Z1617,Z1617⟩,(R u113 Z2511 113),Z3653⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5093 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1874,(R (R Z6892 u30 30) u94 94),Z1874,Z1874⟩,(R u56 Z2746 56),Z3882⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4423,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1140,Z5261,Z1140,Z1140⟩,⟨(R u56 Z2061 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z341,(R Z4763 u78 78),Z341,Z341⟩,⟨Z1397,(R (R Z5566 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2272 107),Z7638,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3460⟩,⟨⟨Z512,Z4928,Z512,Z512⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5762,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2532 49),Z3707⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z6937 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2835 u87 87) u120 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4150 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z5151 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1980,(R (R Z7060 u16 16) u80 80),Z1980,Z1980⟩,(R u49 Z2911 49)⟩,⟨⟨(R u65 Z221 65),Z4524,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1279,(R (R Z5426 u23 23) u87 87),Z1279,Z1279⟩,⟨(R Z2098 u120 120),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z4820 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1503,Z5611,Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩,⟨⟨(R Z587 u16 16),Z4997,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,Z6724,Z1781,Z1781⟩,(R u113 Z2613 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4316 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R (R Z5222 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2006,Z7149,Z2006,Z2006⟩,(R u126 Z2990 126)⟩,⟨⟨Z262,Z4570,Z262,Z262⟩,⟨Z1317,(R (R Z5522 u23 23) u87 87),Z1317,Z1317⟩,⟨(R Z2205 u105 105),(R (R Z7388 u16 16) u80 80),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3337⟩,⟨⟨(R u1 Z414 1),Z4858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1579,Z5667,Z1579,Z1579⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7837,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3614⟩,⟨⟨(R u109 Z660 109),Z5035,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1847,(R (R Z6820 u30 30) u94 94),Z1847,Z1847⟩,(R u113 Z2708 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4388 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨Z2049,(R (R Z7239 u30 30) u94 94),Z2049,Z2049⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R Z4737 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5544 u23 23) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2243 43),(R (R Z7503 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3432⟩,⟨⟨Z488,(R Z4911 u78 78),Z488,Z488⟩,⟨(R Z1622 u87 87),Z5724,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2515 113),Z3670⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1884,(R (R Z6908 u30 30) u94 94),Z1884,Z1884⟩,(R u126 Z2768 126),Z3886⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4436,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1146 u94 94),Z5270,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2065 56),(R (R Z7312 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z349 u87 87),Z4772,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1442 92),(R (R Z5576 u23 23) u87 87),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2294 u124 124),(R (R Z7656 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z4966 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2552 113),Z3713⟩,⟨⟨(R Z906 u20 20),(R Z5129 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1939,(R (R Z6950 u30 30) u94 94),Z1939,Z1939⟩,(R u56 Z2841 56),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4104,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R Z5137 u78 78),Z926,Z926⟩,⟨Z1965,(R (R Z7001 u30 30) u94 94),Z1965,Z1965⟩,(R u56 Z2850 56)⟩,⟨⟨(R u84 Z184 84),Z4474,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u56 Z1217 56),Z5284,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2076,(R (R Z7324 u16 16) u80 80),Z2076,Z2076⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z354,Z4777,Z354,Z354⟩,⟨(R u92 (R u84 Z1453 84) 92),Z5590,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u45 Z2310 45),Z7673,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩,⟨⟨(R u107 Z542 107),(R (R Z4971 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,(R u113 Z2557 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1027 84),(R Z5159 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1985,Z7068,Z1985,Z1985⟩,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,Z5502,Z1292,Z1292⟩,⟨Z2175,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z2175,Z2175⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z389,Z4829,Z389,Z389⟩,⟨(R Z1513 u94 94),Z5631,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2338 45),(R (R Z7783 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3569⟩,⟨⟨(R u92 Z594 92),Z5007,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u43 Z1793 43),(R (R Z6739 u30 30) u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2628,Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4372 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),(R (R Z5227 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2021 u47 47),(R (R Z7174 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z276,Z4600,Z276,Z276⟩,⟨(R u92 Z1336 92),(R (R Z5527 u23 23) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2222 43),Z7427,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3359⟩,⟨⟨(R u65 Z449 65),Z4867,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,Z5692,Z1591,Z1591⟩,(R u49 Z2495 49),Z3619⟩,⟨⟨(R Z693 u16 16),(R Z5064 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,(R (R Z6853 u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2719 113),Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4402 u23 23) u87 87),Z141,Z141⟩,⟨Z1124,Z5250,Z1124,Z1124⟩,⟨Z2054,(R (R Z7263 u30 30) u94 94),Z2054,Z2054⟩,Z3105⟩,⟨⟨(R Z321 u23 23),(R Z4755 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 Z1387 92),(R (R Z5553 u23 23) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7597 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3439⟩,⟨⟨Z501,(R Z4916 u78 78),Z501,Z501⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5746,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R Z6924 u16 16) u80 80),Z1889,Z1889⟩,(R Z2783 u120 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5141 u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1969,(R (R Z7006 u30 30) u94 94),Z1969,Z1969⟩,(R u56 Z2859 56)⟩,⟨⟨Z189,Z4480,Z189,Z189⟩,⟨Z1241,(R (R Z5419 u23 23) u87 87),Z1241,Z1241⟩,⟨Z2082,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z2082,Z2082⟩,Z3211⟩,⟨⟨Z360,(R (R Z4813 u23 23) u87 87),Z360,Z360⟩,⟨Z1477,Z5599,Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z7679,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3501⟩,⟨⟨(R u107 Z551 107),(R (R Z4978 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1771,Z5802,Z1771,Z1771⟩,(R u49 Z2578 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4188 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),(R Z5167 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1990,(R (R Z7109 u30 30) u94 94),Z1990,Z1990⟩,(R u60 Z2960 60)⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1302,(R (R Z5512 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2197,(R (R Z7373 u16 16) u80 80),Z2197,Z2197⟩,Z3321⟩,⟨⟨(R Z400 u80 80),Z4839,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1517 u94 94),Z5654,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z7789 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨(R u107 Z1819 107),(R (R Z6771 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u84 Z2664 84),Z3828⟩⟩,⟨⟨⟨Z88,(R (R Z4377 u23 23) u87 87),Z88,Z88⟩,⟨Z1096,(R (R Z5234 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2035,(R (R Z7182 u16 16) u80 80),Z2035,Z2035⟩,(R u43 Z3018 43)⟩,⟨⟨Z286,Z4632,Z286,Z286⟩,⟨(R u92 Z1347 92),(R (R Z5534 u23 23) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2228 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3382⟩,⟨⟨Z470,Z4888,Z470,Z470⟩,⟨Z1610,Z5708,Z1610,Z1610⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5068 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1866,Z6886,Z1866,Z1866⟩,Z2731,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4418 u23 23) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1131,Z5258,Z1131,Z1131⟩,⟨Z2058,(R (R Z7299 u16 16) u80 80),Z2058,Z2058⟩,(R u45 Z3125 45)⟩,⟨⟨Z331,(R Z4759 u78 78),Z331,Z331⟩,⟨(R u92 Z1393 92),(R (R Z5560 u23 23) u87 87),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7602 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3455⟩,⟨⟨(R Z508 u78 78),Z4925,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5756,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1905 45),(R (R Z6929 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2827,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4144 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z972 84),(R Z5148 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1975,(R (R Z7053 u16 16) u80 80),Z1975,Z1975⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u1 Z201 1),Z4512,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1255,(R (R Z5423 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2090,(R (R Z7339 u16 16) u80 80),Z2090,Z2090⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z369,(R (R Z4817 u23 23) u87 87),Z369,Z369⟩,⟨(R Z1489 u30 30),Z5608,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2327 109),(R (R Z7699 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨(R u107 Z558 107),Z4992,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1778,(R (R Z6715 u16 16) u80 80),Z1778,Z1778⟩,(R u113 Z2603 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4229,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z5178 u78 78),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1994,(R (R Z7138 u30 30) u94 94),Z1994,Z1994⟩,(R u126 Z2978 126)⟩,⟨⟨Z257,Z4565,Z257,Z257⟩,⟨Z1307,(R (R Z5516 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2202 u105 105),(R (R Z7379 u16 16) u80 80),(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z3325⟩,⟨⟨(R Z404 u80 80),Z4850,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1575,Z5664,Z1575,Z1575⟩,⟨(R (R Z2456 u47 47) u64 64),Z7818,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3591⟩,⟨⟨(R u45 Z634 45),Z5021,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R (R Z6784 u30 30) u94 94),Z1833,Z1833⟩,(R u49 Z2688 49),Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4382 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z5238,Z1102,Z1102⟩,⟨(R Z2046 u111 111),(R (R Z7193 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z295 u78 78),Z4692,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1358 u94 94),(R (R Z5541 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3395⟩,⟨⟨Z476,(R Z4908 u78 78),Z476,Z476⟩,⟨(R Z1619 u87 87),Z5712,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2512 113),Z3654⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1875,Z6895,Z1875,Z1875⟩,(R u56 Z2747 56),Z3883⟩⟩,⟨⟨⟨Z174,Z4424,Z174,Z174⟩,⟨(R Z1142 u94 94),Z5267,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2062,(R (R Z7303 u16 16) u80 80),Z2062,Z2062⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z344,(R Z4767 u78 78),Z344,Z344⟩,⟨Z1412,(R (R Z5567 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R (R Z7653 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3462⟩,⟨⟨(R u43 Z516 43),Z4936,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5763,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨Z883,(R Z5126 u78 78),Z883,Z883⟩,⟨(R u109 Z1925 109),Z6939,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2836 u87 87) u120 120),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4152 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z5152 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1981,(R (R Z7061 u16 16) u80 80),Z1981,Z1981⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z225 65),Z4526,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1281,(R (R Z5430 u23 23) u87 87),Z1281,Z1281⟩,⟨(R Z2099 u120 120),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 Z3244 128)⟩,⟨⟨Z380,(R (R Z4821 u23 23) u87 87),Z380,Z380⟩,⟨Z1506,Z5612,Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z7776 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3553⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5001,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1782,(R (R Z6732 u16 16) u80 80),Z1782,Z1782⟩,(R u113 Z2614 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5223 u23 23) u87 87),Z1076,Z1076⟩,⟨Z2012,Z7155,Z2012,Z2012⟩,(R u126 Z2991 126)⟩,⟨⟨Z263,Z4572,Z263,Z263⟩,⟨Z1327,(R (R Z5523 u23 23) u87 87),Z1327,Z1327⟩,⟨(R Z2206 u105 105),(R (R Z7389 u16 16) u80 80),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3339⟩,⟨⟨(R u65 Z434 65),Z4859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,Z5671,Z1582,Z1582⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7843,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3615⟩,⟨⟨(R u109 Z663 109),Z5042,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1849,Z6826,Z1849,Z1849⟩,(R u113 Z2712 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4392 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5246,Z1111,Z1111⟩,⟨Z2050,(R (R Z7257 u30 30) u94 94),Z2050,Z2050⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z299 u78 78),Z4739,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1382 u28 28),(R (R Z5545 u23 23) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z7532 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3433⟩,⟨⟨Z489,(R Z4912 u78 78),Z489,Z489⟩,⟨(R Z1623 u87 87),Z5725,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2516 113),Z3671⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1885,(R (R Z6917 u16 16) u80 80),Z1885,Z1885⟩,(R u126 Z2769 126),Z3976⟩⟩,⟨⟨⟨Z178,Z4440,Z178,Z178⟩,⟨(R Z1147 u94 94),Z5271,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2066 56),(R (R Z7314 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z350 u87 87),Z4773,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R Z5580 u23 23) u87 87),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u45 Z2299 45),(R (R Z7657 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩,⟨⟨(R u43 Z525 43),(R (R Z4967 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,(R u113 Z2553 113),Z3715⟩,⟨⟨Z908,(R Z5130 u78 78),Z908,Z908⟩,⟨Z1943,(R (R Z6962 u30 30) u94 94),Z1943,Z1943⟩,(R u56 Z2843 56),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R Z5138 u78 78),Z934,Z934⟩,⟨Z1966,(R (R Z7002 u30 30) u94 94),Z1966,Z1966⟩,(R u56 Z2852 56)⟩,⟨⟨Z185,Z4476,Z185,Z185⟩,⟨(R u56 Z1221 56),Z5297,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2077,(R (R Z7326 u16 16) u80 80),Z2077,Z2077⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z356,Z4783,Z356,Z356⟩,⟨(R u92 (R u84 Z1456 84) 92),Z5593,(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u45 Z2311 45),Z7674,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3496⟩,⟨⟨(R u107 Z545 107),(R (R Z4972 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1756,Z5795,Z1756,Z1756⟩,(R u113 Z2558 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1028 84),(R Z5160 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1986,Z7075,Z1986,Z1986⟩,Z2946⟩,⟨⟨(R u65 Z233 65),Z4553,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,(R (R Z5509 u23 23) u87 87),Z1293,Z1293⟩,⟨(R Z2176 u41 41),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z391,Z4831,Z391,Z391⟩,⟨(R Z1514 u94 94),Z5638,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7784 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3570⟩,⟨⟨(R u92 Z605 92),Z5011,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1807,Z6745,Z1807,Z1807⟩,(R u60 (R u56 Z2633 56) 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4373 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z5228 u23 23) u87 87),Z1093,Z1093⟩,⟨(R Z2022 u47 47),(R (R Z7175 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z277,Z4604,Z277,Z277⟩,⟨(R u92 Z1337 92),(R (R Z5531 u23 23) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2223 43),Z7431,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3372⟩,⟨⟨(R Z455 u105 105),Z4875,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1598 u23 23),Z5693,(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u49 Z2505 49),Z3620⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5065 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,Z6860,Z1859,Z1859⟩,(R u113 Z2720 113),Z3864⟩⟩,⟨⟨⟨Z146,(R (R Z4403 u23 23) u87 87),Z146,Z146⟩,⟨Z1125,Z5251,Z1125,Z1125⟩,⟨(R u56 Z2055 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z323 u23 23),(R Z4756 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u92 Z1388 92),(R (R Z5554 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2249 43),(R (R Z7599 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3451⟩,⟨⟨Z505,(R Z4920 u78 78),Z505,Z505⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5753,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2524 49),Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R (R Z6925 u16 16) u80 80),Z1890,Z1890⟩,Z2787,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5142 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1970,(R (R Z7007 u30 30) u94 94),Z1970,Z1970⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z194,Z4484,Z194,Z194⟩,⟨(R u84 Z1244 84),(R (R Z5420 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2084,(R (R Z7335 u16 16) u80 80),Z2084,Z2084⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z363,(R (R Z4814 u23 23) u87 87),Z363,Z363⟩,⟨Z1484,Z5601,Z1484,Z1484⟩,⟨(R u109 Z2317 109),Z7682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨(R u107 Z554 107),Z4981,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1772,Z5806,Z1772,Z1772⟩,(R u49 Z2579 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4198 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z5171 u78 78),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1991,Z7112,Z1991,Z1991⟩,(R u60 Z2961 60)⟩,⟨⟨Z249,Z4558,Z249,Z249⟩,⟨Z1304,(R (R Z5513 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2198,(R (R Z7374 u16 16) u80 80),Z2198,Z2198⟩,Z3322⟩,⟨⟨(R Z401 u80 80),Z4841,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1518,Z5655,Z1518,Z1518⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7791 u30 30) u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3578⟩,⟨⟨(R u45 Z622 45),Z5015,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),(R (R Z6773 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u84 Z2670 84),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4378 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,Z5235,Z1098,Z1098⟩,⟨Z2038,(R (R Z7183 u16 16) u80 80),Z2038,Z2038⟩,(R u107 Z3037 107)⟩,⟨⟨Z289,Z4648,Z289,Z289⟩,⟨(R u92 Z1348 92),(R (R Z5535 u23 23) u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2229 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3388⟩,⟨⟨Z471,Z4897,Z471,Z471⟩,⟨Z1611,Z5709,Z1611,Z1611⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨Z724,(R (R (R Z5088 u23 23) u78 78) u87 87),Z724,Z724⟩,⟨Z1867,Z6887,Z1867,Z1867⟩,Z2734,Z3880⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4420 u23 23) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1133,Z5259,Z1133,Z1133⟩,⟨(R u56 Z2059 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z333,(R Z4760 u78 78),Z333,Z333⟩,⟨(R u92 Z1394 92),(R (R Z5561 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2269 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3456⟩,⟨⟨(R Z510 u78 78),Z4926,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5760,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,(R u49 Z2529 49),Z3686⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1913,(R (R Z6930 u16 16) u80 80),Z1913,Z1913⟩,Z2830,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4146 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R Z5149 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1976,(R (R Z7056 u16 16) u80 80),Z1976,Z1976⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u1 Z206 1),Z4514,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1258,(R (R Z5424 u23 23) u87 87),Z1258,Z1258⟩,⟨Z2093,(R (R Z7340 u16 16) u80 80),Z2093,Z2093⟩,(R Z3237 u47 47)⟩,⟨⟨Z372,(R (R Z4818 u23 23) u87 87),Z372,Z372⟩,⟨(R Z1490 u30 30),Z5609,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7703 u30 30) u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3521⟩,⟨⟨Z565,Z4994,Z565,Z565⟩,⟨Z1779,Z6716,Z1779,Z1779⟩,(R u113 Z2604 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1038 84),(R Z5186 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1995,(R (R Z7140 u30 30) u94 94),Z1995,Z1995⟩,(R u126 Z2979 126)⟩,⟨⟨Z258,Z4567,Z258,Z258⟩,⟨Z1315,(R (R Z5520 u23 23) u87 87),Z1315,Z1315⟩,⟨(R Z2203 u105 105),(R (R Z7383 u16 16) u80 80),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z3327⟩,⟨⟨(R Z405 u80 80),Z4851,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1576,Z5665,Z1576,Z1576⟩,⟨(R (R Z2457 u16 16) u47 47),Z7833,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3609⟩,⟨⟨(R u109 Z657 109),Z5024,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z6786,Z1837,Z1837⟩,(R u49 Z2692 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4383 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R Z2047 u111 111),(R (R Z7218 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨Z296,Z4708,Z296,Z296⟩,⟨Z1360,(R (R Z5542 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z7471,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3399⟩,⟨⟨Z478,(R Z4909 u78 78),Z478,Z478⟩,⟨(R Z1620 u87 87),Z5716,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2513 113),Z3656⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z5103 u23 23) u78 78) u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1876,Z6898,Z1876,Z1876⟩,(R u56 Z2750 56),Z3884⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4428,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1143 u94 94),Z5268,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2063 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z347 u87 87),(R (R Z4770 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1440 92),(R (R Z5571 u23 23) u87 87),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2275 107),(R (R Z7654 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3463⟩,⟨⟨(R u43 Z519 43),(R (R Z4952 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5767,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R Z904 u20 20),(R Z5127 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 Z1930 109),Z6941,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4068 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4156 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z5156 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1982,(R (R Z7062 u16 16) u80 80),Z1982,Z1982⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1284,Z5456,Z1284,Z1284⟩,⟨(R Z2100 u120 120),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 Z3246 128)⟩,⟨⟨Z382,(R (R Z4825 u23 23) u87 87),Z382,Z382⟩,⟨Z1507,Z5616,Z1507,Z1507⟩,⟨(R u45 Z2333 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3555⟩,⟨⟨(R Z589 u28 28),Z5003,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1784,Z6733,Z1784,Z1784⟩,(R u113 Z2616 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5224 u23 23) u87 87),Z1077,Z1077⟩,⟨(R Z2017 u47 47),Z7158,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2992⟩,⟨⟨Z267,Z4586,Z267,Z267⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z5524 u23 23) u87 87),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3351⟩,⟨⟨(R u65 Z437 65),Z4860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1584,Z5672,Z1584,Z1584⟩,(R u128 Z2475 128),Z3616⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1850,(R (R Z6849 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2713 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4396 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z2051,(R (R Z7259 u30 30) u94 94),Z2051,Z2051⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z300,Z4750,Z300,Z300⟩,⟨(R Z1383 u28 28),(R (R Z5546 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7554,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3434⟩,⟨⟨Z495,(R Z4913 u78 78),Z495,Z495⟩,⟨Z1625,Z5737,Z1625,Z1625⟩,(R u113 Z2517 113),Z3672⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1886,(R (R Z6919 u16 16) u80 80),Z1886,Z1886⟩,(R u126 Z2777 126),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4452,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1201,Z5272,Z1201,Z1201⟩,⟨Z2067,(R (R Z7317 u16 16) u80 80),Z2067,Z2067⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨(R Z351 u87 87),Z4774,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1445 92),Z5587,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2300 45),(R (R Z7658 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3488⟩,⟨⟨(R u43 Z528 43),(R (R Z4968 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,(R u113 Z2554 113),Z3716⟩,⟨⟨(R u84 Z920 84),(R Z5131 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1950,(R (R Z6973 u30 30) u94 94),Z1950,Z1950⟩,(R u56 Z2844 56),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z5139 u78 78),Z936,Z936⟩,⟨Z1967,(R (R Z7004 u30 30) u94 94),Z1967,Z1967⟩,(R u56 Z2853 56)⟩,⟨⟨(R u84 Z186 84),Z4477,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1238 84),Z5298,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2079,(R (R Z7328 u16 16) u80 80),Z2079,Z2079⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z357,(R (R Z4799 u23 23) u87 87),Z357,Z357⟩,⟨(R (R u92 Z1462 92) u124 124),Z5597,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7675,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3498⟩,⟨⟨(R u107 Z547 107),(R (R Z4973 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,Z2574,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z5164 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1988,Z7079,Z1988,Z1988⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z237 65),Z4554,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,(R (R Z5510 u23 23) u87 87),Z1296,Z1296⟩,⟨(R Z2177 u41 41),(R (R Z7371 u16 16) u80 80),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z392,Z4837,Z392,Z392⟩,⟨(R Z1515 u94 94),Z5646,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩,⟨⟨(R u92 Z607 92),Z5012,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u107 Z1815 107),(R (R Z6767 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 (R u56 Z2639 56) 60),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4374 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),(R (R Z5229 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2026,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z2026,Z2026⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z283,Z4620,Z283,Z283⟩,⟨Z1342,(R (R Z5532 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3373⟩,⟨⟨Z459,Z4878,Z459,Z459⟩,⟨Z1601,Z5697,Z1601,Z1601⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5066 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,Z6869,Z1862,Z1862⟩,(R u113 Z2725 113),Z3866⟩⟩,⟨⟨⟨Z152,(R (R Z4404 u23 23) u87 87),Z152,Z152⟩,⟨Z1127,Z5252,Z1127,Z1127⟩,⟨Z2056,(R (R Z7295 u16 16) u80 80),Z2056,Z2056⟩,(R u45 Z3119 45)⟩,⟨⟨Z328,(R Z4757 u78 78),Z328,Z328⟩,⟨(R u92 Z1389 92),(R (R Z5558 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7600 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3452⟩,⟨⟨(R Z506 u78 78),(R (R Z4923 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5754,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2525 49),Z3682⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5115 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z6926 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2789 56),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),(R Z5143 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1972,Z7022,Z1972,Z1972⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u1 Z195 1),Z4496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5421 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2086,(R (R Z7336 u16 16) u80 80),Z2086,Z2086⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z365,(R (R Z4815 u23 23) u87 87),Z365,Z365⟩,⟨(R Z1487 u30 30),Z5603,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2325 109),(R (R Z7697 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u107 Z556 107),Z4990,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1774,Z5856,Z1774,Z1774⟩,(R u49 Z2588 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4200 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5173 u78 78),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1992,Z7113,Z1992,Z1992⟩,(R u60 Z2962 60)⟩,⟨⟨Z255,Z4560,Z255,Z255⟩,⟨Z1305,(R (R Z5514 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2199,(R (R Z7377 u16 16) u80 80),Z2199,Z2199⟩,Z3323⟩,⟨⟨Z402,Z4848,Z402,Z402⟩,⟨Z1572,Z5662,Z1572,Z1572⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7800,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3579⟩,⟨⟨(R u45 Z627 45),Z5016,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1828 107),(R (R Z6776 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2675 u120 120) u124 124),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4380 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,Z5236,Z1099,Z1099⟩,⟨(R Z2043 u111 111),(R (R Z7184 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3041 107)⟩,⟨⟨Z292,Z4656,Z292,Z292⟩,⟨(R u92 Z1349 92),(R (R Z5536 u23 23) u87 87),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2230 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3392⟩,⟨⟨Z472,(R Z4904 u78 78),Z472,Z472⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,(R u113 Z2510 113),Z3642⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5091 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1870,Z6889,Z1870,Z1870⟩,(R u56 Z2738 56),Z3881⟩⟩,⟨⟨⟨Z172,Z4421,Z172,Z172⟩,⟨Z1137,Z5260,Z1137,Z1137⟩,⟨Z2060,(R (R Z7301 u16 16) u80 80),Z2060,Z2060⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z335,(R Z4761 u78 78),Z335,Z335⟩,⟨(R u92 Z1395 92),(R (R Z5565 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2270 107),Z7620,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3458⟩,⟨⟨(R Z511 u78 78),Z4927,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5761,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3688⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5119 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),Z6932,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2834 u120 120),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4148 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),(R Z5150 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1979,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z1979,Z1979⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z213 1),Z4520,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R (R Z5425 u23 23) u87 87),Z1267,Z1267⟩,⟨(R Z2096 u120 120),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z375 u16 16),(R (R Z4819 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1492,Z5610,Z1492,Z1492⟩,⟨Z2329,Z7720,Z2329,Z2329⟩,Z3525⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4996,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1780,Z6719,Z1780,Z1780⟩,(R u113 Z2612 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4249,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1063 u23 23),(R (R Z5208 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1996,(R (R Z7143 u30 30) u94 94),Z1996,Z1996⟩,(R u126 Z2989 126)⟩,⟨⟨Z261,Z4568,Z261,Z261⟩,⟨Z1316,(R (R Z5521 u23 23) u87 87),Z1316,Z1316⟩,⟨(R Z2204 u105 105),(R (R Z7384 u16 16) u80 80),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3328⟩,⟨⟨Z406,Z4852,Z406,Z406⟩,⟨Z1578,Z5666,Z1578,Z1578⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7834,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3613⟩,⟨⟨(R u109 Z659 109),Z5028,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1841,Z6790,Z1841,Z1841⟩,(R u49 Z2700 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4384 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨(R Z2048 u111 111),(R (R Z7229 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z297 u78 78),(R Z4733 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1371,(R (R Z5543 u23 23) u87 87),Z1371,Z1371⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7476,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3417⟩,⟨⟨Z484,(R Z4910 u78 78),Z484,Z484⟩,⟨Z1621,Z5718,Z1621,Z1621⟩,(R u113 Z2514 113),Z3658⟩,⟨⟨Z764,(R (R (R Z5104 u23 23) u78 78) u87 87),Z764,Z764⟩,⟨Z1877,(R (R Z6901 u16 16) u80 80),Z1877,Z1877⟩,(R Z2759 u62 62),Z3885⟩⟩,⟨⟨⟨Z176,Z4432,Z176,Z176⟩,⟨(R Z1145 u94 94),Z5269,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2064,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z2064,Z2064⟩,(R u109 Z3147 109)⟩,⟨⟨Z348,Z4771,Z348,Z348⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5572 u23 23) u87 87),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u107 Z2277 107),(R (R Z7655 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3464⟩,⟨⟨(R u43 Z521 43),Z4960,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨(R Z905 u20 20),(R Z5128 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1931 109),Z6943,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2838 u87 87) u120 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z5157 u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1983,(R (R Z7063 u16 16) u80 80),Z1983,Z1983⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),Z4536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z5458,Z1286,Z1286⟩,⟨(R Z2101 u120 120),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3263 u111 111)⟩,⟨⟨Z383,Z4827,Z383,Z383⟩,⟨Z1509,Z5618,Z1509,Z1509⟩,⟨(R u45 Z2334 45),(R (R Z7779 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3559⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5004,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),Z6734,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4369 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1089 u87 87),(R (R Z5225 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2018 u47 47),Z7164,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2996 u124 124)⟩,⟨⟨Z268,Z4588,Z268,Z268⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5525 u23 23) u87 87),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2213 43),(R (R Z7414 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),Z4861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1585,Z5679,Z1585,Z1585⟩,(R u128 Z2478 128),Z3617⟩,⟨⟨(R Z665 u78 78),(R Z5061 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1853,(R (R Z6850 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2714 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4400 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u30 30),Z5248,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u56 Z2052 56),(R (R Z7260 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z302,(R Z4751 u78 78),Z302,Z302⟩,⟨(R Z1384 u28 28),(R (R Z5550 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2246 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3436⟩,⟨⟨Z499,(R Z4914 u78 78),Z499,Z499⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5738,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2518 113),Z3674⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1887,(R (R Z6920 u16 16) u80 80),Z1887,Z1887⟩,(R u126 Z2778 126),(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨Z180,Z4465,Z180,Z180⟩,⟨Z1215,Z5276,Z1215,Z1215⟩,⟨(R u56 Z2068 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨(R Z352 u87 87),Z4775,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 (R u84 Z1447 84) 92),Z5588,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u45 Z2301 45),Z7669,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3491⟩,⟨⟨(R u43 Z530 43),(R (R Z4969 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1743,Z5778,Z1743,Z1743⟩,(R u113 Z2555 113),Z3718⟩,⟨⟨(R u84 Z921 84),(R Z5132 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1962,Z6976,Z1962,Z1962⟩,(R u56 Z2846 56),Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26522 ok26522)
