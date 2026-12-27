import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1144001175226744862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 1098976176351641650) (lf 13893214411) (lf 13893214411)) (lf 130307900154029)) (node (node (lf 110511187370119) (lf 17047249022) (lf 110511187370119) (lf 110511187370119)) (node (lf 1581201) (lf 8855301946572114755638) (lf 1581201) (lf 1581201)) (node (lf 102762089264516544363790356) (lf 1044926379994890278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706483601589)) (node (node (lf 79724190736521) (lf 7379562399781945344016) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 101160640446520) (lf 101717107957927) (lf 101717107957927)) (lf 2056415) (lf 1157564758318907584)) (node (node (lf 88520954912905) (lf 13825835086) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526433) (lf 8707908112678497615880) (lf 12953526433) (lf 12953526433)) (lf 7047258149) (lf 3424567))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 8265069173412979130398) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629901) (lf 127554087092304) (lf 130306960629901) (lf 130306960629901)) (lf 13503584177088541573222)) (node (node (lf 11476770955) (lf 900827140072210486) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 7600959383852160712768) (lf 133603213615283) (lf 133603213615283)) (node (lf 581655) (lf 140748897517610) (lf 581655) (lf 581655)) (lf 17114783927)) (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655849) (lf 140753864646772) (lf 3825655849) (lf 3825655849)) (lf 15101305045) (lf 3244303)) (node (node (lf 3959676955) (lf 105565330604086) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 87970460336142) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845) (lf 3408201))) (node (node (node (lf 10000343173) (lf 878301993096364056) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965346338) (lf 1080969471201902632) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1071978770998050958) (lf 747687703466000420) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13577312605488510992464)) (node (node (lf 774698310208405636) (lf 7084234350616960499728) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852171315) (lf 116007604191240) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002143725928598) (lf 1153055657374416952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816747)) (node (node (lf 954846693886673028) (lf 7084369463003828371480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897432) (lf 8781388844198808289288) (lf 105565532897432) (lf 105565532897432)) (lf 1585320401457315920) (lf 3359007)) (node (node (lf 999887088878043286) (lf 109964048269376) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15503794375) (lf 828750302298963988) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3424599))) (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 8264961099116549947444) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192781) (lf 1062939679261327396) (lf 62128917192781) (lf 62128917192781)) (lf 7852679219)) (node (node (lf 13892722831) (lf 819734300642836496) (lf 13892722831) (lf 13892722831)) (node (lf 101716973625493) (lf 14966587454) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564270233) (lf 9003074085033454960744) (lf 14564270233) (lf 14564270233)) (lf 141304358985975)) (node (node (lf 10671546503) (lf 1409064) (lf 10671546503) (lf 10671546503)) (node (lf 483381) (lf 828737103596027912) (lf 483381) (lf 483381)) (lf 1925349) (lf 3326247)) (node (node (lf 1008911880453079192) (lf 131955086458956) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 801730904363253796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846266603) (lf 3309923)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 125905692565637) (lf 7600878300367170224158) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 1098979474886524984) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080994218402152652)) (node (node (lf 684626317392527492) (lf 116561319460904) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16174817425) (lf 8855446061760190873654) (lf 16174817425) (lf 16174817425)) (node (lf 9003002018649834406084) (lf 1071947978161913894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416484532)) (node (node (lf 10805715085) (lf 7527172381168909221904) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 140752455139384) (lf 828762948696850582) (lf 828762948696850582)) (lf 1728667) (lf 3219847)) (node (node (lf 101715631349897) (lf 17047060606) (lf 101715631349897) (lf 101715631349897)) (node (lf 140750441873568) (lf 639588118269378572) (lf 140750441873568) (lf 140750441873568)) (lf 7852564549) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9372026940224896368670) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 17181179984) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194319)) (node (node (lf 7453250302387237781643) (lf 1080966172667043898) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 8855355995265201438784) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777863) (lf 1044932977064804402) (lf 1777863) (lf 1777863)) (lf 7852597305)) (node (node (lf 10182981059645284720658) (lf 116558433779736) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3825639449) (lf 6789041405042750504968) (lf 3825639449) (lf 3825639449)) (lf 778319) (lf 3490065)) (node (node (lf 12550627475) (lf 116560447045686) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 747675608838094862) (lf 125908377247941) (lf 125908377247941)) (lf 7449927751) (lf 3391821))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 837769597792239670) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 8560054952304818077732) (lf 53331750412365) (lf 53331750412365)) (lf 1657386792527921232)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639445) (lf 122606285078542) (lf 3825639445) (lf 3825639445)) (node (lf 5973385241) (lf 134148203872318) (lf 5973385241) (lf 5973385241)) (lf 1144052310303654074)) (node (node (lf 1237015) (lf 11544018974) (lf 1237015) (lf 1237015)) (node (lf 4228341803) (lf 747672309095251976) (lf 4228341803) (lf 4228341803)) (lf 1013431976714764448) (lf 3490079)) (node (node (lf 88521357598865) (lf 123158187999296) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 738671708118220820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047028777) (lf 3440987))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 1958059) (lf 7822338320538517733428) (lf 1958059) (lf 1958059)) (node (lf 53331750363153) (lf 8707908128071660404772) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515)) (node (node (lf 10671480967) (lf 7822230214356251344912) (lf 10671480967) (lf 10671480967)) (node (lf 828761849185206420) (lf 127558315409512) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680011) (lf 1153055660998295662) (lf 680011) (lf 680011)) (lf 1153061709118619870)) (node (node (lf 31337759301653) (lf 12885426216) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356244511) (lf 9002839845076273135624) (lf 35738356244511) (lf 35738356244511)) (lf 1925351) (lf 3195179)) (node (node (lf 319523) (lf 131955220676686) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1098968479770247204) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 7084387480700872769566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 127554087092286) (lf 59928820162573) (lf 59928820162573)) (lf 1067481769849749676)) (node (node (lf 900803498022609028) (lf 900818892459933748) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 92487031319406406334308386) (lf 8855337977568157040698) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002017000365523092) (lf 8781695105466144456742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974963)) (node (node (lf 3422724115) (lf 8855355968876922372112) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685179542) (lf 134154579509328) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 9224371956932425629850) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 109963242962996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 738667310071709708) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3506497))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 864791188308672552) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1099008062188847212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 1207006482449645572) (lf 918844288233209928) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8929043885775664726162) (lf 8855355999663247949896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 101160438972472) (lf 2023635) (lf 2023635)) (lf 1693418338057388088)) (node (node (lf 99516071190675) (lf 810731499300388888) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 87970057682952) (lf 3825541145) (lf 3825541145)) (lf 1827023) (lf 3277077)) (node (node (lf 10551960965571011592206) (lf 105565599039546) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 1153022669206519822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 3457359))) (node (node (node (lf 13221798021) (lf 1597612) (lf 13221798021) (lf 13221798021)) (node (lf 12550758539) (lf 1080966176693944378) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 828752496758816804) (lf 62127843434569) (lf 62127843434569)) (lf 141303419363561)) (node (node (lf 9961593097067841052678) (lf 109960827043856) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7852171285) (lf 116008006844430) (lf 7852171285) (lf 7852171285)) (node (lf 729161) (lf 1153052359644790852) (lf 729161) (lf 729161)) (lf 893021)) (node (node (lf 2080563207) (lf 105563719991326) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 1153012773199069192) (lf 138001260109995) (lf 138001260109995)) (lf 843877) (lf 3227941)) (node (node (lf 123705863954577) (lf 113263120072776) (lf 123705863954577) (lf 123705863954577)) (node (lf 40136939708425) (lf 828743700665794580) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 3408225))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 9371900851529957670964) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 8781713118765142343716) (lf 942163) (lf 942163)) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 8855256889685120040976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 17181696160) (lf 1499191) (lf 1499191)) (lf 614427) (lf 141304358904033)) (node (node (lf 10330573028832560988168) (lf 16107044904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 1062924286098391048) (lf 69823350956063) (lf 69823350956063)) (lf 1990891) (lf 3326251)) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258756) (lf 801734202898137130) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1941613) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764834) (lf 7527136360068471586846) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886871693) (lf 17181179966) (lf 130305886871693) (lf 130305886871693)) (lf 62129856929871)) (node (node (lf 2885902347) (lf 954862082686615587) (lf 2885902347) (lf 2885902347)) (node (lf 102816619602099) (lf 9371873833230728282170) (lf 102816619602099) (lf 102816619602099)) (node (lf 680007) (lf 140748897370154) (lf 680007) (lf 680007)) (lf 8523800631)) (node (node (lf 12013723795) (lf 10200875032) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 1071984269629177960) (lf 35737953558569) (lf 35737953558569)) (lf 794717) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 123157382692916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 1071933684510752780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3195205))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 1080966172666970152) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 140753864228980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946281)) (node (node (lf 112711552835723) (lf 954875284275494988) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639475) (lf 639585919447449608) (lf 3825639475) (lf 3825639475)) (node (lf 1826967) (lf 140749837041720) (lf 1826967) (lf 1826967)) (lf 1007731)) (node (node (lf 117108257235077) (lf 954857689203769368) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 6789140484234552836104) (lf 106115288703129) (lf 106115288703129)) (lf 12986944728738600517712) (lf 3424537)) (node (node (lf 88521357615255) (lf 116560715481146) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 1098956382189256718) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3391829))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (node (lf 11611234445) (lf 1008922876307046484) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 1153022670682914852) (lf 62127843434513) (lf 62127843434513)) (lf 17248952557)) (node (node (lf 9731956871) (lf 123154966773776) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 122606687879206) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 140753058463824) (lf 14564368585) (lf 14564368585)) (lf 14093884496544902398014)) (node (node (lf 10268893319) (lf 116558836432926) (lf 10268893319) (lf 10268893319)) (node (lf 137451504222362) (lf 6789203534629336137736) (lf 137451504222362) (lf 137451504222362)) (lf 942183) (lf 3162407)) (node (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485877828) (lf 1153049057888632852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (node (lf 130853293572238) (lf 8855274924974350483510) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728659) (lf 8560054953404329705510) (lf 1728659) (lf 1728659)) (lf 958517)) (node (node (lf 44531361882121) (lf 7822257235954015617040) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 140752454991910) (lf 34638307680295) (lf 34638307680295)) (lf 1810643) (lf 141304291786976)) (node (node (lf 101715094462613) (lf 12483657786) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672799) (lf 1062924286098538504) (lf 69823216672799) (lf 69823216672799)) (lf 1597603) (lf 3277107)) (node (node (lf 55528894308389) (lf 819741997224230942) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874296242312) (lf 140748898172970) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584194637) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 837764099294576670) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772262603) (lf 140749435043890) (lf 15772262603) (lf 15772262603)) (lf 132507057823949)) (node (node (lf 84122371432581) (lf 107214597963816) (lf 84122371432581) (lf 84122371432581)) (node (lf 1974465) (lf 9371810780636921724982) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632852) (lf 1062940778772807718) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134705544077493)) (node (node (lf 88520417992845) (lf 7527136352371890192400) (lf 88520417992845) (lf 88520417992845)) (node (lf 101717107957911) (lf 116010825416760) (lf 101717107957911) (lf 101717107957911)) (lf 1826971) (lf 141303352131776)) (node (node (lf 101715631349909) (lf 14228488276) (lf 101715631349909) (lf 101715631349909)) (node (lf 17248559289) (lf 8781695088973470040072) (lf 17248559289) (lf 17248559289)) (lf 7852630117) (lf 3506487))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 9371873817837565493278) (lf 15503515783) (lf 15503515783)) (node (lf 1062970472097464516) (lf 129753110380624) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13503584176538450182222)) (node (node (lf 13624254603) (lf 954870335600754742) (lf 13624254603) (lf 13624254603)) (node (lf 133602810945683) (lf 7822320312737077985344) (lf 133602810945683) (lf 133602810945683)) (node (lf 974871) (lf 828760193340211250) (lf 974871) (lf 974871)) (lf 16577781943)) (node (node (lf 46730922074117) (lf 105563317338136) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655833) (lf 140753864745076) (lf 3825655833) (lf 3825655833)) (lf 15101305037) (lf 3375377)) (node (node (lf 10671579283) (lf 109963377180726) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 1044923084010487822) (lf 112713432342661) (lf 112713432342661)) (lf 1892455) (lf 3424585))) (node (node (node (lf 11074084997) (lf 900827138058944536) (lf 11074084997) (lf 11074084997)) (node (lf 1342130965958639626) (lf 1008919572671741992) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1071978770998018190) (lf 8560036937906308562980) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1657386792662171752)) (node (node (lf 918813498284261508) (lf 86871082516496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412517) (lf 122604673957896) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 127550328799294) (lf 6510288981) (lf 6510288981)) (lf 17114816699)) (node (node (lf 954862087250813074) (lf 7379562404179991855128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565532881048) (lf 1153011673687425032) (lf 105565532881048) (lf 105565532881048)) (lf 141302345474209) (lf 3408159)) (node (node (lf 999887088878043278) (lf 112163071557696) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13490512007) (lf 87970862989332) (lf 13490512007) (lf 13490512007)) (lf 7584161865) (lf 3490135))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 7527172400960118521908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 1071946878650286116) (lf 53331750395921) (lf 53331750395921)) (lf 111830139851395719213236274)) (node (node (lf 10671480971) (lf 837748699420753936) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 14161281104) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 1153051262549065832) (lf 761931) (lf 761931)) (lf 141304358985967)) (node (node (lf 12282224791) (lf 12080021544) (lf 12282224791) (lf 12282224791)) (node (lf 532533) (lf 8560117987306438590472) (lf 532533) (lf 532533)) (lf 1990885) (lf 3457321)) (node (node (lf 1008911880453079184) (lf 139651667968076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 828752502127525924) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 8264961087021922041886) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 140749837697080) (lf 1679437) (lf 1679437)) (lf 1080994218402152620)) (node (node (lf 7379382255801213173892) (lf 123158389948512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131954281644176) (lf 9371954895824997842998) (lf 131954281644176) (lf 131954281644176)) (node (lf 8117540287063797563540) (lf 1098969576328790054) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 10805715081) (lf 7600959357463881646096) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277862) (lf 17181696062) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2056395) (lf 3227907)) (node (node (lf 119307817394313) (lf 100067638165556) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 8781289767206029213708) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3375425))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 105564659515432) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 1062977066146562152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773485263)) (node (node (lf 1155085) (lf 900825483422728227) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 7822347334334842257472) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023641) (lf 140749434388530) (lf 2023641) (lf 2023641)) (lf 1693418338862825560)) (node (node (lf 83418980840614172431630340) (lf 131951596797976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953443865) (lf 639585919246123016) (lf 35737953443865) (lf 35737953443865)) (lf 1040479) (lf 3522833)) (node (node (lf 12550627467) (lf 123157516910646) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 765690007347609614) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3359055))) (node (node (node (lf 13221601413) (lf 327715) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 864791195556511798) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 6789203550022498926628) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107241)) (node (node (lf 1171471) (lf 100065222246416) (lf 1171471) (lf 1171471)) (node (lf 7852204085) (lf 1004393985898496014) (lf 7852204085) (lf 7852204085)) (node (lf 6510288969) (lf 17180524606) (lf 6510288969) (lf 6510288969)) (lf 1007733)) (node (node (lf 2080579607) (lf 98966650126366) (lf 2080579607) (lf 2080579607)) (node (lf 3959840811) (lf 747672310303211528) (lf 3959840811) (lf 3959840811)) (lf 9445746397716005191840) (lf 3522847)) (node (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 8560027921910960783380) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3473755))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (node (lf 1368207) (lf 8855355988668131672116) (lf 1368207) (lf 1368207)) (node (lf 62127843385361) (lf 8781695104366632828964) (lf 62127843385361) (lf 62127843385361)) (lf 16577880243)) (node (node (lf 113810124955783) (lf 6863008529720864587792) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098979476296319140) (lf 130856850292846) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1007699) (lf 1153061709118554334)) (node (node (lf 31337759285257) (lf 13422362664) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 1153022668803866632) (lf 69823350956091) (lf 69823350956091)) (lf 1990887) (lf 3244331)) (node (node (lf 352291) (lf 139651802185806) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 140748495519780) (lf 119310502109321) (lf 119310502109321)) (lf 16040943787) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 8264979101420431556638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 129753110380606) (lf 59928551661581) (lf 59928551661581)) (lf 1080994217999302828)) (node (node (lf 1006739467) (lf 900827139937992756) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 7822347331036307374138) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 1153049059096592422) (lf 729159) (lf 729159)) (lf 1040503)) (node (node (lf 10134659219) (lf 8855364976076177129488) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 17181597776) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1810525) (lf 3318163)) (node (node (lf 7969822190145161576596) (lf 112162266251316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 747674509326467084) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3522881))) (node (node (node (lf 1409392645) (lf 900827137522073616) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 927841584031383592) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 140753327358060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718415)) (node (node (lf 1207006482650996740) (lf 927851487487967304) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 8929061900174174208146) (lf 8855365006862502707272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728663) (lf 1044936275599687736) (lf 1728663) (lf 1728663)) (lf 1693417238545760312)) (node (node (lf 117108257235091) (lf 819738698689347608) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719541) (lf 140748226887688) (lf 106115288719541) (lf 106115288719541)) (lf 2089183) (lf 3293461)) (node (node (lf 10551960982613777399830) (lf 109963645616186) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 1044913185855504398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3490127))) (node (node (node (lf 7231862348606289805445) (lf 12080021539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772115115) (lf 1144016571477246010) (lf 15772115115) (lf 15772115115)) (node (lf 44535523123217) (lf 8560118002699601379364) (lf 44535523123217) (lf 44535523123217)) (lf 16175194345)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 1071979316391034894) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1062977062656868432) (lf 5973286937) (lf 5973286937)) (lf 1711434936395595868)) (node (node (lf 3691241495) (lf 109961766567966) (lf 3691241495) (lf 3691241495)) (node (lf 102816283967642) (lf 6789167505832317108232) (lf 102816283967642) (lf 102816283967642)) (lf 876645) (lf 3260709)) (node (node (lf 123708011454623) (lf 116561655005256) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 9002839851673342902292) (lf 57729796874309) (lf 57729796874309)) (lf 131957033582792) (lf 3440993))) (node (node (node (lf 40134925950981) (lf 13691805772) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040419495) (lf 7084387493895012302902) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 9003074047650059616292) (lf 1745107) (lf 1745107)) (lf 958579)) (node (node (lf 1187857) (lf 9371765723749927010320) (lf 1187857) (lf 1187857)) (node (lf 34638441930803) (lf 1071979317867429924) (lf 34638441930803) (lf 34638441930803)) (lf 1007643) (lf 141304358904001)) (node (node (lf 10330573028832560971784) (lf 17046683688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576148511) (lf 882780299124572168) (lf 34638576148511) (lf 34638576148511)) (lf 1925315) (lf 3162419)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 828755800662409258) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584194667) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 8855301933377975222302) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629957) (lf 107762877595716) (lf 130306960629957) (lf 130306960629957)) (lf 69826572574823)) (node (node (lf 5033517067) (lf 954870335466537012) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 8855392020763685584954) (lf 100617462112403) (lf 100617462112403)) (node (lf 778311) (lf 1044928579018293290) (lf 778311) (lf 778311)) (lf 17114783987)) (node (node (lf 12013756563) (lf 11543969816) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 140753059438696) (lf 35737953558553) (lf 35737953558553)) (lf 6241820749) (lf 3178765)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 140746884251660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901) (lf 3227973))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 900825483422728232) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405532684431) (lf 6272640672762163413028) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946257)) (node (node (lf 112709673787525) (lf 1144046259834699888) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 122606285029384) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 9003056044246666379320) (lf 2023623) (lf 2023623)) (lf 1007675)) (node (node (lf 117110136316053) (lf 1008900884732313624) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532897460) (lf 738665109840494600) (lf 105565532897460) (lf 105565532897460)) (lf 12986944728738600517712) (lf 3473689)) (node (node (lf 88521357615247) (lf 123157785346106) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 1153055654555844622) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3473749))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 15906218155) (lf 7379517383576880857140) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 1044925280483262500) (lf 53331750395977) (lf 53331750395977)) (lf 17248952553)) (node (node (lf 113809185431687) (lf 131951059927056) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 122606956314666) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 140753326932048) (lf 14564368537) (lf 14564368537)) (lf 14093884496544365527102)) (node (node (lf 12282175639) (lf 123155906297886) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 801715505831755784) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 942187) (lf 3211559)) (node (node (lf 123708011454609) (lf 113263388508236) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754491495030974873608) (lf 1153051256911921172) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7315742763) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 14228676692) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581229) (lf 9371783759039157452854) (lf 1581229) (lf 1581229)) (node (lf 1744981) (lf 828753596270444582) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 1224988445433233416) (lf 8264979093723850162192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 122606955659306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810635) (lf 141304291786944)) (node (node (lf 88520954929289) (lf 12886310976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 1071931485487497224) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3309875)) (node (node (lf 10773132748219717271556) (lf 864777994169024542) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 828760198708920370) (lf 1663051) (lf 1663051)) (lf 13429734148749317144652) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 6863008537417445982238) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 101165807681592) (lf 13758980235) (lf 13758980235)) (lf 132507057627309)) (node (node (lf 110511187370117) (lf 105557411561507) (lf 110511187370117) (lf 110511187370117)) (node (lf 1974417) (lf 8265069186607118663734) (lf 1974417) (lf 1974417)) (node (lf 134704738771093) (lf 1044926379995037734) (lf 134704738771093) (lf 134704738771093)) (lf 134706416615636)) (node (node (lf 88520417992841) (lf 7600923328666862616592) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802102669491) (lf 1062950674377629752) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 3162371)) (node (node (lf 101715094446217) (lf 15033794656) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695649) (lf 1153049057083326472) (lf 141300197695649) (lf 141300197695649)) (lf 7315693637) (lf 3178813))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 8855446048566051340318) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 130852622024784) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203907735759)) (node (node (lf 10403045515) (lf 954865381221548067) (lf 10403045515) (lf 10403045515)) (node (lf 102816619585683) (lf 8855337980866691924032) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038938879508502) (lf 9002839868166017318962) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1144050111280365750)) (node (node (lf 46732801155093) (lf 109961363914776) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 6789032397843495747592) (lf 4362543157) (lf 4362543157)) (lf 14832804045) (lf 3440913)) (node (node (lf 10671579275) (lf 112162400469046) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 1098966279539032078) (lf 125908377215173) (lf 125908377215173)) (lf 7449944167) (lf 3457353))) (node (node (node (lf 13221568645) (lf 918841536568459288) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 864790096044884020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 8781397866791225835556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657386792662171728)) (node (node (lf 918828891648401546) (lf 9664004112) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412501) (lf 1071979315988381704) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 129749620490302) (lf 5973385289) (lf 5973385289)) (lf 16846315707)) (node (node (lf 954862087049461892) (lf 7822320290746845429784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 6272640657369000624136) (lf 1531963) (lf 1531963)) (lf 141302345441441) (lf 3440927)) (node (node (lf 999887088878010510) (lf 113262583201856) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15503843527) (lf 1098966279941685268) (lf 15503843527) (lf 15503843527)) (lf 7584161833) (lf 3359067))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 1400999) (lf 7822320306140008218676) (lf 1400999) (lf 1400999)) (node (lf 62127843418129) (lf 1098968476817162276) (lf 62127843418129) (lf 62127843418129)) (lf 16577896691)) (node (node (lf 113810124955787) (lf 864770297587630096) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025301) (lf 14966587472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007709) (lf 1153055660595642472) (lf 1007709) (lf 1007709)) (lf 141304358953199)) (node (node (lf 12282159239) (lf 12214255656) (lf 12282159239) (lf 12282159239)) (node (lf 173727132631092) (lf 8707691939896383438856) (lf 173727132631092) (lf 173727132631092)) (lf 1876163) (lf 3522857)) (node (node (lf 1008911880453030032) (lf 116562057658446) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 110514274869385) (lf 90170691403812) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 8855256897381701435422) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551710789) (lf 107762877497406) (lf 59928551710789) (lf 59928551710789)) (lf 8855504637150434525356)) (node (node (lf 900799099506311300) (lf 819754099167117364) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 9371810782835944980538) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 140748629082150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705476960436)) (node (node (lf 720655664502898824) (lf 8855337954478412857360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986675685277846) (lf 127557509644368) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1663131) (lf 3252619)) (node (node (lf 119309428072601) (lf 102266661453876) (lf 119309428072601) (lf 119309428072601)) (node (lf 581699) (lf 87970326118412) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3440961))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 918833285130780712) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097415308) (lf 1099005863165591656) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114718443)) (node (node (lf 1206973497100812292) (lf 900825483422752832) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 8855365002464456196160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777815) (lf 1153049059901898802) (lf 1777815) (lf 1777815)) (lf 1693418338862825528)) (node (node (lf 10182981059645083369476) (lf 139648178307096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543145) (lf 6789068426640514777096) (lf 4362543145) (lf 4362543145)) (lf 778271) (lf 3178773)) (node (node (lf 837756402512576650) (lf 131953610063926) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 828740402130911246) (lf 125907840311429) (lf 125907840311429)) (lf 16040927463) (lf 3408207))) (node (node (node (lf 11074183301) (lf 1597480) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 864793394579767354) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523155985) (lf 801730898994544676) (lf 44535523155985) (lf 44535523155985)) (lf 141303419363565)) (node (node (lf 43432789811215) (lf 102264245534736) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557072917) (lf 1004396184921784334) (lf 3557072917) (lf 3557072917)) (node (lf 794713) (lf 1098986069003206724) (lf 794713) (lf 794713)) (lf 1007725)) (node (node (lf 3691192343) (lf 100066161770526) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 8560036922513145774088) (lf 34638576115755) (lf 34638576115755)) (lf 1153045214564941984) (lf 3178789)) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 9002749779680795328532) (lf 44535120453701) (lf 44535120453701)) (lf 1080992019110461640) (lf 3318163))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (node (lf 1958055) (lf 7822347327737772490804) (lf 1958055) (lf 1958055)) (node (lf 62128917192721) (lf 9003056033251550101540) (lf 62128917192721) (lf 62128917192721)) (lf 16846315699)) (node (node (lf 13892706439) (lf 7084369458605781860368) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 134154579869812) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 679963) (lf 1153061708850118878)) (node (node (lf 10330428896601853558792) (lf 14227767336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356211743) (lf 74772159905800) (lf 35738356211743) (lf 35738356211743)) (lf 1892547) (lf 3260715)) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 91270203179046) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9371783745845017919518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 130852622024766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999)) (node (node (lf 2885787659) (lf 918833290969448500) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 8265069188806141919290) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974937) (lf 1153019372550635562) (lf 974937) (lf 974937)) (lf 974951)) (node (node (lf 10403094675) (lf 9371954874934276915216) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 17181696080) (lf 1515577) (lf 1515577)) (lf 6510321749) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 113261777895476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 765688907835981836) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3547567))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 900822184887795752) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 1099009161700474990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372026984762366017742)) (node (node (lf 95117487743115) (lf 954873085252239432) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929061901273685835922) (lf 8855365009061525962828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 1062950674377605176) (lf 1827015) (lf 1827015)) (lf 2056315)) (node (node (lf 117110136283283) (lf 864774695634141208) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 6125057697579801018376) (lf 101717107974297) (lf 101717107974297)) (lf 1826975) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 112162668904506) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 1062927584633421838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577847527) (lf 3539279))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 918839888643194944) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 8781478931584518651940) (lf 62128917192783) (lf 62128917192783)) (lf 141303419347177)) (node (node (lf 9731956875) (lf 113259361976336) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 140752454795278) (lf 101716973740197) (lf 101716973740197)) (node (lf 729113) (lf 1071984262045827152) (lf 729113) (lf 729113)) (lf 2089087)) (node (node (lf 10268893331) (lf 112160789856286) (lf 10268893331) (lf 10268893331)) (node (lf 137451504287914) (lf 765686708812726280) (lf 137451504287914) (lf 137451504287914)) (lf 942181) (lf 3309861)) (node (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 140747421122580) (lf 44535120437257) (lf 44535120437257)) (lf 131957033566408) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 13825761358) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040419471) (lf 7600896327959819272246) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 1153051257985663012) (lf 1728707) (lf 1728707)) (lf 958565)) (node (node (lf 9346855575561) (lf 7379535378184181071888) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 140752454975524) (lf 31339772796967) (lf 31339772796967)) (lf 104576584825608356753915930) (lf 141304358772929)) (node (node (lf 88520954929301) (lf 12081004596) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705591) (lf 9002893888271801679880) (lf 69823216705591) (lf 69823216705591)) (lf 1990851) (lf 3195187)) (node (node (lf 1466531) (lf 139653010145376) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 93469226287146) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315742797) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 9371810767442782191646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 1098986071956291652) (lf 121509793800333) (lf 121509793800333)) (lf 62129856897103)) (node (node (lf 9597722763) (lf 1080962877555081268) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 8855446063959214129210) (lf 133602945179827) (lf 133602945179827)) (node (lf 778263) (lf 1062942977796210730) (lf 778263) (lf 778263)) (lf 16577880247)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 140753327874156) (lf 4362543159) (lf 4362543159)) (lf 761941) (lf 3244301)) (node (node (lf 2080595987) (lf 139650057355316) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115943859833552900) (lf 1153049057351761932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3293509))) (node (node (node (lf 4630814725) (lf 107212584583192) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 927847081589604392) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 6789149506826970382372) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856913489)) (node (node (lf 112711552868493) (lf 83572547584016) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187621) (lf 828737103797354504) (lf 3557187621) (lf 3557187621)) (node (lf 1630359) (lf 1153049060304551992) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 117110136283269) (lf 6715425574329711493144) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845495992472) (lf 738665111048454152) (lf 864792845495992472) (lf 864792845495992472)) (lf 1585320401457348696) (lf 3490073)) (node (node (lf 88521357582479) (lf 131953878499386) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302181895) (lf 738678309751390228) (lf 5302181895) (lf 5302181895)) (lf 15503777959) (lf 3490133))) (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (node (lf 11611185293) (lf 7527091336166825705524) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418185) (lf 1062939679261179940) (lf 62127843418185) (lf 62127843418185)) (lf 1153054011731837160)) (node (node (lf 10671497359) (lf 139647641436176) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573477) (lf 101165807853624) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 140753461166160) (lf 15101272265) (lf 15101272265)) (lf 14093884494345342271550)) (node (node (lf 10671546515) (lf 131951999451166) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 828737102388068360) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 106994141370981130044981282) (lf 3227943)) (node (node (lf 864779649745617040) (lf 116561923440716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527523827993837576) (lf 1153052356423565332) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449960491) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417361) (lf 7379562420672666271798) (lf 1417361) (lf 1417361)) (node (lf 64327135043605) (lf 8560118003799113007142) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565)) (node (node (lf 1225023080250851340) (lf 8855274904083629555728) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104703966975552176150) (lf 1071979318270083114) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2056413) (lf 141304291655872)) (node (node (lf 101715631349911) (lf 13423181896) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362592313) (lf 1098953083654373384) (lf 4362592313) (lf 4362592313)) (lf 1876069) (lf 3326259)) (node (node (lf 10773348927599102173218) (lf 900806791724859422) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302231115) (lf 97867272798258) (lf 5302231115) (lf 5302231115)) (lf 132507057873101) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 7084369466302363254814) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 101165807829048) (lf 13893197963) (lf 13893197963)) (lf 130307497500845)) (node (node (lf 110511187435657) (lf 105557613084712) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953428113) (lf 9371873831031705026614) (lf 12953428113) (lf 12953428113)) (node (lf 134704470204565) (lf 1062940778772955174) (lf 134704470204565) (lf 134704470204565)) (lf 134706416615604)) (node (node (lf 9731940489) (lf 8855301925681393827856) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 1071979319209607224) (lf 135801968418983) (lf 135801968418983)) (lf 2056403) (lf 3187075)) (node (node (lf 119309428007061) (lf 16107536496) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559265) (lf 6272532573176966791180) (lf 17248559265) (lf 17248559265)) (lf 7315693605) (lf 3244349))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 9371954882630858309662) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062962225558880396) (lf 134151156957264) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114734831)) (node (node (lf 13624500363) (lf 1080966172666970147) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 7600977398250670227520) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827033) (lf 140749434241074) (lf 1827033) (lf 1827033)) (lf 7986815033)) (node (node (lf 10182836929063844724740) (lf 112160387203096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639465) (lf 630578719991365640) (lf 3825639465) (lf 3825639465)) (lf 794719) (lf 3457297)) (node (node (lf 12550660251) (lf 113261912113206) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 738668409583337486) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3375437))) (node (node (node (lf 10000375941) (lf 954870333587488792) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 918833291573428276) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523156041) (lf 1153012775078117412) (lf 44535523156041) (lf 44535523156041)) (lf 1657386792662138960)) (node (node (lf 918828891447050372) (lf 11543904272) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825639461) (lf 140752454746120) (lf 3825639461) (lf 3825639461)) (node (lf 729173) (lf 130849266335806) (lf 729173) (lf 729173)) (lf 16846250171)) (node (node (lf 954862087250813060) (lf 10603528222) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341811) (lf 6789149491433807593480) (lf 4228341811) (lf 4228341811)) (lf 1153045214564942040) (lf 3473695)) (node (node (lf 999886538786652302) (lf 116561118134336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13893165191) (lf 6789140490831622602772) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3391835))) (node (node (node (lf 10134610055) (lf 12885426211) (lf 10134610055) (lf 10134610055)) (node (lf 1400975) (lf 7600977391653600460852) (lf 1400975) (lf 1400975)) (node (lf 62128917192777) (lf 140748494864420) (lf 62128917192777) (lf 62128917192777)) (lf 16846332147)) (node (node (lf 13892706443) (lf 837764098355052560) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 127557510103144) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1153055660864077932) (lf 761883) (lf 761883)) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 12482723880) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 8781478916191355863048) (lf 35738356244535) (lf 35738356244535)) (lf 1876131) (lf 3162411)) (node (node (lf 303139) (lf 123159127523406) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 90170691551268) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049378) (lf 9371765731446508404766) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162629) (lf 10738073662) (lf 59928820162629) (lf 59928820162629)) (lf 1080994218401956012)) (node (node (lf 900803498022609030) (lf 878301994975412276) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 92484965266054652776169490) (lf 7822320309438543102010) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9002984002601856041108) (lf 8707908129171172032550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 1204243) (lf 7600977371862391160848) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 129756532932688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056347) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 140748226920460) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3473729))) (node (node (node (lf 1409359877) (lf 10939924496) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 837769590141796392) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556295) (lf 140753058922600) (lf 61028197556295) (lf 61028197556295)) (lf 140203773452495)) (node (node (lf 1207006482650996746) (lf 1080971125838446656) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8929061901273753084066) (lf 7600977402648716738632) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728711) (lf 9003074055346641010738) (lf 1728711) (lf 1728711)) (lf 1693418338862694456)) (node (node (lf 10182981059645284720644) (lf 9371657641756916432920) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543129) (lf 666607517010395144) (lf 4362543129) (lf 4362543129)) (lf 1843423) (lf 3227925)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9002839848374808018958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3440975))) (node (node (node (lf 13221666949) (lf 1409187) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 927843789363068986) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 9002812838871671652388) (lf 53331750412361) (lf 53331750412361)) (lf 16175194349)) (node (node (lf 9961593097067841052682) (lf 105562780467216) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7852171301) (lf 1004403881503293454) (lf 7852171301) (lf 7852171301)) (node (lf 6510288921) (lf 140750642348100) (lf 6510288921) (lf 6510288921)) (lf 958573)) (node (node (lf 2080563219) (lf 102265185058846) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 8781397851398063046664) (lf 102816351084699) (lf 102816351084699)) (lf 1153045214564909216) (lf 3195173)) (node (node (lf 106113677910161) (lf 112163608428616) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259987013) (lf 1153011674492731412) (lf 57729259987013) (lf 57729259987013)) (lf 131957033582820) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1958031) (lf 8855392017465150701620) (lf 1958031) (lf 1958031)) (node (lf 696403) (lf 1153049058962374692) (lf 696403) (lf 696403)) (lf 9224480056519836713138)) (node (node (lf 13892837519) (lf 8264961079325340647440) (lf 13892837519) (lf 13892837519)) (node (lf 1098979476296204436) (lf 17181179987) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1007691) (lf 1148555360443678942)) (node (node (lf 10330573028832560988180) (lf 15033172008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 1044909887320473608) (lf 69823350956087) (lf 69823350956087)) (lf 1892515) (lf 3309867)) (node (node (lf 1351843) (lf 131955623329876) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 140748629737510) (lf 128107668906121) (lf 128107668906121)) (lf 9224444023324234301610) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 10846928731713944436742) (lf 7379562407478526738462) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130305886871749) (lf 134151156957246) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574827)) (node (node (lf 2885804043) (lf 918841538447507508) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319406406267060242) (lf 8855364999165921312826) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 729111) (lf 828755795293700138) (lf 729111) (lf 729111)) (lf 974903)) (node (node (lf 12013707411) (lf 86871619387416) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1071984262045827155) (lf 3825655861) (lf 3825655861)) (lf 6510321741) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 116560312827956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 1044912086343876620) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3178821))) (node (node (node (lf 4630618117) (lf 1080971122617221136) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 927843783054671912) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 140753461575790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974385)) (node (node (lf 112709673787531) (lf 927853686511222860) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9371954909019137376334) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 1098979471933440056) (lf 2023647) (lf 2023647)) (lf 1040507)) (node (node (lf 99516071190661) (lf 819749700382408728) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 6272631650169745866760) (lf 106115288719513) (lf 106115288719513)) (lf 1843297) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 113262180548666) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 1071934784022380558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047) (lf 3375445))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 1080973873275338824) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 9002839860469435924516) (lf 53331750412305) (lf 53331750412305)) (lf 16175177961)) (node (node (lf 87420906365063) (lf 116557896908816) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740181) (lf 122606553661476) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 1099005860212703312) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 10671562903) (lf 113260301500446) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287898) (lf 8560054936911655288840) (lf 137451504287898) (lf 137451504287898)) (lf 876647) (lf 3326245)) (node (node (lf 123705863905425) (lf 131954818023496) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 9003056024455457079316) (lf 57729259970569) (lf 57729259970569)) (lf 1925227) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 13826023502) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040386703) (lf 8264979114614571089974) (lf 16040386703) (lf 16040386703)) (node (lf 1990867) (lf 1153055656032239652) (lf 1990867) (lf 1990867)) (lf 958549)) (node (node (lf 44531361898505) (lf 7600896307069098344464) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638441930791) (lf 1071979318001647654) (lf 34638441930791) (lf 34638441930791)) (lf 1827037) (lf 141303419248833)) (node (node (lf 84122774184073) (lf 12215222326) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 1044909887320621064) (lf 69823216705567) (lf 69823216705567)) (lf 1990819) (lf 3227955)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258696) (lf 93469226434602) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194661) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 12282290311) (lf 8855337962174994251806) (lf 12282290311) (lf 12282290311)) (node (lf 130305886822541) (lf 140750643003460) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574799)) (node (node (lf 10403029131) (lf 1080971125033140276) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 9371954898024021098554) (lf 102816485367955) (lf 102816485367955)) (node (lf 974919) (lf 1071950177185169450) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 140753462091886) (lf 31339772715033) (lf 31339772715033)) (lf 761933) (lf 3293453)) (node (node (lf 2080595979) (lf 102266795671606) (lf 2080595979) (lf 2080595979)) (node (lf 117111747322053) (lf 1153051256375050252) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3342661))) (node (node (node (lf 9463472261) (lf 107213927677976) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577679573002) (lf 954868679756480552) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 999912930287337614) (lf 747687702258040868) (lf 999912930287337614) (lf 999912930287337614)) (lf 62129722695761)) (node (node (lf 112711552835717) (lf 6641512492847125954576) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 828737104602660872) (lf 3557187605) (lf 3557187605)) (node (lf 2023575) (lf 1153051259327840312) (lf 2023575) (lf 2023575)) (lf 17114816755)) (node (node (lf 810731505810817156) (lf 7822230218754297856024) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 8560027915313891016712) (lf 101717040857240) (lf 101717040857240)) (lf 1585320401457348688) (lf 3522841)) (node (node (lf 8191075032088930599054) (lf 139650460008506) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 801728704534691860) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902) (lf 3359063))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 7822239241346715402292) (lf 15906218149) (lf 15906218149)) (node (lf 44535388905489) (lf 1044925280483409956) (lf 44535388905489) (lf 44535388905489)) (lf 1990771)) (node (node (lf 113810124972175) (lf 9371657637358869921808) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573461) (lf 122607895838776) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 140753863868496) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 532539) (lf 7231952413996934955016) (lf 532539) (lf 532539)) (lf 1892581) (lf 3260711)) (node (node (lf 1008894837821472912) (lf 123158993305676) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877768) (lf 1153055654958497812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3228003))) (node (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (node (lf 1974445) (lf 7600923349557583544374) (lf 1974445) (lf 1974445)) (node (lf 102762974726248130400632900) (lf 8781478932684030279718) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852433461)) (node (node (lf 1225023080250851336) (lf 9371783738148436525072) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407757334) (lf 140752455024682) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810587) (lf 1157564758318907584)) (node (node (lf 101715094462601) (lf 13691617356) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 140746615816200) (lf 175926223028280) (lf 175926223028280)) (lf 7047258181) (lf 3359031)) (node (node (lf 10773348921001831055364) (lf 1080950779504033822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302214667) (lf 97867272945714) (lf 5302214667) (lf 5302214667)) (lf 132507057873069) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p26346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x894597800f1a5618142e74d8b80920af459e4d898e9a012459e803503ce16046768203046a360c5b04d8780da08926c2c04f1a55360e15b81f100922cf448582bd059e2d6c5be83010cd233ba6c0c1ab035200a26bfc5dd16f51c16382800c9afb06a41ab4d7b8cd22df26bcc12706ca059c1bd833c842f07a417b8219042e16ac02d8b7b04ea2caa6bbc41f076d35d620d84170a211dce40987728e7f05c438cc7190e7d35ce28584289ae31c7c1a14d6f8b66173a6b6c34916d935ae03484c09ad30e3c1db47eb80da1302383c5db03d61c1a3f3c76710261e5a383c095082617ec3f387070ece090a38ac7150fd5359e40987589acb07bc02885a10425160e2c1838b006e104c33f839c9ac716b42e74d4b8436016c59547858e1a1d7238fc183166110ee1c88069087616dc1e442158bb60902106c6090bc2178c288420b8cd21a1a024c71f04162d841068b2f05920122107c75b102a1da2024cb6d042a1e1410780488f0b07ac6af420f8692357a024c71f041e2df41058b6103de1e140248d4a8f0b1c7c10a820b16c22c9c1be82651ac62d52107c20d165e1c7c1058b6103de167c10782dd16b604441a382f306fa0a3c3c287729abf09945aa429382220a3a10acb6d05262df42cf871f03de357c1a2834716b60b7410a4d5f8e3e2d2c5b68d5f16aa082c5b0837d05ee07a4134826716f62cac2d5805b043a1d643c2c7070f0a0d926aec1ef1ab9357e38f820b16c22db41be8b4b05262df42cf81e903de0d246af8d63812a0d9411f8d590f0935860f782109abf2c9c6aec0490421355632c8b7e9a9b0a0c51547dd9ab21c6a399c38f00a216841d94713871e01442d083b485272d2c38f820b16c20a4c3ee45898e261cca17ac7070eb20862149c71f1a8a07bc2ca821100920a4c59382f516e50a4e38f8d4516e616541498b5b03de083c1088049164e35542c48d5716aa02546a6840b0c1a356e2b485ce9ab3204c3b34d578bca182a6aacb2716e6195c17acb79084e104c4bf429383d20834597871f04162d84088866105ea0a4c3b987070f2e35145b9838b0b1200ec23e839b0d520f2c5bb8b7f0cb6174a6a9c75b102a1dd2106c04d0e3e082c5b081ef041a0b9c5be8d4b842216543eec6a916ed0836026871f03de0832216c1091661109e21684fb084d1c7e0f7825f04ba095c5bc8b2716aa1f746a58b730b421c7c1094d51880a10a238fcd4b16e6168412f8b7904ba2c9c12b8b550fba176c15b8d51165e00cc5ad82dd1a8d09163e6871e806700cc1c7809503d60d2c08882450ece1c1c38d872d016204b4205847b076d35461738d469a970974593825716aa025412f8b790bb607ac2c28413006e352c6a68b5b069609143b387070e3602c26a6c03707160b6c16e8b2f16fa11f4058839d0f371c74401879a9a970974593825f16f2095c5aa87dd03de084c2cf8d478d9e2df23eec0950bb607ac0f7801300560144102804d16e62cbc1c58585082602c438d871d0e0e1c343b3879b048a0e741a2834b08fa2d6c5be859b8cd20aca105c1ef1a8a2dcc6a5802b009a2cbc105820f056e0b541718b5b16fa07b4088866108fa04b46a3872c841701345978049164e00ac009838b03de158c2be85950b36167c1058b7716f22df4209847d073a1e5c3cd87070e1a1d643ee871d1a9a2d546a7c09501613536134826704ca2dec5958b4b0bb2169402d81e90aba087433082f105622d6a6a5c1ef041a0844171859b16fa35263678b789a8f1c1c3b98295068e2db26a2c1ef00a2168410847e98fd22ace40187509563161c01c8202842b19a4159801304291f7e38687df0ab9184e29084d70a91183e30785610c252abe0f5805b0435244e4118740922312943a2880b0f81243633482dd0d15242e59e82cd165d2426485891112121174223891292172abc484890d0896242a557caaf156211345594aaf88ca11645574933865a0c74197893292830c841988940956b32e41be8cca94c719e4531491188d6117c2298ab4921f11742e18cd29213243c488845112112f2e16782d11795350e02c85a704352dd61c5803d073a0e645ba83d308fa2cba5bacb7d07a62dd26a0c0a70a2134fe33485910d0934f634986b11a770dfc50fc80910161e324fec52f0a8a1b9c285843c8bab17544fe85c5143d34e64068d378ff61e924ffc52f09ba15222eac5c90b8627fa2e9c5d50abe174a69ac52f08e6135c2604d1d8a5e347268cc5311a3134ce1f483e3098117a62f486349a630d6c697c6c70d8a15ea696cd05038e0fe60d2802887eb0fe425483f49a570e3c243859d076d17a62f485e70a2134a627081949a4f13840cb4d258fa21ece40d87b88e2f1c5c3d94d2383b22542690c13b03291276251849d0db1347e29883bf1a3b100421f4d1b84920d6268cc3bf0885345e1df852f087d345636186ea9a2714bc29185469a2310042114d0f8a661a8436186ef1a1b09d41ac4d0b8d8619b41594d098e82208c39a4d078db20d563a487d9105506662f68510831f0664256818e86a70d5428783529a0b05740d181c69a0716442e64d01834e070267fc4d506461aba67ec36d19ed33ee19d819299f3149c26185150a7933de0a981b299eb149c23684cf0a8133ce26785388147027c051851099e307ac1a4824099df045c1584ced83ce07fa675c0470185) (q (ReplayFast.packedGroup 6 0xa641788049167a079c1ca858d007a0abc5aa83b70e9a204c210c7590ece1c221dbc049167a079c1018255059e2ddc5be86570b1e1212063c049167a079c06342af80560154050829904ce3554145842d076e043202ac02b06022d2c5b680a1054a0c14181829905e207d40248b3d03ce2de4157874d10261d643b384210e122c9c5aa864f00aa2dcc213841314aa0d8c523405585e20e3c38f825100a91c7e5bc84871a8d193e0248b3d03ce00ac1788b79055e1d34409876706022d2c5b687590e122d5412480a0825f155c10e405580922cf40f3804f00520154097821d0b26169c5bb42af80922cf401580a1054a0a64157803508422c9a157c049167a161c01580a1054e0a640f38ac11586080c12a82cf16ee2df42c88d89055e121634585cf0ba612142d883f28c1b0e2c209839c8843011c38f813e8257011c210410f8b221a1a015c02b16f2043c3278d46821335643a6402b80922cf4087864f16fa162c050834503ce183409581ab069e2d545b687530056080c3a688130ece031e6788109047d00ae0248b3d005600f401a8b73164e107c13080c68c9f07d416c86690561183608780a1068a07d40248b3d03ce1784336835105622d545b682b705ae0b645978b7d0072162c101874d0eaa204c3e687670f3a33c45bd864f0c1a09845938d7b047d18360248b3d16fa162c305860f0b32163c2058b7316ea2dda095c10f00922cf45608ac30c1a102c6ba812b16e62c9c2c6803d1af636326c7c7cd0f3936360248b3d03ce02c438e88030ea21d4c1014d7b812a024c5aa826716551836050860d04b60d623a9c1f500922cf415b82cf1af60ac2306c7530bca043c0fa8049167a079c132826904ce2d2c5bd8b2b0b56016c6aa860d0ac615f42cc858f05622dcc5bb82b7007a08ac100821b1b07359c3a6475386b2028212ac049167a16040f38254884310b40644255840607fc6c18254825710642108510821f012408b8b2f01420aac14f810f068a242c0958b790ea62df46bcc5970d0d1d4e0248b3d0072079c2c582030ea21d4c40187f30f0e1cc46bc412b9a8e045c024890b165e0284155829f021e04ac0b3833e8257012459e81e715621d4c3f98731007204ac23d868884ab08ac5a54109812e2dec1378b2a81430b4c084830116960bc405081f500922cf46c68b7d0cd2166c08b8b2f121600e412a86869b1b02840248b3d059e0b4c6a5c98d06be263a1dbc18306850bd608b8047027d0b4e1c18b7e855f196c5bf425580922cf40f3857d0b22080c5bb874d0b4e08ac17a412f80922cf40f38ac115860ed46998b770b4e08ac10c4109814207d40248b3d03ce0abc1568669021e045c5be8b2f0b1600e416982030ea61fcc398812702ce0cf2050c049167a0b645be858b05ae2cbc01c82b703ea079c101874d10261d643b3812f076e042415a82f106022db45a5870916aa028412a85eb1a93099c5bd8b2b0b561c3602d821c8e130d24120823f0aae002410e41098042004c5988109018209846a443b7825e012459e81e705b22df42c582b705ae2cbc01c82030eaa1f343ce87530fe61cc43a888030e3a1d34409876703ea2b045618b271a962d2c384822b16ee363c6c682b50026009c0878119025a11ec23e8b73076e164c1da8d330b5e15ea1dbc5610e1a102c1db4d8d80922cf416c8b7d0b160b5c597803915822b0c18183050ba60f2c6998d8c9a9709b41328b7b16da33c45aa470985ae2cbc0248b3d03ce0b645be858b056e00e4101874d10261d643848d4b0b5609a45bd4d4b80922cf40f382671a951c260248b3d03ce1c22386c0b1012a1c345aa425584b20952097c2b705ae2cbc16c8b7d053a012459e81e70b1600e410187530fe62dfc1c1834102ce1cc40974d91878600a2097c049167a00e433b812e9b1f195c6a44d8d96e60e2c23e839a9adf163c6b74d7796f62db4678c5dd19e135b62cb8049167a00ac01e8039006a2dcc5978b27071e121c6bb4d2b83ce162c16781fc8e132d546b687088e1b17946a447098ece1d64120823f0aae002410d45838f0e0d921f4c09500922cf45b681e707d20d2411f43e98e9a012459e803516da079c5608ac30ed61c343bb858316961c2410181fb0aaa15f42c3858b0b0216341138b7916fa2ddc5b98b610cae174c2e783e307d215ac2b785af069213046958b5b05f20a42695c2d90606046415847098ed61c343bb858316961da4384875b0e9a08f40248b3d006a02ac5b68d2b04c536262c9833b06860c0c18281871a6613042d885d09a570adc0248b3d03ce34ac5be8d8919da154410c82f105f22d6c0fa866919de242a6c4c597056e012459e8ac11586089c1158b6116ee195c48585cf0ba60af42b5856f0b6216bc5ad8cef0d160c0c26c84c09a5701241678b3c8b071d340248b3d006a2db46c48b770b6634ac5ad8d8b056e36346c78b730b062de46c8858f041536562c785ce8b070e2c0248b3d006a1e5c38384130b0618dc1cc8b7d0796340a6c9c04f090e05126c7c049167a363c6c8c2cf16f9363e2c982b70415363615b8049167a15f42c5820b16f9362e2d981f100922cf40f382030afa161c2c5858d16f22df45b98669071e15ec2ff85ce9a5736245bb85b303e21d340248b3d006a079c1a68d8b040615542be85870b161634148829516f22df45b982f10222) (ReplayFast.packedGroup 6 0x1b0435f857a948f11dc35f866e948b14cc36186ee945711cc292848c93fb11cc246490b873e12223f1c47309111e863ec87d6855b045c156479d9a1205ba048c5330c4e1bb2047c08f001e02423bcc4970a791dd631686310af51db613983528ed30a641a9476785320d5a0d2c52b03491d8641187ce8ebf14d4242c1630381069629e87cf10461d04410848481a7069406981be8aa3132423785508ebb1f5c3ec87908eb71f3c3acc82310411d4e295869906de1b623a8c52b0d320de436c474f84a615ea3a4c1631a011c7e11083128e1b133c29e4709877e0fda32fc81b1031193e2968369034206ca309c3e10c231ee42d1c81b0f41156623784c30906349467c4551890605bc3dc881b0e6d12160d984a30db110b60ad819287d3033407f43518fb21d221a6c6af05f31f5c3ec880e85e71d04161c8230f150aee0ad86a106190a5e1b6831d18090a460ab8d00851f14bc30941ff807a07fa10ec525073e122a10cc32f09aa05c20fec5bd0b7613020fcc6c3025f1a84374412b83e216f46c34109901e03263ec873c818f1dcc3a640558b22173a024cb6d00560d1c5ad40078b2634cc2e8400596da00ac5ad834700562d6c0038b7d0cc2012459e858b0586079c0638b5501922d2c13580551656025c123876b10061d443bb8005052903260638b5500562d6c0038b7d0cc2012459e82c316da079c17c82910ef21fcc3af876d01922cac1378b7b0bba16ac1a840c9812e016c0978246818f00ac5ad800716fa19840248b3d05862db40f3826704ca09a45958b4b16f60be402d85ab0522354c10e400780922cf406480070afa161c2c08b7916ee195c063825b1aad031e064800716da00ac5ad8049167a2d541a68109165609ac5a580c705f21dac401812a818f2db40158b5b069a031a095c5550aa2079c3ae8777043207e414841098212012459e80c9000e16045bb858716f2032c0fd827882130324003855116da00ac5ad8049167a079c134826d04de2d545a58b2b069a0be402d8097043a083c12340c996da00ac5ad8049167a079c2ab805516960be40648b7b04d209bc5aa8b2b069a016c10e875b102a1da406340c980562d6c5b6834700922cf40f380551696155c0158b5b16da0be42ee8b5504ce2cac02d821d0eb620543ba855b057a0a4202ac26504da35fc5aa400796da00ac5ad8049167a079c00385a300aa0bc417c82f316962d84132826d04d62d545bd8b2b069a169404b8b77048e16443b581fb0b9e200c5bc82830ea2032202ac5a300aa2dec1368b4b0b4e2ddc2c886530b9d01562ac8b6d00562d6c0248b3d03ce16ac5a5826504d62d54595834d012e091c3b588030eee0a5c14883e902220adc15d8b2f1ae22d82003cb6d00562d6c0248b3d03ce10b45bc80070fc61e243b0877100aa2d54133826516562d2c02d82f90439001e2168b7916da00ac5ad8049167a001c40a874f0ed21dd402a8b55068e00ac5ad8b6d04ca2d2c17c8049167a0af40f3828f000b0014101405583ce0d3410a400796fe1d6c0038b770cb616445b6802b16b6012459e81e70b9e16cc5a582f9043a000409540078eb610b45bc8049167a079c02a8b610256001c01e80390aba2dcc597865f0b3a0b94243868a80ab2db40158b5b00922cf40f382bb00aa08d45aa834d042a04240fe442d9ada04ae0158b5b00922cf415e8b6d068e079c101874d10261d643b3824102562d545a5826705f21c345954351843a002412340c980922cf40f3833b056e0b945588b2e81430bdc2d580a0818b031400880c8825709940638b5480570fa45b6812b00562d841a8837d14960c84515435186a22db4095802b16c20a64216837d148910b60158b6100920b1c59e435186a20fa6598838716fd0d465b6802b16c204ac1be8049167a28ac52682270692357c5a541fb8cae35ba095c02b16c2012459e81e7058e07ec5aa825b04b22de40958b2685a707d416942558b3a1a1a0fdc02b16c207ec1a88b4a83f700ac5b08049167a0b1c0f381fb046a2ddc1358b2b16da025c1a4823f0ed61d9c40188130ea20fa412a8b27007a00e41308b73165e2de42c986cf16fa19a416f868683f700ac5b08049167a0b1c0fd874d10261d9c1368d768843177415741fb80922cf40f381fa876f016c0f383b7043615442ab81fd02120aba1dbc1e70eb21d6c40988150e9a1da40fe8553055d0d460248b3d044e079c5b682f7058e1084409874d03f707f469581fb0b0e2df46b68b78869f019c2604301895212ac4fe42d3822e0b7c2cd42af812e090a12ac02b16c2012459e81e7040607ec2c0822716ee362c5a542178a421232095c587006a080c3a688130eb20152087c307098102860f38227043101560248b3d04ca2d2c5b68227042d00ae169802b06022d2c5b680a1054e0a64178805502562d540248b3d03ce043c3a688130eb209a46a4410f80922cf459780391216079c087412b80922cf459780391216079c21088130e9a043e10182550b162ddc0878b7c80ab00ac1808b4b16da0bc40248b3d03ce0154095825b04c22d54593842110260fa2095cac31582028402a82af16e60d3c5aa802b06022d2c5b6829905e2012459e81e70842204c3a6812b04aa36245bb412b80922cf401a8b27083e04aa1a7c599069e0d442f28d750c210abe02a802b06022d2c5b680a1054e))) (q (q (ReplayFast.packedGroup 6 0x1d963ca87648e1f1f6438747298fb21ca2385c8030e151cbe401872e8f3320543cc47278ff61c9a3b1c7fb0ec5129640584a48f93202c40447c190361f023d4c81b0f51198e41186628f87208c3e147898f121f923cfc7890f3d1cc63f987308e0b204c38247c790261fb2331c8010cc515763f0855c89eb1f2c27a47c58f9213d23e1c7c509e91f063e384f4894b1f04252470f8f861292006c70f00191c2e385800c9b6b1a4c35e81a11b6914e629385389b17054c0d9c52d036514ee293853a82330b64334811906060ac2485c4d90a4a242a36ec52b0db933fe34b8cfe99fb14b467e4d1583b6362a156c1f5055910860f58420921b167c486459b83ea166a685c5331a292d6e0fa8d0a842707bc10943af871e0eba1dac38f076919be23b866e823b11e408e422583e208922a6c52f0a99152e297854a8a9314bc2a4449188e61242245c4730915123e239848e88130e4c20443b1871e0ec21d9c38f076510fe298843e8a9f14bc2a743c987220f22220c531088110f6298843c888714c422144458a621112377c5330ddd1b9e29986e68dd714cc375402b80562d6a159c1f505650ad60fa82b4856307d41584cef83ea33ba0e2c535038906fe29a81be838314d40e041c38a6a070a374c5330dd11bb629986ec9c3313743d14a478d36291a70bc4dd1a25341629a8d049c2b058c0e3c535038d384e0d884f1086538461fe84149c1f0534679c4cf0a4e05c459e8cf28e7f133c67c873f0fb538366bd86ae9bbb00fc0444dcf8a3212225aac5910d0a207e2b585ce82db17240b647d78a620efc260407d8326065c099807c81a714d406947bd80e20e541f947a58be2109a3d1c52f16a91cf66e787a28e731ef440f45a38b461ea2386c5330d861ba2244c5270e1a1f5c3e987d91016203c39c8ddc82db11cc03d84d5066205b4251849f02e21cec39e87fb0fb21e9440783dd0d660e5433884889c170a646cd4ddd89aa0cc403d85c91bb914f6293853c9c130c8434b86ae82db11cc26a83310b92381c35884a1101a203c3fd87d90f4a1cf41ee816d072a047c2454e0789aa0cc403d85c91c0b05c408486b09c071004700c523084537fe0e687489bfb35141744d9f866a04ec6cf4dfb8a5a052c0d942c385860dfa6fcc11f13f91d0624b87409bef202c3d14ddd9bba05c26fac6b1100a2086411852b10421b626f9c5330c4e1baa3bbc8030eed37c617c86b09bdf04dc6944ded8d7a14ac1ba86990db137ae3508de98a6618543774dd980f237620d2c4cd0d7a0ddc0d24de78642379634b86b0825f14d40974de38a6a13fc0e04de1817600a2240c46f0901377e0ab81c90a6a03740e245478a5e151a6cbc52d1b2d1d06296837f0f161e34411880b0e8220240d98ddd89461ac26edc5c50fea191a6eccdc501fe375e3d1880b0e49295e2e285c914ad37561dd83de9ba719246e8c8091b9f202c3fb4dbb83ae27fa18cc31906fd369e0f782ea84230bac10882ec8f9b0dc4349832d0a5a052c6dd8da68e2300343e6871096db14b45b64dcd829605ba6e5c07502e133de296837919ed07e629981f89b9308e45a14211809a084268bc0e11a2d371e358861f1b87370c40647bd8fb21ef2395c7950e551eae5c18b4104562d3a0b9c8230f5505b60b9849702d90a4629781cd0521242e239890a843b11cc10e4dc58b92134403c83bb08a60f7a6e1c6470ff31fec3fc4da38532368a1d6c3ad00a537060b18d01834e14d46808b73038d36fe3bf87ce9b7b010c1774dbb904636e63c5837e9b6f053417e823102e1368e19a82ba891b11cc24648199b462062687c1a71a1e36c26dac3771a0f14ac6834da589aa36926d9cd890d5d36a609d8da8826b04f409a80289b6314d40b181a7038d36b635085331b5936be20085109b5b07e43618d2b0ddd36ae2e183d89b5311cc19a84db05de35142474d478a4e146435b8d469b4f1d0441081b309e61b623dcc51d0f7136960b781090d5d368e40d880686170d4c1328309861212fc18547b98d6e1a4c23784c70cee1ee26d0c6f307112de65bc86aa9a0f341c0d94d9f82b6367626d81929b3713f427f83569b3311bc33b84828e9314d43a44d9783663636179837e89ef136c515448589fe13dc2424d27810e349a6c5c52f0dee15323dcc4830f721ef440d87d9100e209440f86ab0dae18e43694d898f66201a03ec08300fa00a26c3c67b0d5d1dfe411877e9aff201c357462d8c5a35da6bdc75910091efe41187bf094935de34d869f0af51d763ae837e9aeb13cc3a84d718ce21aba6b7c52f09ba151a6b6c2bd17c51e4e3ca87929abf20a43d8c7fb0f61355e03b81709aab19e43574d498a4e1a5c35e83751a8f1b643ad853c96eb14d436181a716ea070c686cd0d148934ae3138702891b04ec2464d1f89a2170c358474f9a5e1d3a29cc4cb08ce14e2684c0df1a3d2dfe23b85108e9f0d5c1ac82a70e9d2df603b800496f7028c0144b79893e0f7a5bac4b7097e34025b9c0dd03c91de63c5879110461f643a087d70ef206ca10bc473042d2db6386814b0fb606cc3a5c7950e952d56291854896971d1417d878190161e0259ec7d3165f202c39c4b2b8bf2339a593c28d06ad2b0e3c5879110461f643a087d70366139c29e42c385862082560c5351a01295629a8290949b14cc0e0850f0dd11d863b087409497) (ReplayFast.packedGroup 6 0x3cc6267853c9e5f142c2114f2d834e070a795c3c701b610fa794c275038d3c9e0d1815d03813c9633f85589c5f14547174f238d320bea6a1c1a31a850d361a6853c9e430ff421a4551824a154278fc24903360d6278ec24906a53c6e28586ea9e33187c36e42b183520ac2715c1611c553c5e06e81c2928b131c26889449e2b1bd45264e6f8d2e1a4c4d74a4d9cde152c25584ad14993c4e38786b09cdf13fc27e8e6f0dd136ce33b8db29e23148c2a64f0f89ba153a786c397183d36ce6d9847e9b171bd461c45518a3a15423cec1530f3a362a785c6971dd93c2636086ee9e0f2acc38e4a9f953e0dcc5134f0582961e746fd4f0380ee33ca780c4e50a793bfe28d84829dfb16c42d784c09647167c3454b1d963a1b3c5914efb8cf2383635b8e0d0db13be63578ef785f214ea77ac4d50f922cbc35884a302dd3bce04b823e9de3139c2728d069ddf09241ad424f849e15ea776c4c70cee147473b4edd829a36920a3cedd07e1050e0a3801302853bae33b86ae8f7314ac3dc430b86660c2a774c3331b623b9e14c830904e20d4a3cfc97b0f3e3b9614189869dc71a840484ee189f6151a6e5c3311b953b7e6ba87ce9bbb018c6ee4edd808a35a276dc3930a213b6603883f49daf09440144ed58b3e1a12769c6f31da3189c6854db79b6e0be467c4ecf80f203fa766c5150a753b2e312843c8f3f25ec3cf891b130613240e989490296076c46386771d6a2582764c6771c893b1e07789809d8b18cc3764ec3897e071a760c0770b86393275fc37303421f3c4898d8a9d7b1e0c3c0835119ef209c67b4ebb8d261aba757c46d1d5e25823cfc79f13050c2e14c830a8abb15746c783989d731004137843c9d6f1b0c1ab4eb580ea3ac4198880f019205c2759c6b70d261b4c35586390dad3ac619885c50d6539f60668e7d08693abe03a831f12ed29661298358927303340d8479f9272246c3cf833112c11e7e4c28cf90fa61f243cf493b8bf225fa49cc93b1272133c52c493b8992130c49d479f92c2171433b86b28eaf01d418f462f84061e7c3ab462b8c5e18ac2bd4ead9cf6032c0e24d399a721aaa755c3c90981384e0a98e129d53205c3694ea7819a38da6c4c47f1b121aaa752c6bb0f851c3e387880e9d0b3a140d84ea388fa0f82750c56b0d0d3a7e2ce83ae9d3b203c3d0853c9d37199c3434e99862e1aba74bc3bf08793a562e283270d653a4e25f81929d2314342144e8f87762ac2717ce2f090503a60e380e381c603a40144e8d8b92379a5bcc0790b922de2153c2a70cdd3a2e34c8e269d1316846b44e878f621f52742c4a108653a0e2248ab09d030dcc73fc1a11b1539f627881b09cf71d640b98e798d6e187c36b849f086d184e25d844489030e5c28d8613090139de6d984829ceb1a4c30a86d68e731ce43694e738c5210f2738cb2f1c8d39be25f81c09cdb1474092867f090539ae35086ee9ae335c44fe4e138342384a734c6b71cbb1a4c72e4e6782961fce06687f29ccb1ec43a34e638d6e1b5a730c32902de397e25186ae9cbb187c36b4e5b808a00fc2134dbd808236f272cc69d053a19ba72bc4ef0dad395627986d89ca709441ac4d7592261d6467bcd7519ed200e26b88029ca31adc727c6930dad1d463a88d7b19fd393671d81091bc9392e0d381c69a0716446818e498ad61a1270fc63308811846308847e82bf057c70f4e478e8a1ebc3f94e459c76042467f45f78bee1b4a721c6bd1c831a4c36c4df98ce237e26f2c3231bc938fe1cb8d249c7b10142124e3b829a0c8c0b84e398d26351a71bc3bb086538d62cb860a900305944004d258a2a19dc67c8d2508fd38ce48981b09c631d6c29e4e2f8f661f4429e4e2d819610d2320c4310c821c5e38b87fc8b470f642d184149c47388c3774e2b82ba00a2714c6931c4f1adc36c4e258a1a1112322c5f90c89388e30a84369c43133c2a04e1f8536047270ec59d0765386e6c4847e8d1b100421e46898d1a158c3444d7f899219dc28e84830aa21ecc2518d7e9c271af41b98d0687a31a5c264846f0cee147467f8805100e1efc3d983d108fd383e27884329bb31604676470b833e1c2a6a4c53b1a4a120a6a1c15d02391c46388855c95871a84374472d9a921aaa248c7c91586350c1ca867109211c16382872c9b6f19dc67f4d2d82e22cbc6964d49893e0f626a1c5c30d6534b63e985409a471f3c2a04ac39bee1f242e183d9093e1ac2558c3fd0861250614c8308904703746d8481b8b260eba18fc31f1c1d205602080450915204e0b2880b80ca1302404c671023e123a401c5210a8d20060af80288ff70c7c6db4033857e00ca3f9c5291c2501f626d807c8fdb114c6ec45278a4e2b0a3bcc5270ef11f9629a8d2c834b06840d245598a2a15623f0c4cd1a9107fe2c681fe855f07a4157460d8b0a18323ecc32d12810a4e0f68292842b08c46a141eb83d608523e5c1e715611e560e68d22836b14b40da45418a4e150214ac1ed0529086e0f4821a848707ac121423f83d608fa120c1eb0481091e0f5824687330e2c1cc439b87160e6a1cec38b0739080e0f38202886714a4219448388de120a23fc46f08fd14fe293853e8db314ac36c41b18a5a06c20dbc52d036d1b6e29586da8daf14ac36b46df8a561b7a21cc529087110de2948436886314a421844358a5210d2100c1e70401)) (q (ReplayFast.packedGroup 6 0xa0c2d585310a6a237c1348a0b13f2282450688ef0c3e0e0c57b8a21160d23be298853514123e7450642f78ece23bc47382f711e7099446fcadb070e2bfa17bc283050214cc25b82f711be23cc22b88f1070223ec1c38a1291f7099c57d48f391fe0dcc47948f1951a099c56d48df8a6214cc5118a9885ef12dc2998535140228a446f8a0f05ee280c19c892f0b8a133403a8e4c8ecf14cc29a88f112be245447885030a020d6413282670ece0a0429988fb070e2a3417b88f291f7140c280835904ca099c3b3828111f6284e2d58a0311c1245647885030a020d6413287670a6214cc5058a8685ef0e0c17b48f18a0614041ac826504ce09a43b38283050216ac2988a1306f22454470838715d623c45198adf15b208b4113822f15762b5c7c08ae891e32a3430f88f0944308b4113822f158a2bcc7c08b1891c314c456a8af9161228847bc88e0944308b4113822f158d284e29885351426282c5044a138a6a282c7d08a0c9417245450182f7870e2b7c17b8ad894072c2417b8af8922b0e0c47dc38115e123be141828111ce14c428185010a5e14d447d876706b209a41338265122a23bc5128a211416187c57b82f7160e0e0c58f48ef8a6214bc1bc8a89150a23bc30f80cd15a5245629885330a5e14d45138915156e2a2c0668acb05ee2b3c1c08ac891f70a0429885330a5e14d447d8a27122a2a7c55b8a8b019a12dc1358265159923ee14185310a5e14d447d8a13144a28841ba861f141612dc136826515f923ee14182810a6214bc1bb837911f62a7454a8a770c3e033425b826d04d62b4a473c5030a0208f41ac8d5d05020a0c1a48a030b5629241c388e6949f0de4141826f04d612dc53a8f9d14f1239e298853311ce29445298a4f019a187c56a826f163d29262818501047a0d646ae82810692280c2d585310a66239c5298a4f019a0de45648a4904d612da501c5ab0a6a280a6aec2110b5625ea58dc1f503e60d6a10ac5ef0af507a60f48214818f031c14a4af5820e3772563caf5158e3e0458d4b0b8b2a3572108c37b0a6614bc37e8210894f00d47cc421184223e6c1bd852f0a6a078458585ab0a6a0cd47d842119f363e4410885ab12c108461bd85ab1ef6042c2538e1303de0b9c16d82110b2a2c2456382391635384e7098b089f0316547d944a78a5e12e429a84a71f013ece0218d609f6325247d7c36d12ed3e6e5788f9186f63e6a37fc5330a5e196437f45ab9f2216ac5784f9184f609fc7c845ab84f616aa7d6c5b31f553d8e1fe86b71ec53eae32a8d949f333e641014fa98ada088c0144a8d819a2b2250eca8d143929ce1bb8a728e0f16143834fa78b663e9603182249c0b052c7024f83818e080a0afc13102bd12de25b84b91f052b86585838715c13e8e2ec85fa9f43187c58f838715d51d9e28185010ecd3e7e020808c9c272b1c1198af49b071a64709405b9b06016a7cec61f163d3e6e299852f0df928161b8836f06d628127cccf0701593e5e1b88e39899a38e2508c37906ea28422d5c52f0a6a09f40f1405980b216aa546c37315193e5629785350216078a7c9c09704853e46299852f0e013e3e2ee82429f1b03cc061405b80b616aa511c5310a6614d47c68a2306ea28227c6c5310a660ddc1b98a8694eb14c42998a9906f229d27a4c5db1e921d327c5c335032d16ae2d5821a9f1318dc7b54f878c0215ea7c2c5330a5e1be27c1c33306213e060ca81e09eff140c2808d1a9efb13342a04ecd89863b327bdc52f0a6a078a7bcc0cd14653dde26f854a99db00c46764f75806a33b27b9c4df03ae1e8a7b8c3bb089e10ca7b7c4df03b2064a78bc1cf1e2d3db60778db09dbb00fc0808edc9ed7177c3044f6987da164c02283b49ecf132c227853a822b045405280289ecb132c2a04f6388aa187c6bd86d7092a127c29d8e87086135ee414882b0f621e8421884930a75020e26d80830272064263ec0450b260fb41d94c4390fe170c4384b4d8d2635ea59fcb4d18a6310c1168b3e969b31f41138233169931f65b1822918f93d863fc87d49ebf0f2c2e64f5d93ae17144b54f5b92e2170c4b54a5794ae25827acc2ef022e0ad2325c64b1b293d5e00e801f1aed32661a58c989a93130c6a44f55839607027a9c3211ea13bde77b86b09ea313342e28df10a793d3e051804701813d3629084d70a953d2e266853c9de3047c79a4edf8a2e14ea075c51708c214ea072c0eb01ca00a276ec09d018537e6267846900ee150459e8e3a8e0b0134028848a802b159c00a8577027e1a1c4fe438d82a61a5c26683791de23b7c29e4057805e37ec0db84ed033e067402b84a5025a0e3438242fd8f922cbc6fc421d89b2242c10e8671023e3b720f6c1e903da0bf27a4cd59048113a627484309e8f1d1c3d887450a5a03341dd84a509d210ca7a2c6331a153d0e26a816e9d8313547604df989aa37e467f4f4189de10c26fccdf902dd3b7634b8edc9e7f19a46bc4f3b8fc63cec4fe4f3d93fa1f8c08b8f3b809e04fa6b8c4fd09fe0d623cec69709aa3a040d087450f3a1f2408f8d709e731adc6bdc6af1af61b5a0b0cd0502c2071c3f2850d078e10fa0b0c4bd02c210fc20380289e6f110c22084bd0a1a071a79ac4d90439011e023804b09150fe679381c5038605841fc4f339aee1bb2375c0d501b200a2316c6e90c5a1baa781c4691e05) (ReplayFast.packedGroup 6 0x2cbc23f86b31bba0862517c14b06be13545c186331d2e142c7358a791d6a28ba7d0c077019a0eec73882189c671acc084c109043122961af86d91bf619dc4524dfb865e135434983711bf537a6378809086031bc4312854d0602151a513c52d144d354e2878de8944f0ff4066844d18d606c424c87c10e851cc63788d6e833f0e543388914833b147c0a584d5019a067424f88190d5e13cc7198804833b03341fe851f18d610cc279892f0f59017626a80770b8605c408486ac801b01740ce819f001a1cc409346618d2e0c7435742ff8f1a07a619787c9165e1e045138cff0f3a086417d82ff0cc2044414a8d5303d134ae14c8f1c9613112c55846e98dd234ac37746d9865e052c26a852d0d260dc435b86d91612209c41588050e6a0d44357821902de19dc02b4b0992261d6458442c58d2e13543c5878d0efe1f2459782fb19fe0b140b74f9d8c4a1102750c55f1d413e6e1668c569f3315942ba86869f2315942b685ce9e63157c79846a58ada15d43528af88d9315d42b983930d913e2e2b2856d0b9929c633b8a709f03174c610456f8ace15bc2e74e77898e39da7bdc4e101193de60ad8310881b14b40d086bb08190c2618883090d3a0aca744c5c5185d356e0288e888f8b0eec25287c48ac315846ad42e185c23dc602682129d7b3af41bc82fa9bf71abc40289130eb239546fd4f6f80ea2bf27accf5905d5387608b82b29b8f135c10b8e1d0ecd152e37a8dc70a953d7637a83889eb701d42e28a4e9eab3d4c2cc85110d8e18226ccc4c71b313d4e2cc85e30c113ce63198a449e6315a43044f158d9e338a784c3231b493bee0a58da49dc703342194ed980be022274cc6b71d313ac62fc8c3095871bd45614ea98ac215c43424e459d2a3912752c6a10dd92aee35d8abb1d513a665008e289b1b19a46c64e958ac615c43044e9388ca308a55dc52d157539b62248ede9c9b0c5c7264d2582a634941918b3d1e85206640c86ae849b09341ac4e618b3e084a726c6931df539162cb868499ef1d1467b4e4386461a5c3e4878119fe0bec338828d05d938fe08882949c77172428d8397158903ee39380fa9c37143421f4e13859a319a702c6770cf2297a700c3771c8537963798ee29bbb0e542e08ed89b97133429e87d30f922cbc7304dc789561c32569c6971d31103632f87b30a3e131c33b847f081a2b4a1a6c693069936362cf86869b0f165c6aecf6b1e1218226a0c5330d8635041ac4a3994ee28e2537c6770cf229ba206c40d0da535262318ede9a7b07bc1744d258a2e3cc267dcdcd167a3cc2563c815032129ee3fc878e942b19dc5634a0f86da0da453d4a05940a283c50a4cab89ba1c22648cd8d036d2c7e1b88821092e34f23a0c1a106d21d0458f4c6b87fa03340d88e6508652fce6e986b09633244c3ac8b1897070db41978d3b19fd2c7e0d083691b2d2086349837106fe365c3c584f310412c661b88b099c8213cc6fd4b0786d60b0c5104aff89aa0cbc3584afd89aa381257dcc0506922fca40cc8190da52be61c8847509812bde7ae85c91eb52b162638ac481b3036410f8ae895e70a7c08ec15502392bc62558e9295d70564037430f83ea07c41874ae9878601ba507c369141d2b861fb83f315bf164c6b44adb8e1a34ac5224ad989c233ea56bcca1069632aa56ac4c71b0d2b4e237851b0f8121e643c887b0051216e42f885b00512b3e79087170c8d18463498dc687b3134428f83970cee18441ec4acd82b63e2a356c6ad092a1aca240c45d0b861202565c6291d2d2b1e28d84c7158d2b2633d84c70b8a370c74a4ac78b860e5c562ce1b0d652aee0d08ea48e73131c39c4ab785de0ba433482b48c8317e42e1845d07fa0eec3204a9f8a3e0e5c6d94a9d86d60d9c4d74a9982c6071254aca8b151b12a42a44a8b81c22a2631984428a5714ac3ac87bf09d63902543c549095212b421f850d037d283e1b3836b141d2a1634b8f528cff1a4c79c45518cfe154253bc4d51b9529d626a8e4494a7132c71f4a5189aa3ac2527c4d51c9912062628480949307c47d44a1186de2842523c5911ac528ce28a8d489453130c6924a2789aa3792331c4d51c7511c62388662944b1adc3a9464b8b5a192a4a2c1571ea9132626a894483ff132473641e783ce07fa306c0370c1928260ab8a088ecf135c3b34a2383a63c52510c6bd06d63902509c2a1148d283619b815b1edd282e30f8f410db528260e58ac085ef0bdc1774a0387fa3dc2477c38f072215b42b284d911dd226e33c867711352806412892f8cbe1b4a48ac4d70a421f8a47fc3930722038421f48fb871e0e4c70048f3871e0e442b6856509ba23be2e783f08f5723bc3d58231046e3112478c38f0aea159426d848b0fc604ec34346c98d92144239cc6770e7105de0bb84c091df2e0c648822918d523ae36c81b3894606ca473c53308ea0e4445bc6a111cd22ce45b844908b622ca45bc8b7089e22c2473c15b09812386092887a91bf058c188479d865e3d0a39ec4511baa1cf432445e19ed618242f086e68e73147439c84828c8b119432247678a42122a2f3c5ad0bce15ea2d5c37306461e7225bc4e509e62db21c0c2ef0b2e0bde17486690d0908462d5821112f62b8410885ab12f6239c2d582810ece0bdc47984b711be0ddc1bc8a7511d623c41c08387149e238246fc8f3096e)))) (q (q (ReplayFast.packedGroup 6 0x2bdc6154705930628544be4415802a0a6478e8986833f10540cf86d28dcf3c7c67e469b874e2054023870500a5180e30186f11e1e3d344928929072e19dc60f8e9f1871180e301868786be2482301c6030c430cb448c4603925617e428f8015123634ac48f8697051e24a4263867711c50c06180862509f613f421e84bb0dcd17f62238e8e896f1dd4735433d899a0dc4349814b163212dc3e78fb71a0d00561b18015067a22a441587a1133216962668fb4867b00541b1833d0b4a137c3d189928b4b0d8c14785a50cee37ec48e45a591321b6449f4015802a0d8c4ce43cd89a2170c1dd846f1e250ebe264852d12522494495891f0a3a170c34b81531b660f3478943a988023e7200ac35f002a0eba012c523151a1a3200ac33d06c6005401289930daa0dec56d8c190d361b943818c150b4a305c33b8997182e306437286a109561b0c29287e3071e0ea42fe831d0d5222346088d770caa1e0a2fec6a106f60cec60245a58c6e1a24343847b0afa180c1d4859f0b22304c6068be51822176401e85a50c420e743cc87ee804b009433b8363051e265a153c4df0a91009600a8c17051e1a2200ac6c306c60cf41bd836d002a00943388dad14ba3814447888d0a4a2b6c255869b0d3e1f8c1d4862d0eea15ec2fe8702804b00541b6836306f6009453084cd1f6a2b6c3e9868f0f920df4357402595da00561b683631316299c33b867106c60cf400a8315065a0cbc5168e190d861a841538a451262224200aca670d8619c435082a7148a0ef433b83630a660cf41bd86310c66225470c88911126170c44e801509be056c47385d315ce13041e4843b003a2e8c3ba889714da033447440159c3222443198015127e29b447484511ddd005629184d7122a0e3c1d48775004a005244ecf730f46135c53684510686301a449c671113e22745318a6e912322444498a6514c71dd444bc3a9122922563508a450d8619c415383bd0cee29ac44a889714d21dd448a83a50b26166453185c30d9e30aa533c36d06c6262c7dc8363067a1a841de8a4514ce370c18a832d065e24c635083cb1262137c7b9815b032e064c188821f1f3d370e3508a450c2a0ef47dc8363133618cc2e189950d5a11446e14a678c2a29ac31985c314ce11446e186ad065a28b27dcc3631f7238644c84fb986c60cf44c943518d2e054c1a845fd8bfa1e0e201825384a617ba1a8c2fb0f061e841a88cfd1f6f139c29e4e9b8d12142c27e8e9b0752165c2114fb58a3214f27d8c5191df3133477c4fa18c4e39aa38bc6470e2e10da777c14b1f4115460a585509cbf125c72f4dd38c6639aa19ec363067a2b661af898c84ab122c12a89fc867b2b6419e828f06c6147c4cc84cd0a7a1f3c3ac88a913392b661b1851f15b22664266853d0fb61e4c576898b1a4b0c74616c36d06fd30761b68c1895b30a3c19e4a5b829606c2529c43b098124f61468eee867b0cf4326c35f075f0d8c4c6433d927a0ebc28b84cd0a7a1f4c3e487d10f6614dc344837b0cee3664529864d1872047c19e86fd06c6198452d8ad9097e2b6a576c37b1b590ebe1d7893c8e171bc42a7451b88ba146a1d7c6890cee30e4385840b06c626444cc8397183a374c1d785930f6e30b43ac85c31152266c378899c94bf268c50a89ac8e1724f438586770d120d8c1bd891d065e0d0c604470b8e1624f61b189968e1719dc34483630e16262c1b68c168e1719dc5768c39098e13841bd815b0e1624f437d86a10fae258c4cd8995065a17e42258d90927b19dc61c86f1127a0dc44ce493d8cee305a385c37b1f61198e1248d70867b1a2428b84cd0a7a1f4c59787cf12260dec296893d0e160cf452f8c090cf2381444c893f0d2e0db40a6866300ae349252fc31d064a297a385c517099a14f43e7875911521a241bd85371f6a36b4385493d8d120dec33b864d067a302418e8325065e24f2326c5370cee30e432687029f6b0dec29b8fb1187130c6196837e8c9b14dc33b8a29184e30e420786fd18621a843268a449f6336b437e4fa9864e29c2768c5f917e529ce1bc8a729d4f17142e18a3a9bd30e5c6e94a7d94fa0c8451d4a8195020c845204d918b8a364228dc51b072e170c3964dd3898e146c23f4d919ba61aca410c153104129e606683fd14f1362634e84c09a831a8452247418b8a0cb43a04c918b320eba396c4d10e592e0e33b8e3a914b0ff406688a49613131c6c44a79836e399445247bb8d4237a2396c47f0f761ecc69b88070e5929c62e286ac947334ec3574a378d8635041ac85ed8bda102247bc31d06da054c0658c9091c7206435784f3100a244c67e48a986e238a2453c6771d31229622684328fe3117c1fe8ea68f870f447644303860613023dec6f11da1085e26b82168e4713741df83f28e1f0e446c8470b8cf229c20cec46f09aa067435783b90e1d17d639180fc8b53185458443bd8de207e20a3c3bf09ba051c655419d89aa1abc403880f0f66032423f87bd02e10486197835f024217e41de85a90bea067451b45f586be238a2d4c5c51ba629421dec465089623da090c2b7114a0cbc1af851f0296135454d88fd1152229c54b846f1afe2e0c066844d033a04840918a790bea0ef43d78b2f14710ef61fe852d08663c8424f85a9077a185435786211cd620143f886b50e161f0a6eec32f09aa1eb43d787b30f92) (q (ReplayFast.packedGroup 6 0x1dfc02b8b2f065e373408f8109099a3ed43e987c906f62b6c255868f0d5e19c433b89a913fa198c4bb4057899a052c597832f02e23734296869706da36dc02b4123805e04b434384cd1f6a1f3c48987d3002a0adc1af899f1b6e0a52017c12308fe00bc1af827f12f104b61af8109137500be197835f09aa052c1788637002a0adc14c83d11f6a1f4c3e48b2f1b9a05c401784091816300c08882930ef61df42c48789025a19dc5148c390d5a1abc2bf82e307ae1a545f582370b950f4608483d103f227d223fc687024610240fc892c881304241e8c37b0dfa07b63618fa0824704241bd87030b52048c264405783da015a14ac14b165e08641978f4309aa14b44cf88610dcd048e1bd81090e06005415b82f1052a11ec33b8c3907a20cbc1af8d7f1816048c16c82e316aa300c5f58c2f08fe0a4a14ac5a9052a04241e88621065e0d7c26a85551376259c28c8fb5091217143e9840913650f462d4837b02121c0c1e889208b530dec08487030e0a0dec2d44705868a0a541bd81090e06005415b82f1053207e4601870508f619dc61c892d065e35fc605812305260b8c3b98b5517d61d34617858104051c160fc89f7125a0cbc38289f08e13047c77a470589aa27d44b985191f6a12242e287d313b210267788ef4852b102414a837b02121c0c264c4c90d0d1b9e34b836d00ad0a5620482950db30d7c4da429586f6042438184090c4217e46198f31052a1a842f0858f185e1714359c35f12cd18861af89bc88130dec0848703081216a62d484c9865e13222d4cc1d123d13261a08c0a881307e44fb8409186612062fc89e2881307e44fb8f31052b365474489728213005415b810902ce137c14a86931152209441387b30f921204263851d0cee366400684088903137c3498481051e152427e84ff13520c740a98d831d7a260c49e89b88903137c6cf85491c161552204c6af023e0cb41ea8964852b04240b38015056e0a5420485a9001a0d7c4cf847b09be0f544df81370de23c3c78889b307623c344da4409852a04240b38015056e16a4006840909be2b341ea811f06be26f424087a31369120633b835f00e2131c2fc84811366021c4b384c91199180e26f87a28b530a54147855586be26e2204c35f133d0a560848167002a0adc14a800d081215543de89ae8aab368c13f89888813042426f87a3002a0adc0848167052a003423d837b0aaa1022006c6770a3a131c237852d0d2e0c741b681530cc236cc7768805071600ec489877f0f7e33f40db81ed0019155608480150cee368c4d289ad0bf21552264c4650991155600a8da3135a269426f855508ba112c23285491346269c46584fb1a2d1556263896509930cb46c844098df610244f1447f8b023e0a216c3950b822b121eac33508590a5608484df051e27c43de87a3002a04246d189a906da277426f89ef0bf20a54232845d0896152446b89d313ca13ec04387230e123a5c2c98f6b18250a564ee89ef0bf2368c4d4831d12da17141bf8a7b0c91048614a8555040504260848015056e048436c87cd109504860848121051e24a2090c8a9104e1f2434984c70cee188435741098242042470c828f09923c4437883d5029627c433b89d912e60cbc03d85c91c650f5609081091e221bc449643cf81561e92084c12106f604241d7c6fb1e21042670c828f099204242d483af06be0f3c23f86770a3a052c70c83d511ea3ad451a447f9c322a3c47c85c308d63e021e7c32f06be052c70c8a91153623f403b851d0cee086439a87370e32244c0b987b3102211fc35983cf07a6399c3018a968b53042470c828f09920ebc1af814b1c3216a428e8677137a0f544d945a98a46386454d8a8f0b863e042288a9515250ebe34381099c320a3c2648015075e0054084814b065e38643d184ab095a0674373851d0cee0f544d1869706da28e21eac32f0b862b14359880f019208641ea85a88dcf0cbc4d4836d1a761e6220ac58d040504260a58e1913de19dc4eb832f15ee25c4359807b02110ebe70c87a3082a24a448f846f063a0db41d78c0e8c0718cc01245a9984e340c6104415895a12ac0cec299148a1db418941218242278c09080150a5a147c147892d065e052c1af89f1137e19dc20a84dd033a1a5c4d782991e3a262220ac9f10cee276471d8972881327dc4f885f90cee30cc7228c388147028c20443d186d23062090c1210a5a249c197814b09aa16a44ee851d0cee10544d286971d920f4438289ce8b530cbc1af89b50d86052c26b8521082a269417e87450dce25fa20ac35f136a005414c8f1d12fd04862968603065e052c26a835f02421bc47878f4d082a1ef44d989b90f86267a20ac1f9136626e45c189668243180c197835f0296147c2968415137a04844cf8697051e26e433b8a150e0a26ca090c32f06be26f40a5851f002a14b414789b90cee28544d985a9119a28bc09045a989ba0cbc4ff8ddd033a13ec27e849f1a2e39ac2d489b6882b105430147998d2e198468f867713a5105614784150fde17e4361879913fe35c4124860f1f5e304a3ccc32f06be052c00a82b70f3209241ac819b105633f434b836d03d21d12415ca5f13511e662fc860f0f311fbe26a814b065e147c29689ef135a19dc34b8a9f13ae1c1626e819c882b0a3c1978015053210546cd829913fe3c7438247998ba6) (ReplayFast.packedGroup 6 0x156c0638202842b11d423b85050a0e08525e2cc5717820b2c5e24c5785920b446044c4f8b260ed2616c5db1f2504662e9859102320b6433485cf1dfa136434541218ed62acc3bb812097eb0d1c1a58bf49857025460ec5db048d305e095822500d613023f4c6571b2908063f4820280b7016c1004c158c763e8a609c1631cd6304628781c6981b18cc602c0ef1e6d06de0a981b69807164c2e84bef89a6355a5f2c4e10e1e00a404083f28beb03344f685f4837f07647bb40d782b2072406b81be8fdf021c2708525073e3cd43f783f302661c3c05b8e3c824f04440934bd385be33ba5e3cf311b292e8e230845513b52e0e2668ef696ff069c3868d0b097e3ca25bdc4cd0b8614e417c86aa822b065c0c9805f00820452563c4db02722b1a5bcc2e71ee12dde0c4808896db115c7be4135826a085a24bc49709420f7a58cc1a70d863432246c4db09191a6e26c869a95e707643cf4a97952e313c1638ca4952f0ae415e8c56952b2b8c57285108eb71d6c5104a879b46077221ac1730eb210d248cc6771bf51e2608f878887130ccc1c447c18dea3d32171c2e31cc1138e0fe8eaa893305cc489891888631fd43fe81730f4214fc2a084e3092610c2217c499085e1f0221ac437086a127c72b46df81be2a1c0e884fb09fe10fc25e81be89e30cdc693443988ae27b43e78a95152d06d60db81b50942128c27884f30872357c36f4aed82ae07340e24aeb97a60b3c5e347619d021d842d24a6794ce0bb225bca4b096d27b60b9891313d92b9e3d88493086d2a5e29f854109c62a5a502c3710a4f115c54687cf0a4d1ed63da8a04950f07445434a47882e3d4a328c651148d0bf619182fc95c311cc7a74adb89aa3ad2566c4d116f10876191821c9597114c7a346138c261bb254fc4030bdd2a6e6638cc50c72330a293c0cd08ae149c2a084e709c6124c0da8e651dc52a5e24b81b0952b139c29f41b1819a06c421a49af819a115c29f87cf0dde244c0b98615135d1e462348f648a4f115c29f8a8d0f9d06ce48987590db61b7427981b2893b0dc43c587910a4e1d643d08f0109392a4e16586d294171b7424f8a0a84a309440544a918de637ca547c4cf0aa90c7e03d831e951b05cc48980cd14f706dc0da84a11c1d29be2678fb494db0cb44b04a6b88ea3b6a534c32d14e1299e76a82e894cb11b42a04a638c4a1c0a530c21f1281297e0fa8d3c8f3b052c3ce4a5d864a355251ac401088128be2988dae945b05cc48984f309de3a121d5c3ab091528562008aca8e1311a403b8d2c892313342e1889108ce1f4c3848490941f1b3c66d4419883210f24d7c9af08ae39f24f6c0cd13d927c61988f5093db39f44d7c4a1086d24fe33b86aa926318cc498493d80f20f7a498c4011d2d24a62bd8d2f16fd24660668e8491fb100476548f98a1639aa47acb7718be08a464248e9843e2baa471c4b302b22dea1e2c3c50981227e77e85ce913b12f4570804f07e500be6c0802e913317146f348978c3e271244ac32305fa33da33dc515024a19ec6e548938b3235a2448c4670a81223e349888d0d62139474e488d8d2637d2430c36906e226fa425cb3317d608a45f7410982620422094c4cd025120ae0a9836d036d209618e832513151fbe27081390d3504a63c587910eb21e8409447c384de39aa3dac371141d1e962e28b1e8f333d8432347898ce2085a0b2c11f1e0903662e2864680ff01fc0b280d88efb07d40f983528ef7047c0c747738b26173a3b6c697064237c239bc5990b2e1f8a39ac67915a506c63da874b03611c8e0388dd48e0b135419186971e251ba61918a308dcf003413e897a8d67170c2e48a408b130dcc2c445cb8b96203a343c8270f921aaa2e5c7a10b490d3e1d5842480d301a41a745a98d0239622c4c51916d915fe32d87028aab146467d44c9898e3baa23fc6770a351026196831d12c90f562688a9e87a31344746412d898e04b21a8c4c70cee3822096c6770cc104a67808e40821306a4579405786da054c6cb402f9ca600a200ac50f052d00361bd8109001a1b541b886fd18310036084812913ea04b4094802f02ce042400a82b700ae04ec4f6800d1355015e0968129005e059c0848015056e26ac00689ed002a042401781290526136c1bd8057130904b6094810913ea00bc00a8da3025204b2149c35f137504a60178129052a26bc00a8295099a3ed43e887b30a320a4c08f813b1b3226a214ac4cd1f6a1f6c3c98d2485270a4c084837b06a20a5414984cd1f6a1f4c3e4810906f62b6c34786af0cee26a214ac29302120dec14a8351862a2bc456d4295852613347da87db0f2630b400a84db02120dec4bb805795b6198c57880571e390a4e1af8293063a267a149c4cd1f6a1f6c3c98c2d133d04a60178109002a0dec1788d9f06be0a546d182990dfa300c2668fb50fa21ecc28c8167056e04a46cc89f082530a4c088877b0b1204a4093803b14510a560178295065a1aca14bc6a10dd10a5600a835f1b3e13347da87d30f921f443d98519137219dc6cc86ad023e0f542708123936617244b3405785b227f2017c02f0212015c4d5837b06820a5a02bc057125a015c2668fb50f9e244c091802f0d86247c18e836d06a233f4146819b06ad015e2668fb50fa61f3c3bf8913024600bc00a82b700ae26bc00a82b7099a3ed43e987cf1226))) (q (q (ReplayFast.packedGroup 6 0x239c43c868509c219dc7c58c4319ad2cae26685190a7621fc3e987c9002e009c011801f10762cac43c867714a22132595c83b099a146429d887f0fa61f24595884d071e294424486711c1e21c2595c83b099a21fc28c853b0fa6047c42685c506623bd2513c017004e008c00f8eef10b51ee635e8e5c8d93395c13b81c482d321f4423887f108e3b841a28877002e009c011801f02d21ee441d88790d761b2451186f50f823af44248f0d03b621cc418851f144d1b2629084d70a5e11d401380230d9206b40e985488f733a6443d41699b1620ec23d85750aca1a1433b86bb002e009c6c58141098e211c77088770ae615b43dc8b2b0dea18d4440861f169a05a46da8f0518692cae2b985651e1a21cc3048b2a8f7319dc3dc8bdf0dea2202786ce171f1621c4621845119b1362e23d85750aca3b8434288470cee362c33b81d910ee15cc2b686351102187c61a4d8b83b2362a784c0bd0c153336198884c908f0a0c770484590e20e3c6664843871e21144218847199b111c33b839719993c160e988489e031bdc7bb4ef7863a0dfa778c45708aa20da765c38f002e0e4400f84dd1d953bbe44c884c9dd7138445b4705829a1c12060c38f002e0e4c01180c09dc701e40024ee186be21b276dc52511e13b5623a839109b622da765c08907e5371e3028dc69d9314dc0f040c18a46108c212860501813046097816318213b0e13b81c697fb2fd45fe4c4b8f9e39b254bca9718960b2c54b4ebd83422122513c14b144d3ad64398f7310611b6e1b586bd0c3e1b6a74fc4db091529ae29a81a714d5283e266811f141d3a762668a0e828b005c0138a0d0616051274cc52111e13a4e3388d1789b6345a747c5070a02130249fc13b1e69131626285c3127d367609d8d9c9d1b053434c8f089c9f22644b04de38c3e340a6e6c1d11bc522362e1888c9b730dbc44e8db8858b0c8c0a6869706de2c1c1624a1f8d2e0c7468f8a1f1a491e261fb83f507461c3a24bc3bb08a2187c7a08e4e819301dc2e1846b1a3e20344078d370192125a357c4d51b9a1e243574e7182da2582706c11f0f3937f62868422802b058c00a838a964f2c9c17d4de98d2e0bea180c6f10601345e09d848e97df0cdc26d82991c1604ec6fe848a95971f4c3e483d112c1282e5428960912b052c44a489d8eb205cc30f845914151fae61889608ea31d444be8e19159633bc44e860f12fe261c3f588c695971d44565897b0e8e29544a4489d851e386426f8f0f010e0e0c0cb889d031d1d1e1af8978836b187c3a380cd03691d463a8897c858b0b141bf4acb801a25ea4ffcb19038520660778f2c8ea313742a487510c6e386430784fb12fe17e474988c71846112c68b89808ea313743a8897b130e3c3c378828f0a92246c4c4832f09aa260c0068e0d12920dbc24289768ea325f440c8e1912fe1d444c3481986f6061e37b81868ea31d4448d85f91446262435b851f09aa1a4c4ff84ff0a421d7c4c189770cee0c8c40c4751929238644bf891b0a3e3c3c4ff828f0dee1bd44c18987131219dc3dc85f90d6e1d4474c812512ee0ddc70589788fd711942fc8c2289db2b2c25284ed12711ede3df87b71bd1138e06684530776052c7388bee86bb1fac271419983320d725e9c66917a535b66b68bfa99d702746754e8988f604920c3cf0f1ade14843cf4125824a25d20bcc18702f21302742c4630ead39f60e98748824b04944c1417f80c205fc0444185830a0d0a354cc2f0d52302a17fc3cb01150b1616282fe9cf3075c3734e6783a2395224bc49717dd0b160a682c49ccb038c3f24a7b9a8a123a3a5c13b042d0bf60a682fc83670dc40d947478e9620b43a387b1019a39e23d6c4dd1dc23a5a3a1c7ad0e8629ea72cc32f160d395e3af850f1cd5395606e8a989ca7079470481e29c8338ac2604e3d866e1a841884e3b8776114c21b4e35898e383633b86931c1938ce0f086e69c5f073c6f14a0f8cee38ba34dca0f19bd184e78d8612827b04f434d40c38032030a718c1491581383e26c848e9c13055c7254e05826e065240ac1d909be0ce409d8815031d37d61248556998f055c0e68cc69bcf1f242644de381ba3cb26b3c6891981329628684ff074602ec2124b7982ae329244fc595113d2abe2cf8b788aaf069c3618358855f359c6ac8aaf0aae0aba620cde3188208c447a4de383ee08dc47a4ddd8b1e18226e3c525073e108a6e1c0ef0dde142c2878445097a071a308c4590c2136be04f80c28f371e6c05848b78a6622da051c0a30a2136667548e349b2f19dc46b48e382aa238a029c13700a536462e283311edd34ce2d78d330ba5357e78a8ce48c5f00f4317839895d72bac1688f9a98970b3c6254d5785822a5a6aac081010a09360148d81049934f622c89ec9a5b072452a4d27831a05f42604d0d83a6070a353c4d108a637dc5978dd50d4e2fba683c61f08b21adc32287f51a0705cc3ac8ab1093e1b5a67dc4cf1a8d33de230853e99df1bdc787411582c6072c4a281c5022a09ac25583108f4b0cb43d24cc79bc63dda652c1cd09be2bb408a81c08ef313347188a20893b1e2c24e87790eb2125472a4c578996119c32487fd0f4222420b7c14d064605ba5b9cec30ddd205629088151b8d157605c80bf0051156e0b1838b83822dcc0e3424187161572005c23f0482000c00580c78aa6) (ReplayFast.packedGroup 6 0x16943e98b2f0f9220ec0a584cd10ee0e3c00b80270046007c29d844f10e22134198855502e2047c0388f3507ea152e43c85c10cee1ab229dc12d10fa144c2a586710cee21ec485853b10e1152e0b4812d10fa030428985a50fa61f2441d84cd002e009c011801f19fe216c29d88710a960c5419985551f32215c48588e08a97152c14188ee8a9715d42b28685199a32da29dc83b0a571464244884c8a2705a476d828103d10b9618a83371df21a5c42f41e982d2007c0118027002e21e433b85750aca1a1406081af10ee03c441880cd174a0e1c5dd412d881605a414280c110ee148c729887f025a076475a8f731c32152c06685fc825b05a4729887f018221dc2b9856d10763c3426a814b0dea18d4479812c82d321b40b480c110fa0b9444086931152209c0f4832d109911f634282ea85cb0304142816910fa214443b82e5077a21fc69588f31f32215c4388f8b188619e42288cd685cb217c34b831d03d21d1467e819b165507a63e48b2f099221ec74c86af107505a614280c1002e009c011801f0a6e133443682951f6a216c3e78759115236b4440414989be0772096cf8b0a52310c43f888110e2187c34983bb0a262c5c25240c1850a04b4424852b071e052473e87491b6207440b480c109ae1d9c48a884105be0b941a98271128105a60b187490a6a1b0c350812f0a8a2be2060c87702d203047658017003e022c2ba85650d0a210c0f488d7117222d42268b7c83d3211443941698aea159434288770ae615b431a86fb110221fc00b802702820e3c30f847d10f505260b48877109214ac29d84ad034e05245118d0d03d219fa2fec88110e2187c2fe467f90fe20ec00b80270046007c42d84d5002e009c011801f0646220443c861f0ba319dc33f41e9871e2454459884082930524436416982920a0c43641498ba205a4295853b029207a223ecce908fa33422e8c169109214ac29d85d1097e069c4ff45d1897e05242e881e90d861c342a18a6a83d320ec4408017004e008c00f885b0d260d8c1b78a2503d2209a29dc8490a761b0c5608e4b14d6150c75e8d0a8a77212429d8ac10ba3074c436453b909214d435284d709ba14ec0e885450aea1594342887711021d5c43884510ba11d5e66f8ccb0cee0dbc45145d19066114c2e845fd8776394441487b1086e17f471d84510ba320d406088368a772b04424452b909214d40ab82850a5604b426f8dff0d4904b6096887c8a572124142812d0522211c44545138f5e209c24b412d909205a4096851314122192289c16910ca14ac0e78513070e21dc2b68565050617446218ef119b114ae1c78ac11e5a12b42958841116622bc3f1452b9e5a38bc3a48513003e005c04588770ada1594141826b04f617442958c431de2358447a452b9112220c6db883c8a270a140d38f170a56144c44d84d91081144e41d852b0ce20a142668877071e005c0138023003e3ba43ab84d912161f8c289883f0a761f4c3e48b2f1012216a41fc457089220d23abc52b10ee1d5c22b8d968eaf0a1441d8017004e008c00f887910623ba428a885f0eae2132295c285071e14ac26c884111423ba441f86630fc63c743318bd3091522ce1c788af09160b7c1338352915f099c6b848a189b2069c266838f002e009c011801f1dd222bc45988a1091522ce08f82df06ae1b0c42f8e8d110122be26c84cd071e005c0138023003e1f8c450c5130a7a1f4c3e48cff10b521061c78017004e04fc7cc848e8a570a1441d887b0cf633e442b87d31dd21f2467f885e825b2124096828582d22192096c86d025a22045ee812d099a14d443b852b09b20a140ab88f10d4a144c29e87d30f921a4c52e8e0e850b0a143e785a4850b0e3c1c8875910820a143a488b31b610a1635b8e69050a22ba420c7590a6e07943a48017004e008c00f8a2510b514ae29b812d17ba1bf42668877002e007c295883108ae15043e787591406079404587491666289442080771141280e266887708ae15043e781730a6a055c26d8edb0d4a36c40658871140621ca295cbdd025a14d4295815709b607243a486a48a5721c443b844f1eca1f3c1dd84cd0a6e1d6434981a70a52208c1c581490f7e14ac275836f1af61b5a5eecbdd10da21ec749c5190d26133429e8e390fa60df46f34bdd825a2202458c335128111f623e8bdc825b1b0c5358513099a0e3c29e87cf0fa605cc3e48b2f1dc204b4458886d10be202439a866110763a4c42b412d8d8629ac28984cd0a7a3b843e987c9002e009c011801f10da217c09688789dc31b0c29b8296901333fc404816e91631b0c5358525034e12ac25684d9148a071c30a80cb11613af613a8556916704141f948b190ee22cc7908437077622c272ec2990666299a729c5231a2a0302677c4dd071e005c1c8801f19de0fcc0ed81d90111289e47d8f09144d20ce22684471065383e4288d2b10ad06d622c81b49b6b0c6c6dc4d7b8c3e0a144d64c4b899617f40b98c4a892b145c1fe8d7b1a061b5c3e784950a75362e7298f2c9177145c7b148af935a22ec3a988ae986b187c34c86d6969b171c6ea4b2b8d8614cc1c984750cc61442513c38f0726148c21248e780ea03fa423c6c30cc629aa3dcc1db1e9905a643b80170aea009c0118565003e211c0b484cd10fe115428c853b0f9e1f4c3ac87c90f7222045138b2b1daa)) (q (ReplayFast.packedGroup 6 0x2fc20edc6fb0a9905be0ed828e82872cbc40f811f02dd05060a1814105d51566347849f1c4515460b180e889c70b747304491892224cc49a449192661ba219fc25f1a890c7e04a822900b10c5e5cf8b9b0c7e2e72144c68313f9095635f86c10eea3cca120c5531c3a21120dfc84d0ba5044e361811304aa06fc120898d124226ec14489bd063e0c5c4cf431f863e1b0c120898d04aa044c49081bf13760a244de86790a1e25144a786bf0a0e13f4350815b066e0aec5ad8e1d003600844488689067e26cc27084f10fae23344db80f112ce03341938bae867f19e42e18cbb05922f5a18fc6c30482263412a8113124206fc4dd8289137a219443186bf062e267c19b8835057616cc70e8a4b0b2a16442a943178cf2146434b83171df211b414088cc85131bcc361850f128a253c143899f05123a9446686150c4a10e44db4287899a19e42e58ad284830d84120899b05060952120c1bf1332133428c8113123a090412a8963063e264429c87d30f9222644ba828713150c7e0df89990a320954089891d09c20c7c542898a863f1afc361815b066e0aec70e81928483095418f81d506c223240df899910ae2154429833f0d7e1b0436184fd099a16943e787d10fa61f5448987c91bee1fe4740898b0d4220d444d8de5044222444b1899b0af6265c2e2846d0afa19dc5148559081a1aac3248647159a00ec34a86910bb2090219fc50f04aa0c7c4a2836112950c7e0898361123906fe12a86f509fa06fc089891d0d860d844904255915e12444c7416588ce0c7a089c55111c222bc2a8898f04aa266437a81651d4a1a84511894b0296215c42a86c3131a059c35f84fd0a66138c4cd8ec50eea0cfc26b88a30f72044c464867115b6258a19fc99b0d12265c33b89630b8a294467288070ba6103470b899282cb1b0c2a8898d115e263c12a89991446252c0d086f509aa059c19f898b06460dcc0b289970cee359a271ca2312961cc41808d151322265427188c882cb1afc27e81651145154612a86c30b12154451188b48aa309543618551116b0d844dd45518d8622d41b089b9129e0ca42a848b58b1219ee37a88028b1322bc248c6c3070b0d844d84255915e1b0c12a89b106c2263a12ac6bf09fa19ec47a858904aa252c6f2899b11c212445478991023e22d212ac58911ea19ec28c86bf0d86143c27e83851c3a095426c89910912258a1c2c1630ebe1a8445c830d070a3a922c4c8f50d86263433d851909fa262c0a683230b12252c47981cf0b4a23243e98f0305fa13644c8458983421622479c8f513160c8c34b814d02ce19ec35f850f09fa23cc0e08671095a095408f8da491eb19e433d85190d7e1b0c27e83611b96047c12a84d91366373c4b348f38a1e13f40e08f27095a3cea33dc67b132e238433b84cf0b4a28a43e983950f922cbc3568e5f0b8205c403883d707ea2642470c33112c519ee36183610cf626e2143c6bf0d86056c19b82bb16b63874143801b0026064c7bd818e8fc7164c2c887e29173058c76183128227157c28384fd1e761f8c00d8113074a3aaa278c1d502b613c245ac4d904a922ce0e68f76915f1b0c32648a389ae0952450c5b70791226e0ad8e1d03060c32448c4db04a9223e0ab81cd0381222e0b180dd038d22261b782c31d15220e1b189748403161c10085fa90f70cd40ca487788ee11cc342486d865e0c7449b485f92ee26241bc89488243162c10140c7818e04841234105820a3b6242dc3cb011d21362c983f290930cb418e89f8908f32e41658cde908b355c54b468b8b221a2a2a9caeb05920b1c1658bcc841f154c12340598bba016410782428283045c0a0484387ca108a420c1a71d6d127629287e289370dc424e442f893610ba41fc4cd111d1c2626987088f5f14743d7416f89aa05ba41ec1af1d9120de28b8e84906b056c71e410b82162dda3e5c2cd0f9520ce47f808a8bdb097458540a7814e17b240fc14d1c851fc627d8a368f6f112c56747b1889a31aa3d7c4c71b650676350819c8ef7132c448471f8d461c7a3abc37114e51c2e11083108d5f02543cd46a789be1c0a352cc53046230f21d5c525075519fe2c38cec8613058c18445fd87960f222aacc37185218ec619454b8ac6207a29dcac1097e2912295c6331b85144e31980ef0c26370c3708b72894b18cc0ab80ef1b86071c142c4bb1c4907a60eb84df0e1505a619c80170aea1594705829911e21a141758d2b1ac1051633886771a2e235a096ccd919b618e466e40c18ae61594513408b82d20a040b4812d10e621dc2898871088e0eec060828503d221f40a2883b029613540d78529002e008c00f80f11062022c06680771c8e1a9c55c84a48a2705a40f4887d19de23ca0a2c873002e15cc2ba80270046159400f81d91d3214ac3428879028a217c34b815305ca21c4677887f0c123ac2172c4c708de14a41dd87b683d3133443b8169025a21cc73687cf02e603040f488710fe20a0441841e982d204b4439851f0a2620ec43b84490a560b942668e6d0fa21ecc1428017004e008c00f853b10f207a477f81d5010e1dea29dc8f109fa13fc68d88508a570e3c33886790cee215c68b887a8a27133443b812d10e639b43e987c90892147c060838f002e009c1c88023003e052c2958871109a0cc4679807107e60fd426c854a825b04b443e80c10a26) (ReplayFast.packedGroup 6 0xabe11482ae8203040454e430d866a0c3210fc30f043d10ae27f842a826704e4099443b887622e2026c2b70099228e29088a281c703bc04580e28d8f1b1c52c483d89c22872273c61513fd126e1b8849a89cb0dec41e449b8f16126c489875909ce13944754b9581de23523b2c76510212e4623984db02761cdc1ae483d907a00325c7c9c9001a256a5a8c1af1c652b4e0e582be8e6f136439b4a8389b22b4a309c63301de184a1e6c153079923fe25d84ab11fd287619a815b026e02140ca491184562d4240dc81b192219723dac52d02a61a5c4888e80834306844d844ed8776134429681530d2e13b472347578f6a1d5a44bc897139528460328d1c940f01840328d34823b04c408e43e988b20fa247cc63311f210f2446c0cd140d0eb605f83ac8eaf1d5c50e8a828eaf1d5c508452989a222321e6c52907990fe679383f8942328445034b8b9a8236c430a8e2c951b11645464b8788b239ea5c1c7f70c9120ae1bc8e4c85e73494179882a96fb00344a440f9974e03d45c840f781ee2e2c07c8bb681ef03dc07a8b9895b72b6c5ca80f7170d2b6e07a80f9175519fe1c8839315b50abe157874d0cfd202e030880a96f313fc6fe4b7789fa35ca5adc4ff1d210ece2ba83930eea0eca3cdc4130f35062e0c5817b098119be16a866e969b14d472040b39c56071a057c68d0952344a001c0af000602ca033c0f100ce35aa222c8031ab5019e03380f087670e44222417f87960eca083c03f020e05fa570c21b1e0e3dd210dc0351a9d0006000821a8fbb06240f241e7855e1d340f3479b806e1e6c1cc40ad8fba02b254ec03f1db1225e44b89cc9287250c54e89bf06de267a4a1c9b1139a0dd44d0493589f612a42a348c19182250c03c893486ef21844d8837713992b0e33b89c694772b0c1998112927724ec4c349fd8fba3e3a4fdc9fb0642281a4cbc1cf0e911c2e351870a9123136c44889fc916b187c4cb430984d60c2224bc49711ca01ec480449780ee01d451d405d8192128c02e424f9a5e093a0cfc44b033d121617e8826871711ac24b41a382ae121456388b482bb05740d1838a8fc71a5c18e86b0853704c414d8d42818b03142928ae08d831f8c2e7462d8d8213f476a84db027618b242bc61f10ad2cce18e884c892f170c24b41ad95da06b45bc4a398d2e0c7451c482183a22082595cd3d1bb522d60ab88b4892f187c32387f502e61d6424b47f19a5626b2127c24f06b1125622484948f0714343f8457f8d8e1e0a1c1c3830afd2c6e0ec8f0090ef165c43b4b178b2221da585c2dd1b19271e47089c68273136c09c480989aa2022471c77d1aa900be3be802e897312e447147f18a0a1fc2448c66911212bfe0898fa090f7056c43d4af985b6085a429c29f1a851ee66208004814f029c1ac471f8d4214aa1a7c52108e610043dc8f2b0352214c1a78d808c5b0a242bd43c58a621a8c1e24133880a3cd41cf813317c9111e1fe844684ab095431641998e3e34bc0cc857a888f111c71b413982720eaa158c35305620d62575c77514890b0e1b782c2865701d4195817095cf069c58d80e88e6f0e9c247420d88e61cdc1064adb887e022a569c3a5091d2b3e3ac8e268dd7022c3754ab9866a2de2388c137040a0ba20a8c509038d053e0a8814f0e212a5e2db85e8861b055c10fc30d06220a6c10f8e649517148c2144a3581de28d2539c1a71a3529ae0778e0894a31bc468946258c4a3462525c33503920afa51bc6071f0d237e35088de945f28bc793808b07f128be29580ef097e0712501ca0314891bb638186ec944f1c34501c4bf1c951dd6319808b0ee9134e22884d28d931894364443b839a137c242875f1cae2bb46dd8509087622da4ffc7031d49222e3bf8b2680ff058c44580dd00fe32943f249f9837614424cbc44b1e4113a63198a8b09762912191c5290d2e0c8c2e184511a3e0eec402870502e613a24a0c5c514ee128c57f469d8d3a0c32061cc3304c22e3a007c00f018520de41b8960926f142c2868356926703bc54c48ff837e0fda47ac6a11d89050e0a18744909b133442648f39d7e2992470c27b130522e60e4875f0a1e1c0c09748b59e4e038c0e248af89fa142c212482982260a5a128c69313e106ae22b869906de227478c861f0f9e20a45738a6481ab07243a440b7816e10140d580d504a1198617c866091370b241688eba888b1114045486594ee128c4f8485788aa10d2429c0b71bc1045619b8114908f211c65c82c70592319c5578bd4909b1d745324821958212fc386481f9ade13f46f94817863a2082161c75306360b0a3d3c22b168d067e30f86b70a3e17e41fe8d030f4e205c0cf44d389a601ec5a647d789be07340ab81908f73148c51746e990c60d7c43446c981be3cda348c0df0d21116e22d8f648d2318a479b46318d2e2e0a2ecc29f1af9172e1c883931ce6022a1fcc0e307f106b6077808a8237046c0d6459b8abe39222c4c6310d3e2912160c7f901b10afe35081630d920c42026c2bf009a1624169859a809b013415fc2bf0572172c16382cb17c22abc60042bf97f635b415f82c117822abc60445cb97f60b245df459b8b362f8c1668bc08b370b1c1648bbc8b13162416782cb17c5162660482c717d110ae28681a91b2610aa026c04d178a166c00984e2809b013470e8563042515f65fe8bf50692))))) (q (q (q (ReplayFast.packedGroup 6 0x5be1438976827b072c08a891b12ee37e410e897c805f260c0c3802f051e0744463402f9306061c0178b7d027900be4a48983030e00bc09ec97b02de231a017c983030e231c0eb891b1106260c26b8521005e39c44be402f84a61a0c338835f12f20aec4c48675030e231c4278521027a1cc414e811f1e6a183c361802e86171c644088a6912c10a761978efb0d1e2baa129c35f12f20aec4c486750d8613540c388c7109e148448a8217023e013c3ce873b1a6e0c2c14e897d074a1cc4307802f8eea2bac01784e90f06094c7ab430b922a0e543618851030e231c42784d7069e242c528898112fa261c1dd84511b550aee4548dfb104e19c45978e0d042d061e0c38949057607342908157158e23c442783f88577135c29082bb061625ec194891b12fa0a2c4c4830906be0d8c4bb897912ea0cce6d882670ed10a2e079873105150ca618582bb0ea203cc0ee430b85761d440c381d312910c262428a248577246c14ec4d70a4239c20c3c29d12f6135c29081870dea151a0c3c2bb053a25ec4c486930612246c0a589611b22381c4c3818712f90c2634986b709ae148458d8a0d03b2261c09d87510b8625d426886790d561e8c403893b0ce625fa15dc29d12f6135c15d830903b21d441e584d112ee262441589750f462052184c2bb09ae14844bb891b112a262215dc29d0cf625ea14ec1af01e614841bd800d053a1d1c42781dd13122144156897706c60c744ba848d0cea1624341857b0d8e066c02b42ad801a06bc1bd8a8711050a764548371105a1e4c3f5427391c225ea0ffc3631335075622c84531549073e4af874113ed06965c28229192505ae31e863b18d2323c1148b8082d318e431d8cd8822b0a040e788e104f60dec0b48163118e06944bc8283130e11b408a8ecd06c226243ed89750d421cac199831103aa1e7c48d81c51cae09cc0658afb01fe05ac74e41d586662b4a08ac1cf04f605a44638851109e058c470837b08da3b343e781150f3e07147568ec6834b09ec1bd874914121e7a0b4c1cf11c2146413d837b19f21f443d981690f3e246c0ff897506660c2c0ea8da1055905a613d894902d226246f281cf04f6231c4a4816913120cdc15d88e10a6e261c0d28975053211f44b041a58cee33e43e987c91f5225820b4c1cf11c233e43e987c90986146413d81a512f205a44ba889b1e49075613d85190b09073e14181d506520ccc77481630a3209ec29b8961039e0afc18441cf84f6073c0e5829c865309ec4ba832906c225e2194c1d504f614644cb8a09055907560ea827b06520ccc28c8961130e252448d85a5066212243e98a8f12fa1f2408f84d914e219c41d9432983aa09ec4c389751236169433c83290fa61f245388960855b258414ec987118e1f7c48d41d588e609ec29b84db053a07542788d9f0ba6295c31a86f9185d0a7628c827b055a0a7435081131cd6252446389af0c662602156c51904f60ab45f7858592f216144a442ad8a3209ec4c3897513121a4c15689608b0b06944c4453d82262a44470827b0986146429e85850fa61f2439a8976831f283c0c743df80f60f7a311c0e10dd516a635f85a88be717144b145859336262c34e8962893f16143cd435796b20af459c42ad864e3d42155c845055a154a127cd2f1b0200a41ab82ab049d0bae2638686822f0bbc08b82ea88fb11f473586150c661acc3cc447d8b4a1f4c3e48e9d1bee11f43e8865f145200ec08f86770a3a131c0ad86d509fa141c35a850b0da617c424f89bd13ae10347758d291086278224fc5850b4a1f4c3e487cf02e6244c2e2846d0d1617cc2fc86ab0732128c24f86950f2e1fcc3e38622902731bc65e823317091ace28c84cd0d66204a44fc46b1d9d1e663cc89f28d17133428c868a90cb1b0c6c083588d0f1a4c33b86871c5120f664c8ca6906b13342e28df114c91d8e3b1873a902717142fb47df99ea2cf4432468b88da17da2e8c54b0d1513b626385d0849b033427640219aee1c32008c02300320044010824c8f3327a44ae843911b51ace22a846d11a91a7628c8a848cfb147c36946738a3e24ba1c3c3390276297c26d83b30d021a0c575877515e20e1c68543b385de19cc176424d8efa0932017c77d0d860ecc2ec802e8ceb1a0450943b3811603841d9467385b629ea31ac1131cd620d4350853302b613c4339429d9b3e075419c883502b60a7409d8a5f09b614cc23981fd0c5a39ac43d86a110263b5431a86330d062a0c5c8808c8ce718cc1ae46358e1612da30dc5df0c6911f62618469159a172423e45f78f3214f20b4c77d02120ce40b445779d1e1bba0b4c76902b60a7472e8169026e298476b43b38aca0eca1d6c5c5064232f2099c67d0bed035e2ab870316fd034e3038e5b075903160ab833505320a745334083927e031203ec1a702ae072406980d5010601f406b802902120cea062c4e10a4a0e7c4858133084a3a6c6e380c4861b20f414d8157061a038c73284bb010223a22b3cea70d662a9223ec0791d45006e0fa8da6802704dc6ce818f0026006c55b8fb30ac60ad615a8a668087174c270889e8027064c270808d0026010c55b438983ea159c0f7857708f90c260e28f270df20e2418446179ca23acc30d86170cea19cc3ef429d853a1a7245cc2f9099121262258de2861f21244fd4133872604ca0b0c67f02c1) (q (ReplayFast.packedGroup 6 0x32c466485d905b236643c48937085a108a0e5c13d0c1e24ec6624187815e261400986df129225ec0178e79123624641af898909d225e209ec97b015e261409e8979030e2524009802f1cf2246c48c8989039613a44c041cb92f602bc4c2813d12f2061c4a480131cf2246c0a5802f098e0cbc33b83630332261c185817100e224644c486c312ea213c228844b12fa25fc26e80b70bb21e242e08d3b0d59066601789190f7a26220c3cdcd002505be28b8f4a815f04f44bc853712f6004c71c8989015e252414a8b5106c625dc6d18974815f004c6968d0f123621b40578dbf0b4904f61af897a8273004c22a846108ce26044bf8d0912f902be687884112ee0a340a68de8804b377c009c025130a004c057813912ee04544bd81e3027a260c28a871f1eda26243bc8978827305bc4c188c7004a261409c8949071a262405781df03c61334141898711e60a1c4bc838712e905be0128985027225241c68989015e078c2668cf90f9e1f4c48987c91d0225e47698186827302bc012813d02720dec14e4139815e00944c2813d1306145409c89890fc225e40098a6b03c904e601280af002605bc1bd84a503c902be05781391312004c0cc86131291066609c8989015e004c0cc8f4512f1066605788c7004a2614577819912ee04e44c484cd002623cc74087b5130e244c1dc87cf11fa35244bf41998272262405788f5002504e60128985027225241c68977022a25ec1b8849b0fd504e63498025130a133409c8977022a1d244bd897906d6351a09cc0af002603bc796897906ea3062057c025130a133400988c7015e25fc2318edf0f9e1d6409c897b022a25dc0cc89891bda0e344bc8819129106660128985027225ec08a8977118e02bc4bf8463099a3b7c3e987c90de6061e7278986827300941bd80130dfa04e400689490a761d1a057c025002602bc1bd81870dfa003447e83a912920d7c25d8b1912f1061e057802506f61c0a09cca630df902be00980af12fa2854012801312621be2057c025130a231c234897b022a25dc2668acb0a81009600988c7015e25ec0e589890d6e061c017869302721d440cc86f7130e11fc262897f100a00943ac8e74833302bc463818702721d4401781990a3a19dc23f845f072e261c39685c91a99072e0098301130e02bc4bd86f5118e061c01781390ea211fc0cccf1112fd04e6579897a815f004c0578949027230344c441398e8e1adc0578949002629ac7b6891b058625da057c1af015e26245be802f098e19dc09c836d06d225dc1568978827306bc1bd836314720d7c4ba8977150e25e2057c0af02720dec36a86fa82731bc409c8988815f231c009819913120dc40e58629015e1eb4401897f12fa260c22f83971036333a0e5c8c7130e332c232846b12fe385c4be419980263d143a3413986e2074c0174013827225ec0cc8949002600bc0e5898906e2074e5368e34839704e44bd801306be25e40cc8949005e19dc26382ad12ee0db451c41998272004c0cc81cd1236072c4c4897b06be0d8c4bc8975005e0cbc71a836f066625da0e5c0130332073448d813912f6260446381cb12fa074c4c3845903b1087643b8b1083b307642a1828a83b3385c307893b19b5074e378881e83970cbc017867700ee017453a835f130e25dc1de8978833304e44bd80131302072c0cc86fb16ea1d1a0ccc75112f61bc44c4802f033225fc3d184ad15821d1a0e5c98100261d4409c897b149a3d344c489831e2225fc0ccc6930cee0d7c1728e3112f104e60098981118e04e451181d3033104e61bd80131302231c4a481390ea206643e08f5d04e60c5451d828312ee1a5c1e6898683331d444c4838b1dc904e6463837b002607640c3879e802726044638985043a25ec08a897700262524293837310be25e476989870a32282a009c985043a25ec08a88c7109e0c344c38139131205bc5178199123625140ab8a0909fe2b1c29e83390025066628c81151d5d05be0b7897a8273231c4c08985043a0c344c3897b027205be0e581988273187c08a897710a2213c1fc813912f22824796891b019605ba09cc61f08ae1af41ba8495113a25fc3e78cf51d9a246c09c8982861b0a0c4bd429d83961e7a10ec981118e261422b837b043a252414e89891efa1f3c3bf81730eb20c343a986991bda0dbc27786b512f2069c6c580cb0866128418e8b26861b231c4c2898108ae3df43e78759053a26241868a2112f10c364c0829d1312231c4c2821d129225dc22b8f7d0fb61cac3e987c91b62032c186897d1d9e2582186c16306f634043a48851109e0c344ba8693064a2b5409e8982853b231c4c08985043a2524194829d12ed0ca619488c71302261410e894908ae0d3c19b8746869f231c3138b33130d0ca64638981130a08744a4837b08ae0ca44bb836712f2362c75e8337930a291429d868f1efa0c7409e87d31bce260a194c981118e261410e8949053b343c3a3425381b2258210ec439140a149c30a898906da0da44bb8d4112f1066609e879e82df115c26784351a4504f629a8473130a231c428884f02de04f44bd81e502ae08746d486830d020d7c4bc81a70532366c0cc421d930a231c09e85a50f9e1d644bd8977144a0d7c4c489790aae099c6c5413d8396045409e891b12ee20dc4bf416f930a25d410e811502dd08764ba836312f5) (ReplayFast.packedGroup 6 0x36c406580eb133a10c448e8dff133211b47be87cf170e29ac4ca443184fe266c075899d0c9a01fc464832f09aa3db44ca85f30c2103ae687864c80ff3954218899d1046263413f899b03a207244cc891d099e1d6c013877b01d601fa218ce67133209fc4cd81131cd618cc4ca84550c2a10c42f9864680ff264c03f89908877145c67b42a9822e0aa2120c2b7048104ce28e813280fb282403e424d88a60932104c1250875034e10480d28207040c6754415807a105200dc01b004d11f652f802683971df40e5447583ea19a40a344418b5218b210fc163043d10e61af89b2886b04944e6443384562d22216c6cf16c91066198892287f3396c08243d58b822c221e6c6cf16d10e261c48026877b125c46043b386821da41a142d98fb212420a4c54702921532155c183042e0b6444842a984820aac15488448753320c62e822916e10e4e09281dc827b04f44e34391888624d4220430981ba0c221c7c05f14210dae089812e865316c413e430b833a2912184c62714050b9678785cc85270a4c4e442bb8d320dbc67d42a5854a279c22889d4854b119c22a89d0849f19247b0854083ff16fc0a3413d827a273209fc24b0151011e41387810615005e09289cb13ee005c46d80471c720aea023c36b06de0dc44de89ad1046257200bc01713ee14dc09f89ad03fe011c1b58371137a25743b481631c9609c44588d00827f27dc1b78017008f04a4127401793ee27cc17285210df6005c459832912b9005e7a6852109ae03cc49581dd061226b41af89bd07161b1418680d50116228c1528f3d027e35e45858047005d004e00b801281a7034c00942cb8596004a008c01100250e36388801284fb09f4009438b94e6004a061c0c300250e1e6fa801284a7094c00943758cc6004a1b4cf7f00250d3e300801284bf097c0094205840a004a12ec25d002509861308012817f02fc009425784ae004a12dc25b0025096612c80128497092c00940b98172004a19cc5ff002509fe13f8012866f181400943338c0e004a104c2090025081e1038012816b02d400942e593de27cc4fb83330602257419b82e512550cde009836313360d7c19789bd1c6a0dbc3f8433393ee0c04194c371065226b46ba878b063225c2194c3631336004c6958620817b02f400942bb824a27cc37d88db13ee0aec19481d712550ca615d86e71256331c4ae42bb8d260aec7878f110652272c19789e107aa275a194cf4d13dd0aee0e8832913de272c15d895c8653272c48c895c864b0cb4583430d9a56004a185c36f1e450c0609289ca85cb0a44310424f986225c200bc017049d0b2e00b855c81cb005c0724021802e0082156c017096d01f600b807c853b005c1fc428b802e2d32059c0170165068e00b81a28507005c7324281802e2b9a13ec017146d087e00b821e84f7005c55c407f802e01fa139c0170aa103a600b80e884ab005c12a4263802e38aa129c01711c5092600b84b8826b005c09a4219802e24a20f4c0171001077e00b85e683b3005c6c041d3802e18aa0e5c0170e9d067600b8d768333005c6974187802e1f920b8c0171a61051e00b857a8053005c014413d8a3a229a09cc01710c9038e40980e3046a08dc5b540e39b92316206ac2490025030616382cb18c902be3818d0a81173c740094027824a21a41b18854804713f4797401f969e31fc1198c44802f172c2b2856d002e173400f85730c1221fc43985f9121e21c200bc8ef002d007e00b85251db604940458531072611d41c8801f09ae1a3468e85cb1a261e8c06086fb03ba1b8c4fc401f803e008c43e80171db620ec26a808b0722106430a8fb50f9e1d6472886331101008e00b852501160e3c688401f802e0e3c1c985250849005e2e580170aca15cc30480d501c5005e05788fb0b96005c09e8f8a802f02bc47d85650116051c43880af11f6172c4398017004e008c00f813910fe146c43c40e3815e20cc04580170ae6009c2bc83910aca148c47d8d1d0c1609ec07186fb03b60524689413d8aca02bc0458f91028d02be2e581250aca1c0c43e85750d0a005c0138579027202bc43f883108da337a09cc017004e008c00f867710f1049613d801281ab022c2ba8579072215943ba868c816f09f400940af8c4619fa017c2630025009626686610b49004e00980af004a246c05b897b01aa25241b8836906da26244bc89771a822d44197802f1afe3a24134876881ab004c05b897b015e03544bb836712f23734012891b01ba0c6c4c284cf029a0dbc4c481a70d862dcc3138987027215043e98b2f02e201c43e485131302392c25e84ad0c2a0c8c3f1897d0b820fda06ac0131046004c06a81d1130a02dc4bd80af12f20dac4c4871f01ba260460986150c4e261c09c843104a5035672a8012804b004c012828112f500960128989015e004c1b7837106d625dc4a480d512f100960578025129202dc4bd836d06d225dc4bc815b033a220a057c0af016f0a0400940af92f602bc4c2802f016e04940e98988824b004c0f486f112360d7c4bc88210332252205bc0af130a00bc33b8187130225ec009898703963dcc48d832f016e170c356880d1a6e134c4b040b7815e2614017897b0026072c7b9891b065e38d44c48523130e147423d8677027a213c3a8897d03a235fc26e8949024a0d7c0a589790d860c2c10c80b700e2))) (q (q (ReplayFast.packedGroup 6 0x45446586970a3227c446243859da60de60f288cf06772dd4252430f86c60c6217dc291098907fe25881fe85eb352c3268384846b08d459f82f50f4e2ce217ac2370d490b065b28b5f08262c92056c46508c627ca016c095005a02b461542af9d0e116a010c5eb004103461de8968819f27344d0837912a10026067800901a108e66ad8e190e2507fe257847703fd08d659f823504710aae3728a528513060c17a425384a618fc31e8c7084a7318431c8c6283bb04944df82f1128638e20eac0cb030d06864de846d1efa1f4c3e489bd099a22644b3414f834225420a4c27f00a905161148b66826f049419d413384fe1c0a074c26301d1034e1b1807e80cf1d8c11d4057886613c201dc51d158900ae4e589c308962712003c0b701160a843be81330eea18cc31383750d8616242998149024a0e2c0f181dd09be03541ac86150336022c186800708120b04015803b00ae1a5c4ae8947029e171425e817b02fa06fc659403b929a26b44b28b2b134d00ae0078057135a11644d3400f92ae11644ae400786b2142409281e303ba137c60b82a100221df42ec8007150200ac007832111ca116451e402b862a081c00881250efa176401d84c10056094c6f7870e8057174c450880b005500ee25e817b037e0fdc015c7b911ca0c3c51840078a1204940f181dd09be305c03382070a1a0a3400384bd02f605f40ba81bf05120bbc1c083f70b3a108c484802b18f631445d68c97055e32d2003c12503c6077426f850d0a12130400380d3120e2ab40ea844d0e1e00ec55440d3824a034c482845108962404481870f04fa02fc54540d3824a075422c84650e1e2a9c01dc13701a5003e4768a7f08b226b2003c12503c6077426f85090982305c03382070c2a0a3415b803b0312003c00387b90d2e28c2003c5c1000e365401780ab05f6191c3fe87f70e521f240a280fd0d2e13a201dcc7b18a22eb464b83b7045608a4659802b07ce174a007c12503ba078c10386150a1a066c14682ab0306062401d800f005e192c3dc88e508e22902007c3b90156003c6d7804b05f60f241fa85c10c8e1fd43fe87f702e61ca43e4814501fa14c455883fe828b23940a28a70807700ac092827d1516034c21180ab0e1e313c17d803b0f7223920a4c1250d860e2c0f1813306ea1b940a443ff9556131c7688aa685f7241c55685f514350b0646180571195053e2a9894705822032099c6c301aa0d64286838b061a04942c48a45016e12ec0f181dd0f7a10f42a8813305f60ffc0a7830f86420c3c29d8a7c87ff04cc09280b70d860e2c0f181dd0aa203541ac850d148a12ec21e87bd0d1e022c1ba819b051a16241ff82ab0312053c0ea802b0076290403c8aa4807711c403c88ab142e2a84456803b154511c64438885147e28f401d894687ff04942c486c3029e174c0ea8567196507560ea8aad08d62a820a7c4bb095617640a742fb8266049418689a0829f094c47f85cf07ed04ce09280b70d860e2c0f181dd0aa203541ac850d148a12ec21e87bd0d1e12fc255808b06ea066c186858905f6269c4a68409135a116442c885d051a00ec4d482ab0d8215744b2403b819a116428e86771cee13243d7803b100a201c4898d3d093228b432f89390c3218741ff84710266053a17dc0d506b2143421e838b024a02dc0ee81e30336022c146830d05f6255c4ae8459063a154c4068d370aca256428e86771cee1ebc08f83950ada06244a383f31b8a254a2b6c9590cee176465b81951a7e094c2ea8cb28acb0aac36089470abb171465945538bb2347c264895312b2094c09d82ab1a510bee0a9836d19fa1d143c0840905f51546522868f0d8603541ac819b01160a341c5830d1186233c465815306da0c745a58cfc8a7b2ba403785b1180514ee1268a3c8a632a9c0668a18846308c461d452783e2292410c42f785ee1a2228dc51b18f208a45ab451b846e08ac5a24433886632041148b6e886708dc21944f198b630fc1188b3a86f70dec46e43bd86422682047c08f077a0012277cc6f188e08c45a14239845e08e459a44e9911a29fa269c96700ea2482262c35f119912e646684b786be126e09288ce88771f3c21d437b86f614dc24d81e3094b0034461449b8936232c24fc36f1c71126e28c849b0ef2233224dcdb109360d8c03f876904e222c224dc363061a22fa24bc12508261b644e1449588e6356c28284f9067e124612e84288913025424f448582763a7a229c2ef0aa610c2076c3c701da10fa02dc22700b510c6092831980fe263a15dc4491c2106ae18d875c80ff0dec6a580b711920aec4cd807f129606ac08983190d4239ac79c8615132a11644f68ddb12c50c6603f894b0356044c4c5882506da054c34b8d2500ae1e2c0cd888a857706ac03f894b15fe262c14a89990f7a19320d5c27f1336267403f894b0f4a258a03fc07f04fe266a03fc453133206ac48e807f13160c6415d899c863306ac48e8453133201fc4c584cf086215043ed879302260e2c4c683670632258a218c46108da119c22a899308622322229c453132a06ac03f891d13160b14606899c88a706ac48e807f1316114c4648db5133a044c1c5864c88a737343264431932234244ca41ab95b218dc03f898b06f638246968a6b0522032c4648995133206ac4ce80eb8aae09d4057407f84fe266c03f88c90c9a) (ReplayFast.packedGroup 6 0x21c03e4321824a0d0a18cc6670cda0bb2187c3f500f90176312805c81071fbc04143099c3201f217ac1c31c320172177c12510510a9620081c59d2e01f20e1c12504fe0eba0e0c441022503ae0ad86a11ba6387c74780cb08460ee42748dd7113d023e3f6842280bb049402e827f1396081c03e84d10b8621a460689c508a2023c0ab81cd0382223c0d68a2f134213fc18a8ac70d2e271c68f80eb1dd9023e092805d040e30344e2827f139601f4491808f119e074473380dd134207140e18323097e354a047c12500ba09fc4e5807d181a271422880f3011d09de26b852102da108a0e0c16309be073466381c11cad081e103805d86be0172103c12508460a94103807d13420bbc28c85c9064209dc31842ef824a01741a2829285b3049416c42a580fa017410382a50557172421142a5824a0d1414984cb05ea0d7c15285410fa637dc60682091baa108c6e2807b119e292c49142a5824a09de234844f119e1b24104420780ba0d7c09282a504ee2684180805d068a01f4381869705260bd4374851916f609543388563040e3d62152c12504ee268403e8c0d054a0c0402e8345062a1a5c68f880f0f423d94149427784ee04943818015066a0daa13bc12511be0aac13b89fe855704943818c10838314cc0e282ab0381082609289c480bb04941c3805d136103ae406811f1a6e1c8c3eb405d870e03ac4dd80b7119a14cc03e820902c630343dd89b7137a017449081cd09be331c447852915d901762e184d100ee0cbc02e86cf0e7908261c3899f070e03ac4dd807d016e23341048921050b073444784ff054d0826760827f1379079603c8422824704944d840eb824a01f429b84cb0a32048c07580d7136226f429c85c30fa61f243f1899f0412005206bc1250a6e035a075c1250a6e048c28c80eb024a14dc03e84cb119a26f423485c307fe139c2fb4123824a079403e8123119e1e443e98df7024a30344e28dc512d1079618481251362048e1c3835f181a26dc28c807d1ece1f4c6fb844f070e048c06e84b91b8a108a091c627070e0d7c28c8c13133e0c740918630818b04941af829308ce26f203ec1e50872031403e81e513ae27643de8318835706ac71040c58c6e01f40f289d9050a0c3c4a982ef024a01f40f289d9061e254c14280c50c6e268c19e8367136603ae0758d8a867b079406288d1050a2ccc4ea430f824a0a1406281af03c600340f2428583ca0c3c006833d05090c3e4a9807d03ca276460684ec85df1c7c17740c5861e049406289530dce0cf60f2843900fa001c4ec430f83ca0a16238807e818b06bc03e81e513b2031406f852b0a2618cc14242c3861a01fa03ec30f0586079403e800d12a62064276430f88720792161c1e506ba26cc19e830f039a249423886b700fe0c3416189a2861f04944a9835d13660c3c0f2830d102e268a1aec35f03c90d363d28422867b01f40f2c125138101f6092886f03ca275428c8e931c721de44e983711366254c062807d01de362a0f2c35d024a0d344ea89b30632249446881e513ae0cbc19e884d12a60dbc3a489a286bb04941a689d513660c644928b51065e254c0d3855b13460dbc57b883e869b3964492431993aa0c640d7834d03da0a544d1431992a6069c18c851301890c66092831912a6362c07780c4863327641ae869106310d761a681af01890d364ec831993aa3e5c4a94047944a0c6c0a6804685df04944e889d713aa0c643e782ef13b21f543fc82a513fe185406c8422863327541528f7c85df1d6442b86db019636c44d94271899a14641be834c818b13b44ea8953099a03144928a6f0f9e1f4c3bf87c9165e09c44ec82ef13460d7c34b87e31366210414687fb08450bbe0928271002a2762138c12513aa249453787cf0eb214643bc8a25136637044d140c593aa14640ab80c513b20d8c03f827113460cd43bc89b31dce392a138c0c513b2127c4ea40c5824a275406289d30632268c26d8157099a21bc4e885a5004a0a1c3e9867100fe1f2409d8d170fc60d7c51587330b8226cc4e782ef0aae01f452a8e4b08921f7413887b908450c6609284db08e6055c29a86a106ba237c19a830f88e20c62062c12513aa11ec33b835f13663a74012811f1346031418744ed93a214c44a984ed124a0a4421c45299cae0aae28482aa89db274c197852913b209fc276861f13ad14c629889528a77049413f86fa8a630494401827f0df614a61af8387136513c609281e489d3171c235893c884713a4294853b0a5214c44b9836f09e2108a29dc53b12c914a6092896889e313c413f85288a770c341b189628a5304944b2897112d20c7429886fb12e61adc1b78e350a5225b44b585211add14c62748531070e251a298c12512d200341b1807f06be001c4b344f1824a25a4069830d09d304944b3835f12d10d06092834088c704944e284591395116e231845a898b049417a44b1824a0d8c4674471824a0d8c4e04463859e0b345ef445b98ee0b445e7443382aa04c40ca42a5854a275c4f4844f13e5108e71c896e8833003409281af016e078a209c1250e05008668580210aad10260d3835887ff06844cf43c9865a10620b5c7ab02d61ee2164c2cd059231421deca33138d0ede1f685d28003169c5598785000237621c2c40901a10dee1bd88d886f3164423a4115917a23641bc838511b6)) (q (ReplayFast.packedGroup 6 0x35c319868c829b248407f89bb07ae1b540a6899f0d3206840d1827f0a46005c1e4894f0a5206d44db80d70d1a347430a80cb0dba0d540db41a3936a068c10fc3d703bb119418941a3829a1b540d1852904fe0dec66541a3924203fc14289ba8343248407f89bb07ae068c0e6828f0c0626e44da839708be306c0d083b0834705344cf894f102e048a0d0c045009e1f5a0a6c14d0245063e03c846b0009053649080ff1376218c1eb814d129e0734211827f002e24cc13d81a3136e26344dc84590c3e2b220a6c6d510c2108c3498c31159e1e2a07fc921024614dc012899f029a26fc07f81dc829b03fc29b83d7029a303409189b7004a2db44cf87d31bee108c350815705de371419a821f058638120a6c53703420f5c29b81e301fe0bbc14a8335031e26e207fc8630a6e053417c80ff137209c40ad81a3052e0bbc0c4870b088109c607f89b905f2048c0a68863137e068c0c483631c722634138829b0ce212346de84ff04e503fe09180ff1d2626fa0eac081050503fe1eb82f919f21f6c39587d31bee1f240a6815b00e2218c33b8c0d136e108c22b8acd01fe020404281d485f314dc1eb81e3129e0034091414d933e14dc0a642f19016130404683e4857711044dc429589b60c020eec15b098a3a4c19a89b909b634820d0c99f029b0094091412983ae180a062c337002d01761e184c0804b26ec0ee89bb004a24840a6831b00ba1c2406289b90892133c16b88631f6a1f4c3e48b2f07a228bc1d38808818b0094490814d063626ec02e84d30e7d00964dd80c5063a1a5c01289b9117233e2012c4cd09b613147da8295004a04ec3e8894f0ce21b3c27b848f0f5230344da8395057626da062c9bb05e214644df81291ded01764dd81dd093624844dd81a11372145414a831d0d2e19dc4a78f0b09923ec40e48157023e203c17c87a1018a3d9c4db80df00b9126e0d089b91b6e26ea17cc2c3010e06420d0c9bb05f2248413f81a087a326ec272894e85f326ec26282f9052a253a17cc13b09b607240ab8191010e108c2d282f907a10d9e05e84268357035c22141a187ae005c23681ab06ce0682245c0ef1c29112e224839f09150bfe06b843e81e703cc17f408d81e60232044c0f3011103c607980f0872703cc42d41e381e6078a16bc0f309e104360798392808f04340234087810e011a05ec0bd008d02ee05d804681c3038402340dd81ba011a0e8c1d1008d036e06d804681bf037c02340b5816a011a0e4c1c9008d0a4625a8a96815f0a4405740018456000215dc517057504e63be813885130b5c14443cb8b2a0b82046c3cb01190ed61e583b487630f2c1d843f78796174a03ec3f700f90fc61f8807c87e70fcc03e43a7874e01f21cfc39f00f90e8e1d1807c87cb0f9403e43e387c601f21d2c3a500f90e861d0807c87cf0f9c03e43ef87de01f21f6c3ed00f90fae1f5807c8103020403e4085810a01f2224c4d900f90f0e1e1807c87830f0403e41cf839e10d2172c27f05c905e60bc832085731dac5598414846f314415c8c4c834b13bc0d282371221029e285850d014d0c4e13f8016816f02dc0f142b38c6e104a0a2c31106260cd4159401f803e05145a0822d18a90516113814487eb349c7ac4287850e11a21ebc0b7008d0c16299869f09810b261648305058e2f22182c2c917a1094e129822b190e18e46444303860a0c0a0ddc53918bd06e60dc81bb030d0546259815083db0fd40f643bf9a723752064c2fb01910cf670b807c811f033404742758682301a0ebc1d7008d02be704855704ea02ba19dcf5b08450bee19884228587138403e40138efa004a146c46508b2276a140cba313be112c4f34121859e0482103c28f047107b61eb807c822b32ac03e410984be109a06bc3bf00f9011e023849a81070cb4211407f8b8a108a023c4b900fe011c46e88c304fe0d3400b407f8106011c17d85511179011e0238363000e01fa023c04706762372023c36300fe035c02388bc81af020c17d84a4808f0c344658047051a022a041c0830936237446c833d14de1f3c3ac8a25119612c416184b88107126c04181e30949020e46c8083096e035c46640838972126c46c8207022a13b40658b950106235c33b802503da232a041c82f0a66020c46985a50fa61f243e78173099a055c361849b08920ff42ac8b8b14ba232c03f80250276042433887370501154646e808b051a011c465830d096201fa26ec4dd00f915066b7807c870f0cdc1bd4301827621ea00bc54112ba005c180835f070e26f22a0c30101a60c04310800d000e005a29cccb3044e32121a1c3430a3e113a1e4c1cd054d049609283c8870b04941c2413d824a04f2099c1250265053e092814e819f049406740d1824a0342015c12500550ece09283b2815f04940574293824a0a4a298c125171d14ae09288968a5304943ab4519824a250a1bbc12506ed0576092815c8a27049437644ed824a362a0edc12503b513a609286a6802b049400a4185824a0612273c1250ab50a5e0928296899704947ca44bf824a1bfa0f1c12503c5127e092886883c304940f04471824a2722234c1251341113e09289c28873049449143ff824a21aa1d7c12510cd0df609286fc86f7049437d4371824a1c021b5c12512a10d7634986770a3a0d0e35b8a011cc50cf6092837b119d0c8e4258422810f) (ReplayFast.packedGroup 6 0x1562c78591036501360188637005a11ac233845d1ebe277c2c78593025e30ca018c02d051e15342a784fb0a4612a426e85c308a2117461789db13ba10f433b85ad18721644172402d805a00c4603402d80aa1d346ac8423009a00b45f38bf7044e2fb41368c2504d610845d0403180aa1d546c7842304fe005c0168be70062306c2c6803d0b8a30841fb839b00b619dc613405b805a2f9c0188c1b007a01543aa8d8f0b1a09fc1fb839b08f61d346ac804d17ee2b8c57281190ba2070c5ff82b70015015602a802d17ce00c460d8415056e0b341638bc3030a301a02ac42304fe00b45f38031183600f4598805b04522fb42d987e900aa308c613821f0241011e0ed8370806303240f6802d01922f9c023876b156600c41308c230f961b3c5e18c27090e2d52018c0470ede0914018840b005a2f9c0268bf704362e32023c031009a2fdc023841f171a0254139823e808f07ac6114031819200b45f38c7d045a2cc401880471846161c101821f8e9a35640f5c04d17ee09cc0f54047819231f4598804d005a2f9c5fb8261171a011c5d0826b17da0c7c1378c24819300b45f38c210b0201345fb827f043e00bc5c68599012a00d4064822d04061d346ac827104e70d246074271848e175c30440c9843e00b4026802f184209fc00b85c308360534064421f984209fc00b85c31852087c20e814d082508be1e1880b00f9087e13f82611846087c0258d69051e0322116c02d17ce0b3c1668c271b0a2f0a10fc59d043d07a61e1807c805b01345fb825d04be2e34611802d03d230841168637076e306c1fb8488845b07a4610801703db196c61441e98846097c611825d171a01345fb81e9183612242e3870683d3108c12f8c2303da301c1178bed04da07a4612402d84ba2e345988047174200b4603826b17da08b4211402d9662097c611825d171a01345fb81ed1836109c244842300f2125c1a2802c83db01345fb825f1846176c12e8b8d00a216846b282e105aa2f0c0198bfe80b7308459881ed1835013612b8259171a2f9c01a80d5004a099c12d826904ca09fc5d08c23184a2fb400b8c0f0b0e18e41a38c2117fe09c4603804d00b509c65718ae50232087e3678c26808f032c07a804683d318e418941c397ee0d2c5ff41b59a8200920c9c13102aa064a0d9cc3303471b3c61c40b5861a009201fc03f02b607a404480b48343022c012415d86be00920a5c57d02470d4c01240ff81ae0fca06cc61f1d0502ee19b8b768123035c47c408f81fe17145c14025804a02444dd808f1b9e108a012c3d704fe005c05d89b7004a253c04889bb011e115471087db0e56059c26983e8817702444dd808f004a09fc00b80bb0246133c4a7814b14ca1f4c597832b084502ee06b8025129e09fc00b8123012226ec07081ab087e18543198401137e26d40d9843a804b02440918025133e02ec4db80d7036d02ee048808f02ce048c012899f09ce14240b1853504fe005c4dd84551c421f3c3ac80d9017613043508e69137d02ee13f80170122023c0b38123004a267c273850f034226ec22a8e210f9e05cc28684ff02ba058c43183b907860a0c5588437136a032c1d18a9905ae02ec21241a18122048c012899f0c2a187c73589be81b302444dd808f1c421f543fc827f002e048c012899f089226e428a84230fbe036412880dd0c2a304c4df414588020bfa064c413185102460d080c9012226fc3498313028a023c0d189b701ae06d40db894f00fe2bf20dbc48b01de386a0dac2fb011d068e2118091062618dc06484dd02be26fc349808f09aa051419885c515fa253c30881d08343267c1898145011e01fc52740c98626170c0488637019206844da845d07ee0dec66c41a1812226fc18985c30c6e0dec0e1880303a226e44a7837705d503261898091137e1a4c064808e828b048c0a283130c6e02444df808f08461f3403d894f09ba07440afc37b0a9d053626e8548828b023c03a8422825f17c41b3409187ae023c0b381230122253c086800c8123048c60689b7011e0cbc0b3809109fa13fc29189b5089a04bc2a1875f04e904be0978341156902460a280170de202442558546828b023c0a2833b133d051660689b708b2023c21180ff0e4a1fdc47380d90196185460940ff8f922cbc4a040eb80c60232047c313124203fc4dd814d137e0f5c04789b5043e03ac4db8285129e033409182f3133e108c196807f028a37ac3db41458d42056c28781130d7e057c19a814504d62eb2075c12301d606844cf869700fe023c4da85f9043e0c743248bf30ffe13443c980d71a4a110c077894e834305344df807f011e26d46e986a11242056c10f80ff1376218c26f850702263a3c1dc80d707b20f1415d40eb829a18cc4df408f924203fc4dd85230792253c0d0808f133e287c091408f924203fc4dd814d137e148c1e4894f0342023c4db840107ae134426f80ea811f023c1eb41a1924203fc4dd85230792253c0d1899f03420db409141a192420f5c07f89bb0a460f240a689bf034226dc4a781a3133e2a343c58ef70245068e49083d701fe26ec29183c9129e05344df81a1136e033426f8d1310c614bc0ad84590c6e108c2e281a317662b4477e8fab00aa2ed43678bb883471a840ad81a31d1e1f0a0d1c45907720f041e1871701e21854202809d1cd610a435f827c8343)))) (q (q (q (ReplayFast.packedGroup 6 0x11a474087450f920d42058c6b50006009408f813b16ee17c41af8739138d02660588003073e0e5404c40b184fe005c2d080510506000c01283b5052a00dc20983f708460eb41af8468815709745bb407384fe01ca04dc2e30cdd0266012829306be28a44e340738b42014429283b50a46106c001807307ae104c00b8025013211b422c89e701ce051204cc69b05ba095c56b4093802e108c20985c5052611b466c8b550d3501ce00b80510846148c20d84ff042212540f7807301260b8c16a811d082600a42e28d5f02b2010a049c5a100a214941da80870506084424a81ef086609d2039c0170b42014429283b50a46106c00181ef0136024c04c81e3155e04c4072841300e5026e00b82e308261a6c2368292813316840288525076a148c27f828303de024c0f18157032a021408e82dd0a4a168402882830a46024c0f18157032a3da400b841b082600ca049c5a100a20a0c0c985a100a20a0c0f7802902b2024c04283b5006e3672049c19105c2065a001c00304ba097c12b8b5b06b1022e086830880f7104c1fb8c2e806f0b8c1708a2a8007000c05e825f16ed000e001825d0175000e00186c309fa00dc1bd8540806f000c1cf85a1006e1b0c1b880170b4207bc0cc800307820e7c362850b03be10f45aa807384be1a6c01ec46d08b2279a01bc6c306e2005c0f781990b36097c019c4230b8a357a001c27f0b4201441da803307ee1b0c21180170b8e00dc1bd842308160adc5c28cad00f201cc03d80bd173a000c38e872f024e2f64170813b024a32f201bc6c309fa0b5416e82db0532123410b82d906e20fdc65e40338b4201441da84230d8613f413f80170b8e022c16a82dd05b60a642468217076e0b641b88cbc801700cc12f8b6500160f32019c00b16d210b40058b6916720b3c2c5825b04c22d4c592803504061d346ac8033165200f4779403384b62d4c59c800b16d20b3c2c58261164a00d4101874d1ab2025413782430bba2d9a005c00b16a609640638b65164a0bbc0058b5304ae2ce40198755048a096459280350162024c1338b288067002c5a98257167209645928035018e2d942c387cb04062cb41ab80d505a5002e0638b65047a176c0198b390b0e002c01b876b0ee22acc38a87cb165a121c6c2840b16c217ec60a863f16ce2d8c75482e4806f031c5b28c2d006e00f61a48b5c806f08f40638033005e02ac5b283d7157a2afc60e809901361b3436880fb09e9002e0638b6516be002c2078b60801700cc5af803716722d641ab834b082a1d346ac800a806f00cc59c8b5f007a031c5b285870bb605c415b8201082a18dc3aa8d8f073a11ec69f803682e30bcc088c591041500de5b18b39002e18e45b3826d04de2d1c11a81e7165100ce063825d00662d7c1608036806704440638b6504ba2c942cf85db00a23614596803316162d62088c40b006e2d7c02884e3081600dc5af8051018e2d9412e8b250b3e07bc2ed823d16b20d2c0198025165a0b9c2438b23085615ac0b84037818e2d9412e8b25012a00dc3578d4f0c1a1c6c23d8d59121a0bac60e40c784be031c12d8b52818f2ce42cb8261164a00d404a82cd16b20d5c1a580c702222cb417c820f0436102c3048d850bae2d7c15c8246841f1c7438d8ab31ab2083c10142f98cae0cdc6c282f2859b2ce42cb82fb08ea0be4166865916d50b3659c8b630b020984592823d0c12102c10d8ae10e3608d46ac85b904d60b3217dc5df16ce0ce400b8261164a02541eb8f8f0ede091410d846516c10be632b8b3904c22c9404a823d0b2e0b943048b67081627f410d42f396c22d8c5af83d3061d0bbe2088b6085cb16b4177837905c90bbe5a98b590696048a175c34b16b10b965b48b61085a194c00b826916a6098412f8b251672025401a858b059e0484253875508ca091410d42cd96522d4c2108b668577018c04442a782460a9c41e424183ea07cc3be802504820a9e1a48347192909060fa81f30efa20f40124213873e0fc20f6c4dd09ae0ed20bcc4230862009c2138d6516ee09fc00b8ea102f219e419385c508260dec291869f03da16b437741ed83da32ec1908183054d009e218855f017e084c13f856b004e0aec1bd8ea10eea044c2c48e6b026e090215dc27f0abe084c0bc80168537171c2358cd882f3108c2188ea1163a19e419385c519ca2c8466085b10b5e05e422d429783c600b2145c2d700610a1616b802c85070b0c26d83b483db2f2c5eb82cd18d9021604281ec850312f40bd807c84f706741bd427580520f0c0ac804300f909ce21983f307860b2a07ec7270ff203f41e7864884e309fc00b8465005908fe16c83410a5232c207fc4dd01fd08b6003802481cb03940a2421f873e1d9a0f6c081005107ae06a802483b71a840b184c11d1e1f0c0a840ef81de05120eac549005a11ac26e41c382ae0b0c43d829b010a075209fc4790a0a142409f80288367078c043405d82b201720c2c677158904be1e0807c81870a2c03480f080b712b425e83f0809b051406b8eb880630c4c31b804d00aa00c46b185548063013402a863700b63dac6ee85e30061016e0268055081617c431b81fb0192016c60f8d63186e097c12d80c317d62fe401b858d0bba02541cc87e70485032631b83f680b70fb419f8322809b01fc61740318aaa00c431b802d05023cc421e804d01ad) (ReplayFast.packedGroup 6 0x7cc125825b04b2003c68280e916b60a32007c00f04fe005c1eb846b035600fa007c27f002e0f5c23581ab0032108c14684630a460f24007827901aa1d04012401984fe005c1eb826b003211ac0d58027004a011e1af8462807f11ac045828c804f09ac13f801707ae006423581ab08da116413281f1008a000c6b880270abe15a42d985bd044616ec02381d905760fac1ac850b1d1e02a40aa82cb0519009e132826b04fe005c1eb801908d606ac2368459008a000c013803f0ee6011e03e84ab0586137452283710766038c521403f88d607c41e1812b03b2072c1d0828c804f0d4c0f8806305760fac1f28fa503b2056c1838e8f06b10066132826b03e2011413f801707ae012c130801915ea018c07582c307da0f9454d804f004a0da41a98d711c1204e40ec83590a0e009c7d2803f021d009e57a827f0b7608840fe818b020e011c55a80ce8033012c130826504fe005c00c8025009e164c2d98f5f04fe005c132804b04c20064012804f04d6011401385ce809f2a6c1a48c9d193618e464f402783e2088c2dd8221016212b40f682c3030e144c11f4019800a012c1308265008a0d4c0278019074202e42bf806b14920a7c013406b84ca0d4c1b4804b04c207c4022827f042a004c0a3847500da01ac335869b098207b4209401984d6012c002804f035609946b8836904c207c402283d7014e00646b48473089202c40cc85ef013d0066135804b000a013c0d58265008a09fc00b83d70abe3e3400c8139044a028c3b480d2809f07941eb404b84ca01141eb8003005e013c075804a809f09ac0018265005e16640f8804507ae013c20d8417069e012c03183eb07ca04fc05d85010a06132c54a40bb8576018c0f880bb044a051c0ad8d88817716ec0c5802c815307c409f836903b20864054852702aa07f2027c00304ca00bc027804b8096108a027c04500060994017859904d606ac0f8827f002e0f5c0318f311d2a089415680a302ba16646b4847306d235c40ec8f54809709ac13f801701860f5a022c27f002e0f5c001804b008a013c1358265005e031c00280bb0845031e23583a303560a32061c005017707ec2e28bb301ea2e5a027c04504fe005c1eb8423009e063c1d1404f80060f5c13f80bb08461704027804500960e54061800500f20e9c5aa8bc708a600bc18a80d502ba00ea061c27f002e11ac14683e3035610f413380bd948e00ba05dc27f002e0f5c0018423008a1ee4235846508da0e8c14680d700fa13744ef40b7809602f40f680c2816316cc097409b86c210c202bc05704d20d2404d40ab86b20092051c44f0412341c21a409f80963e3404f80a28137146c59b8231189101461bb836a806f10d4227819f041100a614384708007359404d80310006356c014809b006e095c2d0805102fe112405580b70276055c0ca82d5054d02ae0018d5b0052026c211803704be097409d85a100a205fc0f78c7d031206cc13f80170b8a0eb418b81c319b2338c20889a4813704cc01bc2570006356c01485a100a205fc24a8037051e111404d80930a75026e147813b042e19c4224809b052a0f9445b853a8137048c3ca8099884611a40688e811b061d1421a87c90de229c400b4093800e0572039c47108d213343b685a480cf35c401240298006356c0fb83d70846019c16b810d006e111413f801706f600a4420815d0871019e211812500a2081c12f8133181630cc17181a2808719545e3403785ba2be2014c0750662171426a802909460262014c075066217140338a76800700dc1cf827f002e00a40018025072a108c09285c506be00ee4e38ac3007500de2d08051076a00dc0f685230052108c001802502da0d7c21c403787ae00a4001802504ae108c16b812502960b5457d402984ba00a401b83ed010e010c03985a100a20a0c108849503de024c19b842916b6100c2028085023a055415182f1028e06742da837d0cb9026611d87650d61024e0148037010e0e7c021800304be024a03dc3db09260f8201bc0730b4201441da848d0ce20a0c01b813b008600a40388003004a084424a83950846172404c809b0156108c2e4827f00f502ae2e484d100e2062c1dc83dd1bee34dc3e9880d0b4a1ab41968470813713443478af10d560724402880d101e244c69b87a107ba169425084710c9e256a04cc4230b4201442e484d10506084424a808d10161a3c355880f0f421e441494043805201c403985a100a2000c012827f0252005c2118043076a023423585c7091a281c1c786710d1e13441df835f0411010e2118129005201cc2d080510506000c108849503de0e7c184854107ca0fb41e482810312062c0c0809900860c6413e80aa813309fc00b80250d460c142da8519070e073c3468a9b064a118a021c21103de010c176866b04fa051c2018511085202e408d40438cca0b74533402980e6168402882830006026409480b1008602ec097807d078612ec01481ef013609f40a38403092100a60f78433059600a412f8d508177108c2d0805105060ed403c8295018d010e13f83f70b42014414180bb10f609fc1088495073e0c24021854b02aa05f415a40bb84fe084424a813b017608e2058c25d016102ee0ba80428163026421181290b4201441418003004a02c443d80bb076a01e4063c03700160cb406840bb873e0c241af89c70f2a)) (q (ReplayFast.packedGroup 6 0x5a00ec06d01d616443288b17153e0072020c3d700720c4c03680eb0032109c2c7834f003a0224020845307560bda03dc01d011101b61eb83ef01e60e4a022c2b301ea031c26e804500bb164c0ba403180620f5a01cc5ed003d00d6189803907ae00d4235805d04de051202ec03503d600e401f83d708d600f4291853b0a8100fe1eb846b0a6603a404b81a10c6607d403380ab007a1424286809d0a82137401f86e500ba047416583a3084901ae0f185308063078c018403983d6000401c833300d900e61eb803508d607ac22c82a510ea102c23680390a4615040a68069012e06d411681290ae2042a01ac03504c20964035859300db008c5bc80aa80d7029c01a809504ba01b4218806b04b2098405f807b018232d463084230466089c0028fa7190d03063678cb718ca108c1198227000a3e9c645407b962e01ea053c095006a0974036843104b2098466d8c6719421a6c16f8bd51e921f2a04ac03504b2048a03dc1f504220f5c16f8d3f00d20acc292828f0896135c0748097021a05541248efc80db0adc0368c51059e0af465b8111194501b615b82c70182044411b403582e217c42e0801f0c921fdc3e48035056e19e435682c701823cfc11b403587ae025414b8171003e096c01a84bf069e163c2188387012e040c29183d702aa053426e810d00da11f409d838880db057c0a3847700da01ec1c6805d014d025600f817104b600d40748386806b102c5cd8c67194232e410d8095006a0b1c107417581f600020b8c427000607ac017416d89ba0fc20b4c3bd08e1007631b801c804f18dc30d400f8c6e003a012c0270049011e31b804680a30d14028415f8c6e09ea0aec63702bd055631b8f5e815f009431b80ae829f18dc23140ad8c6e02b2010c0210049052e204802482830d140a7413f96ea0092015c637005504e631b829082630d14154412b87160092094c30b0049049e1a282928243214c012411d8272009208dcf390049046633a80248027004c012401180220092087c6370a55042e1588024821318dc10641078c6e144a082ce090049040e2c4802481f718dc6b140f98c6e361a07bc637037d03d631b854a81e718dc27440f194aa0092075c6371f0903a62ab802481cf18dc6ee40e38e1a009206ace4b0049034e31b8bc681a31df401240cf86ea0092063c6370add030e31b8d5c817b18dc74a40bb8c6e391205bc6370bd102ce31b8b54816318dc2f040a99eda0092053c1d90049029631b8d94814736c401240a1948a009204fc1f9004902760d48024812f1b0c012408b834e009203dc35b004901b6150802480d70a6401240698c6e0dea031c2d7062a0cd42118e6f0b8a20d403989e713ea36e44d540618482095202fc209086a30d4234401d803a09ec405404b944e0092022c42706520fca00fc0030211006627c85050849005e0a08452801f16bc2e74007901603ca000c00100960f5c13f8019001e099c030804d06120e7c0018017072a108c022845908c62794034802f013a017c0b58063003e0d8c1af863b086200941d48007061a27ac1b789a680d3012c1eb827f001e0004030804d008a118c291854106120d8c1af8431004a001c1c340638b82147418a8184808b108c02583d704fe011400c800f04ce000403083a10a46150418484dd000614bc031802f069e01a41f68105030206240bd847d04f607fc17840698096000c00782670846018c017834f0002148c1eb827f003201842a083a106120e7c26e852f0f720f8c2b7854b0d0a0e1c13d830b0dde15dc2838113037a043445b83f480c70004025852307ae09fc00c800f00c2150402683a10612000c297801704c2027402f816b07c615bc2b0837b04f61bbc28380b680bf017c1fc81cd01e1018600b80cb072a108c235889f0e4a01e42e38df700f5012e000800f04ce0114001804b02fe0ec42cc859d051e00bc08182168097000400782670032011413f83d70006012c26e852f002e108c14680610f72017c0448edd005e224c1478521041a073405280f080c31374297859315be11cc14785210b9e16bc6998069037a03c404e80a5041a00ba025c00f04ce011413f83d70006039c06b843d1f1a02f2000c27f002e0f5c000846b08ca1164236803993be0a944f3400182660002013c55703c500060078267003209fc0018b13162a319c6468cdd19960a9c6508cf10ed62acc3c280010142336465c811919be048401c803518522f541448b9a801f0f5c007802700960a5a02ccc67191a08ac66c4027801e09fc00b83d700c60f5c022802700c200b402c80890216060423e818680b3000c1eb8019001e009c13f8059005a005c21182d703120204032c5c70375018603081570111016629a859307da3da47af839308e6055c6994027803209e40258027001e006402283d703e6092c14b80b304c60a7429e81b88097003c13f801700c60f5a013c00f003209fc1eb8003004e098412d8065000a1ee407b8adb0096016404b80951711019600b806388d6116423681ab13cd009e00c827f002e000c0b58422801f003c00c804504fe005c1eb800304f2035412d8259004a108c01383b7000a012c11480f880972ea407a8b92804f094c29787b91986335462f8539161a334c1a38169195200b42a2810b031201941818340801f006413c827f002e0f5c23581ab008a) (ReplayFast.packedGroup 6 0x10e0028042806700cc189408f811e0c4a03fc07f062502fe06c8312817b057418940af815e0c4a05dc005068502b6056831280570c4c002802a8173093c18940b7800a277a059c00509020c4a058c6170625029e0b28312814b09441894099821e0c4a04ac8490625024e45a8312811b0c4c00281088117341c1894089820e0c4a040c0fb062501ee189800501f101e645d831280ef1904189407588fe0c4a039c00501ce0c4a037c313000a034a036ca69062501a644c831280cb1d0418940639f520c4a030c313000a030a02ec005017a0c4a02cc00501760c4a02bc6450625014e18980050161013e5428312809b0c4c0028f8880933b0418940478b8a0c4a022c5f90625010600289dc807f0014493403d88ba0c4a01cc461062500d623683128063190c189402f800a113a013c6470625008e3248312804300144f1401f800a255200ec0051349004e002831300260a3400e810d181a0c4c0028465003a249c009810d089e11ac14680d713c60b140db89a4803b0c4c002846508da277c00981cd12aa00744f18313000a0d34227401d862600142358465051a00142278633012206ac47b89a480330c74444401386260014232846d13be0754002844f06be033a007c0b50861001e1578446800b001c00f8021001e006400286030302062422985230896001c009842706660bda009c00f0042180c00281810312114c00c852308960e8417b40058032008400784df0626001c002830f025e004c00e8001074609a4017826d004e108c02b811c80330c4c1eb8019031e108a00cc01906260f5c2358021001e137c68986030302062422982c908fa10c41748669004600042ce877500d1008e00c8021001e180c0c4818106260f5c23582c90862001c213876707010066003801e801f00640078021803204cc01840198626008415980190006001c0008269005e108c13680210626001417a81cd0a8a00d40268023025e1ee402b803f004d008e00c802106260bd421181cd006a0e8c2a28003000e0004134802f069e0ccc13781510a6a01ec1eb40198042001c21380c50566001c21380c5115e0084002852305ea0734212850d084600d400c805b004612ec377826f038d00d61eb8393031d008e0038427070e0086003801f000e00141eb80210626000451a8427115e0ccc12d814b0846018414d833d007a33741af810e804300141eb831304da108c14d8059009a0cf401e401d800a07a2009c0050229001e130825900420c4c003800100462de470180390155001e1eb8021000e09bc189825d017e09b4211804100260074010800709be180c12e800500fa084c0b6818903020e8417b84528027097401080070a460f2401a826f04da108c020860309be151c189825904c212f425d84af0b6e17f4009818903020f94229831100462de433881390156005c04c836a802702e405f800500ae0c3c1d080128083180c18983d702b20104037818f0785010600283d7031202042358064806b09bc0108523000e137c2a3831304b202fc68e83c7006a0474034403580420f5c0a28d1d078e02fc046831307ae051423581e50091001e01083130a5e02fc1eb8035001e010468e8145095212f425d84af08d6001c0b080d5009201dc41c40418082008400780350626096413080b9017e00e406a80d104c501060108041001f0c4c291800f07ad010601082f5006a0c4c291852f04ba00141eb815104da108c02081a50f72015c0c78545029e005c045812f016d010601083130a4614bc05f800507ae02241c9854109ba08bc3728068807300141eb8047009d00d6135831304c20974002826f084604040b540218626098412e80bf000a0f5c2118021007a0acc096826d00b100861eb840101da013400ec46b011a3b8a00cc00502da0aca002c00500320f5c14583130a4603242a0400586260f5c00c800501d601a41c180c906820c2426e810d02c6076c2d883e3014a008c5bc87c3038d0066189802100320f5c2118005062a170406482c3003a060c01a8795043e00ec561839514e20fcc40680d70412053c06680fc806b001400e818300320f5c21185c108e20acc039846d17aa0cd401c8e130861007600c801d07ad008600c83d7000a062400ec60308e211b401640198032180c159803106be03c200cc019039a00140c48183031a0f5c06480c705660d8c1af84310242007403180e5017e08141d18052803b031c01080e3097603da00dc22d0861006600283d703c606346898069002f0d8c0498430801f04340ea400b8872003448b400588460f5c1898017003211c4236800f000a002c14b8157006a170403c82c30136065409d811f138e05a426186cf049d006600b831307ae0064235804d029d0066005852309be151c007831307ae00142118079008a002c26f800f006a0c4c00b80050846026c1eb8079093e0174139400b801e0f5c2118017087201d4092800a802f0d7c01a400f862603241eb8313001e00e420583ef07da344c01880ef007a319c4238ccf0b1a18ba007c31301920c4c01c806d01d60fb41f3801700360064213858f003a114c0078176803b052415980b3003a3a8200dc3ed002e0c4c01c80350172098400d8149056602cc0bc801d8a46121200dc01b010a04c408b8430802f0f5c01c831300da010412c80bf04c20224011801d093a))) (q (q (ReplayFast.packedGroup 6 0x10d400982090ec2046a009c471077212ec1b58021000a10d40b787610f9e05cc0098e8280230024234836b002200540158029003d0056010846900120dac008800d077214b406b803d055600b40eb843905b22c0438240118042147c022869707720dac0a9852d0022082406b84d10556012403a8439138e1484013801c802300841b58005086a1ec40cd8141002d0026010846906d6054c00d851f001200ac10483fd004a137c01480cd00220dcc0a086bb14f21d0c21781b08023001421a8097002e00440cd809d002900a60eb802c802b00841fe869702a6127c12687b1093206c40428493100a1f3c30a807d0002170400a86aa804b00241b5801b003f0084002843508d210e4015800d05b200a404b8045196a017426a82090a3e1a5c0a9852d002e07ac01284ff02161b2c1168cb7029a007c02c4029801a0dcc73f81430135009601083fd012e005c0f584ff0336042c1168add0f8a053200bc09703d602aa004c02106d6006c28f8045001a001421a84690a66127c012847309ae148400b828f03ae10e416c85ab05fa025c3a2881d0052066c2798511011a1b4c0048407196a19c4218803d122a04d408c83a501b6074c2214029800a10d452d80cb1511005e00d802500421484138810d002e009e3388679091a10c2012c0210036147c23489c7158601d400b8697004a01c40438a750871009607f8115072a0f5200fc02107fa147c02284d105560eec2d18395122a19c400ec6ab100a201c3df865f09d61b4a00bc385002d006e01084710a2e11a40278422800b1b5429d80210036011436a80050872000c26f801d039a0144401813c803b1b5405e401b800a10e400584df0daa14ec0f580670a8d0056010851f0ce20092004c021008a147c33c86d2800b00840048167000a0b5c23881e10072133c76f87cf02e6005400d801d01461af404a81b7041100760108009000a059c16b81e108e200e42678edf0f9e1d640b9801b0846145c36a84690d32029c35b86d70066017a00dc0210196037c0498208802b008400284710072133c76f87d31bee0ee43e78173017e082406b84230b920f7a002c0210daa005404c8045000a0d744e34019824a108a00ac0150012059c00c8c050219006600a86d501c214ec1c840158c2a008434986d50a76011405d880315850026005802d0042077401e802b09ba0384004400b80060082004c54909f60bfa001c00d0266000c0228cbf00de108c0238cbc8007020c238800b06be002c35d800900720034099851f008a14fc3e787d112261d6432f840d1c021b4c33881af0136271c21a8e81000611a40f086a118661aa402a8052801700e40068133197201140998039001a002c28f84cd0a7e1f3c3ac87d10cbe1f4c3e4801907fe0ebc00a8435013e00a400d40158a3e00e429f87d30f921f4432f87cf0eb21334022801480330ffc1d781331816005421a809f0709005635b80b11526160a005c419001300e428f80450a7e1f4432f800b002a002436986b50255002601c800d02662ad433c84310ce200540058039001a04cc561800900060a12004c3ff075e147c01c853f0fa61f243e8865f0f9e1d6426680dd00960414051843505b201e40588bb10e42002200ac00b0a3e00e429f87d10cbe003402286bb06c20d7c369867108622b0c001843900061f4c3e484cd002a11a40348422802b005421a80a50845000e68b813b0006114a005c3d700160daa009c6150141003600f801d001a004c218800f005e011400c8013001e00bc022809b0862003421185c1026e14ec0da867900c6185440687f90061004e007800d003e009c1c18013122a164c0408000804f00bc00e801f00261a6c01c880308e1006667382cf05a231d41e58bda80270adc00e802f008a147c00685c1003e0c544e38ac30076131c35688070f66197c24180190da60d9435c878715661ddc20a8e3f18e60b54657400d804e00741eb800308460034009804500023184669826d0456321a013c01d001e007c211802708f600bc0228ac3008e3382019c6150355009e00e800f003e271c48a81330065007601a861500020f5c03f801d0be2007c006800b0026147c0138022806b00d42cc804d000100d600e801f07ae003400581dd00ae147c013c7fd0f420096561853f122a11c2010c00d07ad007e338801d862a005c1eb40198d760d7c01780450cf9005e211800d008e1ab402281dd1ba2008a007c00b07ad0036017800b88460cb4023800b0032004c0068c310f1a1e3c3e487f900da008c33886790cee0114218874b0081002e03f80130016003c0478422801f0cbc36786ad10221e4c006837e801700fc009835f008a008c3fa8759001624b4512891f06c6003a005c35f012e04ac086800a801b00340168423008e005c29d8cd8801b003400e834106420d7c05a401d8846009400c8cc7003a01bc013401d808e007c58f806506da008404f801c804f011466d40258a76005c016400d8846011c65c8cb30a76010c1af8017196a003409f8045003d006600c80350846020c0238f7d0faa1fe43e987c9099a02e401386b10c2a1a3c34980890165006600c80b7015a0a1414b8127015d006600c80c113e9006605b802513ea006404589ab13ce02a4035402583d603a4012853081830c94211405f80be0c4a01bcc570625001600280370625) (ReplayFast.packedGroup 4 0x108c3388125160a2aea005c007051e00840028435000e147c02280091cae0dac0da89c7158611bc03a8abb07f60712003c0210016004c21c800708e201d413b89c6800f0084009800b0012001421a853703c20b5c0038c130c2a312c00840078042032c06f80070411004e01080450016004c23882ab006d004e010800b0012001421a849f002601d44e380151ba600840048005086a08246f58076802b003435081c10b7a3de2009c0210012056c0058005086a1a8469a8075138d002e0108005086a002435080450016137400a801302b6075c45b8d3503ba2b0c10e8b0e8027008400a8005086a002c26e8045001a002435080910056006400940158042001421a8045001a002425e80d7005600543508311084604940238cb519723eb465940158042035c104802b0772002c022879503ae22940b9807f0fea008a008cc0d04110026010801b002201d44e384d70a421524008801b001211a40e681d1009210e2008c005086a00246068021001a011400d8005086a0024015801105b2005425d8cb5197232c437086e5025600041a4816d192e179403940158042001421a802b001a011400d8cb500f6018465b8599122a2b0a009c533196a2c0c03084c10b32163c02d4011801a006c004849f035900260088471001212ec1b58469000a)) (q (ReplayFast.packedGroup 2 0x1c0048005086a00043198209001a0ff400582bf06d60a3c008400b8042000430a8005086a18cc1048077000e005c27f814c800300840028435000e002472b81b506d6002c10483fd00020046010851f008a271c561846f157500060108e6b0226143c27e81b5008a000428f800d0a66135c48a808d1b3e) (ReplayFast.packedGroup 0 0x3c01080030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26346 : (runProg 6 (evenMask 217) (s26346,get4 s26346 0) p26346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R Z5207 u84 84),Z907,Z907⟩,⟨(R u109 Z1918 109),(R Z7351 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2770⟩,⟨⟨Z176,(R (R Z4188 u14 14) u78 78),Z176,Z176⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5668,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2177,(R Z7541 u95 95),Z2177,Z2177⟩,Z2982⟩,⟨⟨Z380,Z4859,Z380,Z380⟩,⟨Z1388,(R Z6545 u104 104),Z1388,Z1388⟩,(R u109 Z2320 109),(R Z3315 u124 124)⟩,⟨⟨Z602,(R (R (R Z5095 u14 14) u22 22) u78 78),Z602,Z602⟩,⟨(R u88 Z1668 88),Z6874,(R u88 Z1668 88),(R u88 Z1668 88)⟩,(R u49 Z2526 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z980 87),Z5293,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1989,(R (R Z7383 u16 16) u104 104),Z1989,Z1989⟩,(R Z2809 u23 23)⟩,⟨⟨(R u65 Z226 65),Z4480,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z5754,Z1287,Z1287⟩,⟨(R u43 Z2223 43),(R (R Z7622 u64 64) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z463,(R (R Z4910 u14 14) u78 78),Z463,Z463⟩,⟨(R u60 Z1422 60),(R Z6710 u64 64),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2356 109),Z3385⟩,⟨⟨(R u45 Z634 45),(R (R Z5128 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1769,(R (R Z7062 u16 16) u104 104),Z1769,Z1769⟩,(R u113 Z2558 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4076,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5378 u84 84),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2046 u104 104),(R Z7405 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z294 u78 78),Z4741,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1314 30),(R Z6006 u104 104),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2241 107),(R Z7768 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z507 u78 78),Z4992,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6790,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R (R Z2460 u16 16) u64 64),Z3460⟩,⟨⟨(R Z773 u95 95),(R (R Z5148 u14 14) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1818 107),(R Z7178 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4145 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),Z5593,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2063,(R Z7475 u104 104),Z2063,Z2063⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z336 87),(R Z4787 u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1347,(R (R Z6264 u16 16) u95 95),Z1347,Z1347⟩,⟨(R u107 Z2277 107),Z7844,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3238⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z6842 u104 104),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R Z826 u78 78),(R (R Z5168 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R Z7296 u16 16),Z1863,Z1863⟩,(R u113 Z2712 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z928,Z5251,Z928,Z928⟩,⟨Z1939,(R Z7360 u16 16),Z1939,Z1939⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z188 u84 84),(R Z4292 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1247 88),Z5698,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2202,(R Z7554 u104 104),Z2202,Z2202⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u88 Z393 88),Z4868,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1407 u95 95),(R Z6568 u64 64),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u109 Z2324 109),Z3320⟩,⟨⟨Z608,(R (R (R Z5101 u14 14) u22 22) u78 78),Z608,Z608⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z6895 u104 104),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u49 Z2530 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z5309,Z992,Z992⟩,⟨(R Z1993 u104 104),(R (R (R Z7387 u16 16) u64 64) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u87 Z2823 87)⟩,⟨⟨Z244,Z4539,Z244,Z244⟩,⟨Z1296,Z5764,Z1296,Z1296⟩,⟨(R u107 Z2228 107),(R Z7718 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z482 u14 14),(R (R Z4915 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u60 Z1429 60),Z6738,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 (R u43 Z2393 43) 45),Z3397⟩,⟨⟨(R u109 Z663 109),(R (R Z5132 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,(R Z7089 u104 104),Z1774,Z1774⟩,(R u49 Z2587 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4124 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1070 87),(R Z5443 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2051,Z7418,Z2051,Z2051⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R Z4755 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1319 30),(R Z6108 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2246 43),(R (R Z7806 u95 95) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3153 u126 126)⟩,⟨⟨Z512,(R (R (R Z5058 u14 14) u22 22) u78 78),Z512,Z512⟩,⟨(R u30 Z1468 30),(R Z6798 u95 95),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R Z2483 u104 104),Z3465⟩,⟨⟨Z808,(R (R Z5152 u14 14) u78 78),Z808,Z808⟩,⟨Z1833,(R Z7196 u104 104),Z1833,Z1833⟩,(R u60 Z2648 60),Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4150 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5626,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2067,Z7479,Z2067,Z2067⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z343 87),Z4832,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1354 u94 94),(R Z6276 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2306 45),(R Z7852 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3260 u95 95)⟩,⟨⟨Z568,(R (R (R Z5078 u14 14) u78 78) u84 84),Z568,Z568⟩,⟨Z1575,Z6846,Z1575,Z1575⟩,(R u113 Z2511 113),Z3519⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5174 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R Z7305 u16 16),Z1877,Z1877⟩,(R u113 Z2719 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z5258,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1959,(R (R Z7372 u16 16) u95 95),Z1959,Z1959⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z193 u84 84),Z4434,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1276,Z5721,Z1276,Z1276⟩,⟨Z2206,Z7558,Z2206,Z2206⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u1 Z414 1),Z4879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u95 95),(R Z6666 u104 104),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u109 Z2328 109),Z3325⟩,⟨⟨Z613,(R (R Z5118 u14 14) u78 78),Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6940 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2550 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3980 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5353 u84 84),Z999,Z999⟩,⟨Z2017,(R Z7393 u16 16),Z2017,Z2017⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4592,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1304,Z5792,Z1304,Z1304⟩,⟨(R u107 Z2233 107),(R (R Z7742 u95 95) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z488,(R Z4939 u84 84),Z488,Z488⟩,⟨(R u60 Z1433 60),(R (R Z6773 u16 16) u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 (R u107 Z2419 107) 109),Z3417⟩,⟨⟨(R Z746 u16 16),(R (R Z5138 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R Z7136 u64 64),Z1779,Z1779⟩,(R u113 Z2604 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),(R Z5460 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2055,(R Z7447 u104 104),Z2055,Z2055⟩,Z2871⟩,⟨⟨(R Z325 u23 23),(R (R Z4759 u14 14) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u30 Z1326 30),(R Z6146 u104 104),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7831 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨(R u43 Z530 43),(R (R Z5063 u14 14) u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,(R Z6805 u64 64),Z1510,Z1510⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨Z812,(R (R Z5158 u14 14) u78 78),Z812,Z812⟩,⟨Z1841,(R Z7251 u104 104),Z1841,Z1841⟩,(R (R Z2678 u84 84) u124 124),Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4156 u14 14) u78 78),Z141,Z141⟩,⟨(R u87 Z1186 87),Z5642,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7483,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2946⟩,⟨⟨Z348,Z4845,Z348,Z348⟩,⟨Z1360,(R (R Z6292 u16 16) u64 64),Z1360,Z1360⟩,(R u45 Z2310 45),Z3298⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5084 u14 14) u78 78) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,(R Z6859 u95 95),Z1582,Z1582⟩,(R u113 Z2515 113),Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5182 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1884 u104 104),(R Z7321 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2734,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u23 23),Z5269,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1979,(R (R (R Z7376 u16 16) u64 64) u95 95),Z1979,Z1979⟩,Z2790⟩,⟨⟨(R u1 Z211 1),Z4445,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1281,Z5737,Z1281,Z1281⟩,⟨(R u43 Z2216 43),(R (R Z7611 u64 64) u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,Z6680,Z1418,Z1418⟩,(R u62 (R u45 Z2332 45) 62),Z3339⟩,⟨⟨Z617,(R (R Z5122 u14 14) u78 78),Z617,Z617⟩,⟨Z1754,(R Z7024 u104 104),Z1754,Z1754⟩,(R u113 Z2554 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4050 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,(R Z5369 u84 84),Z1009,Z1009⟩,⟨Z2022,(R (R Z7397 u16 16) u64 64),Z2022,Z2022⟩,Z2841⟩,⟨⟨Z283,Z4628,Z283,Z283⟩,⟨(R u30 Z1308 30),Z5957,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2237 107),(R (R Z7758 u64 64) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z500,(R Z4960 u22 22),Z500,Z500⟩,⟨Z1451,Z6783,Z1451,Z1451⟩,(R Z2456 u64 64),Z3434⟩,⟨⟨Z751,(R (R Z5142 u14 14) u78 78),Z751,Z751⟩,⟨Z1784,(R Z7161 u104 104),Z1784,Z1784⟩,(R u113 Z2614 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4141 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),(R Z5494 u22 22),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2059,(R Z7452 u64 64),Z2059,Z2059⟩,(R u88 Z2881 88)⟩,⟨⟨(R u87 Z332 87),(R (R Z4763 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1337,(R Z6240 u16 16),Z1337,Z1337⟩,⟨(R u107 Z2270 107),(R (R Z7836 u64 64) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5067 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1516 u94 94) u95 95),Z6829,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u49 Z2496 49),Z3498⟩,⟨⟨Z822,(R (R Z5164 u14 14) u78 78),Z822,Z822⟩,⟨Z1858,(R Z7286 u64 64),Z1858,Z1858⟩,(R u49 Z2682 49),Z3763⟩⟩,⟨⟨⟨Z160,(R (R Z4166 u14 14) u78 78),Z160,Z160⟩,⟨(R (R u87 Z1200 87) u95 95),Z5659,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7496,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z366,Z4853,Z366,Z366⟩,⟨Z1371,(R Z6400 u64 64),Z1371,Z1371⟩,(R u109 Z2314 109),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z594,(R (R (R Z5091 u14 14) u22 22) u78 78),Z594,Z594⟩,⟨Z1591,(R Z6870 u104 104),Z1591,Z1591⟩,(R u113 Z2520 113),Z3559⟩,⟨⟨Z898,(R Z5196 u84 84),Z898,Z898⟩,⟨(R Z1889 u104 104),(R (R Z7331 u16 16) u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u62 Z2748 62),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u22 22),(R Z5211 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1924 109),(R (R Z7352 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2772⟩,⟨⟨Z178,(R Z4268 u84 84),Z178,Z178⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5671,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2178,(R Z7542 u95 95),Z2178,Z2178⟩,Z2992⟩,⟨⟨Z381,Z4860,Z381,Z381⟩,⟨Z1389,(R Z6546 u104 104),Z1389,Z1389⟩,(R u109 Z2321 109),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z603,(R (R (R Z5096 u14 14) u22 22) u78 78),Z603,Z603⟩,⟨(R u88 Z1669 88),Z6875,(R u88 Z1669 88),(R u88 Z1669 88)⟩,(R u49 Z2527 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z981 87),Z5297,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1990 u104 104),(R (R Z7384 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R Z2813 u23 23)⟩,⟨⟨(R u65 Z227 65),Z4492,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1290,Z5755,Z1290,Z1290⟩,⟨(R u43 Z2224 43),(R Z7691 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z474,(R (R Z4911 u14 14) u78 78),Z474,Z474⟩,⟨(R u60 Z1423 60),(R Z6712 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2357 109),Z3392⟩,⟨⟨(R u109 Z657 109),(R (R Z5129 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z7063 u16 16),Z1770,Z1770⟩,Z2575,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5398 u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2047 u104 104),Z7406,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z4751 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1316,(R Z6008 u104 104),Z1316,Z1316⟩,⟨(R u43 Z2243 43),(R (R Z7803 u95 95) u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z508 u78 78),Z5012,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6792 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,Z2477,Z3462⟩,⟨⟨(R Z774 u95 95),(R (R Z5149 u14 14) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1819 107),(R (R Z7182 u16 16) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2645 60),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4146 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),Z5617,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2064,(R Z7476 u104 104),Z2064,Z2064⟩,Z2916⟩,⟨⟨(R u87 Z340 87),(R Z4788 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1348,(R (R Z6270 u16 16) u104 104),Z1348,Z1348⟩,⟨(R u45 Z2299 45),(R Z7845 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3239⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6843,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,(R u113 Z2508 113),Z3512⟩,⟨⟨(R Z827 u78 78),(R (R Z5171 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,(R Z7297 u16 16),Z1866,Z1866⟩,(R u113 Z2713 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z929,Z5253,Z929,Z929⟩,⟨Z1943,(R (R Z7361 u16 16) u64 64),Z1943,Z1943⟩,(R Z2782 u126 126)⟩,⟨⟨Z189,(R Z4352 u22 22),Z189,Z189⟩,⟨(R u88 (R Z1253 u84 84) 88),Z5701,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2203,(R Z7555 u104 104),Z2203,Z2203⟩,(R Z2996 u124 124)⟩,⟨⟨(R u88 Z396 88),Z4869,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1408 u95 95),(R (R Z6628 u64 64) u95 95),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u109 Z2325 109),Z3321⟩,⟨⟨Z609,(R (R Z5115 u14 14) u78 78),Z609,Z609⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6898,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2531 49),Z3614⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z993,(R (R Z5317 u22 22) u84 84),Z993,Z993⟩,⟨Z1994,(R Z7388 u16 16),Z1994,Z1994⟩,Z2827⟩,⟨⟨Z247,Z4553,Z247,Z247⟩,⟨Z1299,Z5768,Z1299,Z1299⟩,⟨(R u107 Z2229 107),(R (R Z7722 u64 64) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z483,(R (R Z4917 u14 14) u78 78),Z483,Z483⟩,⟨Z1430,(R Z6742 u104 104),Z1430,Z1430⟩,(R u45 (R u43 Z2394 43) 45),Z3399⟩,⟨⟨(R u109 Z664 109),(R (R Z5133 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,(R Z7101 u104 104),Z1775,Z1775⟩,(R u49 Z2588 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1071 87),(R Z5444 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2052,Z7434,Z2052,Z2052⟩,Z2867⟩,⟨⟨Z300,(R (R Z4756 u14 14) u78 78),Z300,Z300⟩,⟨(R u30 Z1320 30),Z6116,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z7807 u64 64) u95 95) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R u43 Z519 43),(R (R Z5060 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1471 30),(R Z6800 u104 104),(R u30 Z1471 30),(R u30 Z1471 30)⟩,Z2484,Z3467⟩,⟨⟨Z809,(R (R Z5153 u14 14) u78 78),Z809,Z809⟩,⟨Z1837,Z7197,Z1837,Z1837⟩,Z2651,Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4151 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5628,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2068,Z7480,Z2068,Z2068⟩,(R u113 Z2934 113)⟩,⟨⟨Z344,Z4838,Z344,Z344⟩,⟨(R Z1355 u94 94),(R Z6284 u16 16),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2307 45),(R Z3261 u95 95)⟩,⟨⟨Z579,(R (R (R Z5079 u14 14) u78 78) u84 84),Z579,Z579⟩,⟨Z1576,(R Z6847 u64 64),Z1576,Z1576⟩,(R u113 Z2512 113),Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5177 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,(R (R Z7306 u16 16) u64 64),Z1878,Z1878⟩,(R u113 Z2720 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z5263,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1962,(R (R Z7373 u16 16) u95 95),Z1962,Z1962⟩,(R Z2786 u126 126)⟩,⟨⟨(R u1 Z195 1),Z4436,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z5732,Z1278,Z1278⟩,⟨(R u43 Z2212 43),(R Z7560 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u65 Z434 65),Z4885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1412 u95 95),(R (R Z6670 u64 64) u104 104),(R Z1412 u95 95),(R Z1412 u95 95)⟩,Z2329,Z3326⟩,⟨⟨Z614,(R (R Z5119 u14 14) u78 78),Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6953 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2551 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z5356 u84 84),Z1003,Z1003⟩,⟨Z2018,(R (R Z7394 u16 16) u64 64),Z2018,Z2018⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4596,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1305,Z5798,Z1305,Z1305⟩,⟨(R u107 Z2234 107),(R Z7754 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z489,(R Z4940 u84 84),Z489,Z489⟩,⟨Z1440,(R (R Z6778 u16 16) u64 64),Z1440,Z1440⟩,(R u109 (R u107 Z2420 107) 109),Z3418⟩,⟨⟨(R Z747 u16 16),(R (R Z5139 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R Z7158 u104 104),Z1780,Z1780⟩,(R u113 Z2605 113),Z3686⟩⟩,⟨⟨⟨Z87,(R (R Z4137 u14 14) u78 78),Z87,Z87⟩,⟨(R u87 Z1083 87),(R Z5463 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2056,Z7448,Z2056,Z2056⟩,(R u88 Z2873 88)⟩,⟨⟨Z328,(R (R Z4760 u14 14) u78 78),Z328,Z328⟩,⟨Z1327,Z6160,Z1327,Z1327⟩,⟨(R u43 Z2251 43),(R Z7833 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5064 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6808,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u49 Z2491 49),Z3493⟩,⟨⟨Z813,(R (R Z5159 u14 14) u78 78),Z813,Z813⟩,⟨Z1849,Z7255,Z1849,Z1849⟩,(R (R Z2679 u84 84) u124 124),Z3760⟩⟩,⟨⟨⟨Z157,(R (R Z4160 u14 14) u78 78),Z157,Z157⟩,⟨(R u87 Z1187 87),Z5653,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7484,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z353,Z4848,Z353,Z353⟩,⟨Z1361,Z6340,Z1361,Z1361⟩,(R u45 Z2311 45),Z3299⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1584,(R Z6863 u104 104),Z1584,Z1584⟩,(R u113 Z2516 113),Z3553⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5183 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1885 u104 104),(R Z7322 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u62 Z2736 62),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u23 23),Z5273,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1986,(R (R Z7377 u16 16) u104 104),Z1986,Z1986⟩,Z2792⟩,⟨⟨(R u1 Z213 1),Z4448,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,Z5739,Z1283,Z1283⟩,⟨(R u43 Z2219 43),(R Z7618 u104 104),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1419,(R Z6688 u64 64),Z1419,Z1419⟩,(R u45 Z2334 45),Z3372⟩,⟨⟨Z618,(R (R Z5123 u14 14) u78 78),Z618,Z618⟩,⟨Z1755,(R (R Z7026 u64 64) u104 104),Z1755,Z1755⟩,(R u113 Z2555 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4052 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1015 u24 24),(R Z5373 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2041,Z7398,Z2041,Z2041⟩,Z2843⟩,⟨⟨Z286,Z4720,Z286,Z286⟩,⟨Z1309,(R Z5968 u16 16),Z1309,Z1309⟩,⟨(R u107 Z2238 107),Z7761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z501,(R Z4961 u22 22),Z501,Z501⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6785 u95 95),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R Z2457 u16 16),Z3436⟩,⟨⟨Z752,(R (R Z5143 u14 14) u78 78),Z752,Z752⟩,⟨(R u43 Z1789 43),(R Z7172 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4142 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),Z5589,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2060,(R Z7463 u95 95),Z2060,Z2060⟩,(R u88 Z2884 88)⟩,⟨⟨Z333,(R (R Z4764 u14 14) u78 78),Z333,Z333⟩,⟨Z1341,(R Z6244 u16 16),Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R (R Z7839 u64 64) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z5068 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),(R Z6833 u104 104),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2499 49),Z3500⟩,⟨⟨Z823,(R (R Z5165 u14 14) u78 78),Z823,Z823⟩,⟨Z1860,(R Z7289 u64 64),Z1860,Z1860⟩,(R u49 Z2688 49),Z3764⟩⟩,⟨⟨⟨Z161,(R (R Z4168 u14 14) u78 78),Z161,Z161⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5662,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2155,(R Z7525 u104 104),Z2155,Z2155⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4854,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,(R Z6428 u104 104),Z1383,Z1383⟩,(R u109 Z2315 109),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z596,(R (R (R Z5092 u14 14) u22 22) u78 78),Z596,Z596⟩,⟨Z1625,(R Z6871 u104 104),Z1625,Z1625⟩,(R u113 Z2521 113),Z3560⟩,⟨⟨(R Z904 u22 22),(R Z5198 u84 84),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1890,(R Z7343 u16 16),Z1890,Z1890⟩,(R Z2757 u22 22),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5247,Z926,Z926⟩,⟨(R u109 Z1925 109),(R (R Z7354 u16 16) u95 95),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2776⟩,⟨⟨Z182,(R Z4273 u84 84),Z182,Z182⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5688,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2197,(R Z7552 u104 104),Z2197,Z2197⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z384,Z4861,Z384,Z384⟩,⟨Z1390,Z6553,Z1390,Z1390⟩,(R u109 Z2322 109),Z3317⟩,⟨⟨Z605,(R (R (R Z5097 u14 14) u22 22) u78 78),Z605,Z605⟩,⟨Z1670,(R Z6877 u64 64),Z1670,Z1670⟩,(R u49 Z2528 49),Z3598⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),Z5303,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1991 u104 104),(R (R Z7385 u16 16) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2821⟩,⟨⟨(R u65 Z231 65),Z4529,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1292,Z5757,Z1292,Z1292⟩,⟨(R u43 Z2225 43),Z7695,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3047 u124 124)⟩,⟨⟨Z475,(R (R Z4912 u14 14) u78 78),Z475,Z475⟩,⟨(R u60 Z1426 60),Z6721,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2360 109),Z3394⟩,⟨⟨(R u109 Z659 109),(R (R Z5130 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R Z7066 u16 16),Z1771,Z1771⟩,(R u49 Z2576 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1067 u22 22),(R Z5433 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2048,Z7408,Z2048,Z2048⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1317,Z6020,Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R (R Z7804 u95 95) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z510 u78 78),Z5023,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1466,Z6793,Z1466,Z1466⟩,Z2480,Z3463⟩,⟨⟨(R Z775 u95 95),(R (R Z5150 u14 14) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1827 107),(R Z7186 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u60 Z2646 60),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4148 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5619,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2065,(R Z7477 u104 104),Z2065,Z2065⟩,(R u113 Z2921 113)⟩,⟨⟨Z341,(R Z4789 u84 84),Z341,Z341⟩,⟨Z1349,(R (R Z6272 u16 16) u104 104),Z1349,Z1349⟩,⟨(R u45 Z2300 45),(R Z7848 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3242⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z6844,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,(R u113 Z2509 113),Z3515⟩,⟨⟨(R Z829 u78 78),(R (R Z5172 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1867,(R (R Z7299 u16 16) u95 95),Z1867,Z1867⟩,(R u113 Z2714 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),Z5254,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1949,(R (R Z7370 u16 16) u95 95),Z1949,Z1949⟩,Z2783⟩,⟨⟨(R Z190 u84 84),Z4422,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1254,Z5716,Z1254,Z1254⟩,⟨Z2204,(R (R Z7556 u64 64) u104 104),Z2204,Z2204⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z401 u104 104),Z4872,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1409 u95 95),(R Z6654 u104 104),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u109 Z2326 109),Z3322⟩,⟨⟨Z610,(R (R Z5116 u14 14) u78 78),Z610,Z610⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6926 u16 16) u104 104),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2532 49),Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R Z5344 u84 84),Z997,Z997⟩,⟨(R Z1995 u104 104),(R Z7390 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u87 Z2828 87)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4555,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1301,Z5770,Z1301,Z1301⟩,⟨(R u107 Z2230 107),(R Z7726 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z484 u14 14),(R (R Z4920 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1431 60),Z6754,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 (R u43 Z2395 43) 45),Z3412⟩,⟨⟨(R Z665 u78 78),(R (R Z5134 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1776,(R Z7131 u104 104),Z1776,Z1776⟩,(R u113 Z2602 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5454 u22 22),Z1076,Z1076⟩,⟨Z2053,(R Z7438 u104 104),Z2053,Z2053⟩,Z2868⟩,⟨⟨Z309,(R (R Z4757 u14 14) u78 78),Z309,Z309⟩,⟨(R u30 Z1324 30),Z6120,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7821 u104 104),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u43 Z522 43),(R (R Z5061 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z6801,Z1477,Z1477⟩,(R Z2485 u104 104),Z3488⟩,⟨⟨Z810,(R (R Z5156 u14 14) u78 78),Z810,Z810⟩,⟨Z1838,Z7200,Z1838,Z1838⟩,(R Z2675 u124 124),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4152 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5632,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2069,Z7481,Z2069,Z2069⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z345 87),Z4839,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1356 u94 94),(R Z6286 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2308 45),(R Z3262 u95 95)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1578,(R (R Z6857 u95 95) u104 104),Z1578,Z1578⟩,(R u113 Z2513 113),Z3522⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5178 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R Z7314 u16 16) u104 104),Z1879,Z1879⟩,(R u113 Z2726 113),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5267,Z934,Z934⟩,⟨Z1964,(R (R Z7374 u16 16) u95 95),Z1964,Z1964⟩,Z2787⟩,⟨⟨(R u1 Z200 1),Z4438,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1279,Z5733,Z1279,Z1279⟩,⟨(R u43 Z2213 43),(R Z7587 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u65 Z437 65),Z4897,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z6672 u64 64) u104 104),Z1413,Z1413⟩,(R u45 Z2330 45),Z3328⟩,⟨⟨Z615,(R (R Z5120 u14 14) u78 78),Z615,Z615⟩,⟨Z1731,(R Z6965 u104 104),Z1731,Z1731⟩,(R u113 Z2552 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5364 u84 84),Z1004,Z1004⟩,⟨Z2020,(R Z7395 u16 16),Z2020,Z2020⟩,Z2834⟩,⟨⟨Z276,Z4600,Z276,Z276⟩,⟨Z1306,Z5819,Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R Z7755 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩,⟨⟨Z495,(R Z4942 u84 84),Z495,Z495⟩,⟨Z1442,Z6779,Z1442,Z1442⟩,(R u109 (R u107 Z2421 107) 109),Z3432⟩,⟨⟨(R Z748 u16 16),(R (R Z5140 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R Z7159 u104 104),Z1781,Z1781⟩,(R u113 Z2612 113),Z3688⟩⟩,⟨⟨⟨Z88,(R (R Z4138 u14 14) u78 78),Z88,Z88⟩,⟨Z1093,(R Z5465 u22 22),Z1093,Z1093⟩,⟨Z2057,Z7450,Z2057,Z2057⟩,Z2877⟩,⟨⟨(R u87 Z329 87),(R (R Z4761 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1335,(R Z6168 u64 64),Z1335,Z1335⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7834 u104 104),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3211⟩,⟨⟨(R u107 Z542 107),(R (R Z5065 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6812 u104 104),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u49 Z2492 49),Z3495⟩,⟨⟨Z820,(R (R Z5160 u14 14) u78 78),Z820,Z820⟩,⟨Z1850,(R (R Z7282 u64 64) u104 104),Z1850,Z1850⟩,(R (R Z2680 u84 84) u124 124),Z3761⟩⟩,⟨⟨⟨Z158,(R (R Z4162 u14 14) u78 78),Z158,Z158⟩,⟨(R u87 Z1190 87),Z5656,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7485 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z354,Z4850,Z354,Z354⟩,⟨Z1362,(R Z6348 u64 64),Z1362,Z1362⟩,(R u45 Z2312 45),Z3300⟩,⟨⟨Z592,(R (R (R Z5089 u14 14) u22 22) u78 78),Z592,Z592⟩,⟨Z1585,Z6867,Z1585,Z1585⟩,(R u113 Z2518 113),Z3555⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5186 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1886 u104 104),(R (R Z7324 u16 16) u95 95),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u62 Z2742 62),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z962 u23 23),Z5276,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1987,(R Z7381 u16 16),Z1987,Z1987⟩,Z2793⟩,⟨⟨(R u65 Z221 65),Z4454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1284,Z5743,Z1284,Z1284⟩,⟨(R u43 Z2221 43),(R Z7619 u104 104),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z455,(R (R Z4908 u14 14) u78 78),Z455,Z455⟩,⟨(R u60 Z1420 60),(R Z6700 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u62 (R u45 Z2335 45) 62),Z3375⟩,⟨⟨(R u45 Z631 45),(R (R Z5126 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1756,(R Z7030 u64 64),Z1756,Z1756⟩,(R u113 Z2556 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4060 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z5375 u84 84),Z1042,Z1042⟩,⟨(R Z2043 u104 104),Z7401,(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2846⟩,⟨⟨Z289,(R (R Z4733 u14 14) u78 78),Z289,Z289⟩,⟨(R u30 Z1312 30),Z5989,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2239 107),(R Z7762 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z505,Z4979,Z505,Z505⟩,⟨(R Z1462 u124 124),(R Z6787 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z3437⟩,⟨⟨Z755,(R (R Z5144 u14 14) u78 78),Z755,Z755⟩,⟨(R u43 Z1802 43),(R Z7173 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2617 113),Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4143 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1133 88),Z5590,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2061,(R Z7464 u95 95),Z2061,Z2061⟩,(R Z2887 u104 104)⟩,⟨⟨(R u87 Z334 87),(R (R Z4767 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1342,(R Z6253 u16 16),Z1342,Z1342⟩,⟨(R u107 Z2273 107),(R (R Z7841 u64 64) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5069 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1518 u95 95),(R Z6840 u95 95),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u49 Z2505 49),Z3501⟩,⟨⟨(R Z824 u78 78),(R (R Z5166 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1861,(R Z7291 u64 64),Z1861,Z1861⟩,(R u49 Z2694 49),Z3765⟩⟩,⟨⟨⟨Z172,(R (R Z4172 u14 14) u78 78),Z172,Z172⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5663,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2175,Z7526,Z2175,Z2175⟩,(R u62 Z2963 62)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4855,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1384,Z6440,Z1384,Z1384⟩,(R u109 Z2316 109),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z597,(R (R (R Z5093 u14 14) u22 22) u78 78),Z597,Z597⟩,⟨(R u30 Z1626 30),(R Z6872 u104 104),(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2522,Z3561⟩,⟨⟨(R Z905 u22 22),(R Z5199 u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u45 Z1892 45),(R (R Z7345 u16 16) u95 95),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2763,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,Z5248,Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z7356 u16 16) u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2779⟩,⟨⟨Z185,(R Z4275 u84 84),Z185,Z185⟩,⟨(R u88 Z1241 88),Z5692,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2201,(R Z7553 u104 104),Z2201,Z2201⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u88 Z391 88),Z4864,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,Z6560,Z1401,Z1401⟩,(R u109 Z2323 109),Z3318⟩,⟨⟨Z607,(R (R (R Z5098 u14 14) u22 22) u78 78),Z607,Z607⟩,⟨(R u88 Z1671 88),Z6888,(R u88 Z1671 88),(R u88 Z1671 88)⟩,(R u49 Z2529 49),Z3601⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,Z5306,Z991,Z991⟩,⟨(R Z1992 u104 104),(R (R Z7386 u16 16) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z239 65),Z4537,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5761,Z1293,Z1293⟩,⟨(R u107 Z2227 107),(R (R Z7711 u64 64) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z480 u14 14),(R (R Z4913 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u60 Z1428 60),(R Z6725 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 (R u43 Z2383 43) 45),Z3395⟩,⟨⟨(R u109 Z660 109),(R (R Z5131 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,(R Z7076 u104 104),Z1772,Z1772⟩,(R u49 Z2579 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),(R Z5435 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2050,(R Z7410 u64 64),Z2050,Z2050⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1318 30),(R Z6028 u64 64),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7805 u95 95) u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1467 30),Z6796,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R Z2482 u104 104),Z3464⟩,⟨⟨(R Z776 u95 95),(R (R Z5151 u14 14) u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1828 107),Z7192,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4149 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5625,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2066,(R (R Z7478 u64 64) u104 104),Z2066,Z2066⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z342 87),(R Z4802 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1353,(R Z6274 u16 16),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z7851 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3258⟩,⟨⟨Z565,(R (R (R Z5077 u14 14) u78 78) u84 84),Z565,Z565⟩,⟨Z1573,Z6845,Z1573,Z1573⟩,(R u113 Z2510 113),Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z7301 u16 16) u104 104),Z1873,Z1873⟩,(R u113 Z2718 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),Z5257,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1955,(R (R (R Z7371 u16 16) u95 95) u104 104),Z1955,Z1955⟩,(R Z2784 u126 126)⟩,⟨⟨(R Z192 u84 84),Z4424,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1275,Z5719,Z1275,Z1275⟩,⟨Z2205,Z7557,Z2205,Z2205⟩,Z2999⟩,⟨⟨Z406,Z4876,Z406,Z406⟩,⟨Z1410,(R Z6658 u104 104),Z1410,Z1410⟩,(R u109 Z2327 109),Z3323⟩,⟨⟨Z612,(R (R Z5117 u14 14) u78 78),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6931 u16 16) u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2549 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3978 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z5352 u84 84),Z998,Z998⟩,⟨Z2008,(R (R Z7391 u16 16) u64 64),Z2008,Z2008⟩,Z2830⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4576,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1302,Z5789,Z1302,Z1302⟩,⟨(R u107 Z2232 107),Z7728,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z485 u14 14),Z4936,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1432 60),(R Z6758 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 (R u107 Z2409 107) 109),Z3415⟩,⟨⟨Z724,(R (R Z5137 u14 14) u78 78),Z724,Z724⟩,⟨Z1778,Z7135,Z1778,Z1778⟩,(R u113 Z2603 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5457 u22 22),Z1077,Z1077⟩,⟨Z2054,Z7442,Z2054,Z2054⟩,(R u88 Z2870 88)⟩,⟨⟨(R Z324 u23 23),(R (R Z4758 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u30 Z1325 30),Z6132,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2249 43),(R (R Z7822 u64 64) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u43 Z525 43),(R (R Z5062 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,Z6803,Z1509,Z1509⟩,(R Z2486 u104 104),Z3489⟩,⟨⟨Z811,(R (R Z5157 u14 14) u78 78),Z811,Z811⟩,⟨Z1840,(R Z7201 u64 64),Z1840,Z1840⟩,(R (R Z2676 u84 84) u124 124),Z3758⟩⟩,⟨⟨⟨Z139,(R (R Z4154 u14 14) u78 78),Z139,Z139⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5639,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7482 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2942⟩,⟨⟨(R u87 Z346 87),Z4844,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1359 u94 94),(R (R Z6289 u16 16) u64 64),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2309 45),(R Z3263 u95 95)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1579,(R Z6858 u95 95),Z1579,Z1579⟩,(R u113 Z2514 113),Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5179 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,(R (R Z7319 u16 16) u64 64),Z1883,Z1883⟩,Z2731,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u23 23),Z5268,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1975,(R (R Z7375 u16 16) u95 95),Z1975,Z1975⟩,Z2789⟩,⟨⟨(R u1 Z206 1),Z4440,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1280,Z5734,Z1280,Z1280⟩,⟨(R u43 Z2214 43),(R Z7591 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4904 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z6677,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2331 45),Z3337⟩,⟨⟨Z616,(R (R Z5121 u14 14) u78 78),Z616,Z616⟩,⟨Z1742,(R Z7022 u104 104),Z1742,Z1742⟩,(R u113 Z2553 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z5366 u84 84),Z1005,Z1005⟩,⟨Z2021,(R (R Z7396 u16 16) u64 64),Z2021,Z2021⟩,Z2840⟩,⟨⟨Z277,Z4624,Z277,Z277⟩,⟨Z1307,Z5846,Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R Z7757 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z499,(R Z4954 u22 22),Z499,Z499⟩,⟨Z1445,Z6780,Z1445,Z1445⟩,Z2435,Z3433⟩,⟨⟨(R Z749 u16 16),(R (R Z5141 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R Z7160 u104 104),Z1782,Z1782⟩,(R u113 Z2613 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4140 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),(R Z5477 u22 22),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2058,Z7451,Z2058,Z2058⟩,(R u88 Z2879 88)⟩,⟨⟨Z331,(R (R Z4762 u14 14) u78 78),Z331,Z331⟩,⟨Z1336,(R Z6236 u16 16),Z1336,Z1336⟩,⟨(R u107 Z2269 107),(R Z7835 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5066 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1515 u94 94) u95 95),Z6813,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u49 Z2495 49),Z3496⟩,⟨⟨Z821,(R (R Z5161 u14 14) u78 78),Z821,Z821⟩,⟨Z1853,Z7285,Z1853,Z1853⟩,Z2681,Z3762⟩⟩,⟨⟨⟨Z159,(R (R Z4164 u14 14) u78 78),Z159,Z159⟩,⟨(R u87 Z1193 87),Z5658,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7488 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z360,Z4852,Z360,Z360⟩,⟨Z1365,Z6392,Z1365,Z1365⟩,(R u109 Z2313 109),Z3310⟩,⟨⟨Z593,(R (R (R Z5090 u14 14) u22 22) u78 78),Z593,Z593⟩,⟨Z1588,(R Z6869 u104 104),Z1588,Z1588⟩,(R u113 Z2519 113),Z3557⟩,⟨⟨Z883,(R (R Z5189 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1888 u104 104),(R (R Z7326 u16 16) u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u62 Z2745 62),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z979 87),Z5281,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1988,(R (R Z7382 u16 16) u64 64),Z1988,Z1988⟩,Z2795⟩,⟨⟨(R u65 Z225 65),Z4456,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,Z5746,Z1286,Z1286⟩,⟨(R u43 Z2222 43),(R Z7620 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z459,(R (R Z4909 u14 14) u78 78),Z459,Z459⟩,⟨Z1421,(R Z6708 u64 64),Z1421,Z1421⟩,(R u62 (R u45 Z2337 45) 62),Z3378⟩,⟨⟨(R u45 Z633 45),(R (R Z5127 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1768,(R Z7033 u64 64),Z1768,Z1768⟩,(R u113 Z2557 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5376 u84 84),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2044 u104 104),(R Z7403 u95 95),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2852⟩,⟨⟨Z292,Z4738,Z292,Z292⟩,⟨(R u30 Z1313 30),Z5991,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2240 107),(R Z7765 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z506 u78 78),Z4985,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6788,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R (R Z2459 u16 16) u64 64),Z3439⟩,⟨⟨Z772,(R (R Z5147 u14 14) u78 78),Z772,Z772⟩,⟨(R u107 Z1815 107),(R Z7177 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4144 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),Z5592,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2062,(R Z7474 u104 104),Z2062,Z2062⟩,Z2893⟩,⟨⟨Z335,Z4783,Z335,Z335⟩,⟨Z1343,(R Z6256 u16 16),Z1343,Z1343⟩,⟨(R u107 Z2275 107),(R (R Z7842 u64 64) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3237⟩,⟨⟨(R u107 Z554 107),(R (R Z5072 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6841,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R u113 Z2506 113),Z3503⟩,⟨⟨(R Z825 u78 78),(R (R Z5167 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1862,(R Z7292 u64 64),Z1862,Z1862⟩,(R u113 Z2708 113),Z3769⟩⟩,⟨⟨⟨Z174,(R (R Z4176 u14 14) u78 78),Z174,Z174⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5665,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2176,Z7528,Z2176,Z2176⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4858,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1385,(R Z6448 u64 64),Z1385,Z1385⟩,(R u109 Z2317 109),(R Z3314 u126 126)⟩,⟨⟨Z599,(R (R (R Z5094 u14 14) u22 22) u78 78),Z599,Z599⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6873 u64 64) u104 104),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2525 49),Z3572⟩,⟨⟨(R Z906 u22 22),(R Z5204 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1905 45),(R (R Z7347 u16 16) u104 104),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2764,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26346 ok26346)
