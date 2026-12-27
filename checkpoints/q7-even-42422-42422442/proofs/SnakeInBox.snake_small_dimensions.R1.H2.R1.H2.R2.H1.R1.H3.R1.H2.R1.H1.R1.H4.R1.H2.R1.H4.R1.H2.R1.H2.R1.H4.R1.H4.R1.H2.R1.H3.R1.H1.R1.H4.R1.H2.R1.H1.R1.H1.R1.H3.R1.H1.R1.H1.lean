import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 140750106329148) (lf 57349)) (node (lf 57727112224777) (lf 7822176175558769311768) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151792) (lf 8855392028460266979400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1098968478964285460) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 878296495538143256) (lf 140753864851564) (lf 84122371432581)) (node (lf 130304812884139) (lf 8855211861385427648542) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 96766150443016) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 13960151120) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 97316511015049) (lf 900825483422752832) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833297) (lf 8855301938875533361192) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990867) (lf 134150350864396) (lf 1990867) (lf 1990867)) (node (lf 16443539668) (lf 7674692301558441803812) (lf 16443539668) (lf 16443539668))) (node (node (lf 10671579283) (lf 8855148803294062952464) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 8855392018564662329398) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 1062952873400696844) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 1153029268155433002) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3211625) (lf 140753059119208) (lf 1335443)) (node (lf 128105521225897) (lf 8264961083723387158552) (lf 128105521225897) (lf 128105521225897)) (node (lf 954873085387358340) (lf 116562057658446) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 96768029491236) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 11879637135) (lf 7379562407478526738462) (lf 11879637135) (lf 11879637135)) (node (lf 113813078204559) (lf 7231862342004387381256) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 16376168516) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1080973874818842696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 7822239236948668891180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 747687700647411724) (lf 680007) (lf 680007)) (node (lf 1007675) (lf 140753864261668) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575931) (lf 7822320309438543102010) (lf 4362575931) (lf 4362575931)) (node (lf 794717) (lf 140753326931980) (lf 794717) (lf 794717)) (node (lf 3227955) (lf 1062950678941237296) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1098992670904811580) (lf 13221798021)) (node (lf 102815948431499) (lf 8265006119719660945432) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933166948361) (lf 2097375) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 96768432144426) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43432789794827) (lf 878304193461829676) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071953479747289230) (lf 10603823134) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434513) (lf 7231916385199915925512) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 6494001601647080685604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691241495) (lf 1080980471888609364) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 1044926379994693644) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 8560136018197622521894) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 900799095412162576) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 1080966173204283450) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 8560027918612425900046) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 1098986073029640240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 878288798419763216) (lf 140753864474686) (lf 1122313)) (node (lf 33538393350181) (lf 8855446045267516456984) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 9126903816) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 114361021104176) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 12215148598) (lf 13892837519) (lf 13892837519)) (node (lf 11216124826914660876304) (lf 819747496258879528) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573265) (lf 1153029265873731592) (lf 123709085573265) (lf 123709085573265)) (node (lf 8892402629997261095088) (lf 7010555471708161441828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1261056275853246472) (lf 6862873421732043227152) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845495894168) (lf 7379562420672666271798) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 134152230141964) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 8707655929791062081578) (lf 3326221) (lf 3326221))) (node (node (lf 11342766215) (lf 9664659472) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 8265069192104676802624) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 7674692289463813898254) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 134152768077874) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1062953978012991550) (lf 1106053)) (node (lf 92919941079177) (lf 6715389545532692463640) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 131954818023496) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1098975076034150420) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001391241) (lf 878304192119652376) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884133) (lf 8855256897381701435422) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 104462731952136) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 2097336) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96766755192968) (lf 954870336271843392) (lf 96766755192968) (lf 96766755192968)) (node (lf 132504104607889) (lf 109962437656616) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 11408850956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 1153024869706203172) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 6862945479326081286160) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 123157516910646) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056415) (lf 1062953972912341004) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 1099008062859870250) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3342701) (lf 140753461772398) (lf 872488965)) (node (lf 8560081976655523119240) (lf 7084387477402337886232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 1008922872817385556) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 107763145932836) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 1008913529518686238) (lf 11476885643) (lf 11476885643)) (node (lf 16040468623) (lf 8265006123018195828766) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 1153011673687425032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 130855843250256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893637) (lf 13423370312) (lf 1677893637) (lf 1677893637)) (node (lf 4093943829) (lf 8855274919476792344620) (lf 4093943829) (lf 4093943829)) (node (lf 581655) (lf 846766893925957644) (lf 581655) (lf 581655)) (node (lf 208915397443676) (lf 828759099599880230) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 999903581552459926) (lf 837748700628860944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094124077) (lf 954865381221695546) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 96766553096206) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 7231970450385677025328) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 1099005865044541500) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 7822320290746845429784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 140752454991910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 104465013653546) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956875) (lf 107213927415852) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 8265096195010743402526) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1153018270757289992) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8560036937906308562980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282175639) (lf 1080987068958376032) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 846770192460890124) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1153029267886997542) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 900799098364952592) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 7600959383852160712768) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 8560036925811680657422) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 8781587024572645507120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 878304191582781456) (lf 8707908152260916215888) (lf 40133852274697)) (node (lf 59927477755949) (lf 131951596797976) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 101164196659208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 16376004656) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 107214866579514) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 100066832859176) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 8707908112678497615880) (lf 132505178546321) (lf 132505178546321)) (node (lf 1990771) (lf 8781442902787499622436) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 7600743184681767469072) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495894168) (lf 864791192066850870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627771322520) (lf 140749434142732) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3375385) (lf 8707664936990316838954) (lf 3375385) (lf 3375385))) (node (node (lf 12282290311) (lf 7084261376612771282968) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011888) (lf 954868682172563520) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925283) (lf 1153025967741452302) (lf 1925283) (lf 1925283)) (node (lf 3457359) (lf 1098981675117281330) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1062957276547874884) (lf 1597573)) (node (lf 128104447402121) (lf 7822194189957278826520) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 13825065036) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 134152767832084) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 1080971123154092056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877965025450) (lf 7379535385880762466334) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100344827939109294114897932) (lf 129751499767816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666995278) (lf 127555966140476) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 936845489248256136) (lf 107215269593152) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7717969971) (lf 11274911784) (lf 7717969971) (lf 7717969971)) (node (lf 8117540287063797563540) (lf 12616957964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693419988264484952) (lf 8560226089090658467876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14765211796) (lf 756683910288834576) (lf 14765211796) (lf 14765211796)) (node (lf 138001528610987) (lf 864793388137316410) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 134153572483084) (lf 1728667) (lf 1728667)) (node (lf 3162411) (lf 6936777509209513541680) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 1153025970828460092) (lf 2483134469)) (node (lf 1400875) (lf 7822257240352062128152) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 131956428636256) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642341) (lf 130852890460196) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 13087522846) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819193999) (lf 7600959365160463040542) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 8781397851398063046664) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 130857453863016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 131954482479180) (lf 10268876933) (lf 10268876933)) (node (lf 169328817504276) (lf 8855337969871575646252) (lf 169328817504276) (lf 169328817504276)) (node (lf 1827033) (lf 1044925280483049484) (lf 1827033) (lf 1827033)) (node (lf 208914457788476) (lf 1153018272770555942) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 303139) (lf 102264245534736) (lf 303139) (lf 303139)) (node (lf 499757) (lf 12482871354) (lf 499757) (lf 499757)) (node (lf 778319) (lf 127552879132686) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 8781496952580097933360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 1153051259596275772) (lf 11208302727)) (node (lf 26941055131661) (lf 1080947480969445400) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 127555697705043) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 130853293113386) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431687) (lf 13087637548) (lf 113809185431687) (lf 113809185431687)) (node (lf 62126769446957) (lf 1008893186003435550) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 134152767733768) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347153) (lf 6494019616045590200356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282224791) (lf 16107462768) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7084387493895012302902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 801737494051029004) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 1153049059096592422) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 9664299024) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 900825486644019264) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 6936768483318561112078) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 8781695110963702595632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913528579162128) (lf 1153051260938453072) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 7379454321087469649950) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1062924286097981448) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 104465550524466) (lf 7584194605) (lf 7584194605))) (node (node (lf 44533509398543) (lf 102265521111098) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686377) (lf 7822257249148155150376) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360086160) (lf 140753864032264) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443662515) (lf 1098976176619536420) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 684626316250775568) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638710399019) (lf 8855337975369133785142) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 127555697704972) (lf 1007709) (lf 1007709)) (node (lf 3522841) (lf 1062950678538584106) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663461) (lf 7822131139562495524888) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 1080969471739166784) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 140753864081422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 1099005864373452850) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 134154378739792) (lf 1597575)) (node (lf 101716168319113) (lf 94568200896536) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 15033172044) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1153025968144105492) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243179) (lf 8264979101420431556638) (lf 12819243179) (lf 12819243179)) (node (lf 100948774286038799349235726) (lf 6125057697579801018376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 114361960628286) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 1008898683561574440) (lf 133603213598867) (lf 133603213598867)) (node (lf 729171) (lf 15838576652) (lf 729171) (lf 729171)) (node (lf 206716307046488) (lf 8781695104366632828964) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14765490324) (lf 774698308798349328) (lf 14765490324) (lf 14765490324)) (node (lf 9224227824150619963546) (lf 864793391090106426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956932425629850) (lf 1062977062656868364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326251) (lf 846777896827060272) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 1153029269363392572) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 102264782405656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 17181696012) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 12349390886) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270128132100) (lf 107213658619944) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040386703) (lf 927828389892030494) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 1153014972222357512) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 16376496236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954846693886673028) (lf 622659) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 1080958476085723180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728711) (lf 140748494503948) (lf 1728711) (lf 1728711)) (node (lf 17248813248) (lf 1062950678270148646) (lf 17248813248) (lf 17248813248))) (node (node (lf 1351843) (lf 8265006115321614434320) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 954865383637680186) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 6125057700878335901710) (lf 1826975) (lf 1826975)) (node (lf 3244351) (lf 8707718983484380266544) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 1153035866567475262) (lf 13355835527)) (node (lf 59926403964965) (lf 8265096191712208519192) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1062977062656868435) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 12349472816) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 107214598144054) (lf 10671480971) (lf 10671480971)) (node (lf 62125695639569) (lf 10604183582) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573321) (lf 8560136001704948105224) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314353) (lf 1098971778572959780) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330573011789929414664) (lf 1597560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719529) (lf 7822257256844736544822) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 882802288551657484) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 10847144904496058220550) (lf 8855446040869469945872) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325087) (lf 1008911876090331200) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 1044936278150021134) (lf 1990885) (lf 1990885)) (node (lf 3490121) (lf 1153051258790969392) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110510650499207) (lf 13087408144) (lf 1153051262549065832) (lf 110510650499207)) (node (lf 103915728511147) (lf 8855193846986918133790) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 1153002877594271752) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 17181327410) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398537) (lf 12482797626) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 7379562412976084877352) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 936826793187459084) (lf 696403) (lf 696403)) (node (lf 16443654372) (lf 1062950678135930916) (lf 16443654372) (lf 16443654372))) (node (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 94902964506261946789871642) (lf 12214435894) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007643) (lf 855787287454646284) (lf 1007643) (lf 1007643)) (node (lf 3473695) (lf 8707709972986590625834) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128487) (lf 86871619387416) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728433) (lf 1080973869248512072) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 103364025614356) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 882808893406216252) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 882809992917844030) (lf 90117)) (node (lf 57727649128457) (lf 8264898033328603856920) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 116561655005256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 8707628896098669903892) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 819744752580083736) (lf 140753864867950) (lf 92918464454789)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 97865662087176) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 15570763880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 105564391079976) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 140747420631052) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 8707709969688055742500) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 711647914015047696) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 954863184614424630) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 1071960072789655564) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 8560226092389193351210) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1071986466035187820) (lf 1597587)) (node (lf 128105521160329) (lf 8855256894083166552088) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026930679425286276) (lf 123159127523406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 107212987531294) (lf 10403045515) (lf 10403045515)) (node (lf 16040468647) (lf 864777994974527518) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 8560027915313891016712) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 17181474884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 109964249989192) (lf 1220629) (lf 1220629)) (node (lf 4094058533) (lf 100067101294636) (lf 4094058533) (lf 4094058533)) (node (lf 974931) (lf 765702099425329164) (lf 974931) (lf 974931)) (node (lf 16846315707) (lf 6567806593440074252326) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777367054) (lf 819734305072136208) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 900822188109135930) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 17181868044) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 134152768061488) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851320965) (lf 3424633) (lf 1153035866433257532) (lf 882795696851320965)) (node (lf 129205167038635) (lf 864774699392434200) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 122607895871524) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 97867943788586) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794823) (lf 107213927055404) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176731369614) (lf 8265069173412979130398) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395977) (lf 7674638242969750470664) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 828753601907441700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893331) (lf 116561319755860) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091735) (lf 8855392013067104190508) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023575) (lf 140748628738060) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 8707709970787567370278) (lf 3195139) (lf 3195139))) (node (node (lf 3020234789) (lf 7600959357463881646096) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211743) (lf 131953878499386) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 8707601871202370748430) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 1153029268558086192) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852209159) (lf 878296495001272336) (lf 1153035866970128452) (lf 40133852209159)) (node (lf 26941055082509) (lf 1008889887468552216) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 738665108095467528) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 127555160834096) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 13087719478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494649641645356941328) (lf 7822239234749645635624) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178595473) (lf 8560226073697495678984) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107209818288) (lf 7231916400593078714404) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897448) (lf 864791189114060854) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272265) (lf 140749299908620) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 1098975077510545450) (lf 3293455) (lf 3293455))) (node (node (lf 15503532199) (lf 6198817661073102192664) (lf 15503532199) (lf 15503532199)) (node (lf 175926223028284) (lf 8855365002464456196160) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 8560136005003482988558) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 140749837844530) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1071961177267748926) (lf 1138821)) (node (lf 128104447402149) (lf 6862963498122637312024) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 13422755912) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1153018271562596372) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 864780748853870616) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580123812) (lf 819742001653530654) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939109294114947140) (lf 107761266884616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302001836) (lf 104466221613116) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 114358941237384) (lf 1008913531800387648) (lf 114358941237384) (lf 114358941237384)) (node (lf 8855301943827363070096) (lf 927833887450169384) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544200349672429731860) (lf 11811553292) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577880247) (lf 8707718976887310499876) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684845205) (lf 7084306408210998558736) (lf 12684845205) (lf 12684845205)) (node (lf 103916399583387) (lf 131953610063926) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826971) (lf 134153169780748) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 1153051258388316202) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 17181868216) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 7379535382582227583000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 123159530176596) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 114360215797796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 1080971123556745246) (lf 13624500363) (lf 13624500363)) (node (lf 12819194023) (lf 864777997927317534) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 6494001586253917896712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 16376266832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704458261) (lf 113262784528460) (lf 5704458261) (lf 5704458261)) (node (lf 169328817618980) (lf 102266124582956) (lf 169328817618980) (lf 169328817618980)) (node (lf 974871) (lf 855774093314916364) (lf 974871) (lf 974871)) (node (lf 208915397443644) (lf 6936768496512700645414) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 999903581552459918) (lf 7600896307069098344464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 1008908577555447866) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 103363622961166) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 7674692308155511570480) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 1153049060572987452) (lf 2617368583)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 140752455024682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1049465172316979368) (lf 114360618450986) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431691) (lf 11543085091) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055115281) (lf 8855392005370522796062) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 855785093397463048) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 8707610890496253411364) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546515) (lf 123158389522528) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 1080958476622889004) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1062942977795899404) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 8560226090190170095654) (lf 3482023) (lf 3482023))) (node (node (lf 774711505958748292) (lf 109960827043856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575611) (lf 7822320312737077985344) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942040) (lf 828755799454334990) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 1098992670099505200) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 878307490117713936) (lf 8781695128555888640080) (lf 40134926016521)) (node (lf 59926672416781) (lf 10201530392) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 846751500762972168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 17181311024) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 954865386523361338) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 7084387486198430908456) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 8781695088973470040072) (lf 132506252353681) (lf 132506252353681)) (node (lf 13651140118578511626290) (lf 1098975077107892260) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 828746454143238280) (lf 7822104113566684741648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532782744) (lf 105565330604086) (lf 105565532782744) (lf 105565532782744)) (node (lf 778333) (lf 103366441533452) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 846777896424407082) (lf 3408153) (lf 3408153))) (node (node (lf 15503646887) (lf 7379409281792660979736) (lf 15503646887) (lf 15503646887)) (node (lf 106115691421881) (lf 116561118134336) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990851) (lf 1098992667817803790) (lf 1990851) (lf 1990851)) (node (lf 3490127) (lf 1153024870645727282) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 134153573433412) (lf 1138823)) (node (lf 101716705222821) (lf 8264916047727113371672) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 116556286296140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 140749837598740) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 89620399194136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 837756397210255390) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 130851011411976) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 129754989428796) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114361021636744) (lf 12885426211) (lf 114361021636744) (lf 114361021636744)) (node (lf 92487031319406406267060242) (lf 113260972589096) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9003002018649834406036) (lf 12751192076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161192) (lf 8707800041680603316260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120958896783508) (lf 92368640737296) (lf 120958896783508) (lf 120958896783508)) (node (lf 7010609527555859234970) (lf 7822284280641524072506) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056395) (lf 140750642249740) (lf 2056395) (lf 2056395)) (node (lf 3195179) (lf 7231925414389403238448) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 7674728343549600366652) (lf 4630618117)) (node (lf 10994520700901422022666) (lf 8264979098121896673304) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503843527) (lf 15033368672) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738633) (lf 16375906340) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 878301994170105896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583339) (lf 8265042151815214858270) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 1153012773199069192) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 16376463464) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295441557) (lf 13087211596) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 900814491527741484) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 1062939679260966924) (lf 1777863) (lf 1777863)) (node (lf 141303419248833) (lf 846777896155971622) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 106115557187757) (lf 113262180548666) (lf 106115557187757) (lf 106115557187757)) (node (lf 778271) (lf 130851414065166) (lf 778271) (lf 778271)) (node (lf 3440955) (lf 1098981674983063600) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 1153052359107919932) (lf 13355786375)) (node (lf 59926672416811) (lf 10201169944) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147973) (lf 127557510299752) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 16375955498) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 837769597188259894) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672337) (lf 123155906297886) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 140749837500424) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347121) (lf 828755800930730020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282159239) (lf 983075) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 7379535399074901999670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 101166881308684) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 1153051258119880742) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 113259361976336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1098975075631497230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408201) (lf 1153049059767681072) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869319544422404) (lf 1080971122617221136) (lf 140753864622160) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 756691603917439006) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 140746615259144) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 114361155321906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175837705) (lf 107214866939962) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 8264979106917989695528) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069898670224) (lf 9529573388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315699) (lf 855785095276511268) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850651272) (lf 83572547584016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 129754720993292) (lf 761883) (lf 761883)) (node (lf 3359007) (lf 134152768012330) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 131954281152576) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 1153051258925187122) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1062977067757174888) (lf 1204363)) (node (lf 128105521160357) (lf 6863008534118911098904) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 16107044940) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 140753864130580) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 878301993499017246) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669903) (lf 8855274911780210950174) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 6493992579054663139336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 129755123646526) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 109964249628744) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 123156577386536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729159) (lf 15972810764) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 1099005863433928740) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 105565599039546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 140753058463756) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 855785096081817648) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 8560226102284798001212) (lf 13221568645)) (node (lf 12550774955) (lf 864774696439644184) (lf 12550774955) (lf 12550774955)) (node (lf 44535120453701) (lf 14161674320) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 103365233573926) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270329483268) (lf 954870334661230632) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583311) (lf 1008893184392658974) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 828759097586614280) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312604388730732592) (lf 17181802604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 1597516) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 94566053675052) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 792724797103849484) (lf 1728663) (lf 1728663)) (node (lf 141303352131776) (lf 134152767979558) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368227) (lf 8855301925681393827856) (lf 1368227) (lf 1368227)) (node (lf 105565801365676) (lf 116560715481146) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843297) (lf 828752500919402510) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 1153049060707205182) (lf 11208417415)) (node (lf 33538124898317) (lf 8855392002071987912728) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 140753327874156) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 103365904662576) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 954870335600754742) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446929) (lf 774711502937882664) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 8707709954294892953608) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1153014974101405732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261056275853262868) (lf 5829855753602429288464) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288719513) (lf 8264979114614571089974) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 1044931877552914444) (lf 8120901657) (lf 8120901657)) (node (lf 3195149) (lf 6936768498711723900970) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 1008885489422041104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 1080969471202000960) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 134152767782926) (lf 1876163) (lf 1876163)) (node (lf 3391821) (lf 1153052358302613552) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001325703) (lf 878288798956634136) (lf 1153052362060709992) (lf 92919001325703)) (node (lf 130304007577771) (lf 756691606870229022) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053955576127045770) (lf 90169080578056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 12617973820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035244958226898321416) (lf 13087752250) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318390276241) (lf 864783492532666408) (lf 97318390276241) (lf 97318390276241)) (node (lf 942163) (lf 1062927584632881164) (lf 942163) (lf 942163)) (node (lf 16443654356) (lf 134152767963172) (lf 16443654356) (lf 16443654356))) (node (node (lf 1269907) (lf 6862900443329807499280) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 8855364996966898057270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608356753915930) (lf 882808885621522444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490079) (lf 1153024870108856362) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 6862945483724127797272) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197695665) (lf 13422395464) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 1044938479991849020) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 936853188446388286) (lf 90119)) (node (lf 97318121824421) (lf 756688308335345688) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 8855446071655795523656) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 828759098391920660) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 878301993096364056) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577765) (lf 6863008537417445982238) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 12349145096) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152620) (lf 15839199340) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559503) (lf 107215269232704) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607913) (lf 900812289551695912) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 11006148620) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 8781496945983028166692) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550660251) (lf 86871082516496) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648939) (lf 116560447045686) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 134153035546636) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 8781695107665167712298) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 134156257788012) (lf 7158066364012550996100)) (node (lf 6789194545579406164104) (lf 819738703118647320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 13825409102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 12349374500) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 1008893184392323102) (lf 11476787339) (lf 11476787339)) (node (lf 12819243151) (lf 7600923336363444011038) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 8707601867903835865096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 127557308317776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677893651) (lf 13422362659) (lf 1677893651) (lf 1677893651)) (node (lf 4094058517) (lf 7379535393577343860780) (lf 4094058517) (lf 4094058517)) (node (lf 679959) (lf 792723697592205324) (lf 679959) (lf 679959)) (node (lf 16846250171) (lf 828755801064947750) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 100065222246416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094124077) (lf 109963645616186) (lf 4094124077) (lf 4094124077)) (node (lf 761941) (lf 1098959682468478990) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 140749837828144) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8707908141265799938108) (lf 1105927)) (node (lf 12550758539) (lf 105563317338136) (lf 12550758539) (lf 12550758539)) (node (lf 57729796874249) (lf 140752454975524) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 12349423658) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961593089371192508422) (lf 954870334929666092) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731336846) (lf 8855364983772758523934) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843418185) (lf 8560081958509419560968) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 6936723459416915230756) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671562903) (lf 14228414548) (lf 10671562903) (lf 10671562903)) (node (lf 135802505339063) (lf 116559775957036) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002143725928598) (lf 792726996127137804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227907) (lf 1153024869840420902) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 8265042144118633463824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 12483231802) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 8781388847497343172622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8560226095687728234544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271621) (lf 878301992559493136) (lf 8707908145663846449220) (lf 13745036271621)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 747672307484426248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 129754184122416) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 900822190994817082) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 8264961092519480180776) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353737) (lf 1098992667415150600) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464106941382832) (lf 8560081973902582349860) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101715094446217) (lf 7379382255796850196496) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 7822284278442500816950) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 1062947375842476044) (lf 15101272217) (lf 15101272217)) (node (lf 3490065) (lf 1153018273038991402) (lf 3490065) (lf 3490065))) (node (node (lf 100616656707719) (lf 6346391613663047041048) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 927847084408291392) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 8707709957593427836942) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 7010609522600271380530) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 134153170780222) (lf 1204357)) (node (lf 97318121824393) (lf 7379472332187444281368) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 1008919572671742028) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1098976175545794580) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 878307490654584856) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 100066161770526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 114358336749576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 107764756545596) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 1080971125838446656) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 1008898681950797864) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 11945787404) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1153025969217847332) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607381) (lf 756683907336044560) (lf 14832607381) (lf 14832607381)) (node (lf 138001394393259) (lf 12214796342) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728715) (lf 140750239547404) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 140753864310826) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 8707718990081450033212) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 837753098675372056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 131955623329876) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841))) (node (node (lf 909820593553129611) (lf 107212987891742) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11476983951) (lf 105563719991326) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 828753600028393480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 17181573200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876947) (lf 116561319460940) (lf 10268876947) (lf 10268876947)) (node (lf 169328817618964) (lf 105564659515436) (lf 169328817618964) (lf 169328817618964)) (node (lf 103367511432038938879508502) (lf 882795691481792524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 208915397312572) (lf 8560081975002093977638) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 999903581552427150) (lf 8264979093723850162192) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 532541) (lf 1080966172667117626) (lf 532541) (lf 532541)) (node (lf 1810645) (lf 104463134605326) (lf 1810645) (lf 1810645)) (node (lf 3506487) (lf 8560136023695180660784) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 8781713131959281877052) (lf 9597689991)) (node (lf 26941055131685) (lf 900803496411463704) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 122607895969840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110232232) (lf 127554758180906) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 11544059948) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672361) (lf 116558836432926) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 1044936277747367944) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 8781397866791225835556) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 15033720928) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 131952938975276) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 134151827439628) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 8707908129171172032550) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102818) (lf 1008885487811264528) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405471) (lf 8265042170506912530496) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 8560054940210190172174) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 1153035865627951152) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 900827137522073616) (lf 1153049061915164752) (lf 40134926082057)) (node (lf 33538124849165) (lf 6715371534432717832222) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 882780298318807048) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742797) (lf 12349489202) (lf 7315742797) (lf 7315742797))) (node (node (lf 26939175854089) (lf 954870335869190202) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 7379535391378320605224) (lf 12953460905) (lf 12953460905)) (node (lf 1080987069898670280) (lf 1153049057083326472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577896691) (lf 1153018272636338212) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 8264825971336519286800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 900819986133090358) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 104465953177612) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 882806693443436586) (lf 3424537) (lf 3424537))) (node (node (lf 8486322021408760414342) (lf 711652309108768792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744829) (lf 1008911877701107776) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990819) (lf 8707908115977032499214) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 8707718984583891894322) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 140750643200068) (lf 1204359)) (node (lf 97318121808009) (lf 8855211858086892765208) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 14227767372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1098981673104015380) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454313395251101828) (lf 107212585238552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877965025444) (lf 7600896314765679738910) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028331806735) (lf 16375676936) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194347) (lf 16376102972) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 8265096200508301541416) (lf 133603213631667) (lf 133603213631667)) (node (lf 9002984002601856041108) (lf 13959299084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 8781587017975575740452) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14765490330) (lf 7379472327789397770256) (lf 14765490330) (lf 14765490330)) (node (lf 9224227824150620029098) (lf 8265006138411358617658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1663131) (lf 1062963868517138444) (lf 1663131) (lf 1663131)) (node (lf 3244331) (lf 8707664940288851722288) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 8560172059089269456956) (lf 4630814725)) (node (lf 10994736881380184383522) (lf 8855274908481676066840) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893165191) (lf 16107110512) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 17181212708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 837761900606865448) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419471) (lf 8855337962174994251806) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 828755799051681800) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 17181769832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108257235077) (lf 622627) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 109962706092076) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 1071946878649925644) (lf 2023641) (lf 2023641)) (node (lf 17248944352) (lf 936849888703545382) (lf 17248944352) (lf 17248944352))) (node (node (lf 352291) (lf 864770298393133072) (lf 352291) (lf 352291)) (node (lf 12953559227) (lf 8265096210403906191418) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 16375726094) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 1153024870511509552) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 140753864458300) (lf 10134610055)) (node (lf 33538124898341) (lf 7822347312344609701912) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 129757338861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 17181261866) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 878304194132918326) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 1080950780041494558) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 7231970428395444469768) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 6936741473815424745508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 1335416) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 837769591349788726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 846773490995822604) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 140753864278054) (lf 3227913) (lf 3227913))) (node (node (lf 10846928731713944436742) (lf 8855391997673941401616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819325111) (lf 927847081589702720) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 1153018271159943182) (lf 1892581) (lf 1892581)) (node (lf 3424585) (lf 8781713125362212110384) (lf 3424585) (lf 3424585)))) (node (node (node (lf 84122371432583) (lf 107212048367632) (lf 8781713156148537688168) (lf 84122371432583)) (node (lf 90673421238059478307602444) (lf 7822176178857304195102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7181279307) (lf 78074452492296) (lf 7181279307) (lf 7181279307)) (node (lf 7315693645) (lf 129754318340146) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361882121) (lf 12482723875) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174817457) (lf 837761897721184296) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906933904) (lf 738668406630367244) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 936849888569327652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 6198817656675055681552) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 954863182198439990) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 16376070156) (lf 1007691) (lf 1007691)) (node (lf 3408159) (lf 140749837778986) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 12885884992) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 97866467393556) (lf 7315726437) (lf 7315726437)) (node (lf 3424597) (lf 140753864376370) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1071984267011932264) (lf 1335435)) (node (lf 128104447385737) (lf 7084369463003828371480) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 983116) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 878304192522305566) (lf 1006739467) (lf 1006739467)) (node (lf 16040468651) (lf 837756400163045406) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 828752500516749320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 16376119358) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 131952670539816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974937) (lf 1998860) (lf 974937) (lf 974937)) (node (lf 1007731) (lf 1099008062457217060) (lf 1007731) (lf 1007731))) (node (node (lf 10551960965571011592206) (lf 6863008529720864587792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227823600260169882) (lf 900822185156345914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 1071986461069115404) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 936849889374634032) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 8707800054874742849596) (lf 11074183301)) (node (lf 11611234443) (lf 7600923333064909127704) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 14966980688) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 129753513033766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 1008913530189774888) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 1080950779504328734) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192783) (lf 6936768480020026228744) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 17181818990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 13826023502) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 11543347244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 101166210138124) (lf 1826967) (lf 1826967)) (node (lf 141303352131776) (lf 140749837746214) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1400995) (lf 864770301345923088) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 1008908579166224442) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 6936714440123032567822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 8560172052492199690288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 1153051259730493502) (lf 13356032135)) (node (lf 59927477723179) (lf 954846691940007960) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 17181868243) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 104465416306736) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 1008913531129298998) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132547092496) (lf 94569274638376) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858284177) (lf 1153024867827154952) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419117745) (lf 828759099465662500) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10330573011789929414664) (lf 6198790635077291409424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107875993) (lf 837769594302578742) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 1062946276330831884) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 7010555475006696325162) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912192639614982) (lf 123154966773776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 864796144299327646) (lf 105561169952832) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876131) (lf 140749837549582) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 140753864359984) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110511187370119) (lf 878294296514854936) (lf 140753864818792) (lf 110511187370119)) (node (lf 103915460059301) (lf 92369580261406) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 91268592222216) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 12752191550) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389073414974177288) (lf 900825483422728227) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766673) (lf 7822284270745919422504) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 792714901499052044) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 140749837729828) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 113261912113206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 936852081955274764) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 8707718980185845383210) (lf 3522847) (lf 3522847))) (node (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 113263120072776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 16375775252) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 1062952878501363772) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1044939579503476798) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8707655917696434176020) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 837759151089598488) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812916909) (lf 8264961087021922041886) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468997) (lf 103363220307976) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957302050988) (lf 1999032) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 114910844559497) (lf 954868685058244672) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030800529) (lf 7822320299542938452008) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544200349672429731908) (lf 11140382732) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147495) (lf 1098981674177757220) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 6715371526736136437776) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 1008906380142968886) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827019) (lf 140750105313292) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 1153049059365027882) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3178861) (lf 140753327554668) (lf 1089541)) (node (lf 8560118009301034123428) (lf 100065759117336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276495052932) (lf 8855446078252865290324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 103365099356196) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 1008893184392585246) (lf 13624270987) (lf 13624270987)) (node (lf 16040583345) (lf 7822284265248361283614) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 8781388844198808289288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946225) (lf 129756331606096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704425491) (lf 13422362691) (lf 5704425491) (lf 5704425491)) (node (lf 3422855189) (lf 8264979109117012951084) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 101166075904012) (lf 974919) (lf 974919)) (node (lf 138004951548090) (lf 1153014974235623462) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 999886538786652302) (lf 7084387473004291375120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499771) (lf 927843783054819386) (lf 499771) (lf 499771)) (node (lf 761933) (lf 90169483231246) (lf 761933) (lf 761933)) (node (lf 3522869) (lf 7010609521500759752752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 8781695117560772362300) (lf 1006706695)) (node (lf 15772115115) (lf 7600959361861928157208) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877828) (lf 122607895887910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 103365502009386) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 1080971124496269356) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 113260301500446) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 8707655911099364409352) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363505) (lf 7674593222366639472676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 8855446056262632734764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 101166478606348) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 1153025969352065062) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552453) (lf 8855337954478412857360) (lf 95119098552453) (lf 95119098552453)) (node (lf 1432179320012849182) (lf 900825483691229248) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9445746397716005191888) (lf 6936723447322287325198) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 8707800048277673082928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 140753864523844) (lf 22541666230281)) (node (lf 33538393350157) (lf 1080947481506611224) (lf 33538393350157) (lf 33538393350157)) (node (lf 7969930299079227113608) (lf 792708304429219848) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 130853695766576) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 900827140340645946) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 819747499211669544) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 1153035862943596552) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818463007429755056) (lf 8707655926492527198244) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 119307280490633) (lf 684626313297985552) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040758936) (lf 8855301946572114755638) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564270233) (lf 134152364376076) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 6936777505910978658346) (lf 3522833) (lf 3522833))) (node (node (lf 127005875314855) (lf 6862900447727854010392) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028272) (lf 113262583201856) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 1153024868229808142) (lf 1925315) (lf 1925315)) (node (lf 3440975) (lf 8707709977384637136946) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1044942878038360132) (lf 1335429)) (node (lf 101716168335497) (lf 7600833261072361553944) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 113257751363660) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1062950677062189076) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 107212584878104) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 7084387480700872769566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718709350) (lf 114361826410556) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 114361021636750) (lf 105564055994432) (lf 114361021636750) (lf 114361021636750)) (node (lf 3959873587) (lf 1080956277062467624) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1507340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259766) (lf 8781532974780047196196) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12617728148) (lf 7600815242275805528080) (lf 12617728148) (lf 12617728148)) (node (lf 105015911211163) (lf 7379562422871689527354) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 1062957271447273484) (lf 2056403) (lf 2056403)) (node (lf 3326247) (lf 828760199782613040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1098982775300014140) (lf 1409392645)) (node (lf 8560118009301034107016) (lf 7600896311467144855576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 14228062292) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 129753378816036) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42332338626571) (lf 10940039198) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040419495) (lf 900806791993557022) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 8560036922513145774088) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 129757942218856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 123158389325900) (lf 14295408787) (lf 14295408787)) (node (lf 169328146415636) (lf 900814488574951468) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777875) (lf 936838887815544844) (lf 1777875) (lf 1777875)) (node (lf 1711434935858593852) (lf 8707655927592038826022) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 8191210140077751713934) (lf 837748703581650960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 102262635069498) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 114358739402766) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 8707709976285125509168) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1099008064067829820) (lf 10134560903)) (node (lf 33538393350187) (lf 109961363914776) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 134154580000816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 129753781469226) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956871) (lf 11543273516) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 8855446048566051340318) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1062950676256882696) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 1153012775078117412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 11543707692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 140748897206284) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8781695105466144456742) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 1080943082922934288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 8855337980866691924032) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 1153014972625010702) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293509) (lf 8707908134668730171440) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79790579942186610048679940) (lf 107212048007184) (lf 8781713142954398154832) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 6862945487022662680606) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 1044909887320064008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584194637) (lf 103366038880306) (lf 7584194637) (lf 7584194637))) (node (node (lf 44531361898505) (lf 1008913531397734458) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 837761894768394280) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229322158224) (lf 1153051256106614792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846332147) (lf 6936777502612443775012) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667668) (lf 8855121781696298680336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638710399027) (lf 7822320307239519846454) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 107764488110092) (lf 761931) (lf 761931)) (node (lf 3490073) (lf 1044936280029069354) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 7600770210677578252312) (lf 1384489) (lf 1384489)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 8781713106670514438158) (lf 1597603) (lf 1597603)) (node (lf 3244369) (lf 1153025970157371442) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1044949475108126800) (lf 1335431)) (node (lf 128104984289445) (lf 774702706844860440) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 1080987063388209228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1153024868632461332) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793297612932) (lf 10939990040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669927) (lf 7822257243650597011486) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 17180983304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058063) (lf 17181409340) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 116559507521576) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 15570108428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264484952) (lf 8707908128071660404772) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120958896783508) (lf 774698305845559312) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029082) (lf 8855301948771138011194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056347) (lf 134154377887756) (lf 2056347) (lf 2056347)) (node (lf 3309867) (lf 1153019372953288752) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8707746011679214305340) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 837753101628162072) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 122606552645644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 96768163708966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270329483274) (lf 900827139132686376) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819161231) (lf 109961766567966) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 6936741458422261956616) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 130857722298476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295408773) (lf 1335372) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 1008900880974053420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777815) (lf 134151424737292) (lf 1777815) (lf 1777815)) (node (lf 17248944320) (lf 1044936279760633894) (lf 17248944320) (lf 17248944320))) (node (node (lf 417827) (lf 7600923328666862616592) (lf 417827) (lf 417827)) (node (lf 12685107373) (lf 8855392020763685584954) (lf 12685107373) (lf 12685107373)) (node (lf 1827023) (lf 17181032462) (lf 1827023) (lf 1827023)) (node (lf 3522875) (lf 8560145030894435418160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 1153029269497610302) (lf 11208351879)) (node (lf 24741897609229) (lf 113259898847256) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 17181597880) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 97868346441776) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892722831) (lf 900827140072210486) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 131951999451166) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 7674692286165279014920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314385) (lf 8707628904894762926116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261021641035644936) (lf 983107) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653868811560468630) (lf 7600896327959819272246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 855780690384781324) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 6567833617236861780010) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192706764834) (lf 116557896908816) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 105015911309471) (lf 954868679756578880) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1098976175143141390) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 1099008063262523440) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 1099008067020619880) (lf 92918464454791)) (node (lf 97318390292645) (lf 8264898036627138740254) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 6051171642093026263048) (lf 15772278987) (lf 15772278987)) (node (lf 7315693613) (lf 16376021042) (lf 7315693613) (lf 7315693613))) (node (node (lf 44533509398541) (lf 12483584058) (lf 44533509398541) (lf 44533509398541)) (node (lf 16174686353) (lf 102265856147496) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898621072) (lf 846754799297871884) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 134706416615636) (lf 1044936279626416164) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959676955) (lf 6346391609265000529936) (lf 3959676955) (lf 3959676955)) (node (lf 67623924949035) (lf 1008906378532192310) (lf 67623924949035) (lf 67623924949035)) (node (lf 614427) (lf 17181376524) (lf 614427) (lf 614427)) (node (lf 3440927) (lf 7674692304856976687146) (lf 3440927) (lf 3440927))) (node (node (lf 26940786663433) (lf 711652312061558808) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728441) (lf 1008916274136842312) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 12349243412) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 855787295641944124) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 134155989352552) (lf 1597579)) (node (lf 101716705222793) (lf 7822239225953552613400) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276696404162) (lf 8855392031758801862734) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 93469494558756) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 12819243175) (lf 102265185058846) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 6936714436824497684488) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013756563) (lf 1008916280780783688) (lf 12013756563) (lf 12013756563)) (node (lf 1089971177395601554) (lf 11275272232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 2097164) (lf 729111) (lf 729111)) (node (lf 1007723) (lf 1153051257985663012) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399830) (lf 7084369458605781860368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 7600959380553625829434) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 134156257165324) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 1044936280431722544) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8781587031169715273788) (lf 13221666949)) (node (lf 15772000427) (lf 7822284261949826400280) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1999059) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 17181229094) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789811215) (lf 1080971124227833896) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369638) (lf 86869472280606) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412305) (lf 7010555456314998652936) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363565) (lf 2097396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3691192343) (lf 1008922877850550356) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 113261241024556) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 846767993437601804) (lf 2023623) (lf 2023623)) (node (lf 141303352131776) (lf 7674692302657953431590) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 123157785346106) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 7231862345302922264590) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 8707746005082144538672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 1153052359242137662) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 116558433779736) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013001) (lf 17181868255) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 107763951239216) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333661736) (lf 6863008542915004121128) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353743) (lf 1153025967338799112) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014896) (lf 6936768495413189017636) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1261056275853262856) (lf 6346364587667236257808) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288604825) (lf 102266795671606) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 1071953475719790604) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 7231916403891613597738) (lf 3293453) (lf 3293453))) (node (node (lf 12282306727) (lf 131951059927056) (lf 12282306727) (lf 12282306727)) (node (lf 1581121) (lf 12885524544) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 7231970431693979353102) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 1062950679075455026) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110512261111943) (lf 774708756306296856) (lf 1153052362329145452) (lf 110512261111943)) (node (lf 130303739125925) (lf 774706002426953758) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 93467615510536) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 13154844740) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750796) (lf 900825489529700416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607917) (lf 8265006128515753967656) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 1062930883167813644) (lf 1728707) (lf 1728707)) (node (lf 134706416615636) (lf 7010609514903689986084) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1532059) (lf 8264852992934283558928) (lf 1532059) (lf 1532059)) (node (lf 94905178115550791936065562) (lf 8265096208204882935862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810643) (lf 1044938474622779404) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 8707746001783609655338) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 756688305382555672) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151800) (lf 8265096218100487585864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 17181081620) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 134153036562492) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p27942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac4218714a3cf022c85851e58b6a1ccc8e151e3a16606428f0d0ad1081477e04080750049453e2d785530b42453a870c4fd21c147760ad913b2129476e407881110921ec638487148f570cdc1be87ab10aa1ec28ecc4f90822141a8ebc4f90a9a1694285510ba2160cda3d4c85f0f5147563f9885523a7210438a51d18b5605e42dc81450aca42442e583ed0329455e27c859d22ad464e38a910ba2161ea23fec85f0ffa14b28b6c3c322da464a86fc4fd21bd473e2da84e50ac6171a8b6c773074645b28e6c3231c4945662ce9158a3971ce474447c58f8e1f128e4c7bd0ed20f8c0ad839f22e945de40783a322ed1fa641b87e8a38f01a40af51c58e12425a8e1c4eb0b9947060798e6aa37f18d438b51bd8b6a46c28b9c72322e546ee1e491b9876a0ff28c1c179230516f62a884cf0b7946de2808598a2e70f541cb8399062a45ca8dac4d100d232328d9c03700ea42cc0ca51b182a20f6c84851af80d232028d6c0d9004946ae27184aaa353149c226514180d2056284dc5b921350f462dc83d1228201340d651418b720f448c191410302009284dc3cd2135462e3de87c310be20443b9880f2316067a3bec7c70ef9469e40591a5908a1db28d1c66f210146862d58512a33f04dc06c80dd025e00928a3d147033d45de8bb83e2a33b0c341cb519b8f7a1f0c42f88110ee6203c0cf85730b8146662dc83d92135465e2dc914387b2450a8c6c13f078a46328c2d1850ee546362aa85af02ee46340cf477b8b5e130c2df43e58ef645dc1f2519581aa129a289c4fd0a25464e0a091628a1f13f428751919022203a8c7c11b063546360b9815a813704f48b140998132002404d518b8a3e17028c4c72107461cb28c3c30f1fc945761d6915ca30b217c40351838b720f440a881a8a3030e9c396464f829e193a0c1c183018e069a8bfc5ab032545562a784f922a945f6849917b87c645e6407917790221f0a8bac123032545ce12385f0a2e30f5c0a8909aa2df15542e0516d90be1ef41f1516b82ee1c842d98141061e0f141be87b110aa1dd40cf5169826204b40125167a1561cb28b2c85510a5458e2d983c102ee067a8b0c30f0659457e3fc881110b61cb2227c44f0fa71fcc42a87d2a2bb1cb48559092a2b70c3c1be47f5908a1fd28acc4f90a92455e28590af21254556285815b22a71fcc42a876aa2a305140b7514f8e5a1704855d0ab10a54536408877aa2971c548a4c80f102221228a3c3e3228b1dcc42f87bca287051484d468b8b6a1a2a8a0c1830351071601a81c4a27f157c2d68510a27b156c0af478780e21e1c42687508c4f18a4313854480bb06ec314805ca277212489cc8110edd44de3008646a26b1824344513381521662898c5e50d051e460df8790a25f195c896c0a1046d44ae09c91298b5a0652893c62308cd44962038489082d448e0df86f1063d44860df86f3063d1f3e40287cea23f43fc3bf511d8c121be288dc6210be1446604e80e90165445e3508680a22b180c87a51138d42191a888c55f0a89017602e81eca16b00fc85a41878312061c012510f887243aa886c6bf0d051d6e427875aa217217c41f47438e86001a843c1b9210d1dc60af874f8e9e1dc23d0c7a1107a1e520e8c1b90c0e0742884c60d220f06e40e8405980b21512213c409084d441602e8544a20719543a0c1b50e81440630881cd83720732414c75901651d0604f84890e81209e2e98789109e205a3c8c11b21b51d0633d88270e821e4411b47498e9220a287fc84d0f0d1e2e0dc80410c2607423a3c7470f1520762e98749103943f634090fb8cb619742cc50f9831a166287bc787109a1e7287ac6f10df143ce04f8251046543c63c48793909e1e4a877c6d30d05074e0dc81d2a1db439c3ac50eb88120104309842283af06cc0eb50e98372181c0e650e7909a1e42872c53706a9438e85981968ebf20143af50e18abe437e2d68512a1bb1d743e6c83d0f99436e3788320a1b3027c12f80b8839706e40e550d78372010430981ce8f0720f43c150d58cd202ac12448198e8e20642e9468b8b5215742e446878d0e175c34550d3836a012c0ec50d190be1dca867c6050c89433637886fca19706fc0bd817f06414326864907c9667012430c81d895b72b6c31c8b32a19342043519082a18f14c4297817d01561662862c6030ded1d36180810e8e97211c424874b0e9a1f5c3b7844d0a520572861c847218320dc3eb50bf8b6a158c27385c88c9f033485d464d8c9e175432650bd8b6a13f42ae8544994707e40f88ca2a17705e40d350b98b6e429285bc6610d3d1c8e39287230be1428685081af08df060c012446988de14cc23450b58812143430784268cc706e430981d28cc3198c3308598a16705ec0be8024a163159c0b850af901242b642a87f2a1572154404448d88e61232854c479095908ae0dc81bb04551fae3a687eaa14f16d426c90a5885a12aa851c42d0b6a136425341738ee6217c3b4416b82e614dc0b54395871602a41244393872a165c1c950a1829606040d7509f8c06191284ec3a107c5426e0c281a8a1330efc84bc30f066d42562ad8714a12716bc2a4859d0b8142460bc81a8a11f16bc26a85550b8942362cf85af0996422e2aa85bca11317a42eb9087807a074a842c11b063d34b60d881c498db34b4018802b18d934b669680291941) (ReplayFast.packedGroup 6 0x4a3e2ba8728a51b1694095850a8cc3103c09185108c57198422441e783ce1c34315528b809a024a944c13d250f02fc2bb52858fd21de2941d1eb02b5454e8a98156909b157442652158be211dc34984a4a27749d489d9214a50306140d7527f806e024a3e9c7d30a0d1dde3bb87e70aed49f693a913b247949ee42385068fd71fac42d46618a52057a251c661094611ea93cc42d094d49de2089268a4eb04fc0af527388561262938c03b084149be31a8710a4db182434150bf8b5642fa422c153108949ae06b84a8a4d3167484990afa15e141a933d0d10339499620885090916498e3ef87f6a4c31ea48e2519ba33642ea35bc509215a20242df4497892e1adc3f58838a13f180c84f925f8bc21be292ec5ab23c5496e0a58024a4b319bc35c52578a6e42ea92ac8570e59494e2d692518a22144c927c60f08451c068f085068df71c042ec86faa49b153c2d291d38a164554856852b23a5492e2d585c8a49311cc24c5247817a0672922c5f91a59490e2ce85bf215e142a8d5c14b0241466e05e8498a3171814211515d83be0d52892c815224944b60ef822ca207440c0af46638082198a881d1a52205449631a8718a207202c2e250f38faa205431a8717888e149c38b50a188e6125a651c03f08452cce302841e800f001c3ae485f806e00ec288485582a6213e0298544909b16a42e34845829a00922bbc5b10aed0f460a883d0908716848ae483d8b5e466a41dc5af23151d2e2ac874a906f16e485047d78ace1f5a417c25f220520ae2db91aa838b17fc0e24825836644b240dc5fb2249205e0fb8ca2902307ec59947c7836a43ca0d0c5b3034107560d981d48b8b16bc2e24313836e0c4a0ecc1b303b107760d981dc846f06d411b4233836a08ca11cc1b5047108d60da82348827101c2094415880e105220bc407082d12662d884988a0f13e428345c38b5e170a0d2c5b3034906762d9819c834716cc0d1449d8b62127224bc5b1092d126e2d8849a8f6f1f1c3db47a78f8e1e9a296c8110a591d9640887648fb320443ec4007907a001a3aac83d0ea91ffe42787fe8e87213c3a147cb909e1f2a3c0c84f0f011f7e41b87de902b211442147a5908a1e923a2c8550e891f6e42a87da8f4721543d1479b90aa1e6a375c85f0dd515ee42f857a8f5f217c3d747bb8f7620ba402c7bb10491f463dd87d08ec720143b14757900a1d5a2e9c84d0ba5200e426882a8dd720ec37545d3902a174a400c81b0ba51ffe40b85d28af720042bd4745900615ea296c7ff0a59001e3a2800683b706cc0ed45bd8b5e16f2920c6030df1067e0a085b3033d16fe2d785be867f006c190431f8de2047419f831ea47f05e40a281a8a47b1c2484a521989b648628c7c1bf231d44fe27e913ea25f06d4897464f8b72193a85dc5b92175436e0df90daa15316dc854441f8812107a212c40908491bd628086f4872b06f41ca41218a0604820e7c1b9039d07b60dd81ec8b9b16d42e645cb8b6a172a2e4c5b50b91171e2da85c68a2f13f428b451189fa144228ac4fd0a2911ee206847a8843102421044238812108a253c5b7094d173e2da85ce886f102c21b4249837a0922254c5b7095112962db84a4895716dc25544ad8b6e12b2190c1bf06410c7e0df831e863706fc18d431d837e0c72842c1bf210906b62dc81ac834f16e40d341a98b7206a286ac1bd21a948ee0129169028605b28e1c5ab238548e62d585b50ac613942e452378246064291ac179246705441ed81af8b7206ba8d8c5b9236142462dc9090a4631a1c917c66f1d0910be2178544a45b132433790708aef06742bb8498a45710b426e846ca45319bc75d5227802a04e2845c5550b5e057c8d3908a8ee31dc4409522581a606141ec81ab8b7206aa911c5e10c8d48860959154889718ec2255213804e44628b7c5b7085a15120c1c5b90305211e2078466901f216c3f0c8110fc11fce3fc885a8edb16bc8b7880f1016204442288490eda211a225c06d0ab6112c295876f82be1dbc40888490e3103363f9852b10aa1dac0ae40c7818e033401248478ab601b431d92128b8316bc2e047d789d2022c0b6854108d9112e27e855b0c76488438b8529108e212441b88110fae1dbc2258157081e048c28852218ab601b431d815f22761c5a90fc5b3027a067a3eac8450fa948768d38156a4371a3415f5213a426057a90cc69b2149485e8a48716a38716d48e151958b7210b426e9194a42b1c2438b50a58b720384852450989f21422909c52b0e2d2cc631b863b16614846215844ca41f04f40ad520d80ce057a905c16b241305b40a483629963119c2a0816c8ff320443fc47678f8e1d9a4cacceb194e07d465847e390be1f8a4afc06700d628320b0c99500da257a0abc1610a3e055a8a1c5b52285481e8d287c0a40b18ec2ab806b085612ec2265203902648063e283e8906b20dc41a51478b66451a429c71506a30d444295145878204f41f1914522c547fe84e918123fb45943df51dd8ab647728fdc3a30e42453a8fcc5532296424a8fbc3a71d2d47d62ad813d23b947ce89d871486a32154420434f869e150c1a851a99012215442991818e424602388d1a90e2147c609981490ac205ba8f7c5830b0a0e5a285c4f90a1545c62dc91708ee70f0484e87bd0f82217c42287731086458c8f6c51f23d714ac38a51e9908a)) (q (ReplayFast.packedGroup 6 0x36da93ac55509a201a42e291a724e94e7e3168a58a73b00f40208510a73716b42875399902a48f29cbc5ad1bf14e562ad815aa72705fc0ca5391a2ca1ca29bbc6f1223946b69bd9377212205e40d58137029e46b29c7c6f90c1e14429c6c5830b0a0e629c5c23b05194e2632e847a833316b409b8198a70f01dc9c2c0cf02114e0e0bc8194818f4dec06346f387321bcc1c9537fa16644a2063c0c708df4dec0d681ab029e11ba9bec0c9019e00929bbc5ad26eb05e40c85373810601dc012418f831e16140cc535f8e421cb29a7c4f31d594cf6268933c8f93198c11444918e5202c495e4475891e124423a87c9082947e62aa85c08f0b18f44028784a3a706140d54a598a6e150423547a78bf234b488f81d88b37166c3d3835f26be29649b991f90b3a04ac8e951f9a6e60d7c2cd87a706b24c9c8fc4e238bca1bf26fac08d269d37ce6fa8df3064e0c947134df59bea39bc1948e22a6e70d7c9af859b14b21e9c1ac85a10b824d364058815265e1c5297ece6f07ee39e22cdc59b185d45ae1d3916a8b370d7c535859b26ed284e1878a9c8f4f4d7c2cd835f06b2284c5c38a630f4e30a409592fc8f4f30a42a7812b02f24a343fd87a726fe4d329a8c4e9022546ae0c091aa9f2309347c853178e2a0d443984a13a6be166c1af835926a228849b989f30f5a28cc1af935f0b361bec1da817f1bf23a542c183b1262e284a9b9d37526e64df4519537582f24dfa9a8d35f0b360d649ba9351270305fc9bfc3b5031d4d469bb8ac926a22ed49bec6fb074e39dc74a831b07d64dee0a59090a6f305e40c9537782561bec6fe5375a6be4554615537394420c3c51953718c7a01c43ab8822a6df127c279449b88e6126a3d6d1c50f5a067a9b6c23b0725496e0a7925aa6d7034c0d553698a9a155c52442e38f3e0b8a9b3c3b3262d4d9633787210e5d4d8e2b184e50b9d47568ea8506a38b05048e2532182564c827f2c30f078a0e9c7f247ada29a1eb29b0c17b032537e60bf83b5032537ce6fc83231be54d7e2cd86fb0b5606649aec3f71d7d45560959154a6b71c841d3914ea6b316844295155827a16948aa53578df63afa94bc42b252d4d562d2915fa2be142a9a9c7830eb94d465da830f16fd4c362a785a5251a1fd4986530f8cf21cba2cdc59b06be0d64987534f8c8613a4234534da2c22ef29a3d347269e4d347ad826d1a894d3e126826304c235229a6c25504ae35529a3d3471dbe349412d8ed0a68f4d1c69182671da94d2e126826504c23de29a4c25504b23eba9a3c251049e34a2913c009244d4d1601e93438c22074a9a0c00b003604e252cc55314b14cfe01f8426a67b01a4845529780d24a5a99cc141027e27da52cc54d0ab62962311c5a30a15188631186210a89113e262844ea64b09541308f64a6373c8498d9054a2970184316822898271c244d2459b98260d7c1da817f02460d640ca859b0b564ce499793250aa6452a99dc13f02b54c7e74a931f1ced4ce62a6924d0b4a4c9c84253379d160fc474b53358a9a4cce2d19084a663168c38490848a131044284532f8e122e12992d32514b14cb68c885be9827048c609532b8e2a4ca68a485bea64f1c245135325a646156c8428c2aa6471c245c452fd8b4a4bf48aa813d15154c862d292fca63f0c8c719531d89be1732609d31d0b4a169c609531d985e0d7c535835925fa2e3298dc3231fe94c662d585caa62f0f2c989c23b0731090e12185f0a61f4c3c989531587ee172a989ca6b024630bc2a785a5251a1fd442b918125fa2d72987c12306be0d6498753118a9a1694842530fa61e297c5c28bbb247a45843d3884aa61f15342d290850a161c243fa8b5f261b215c8c0530b974a01a44d8530988223a828b0c3a722c14c1e2b185ca90a7214c8c047938f261e7a982ccf318ea03cc6d45303885a136c236530189aa170a41ec83d07c54bfe047835d029242c23a4c41b026e44fa33dc7490cf54bf609f9154a5f745943ba52f98016024a97bc54b24c944b6176912ca5eb029401252f381c212b23e4c5d30f914bc626f869b0dc94bbe2c085c6a5db00ec21352eb881a16628a5d14b0b814ba691e914921254b9e2ce85bea5cb14cc25252e383d20092970c2ed25bf077c113480180ce422a3e7c8010f9e104a96ec067257e212489c815ea5b7437420952d9817e067296bc1fd1f494b563e88784a5a710dc2a252d190a21ca2931c0bf24e512362d1848d24c6141a967c7210af54b36384852d8e3214b442452a1a5420672965c60f083d1ede1be87b710b9468e34391a2a59346442e052c78dde1be2962cc410a89494e099856124a54b0e0a48170a58310b425252bf8c6e1c6295ec575091d1c5e40a87d50e2d4a3e337928f09154aee045816aa57311cc2bd52b78a8605ba95ac42b21411ade2ce85490986104435b40d181a20092959c0d901ba0092857c4c3082242bc2df52b188564a1a388c06b0c761c42957c69b10554ab6044816aa5571f5440a926ea55315e492352a78c8613a41838469045e00fc952c613084d4a8e0a290baa54314a424c419f878a05dc0cf529f828e48ea8e2c3c523894a760288226889f10442d1844f0a1142168ea850a8de71bcc842529b8fe61ca294cc69b09494a5e09e80bf02b21dde8d28776a52b1d3c42e52938b56065293cc4db24f14a460a883db0351) (ReplayFast.packedGroup 6 0x51ce0a4808928e30d740b8539f8a9a141c38c840f273d51be2a69258a8db036c854546b828e01f40b6546982660642a33c55728b5519609990de9c47175c71154638b4e154c2df880922ca509ca30c1232891517e25a84730cde18d43ee545d8ac613642e4545b8b4e10448ea54598ab604ac99947dd8aae169c20887170fba122aa2bc5a708224624a2ac7f30a0d514e27085c90a6614dc2538595034d14262d1850893fb18dc31a89fca8a30efc546538785de4e1a9f3c1f927cd4d962d39364a41b156c906444f8a96113a93ec55b24f94fae2a89276a7cb156c95f513b8ab644ea251c58109454ec612893e4a693197c9f55269849a4d22375c54924d113ee27d86eaa53716ac94d437b8c1e0dea9b4c03927614a362ad9368838b153c94641b18362071240dc033103510962ae8424a89f0d6c0a493e087cb0f940d0511189fa4442251c0a70945060e0a281710306477a9e3c4090bd6176c2d693c6a8370bf4a0d544d87464d92a25ce7d07c239629b5c17926d54f8e0bc93e2a8370ee414844ed821e042404684eca7df0bcc0894ecd8812102c2f185db0abe3b3245cc2fd05291cc620493cd0bd6176c37f88b907720bf41fe818f07961cc245cc409279a17ac2ed86ff11724ab4181873111d30ed41e583fc917310249e688c90bb6179c34485eb0dfe22e418488c7204922e62ed85e70d1223a456e88b90cf24092474c5db0022074c9f748c98bc6176c3258caf0c8d23060c593ba8e6323040918409279a0ec4a0d88ed1192169428587f510ae1cc433c88e8a837048ca0d8409279a251aa0dc5a50e42457c464c5490a9a152c4a5892324725102462c54926a923060918409279a506c1cf83b9118a230439085a50e5a216c3fc850b0a9a2322a0dd44b05e600442ed81d3220e506c1af8089080a044c36885e70bb61a02a25c5eb00460c8498f541b8022176c17e83b905220a54883835f0112506c1fe54498b4e1cc4a23c39f031d231ea23866f0cf2231aa23c9310ce2230a9e6c5ad279951162ae85a90a1d510e206840b09c2035c25354418812102c2f185db0ac6139c766c46508ce02343234ceba7924eea4cacceb132a07ec1008ecca87f10242f585db0ac24f1e37c850ea4871c9c2cc49438a96155c4a1506ba3524f624a0d0691f8a1a9c83546b78aa6250449892430d6e12bca1a89209e9f08540e74ceb99d63d3c0f98f189f73167c9e34ee59f722522657c4e92869205e6558ee5102e3b240fe8caea87b1024205856708d550ee0e093bb04de4f221c7c38f0b3150e6a1b8f7104ca3d62a1bc24d04b23e827c8c3cf080124ae7c88eee923b24ac25984c3123924ae49584b912354f362b093cca86b1024205808b0ace119aa19cd531ae6094c6a3543189d20242772ccab198a3b940f98f2c8a2316b4288542f861e39baa16c90508222422a15c0cb08f2129a94dc4e10b9949662d2929b0a1514362669258884b16a4288437b8a1a10921bcc37b0af20de2a14c1230266475c565472b8e5615c439853f18b564fc2a13c5532485509630584268d33131c5e646958d321a542f8542393620f144d25421837e06f41cd481183662042a0fc1bd0492179c012541d9896095c61c541b85620422a0ccc4d04d63152a0bc4390f0950560ff826315b9504e0bb921ea8230844a08479384a21e4a2c4c58b0b124c4aa03c051009a0b02971c23d25c5311ea038aac9887313462381f1188520be2fd882ea8231894a07c05103d9503632a8236a8174d4c05954098ebe02ca9fec04927f9501e1e28b9aa80b19549f241db8092076aa01c657046d500602593fca7ff0bfc39a53fd8c3607629fdc6a127b94fe602593f78c320762973c54925cd4fd60ec93f38c7a20143c753f18aca172a9f7cefb203e07fc7d140b58066104c86e80b4a7db00ac69653eb8c1a09fc34447858c2e1e123c9c09f0f251e162fc878527d300c469647938cae0b843c98236a7cf012c30c82e121ee07629f2c09f046d4f8e1e9936aa7c315940b753df85e60ff29eec6590d014f6e0278163012d1a5e34b84330949028e08c80a300494f662a885c4a1e7155c87941358ac2020409a816ca7af04cc9eac5ad03214f4e8bd85c0a7a3355476f82711f5d117601d860508ba108a342c65f0c1a09fc3424eb19d6e399c3588eb0a79f09fc9d653cd82661442406c83510194ed621c8644995732ac0ff81f904063262655d3b5040207d46554b3196624f347da53b5a76a326a9e6ceed04da358a598cb311e12098c6c34b3184c2099c69c4adb95ba2cc456d8b4a812f00dc04b53bfa77e3b6c6a7826d1ef54efe9df825b04aa34e29dfd3bf1e114f2e68f826d1c694eee9e593bb1a92096469453bb84be4eea9e5cd811e06095c7bc53c9a792096c1368ed6a793352c12a8d32a78f154c264932a9f73252c31a891e9f4f3e9c7dc8f0b04d23bfa7dcc26104ca40b27d3cee11f7209bc7d353c58ece204a9e1c2e705194f06173828aa77f361c12b8f7aa77b342412a8d04a77709c476a4eeb8b360d9a76cced91e3a094c7754d379a6e3c741358eeaa7733bb469c826b1e3d4ede1768402a76b07ec76053b38aa618dc90b85c0a76308540e54a1394262a2a9d7cbbd061e2e1a9d6c60d03994eae2d4855d0b954ea62b785bea74f14dc1e99090a74b167c2df53a38b3e13242df53a181da))) (q (q (ReplayFast.packedGroup 6 0x2b1c98791809003154c2cf89850996423440588150e2a1c4c295862d1002422c5948a7c9c134d6c54f47fb8612154c37d8acd28b204ac0e2852b1c2238243fd90ad06b21d3c4208a7d02ba080c3894b57a9322b322d7cb5725c616bc9cb92898b3e4a22987c85b09664cb28cac70b0bda535a2d7d3810aa6167c2d78a3914be46548f552ff83860ec478352e389d20c242a9813d2976202c8d2815f00c2044a94ed181177544b62cf918116bd4066095862296af167c5ab90190abe438489f8419062a44b4944c5530b8220248b291eba30228e2896d4bb1016469440a880922ca201c3f190d1027a154c2cf918102be1c5438989b100c2149c31684cb25124c0c5d94315876a05fc1e48314a0334064896519582ee1c8427c885110b615ec8c887f9274a11f4283512d8df6167c2a985c11016205440387e321a225cc52f84cb23d651f4293928714ae136c755501996ae52ec40490ad21ca1beca5d880b234a205440490ad100e1f8c868813d0aa6132c90681c50e2a2c5c29383592512406426d8c20a1cb07144eb4b57984e289c2af85ad0b3e154c2e0880922ca46046fc813d0b3e154c2e0880b234a205440387e321a22674265815f0e2a1c4c03085270c5a4c0c9448b56984f289c2cf85530b82202485681c517090ea639083a8983f19f42f84c018a6a43925f1d29d01252e061e783fc96e30b1497182c287530ea49874b2980c244b2565c67928c5275633c80b1091d211e26d94788d6f1adc4ea8bf32306307c3848847024604cc5659335184d2b2e09981230aa64cc2423cc31183e460c5658847031d2b2e38485530e2a21248c893a50996277a4eac6b713aa2fca511c4b317c527564ea8c3116521c245118553232a05e489485530b3e2b2a594ca230aa6167c8c18b8116e216b426185bf16522022565ca5b180248f426193289447154c2cf90af2306288c9748a4a944714142a9859f2665275661885530b3e460c56589d525fe048c51187090e2a2104594d16516524e0a511d183144650a62a985c1101620548d29282a5ff154c0bc8193183e1c248cac715108245945944c1fa3062e2a4eac5530b0216b452d8b81247a21248c893a5211a12cc4ea9195183d2b2e28291830df63bac7434a89a5fe48224c0c8150f611ade5f985a729a21adc5678553285250ac544835b029247c456590af156a159c8f3816f1302048c2659426a85321048569165165250a40c7542b8e12154c38a46b78d6e0d6c8f886fb0e6a40aa35bc7351862169c2a9942b076a2ca442d91910ff24e9425784cb09661adc4ef542b91be4d5a5bdc60b267d237e099818e8d6f211c091812d026604c435b94c30f5a237a423c5531652216c8c893a5096612bc42b88150ff2211c9e685ad0ac25194a1f860f0df217b49eb817b02fa477c08983f502d5211e2a985a70f622e049998b7b0a0e159c045842d108d237e9998b7b11be10b4a1548df91be4ccc5bd91df0ace10b423654db81ae0b12999cb81215e2dc223fd165215a169c2a6850708fe4ccaa6cd46b21655346a688ad6a9af10b48b7942b1089535630886f8a9a3534461854d387260cf415f54d18aa6169c2e0880b234a53445348123241d534653485a70aa61704404916529a2169c8c08bc2a9a3169c2a985c110124594594817f299a533e2d68196a99b526461654c98cf24202594c39f076a0ee4a648b29299719e439554c98b4e46025a1c6870df62d0c33c8eb8968752645a146eb8b4e154c2e084f90dd620248b288070b66169c0bb87210af611fe23f8728892345943ed85a70cf2124218ad2c70df20c541cb54c7a1d6145a998cb8b266230b2a62c4af08d9271e26189c6a987142c5db54c18ac25192a5fc3cf27bd44b61ac912ca97b12bc99654bb8b3e47e2a5cc359060646eaa5bc59f296b483c8d391f8a96704cc929885f02d952c60bf83b7032952be1d69495295b0d4438954ab87860f045af5451a8a22a7aa54c3ad294f0f8c8a387bf0af252968b294a3875a1cb2a4cd4590a565262942c473017e06749428498a9430e8c9b2949fa3fa0fa28a2c3a1228952761d582cf07d14af62d383af07d21efc3ed91650e5e15c62b892bca937183c96354998b464882a4bc12f026e0092a4ac66f0e55524e5418b3f017e266aa48c3510e51523e0de925ca91b137c34d85c90a6612aaa45c4c5099a26caa44cee724d23d827efcffd1ee20dcc7ef53138e122daa85bc2bd058607840f190b3216d3fb60bf83b726253f9e0be81949efb3f9c7be8fed06e640b27f3cfe71ef20dbc7b44fe786ea0dc47f354878492175c0e95485881613fc2a247018a9a1c0294fc537253d3dfe80a9027091235da76cced91efe09941268f889eff3f5c12c8f629ebf3d7c13582511efd3d7e7df825f1ebd520e2eb85df0c9504860a18120a56f14d495b52098ace022c90492baa903160c2cb8190a87b337c82d82011e1911e60be84790159232604588c9287951461e0945088db11b42338605084d51fe2b3816d02de023c1b1547d8a9a1c52a3dc5cb0b92139439b533389f2168c3a247d38aae169c20884478fa6111a93dc54d26661c54091884102da42b42a0927a8e271c4c28e8718a8f31a6c96054778b4615349674ba196de1eb45d052cf8c6a1044380c7010e3147160bb92cea3271c248c991c4a8eb4f34a328135249d) (ReplayFast.packedGroup 6 0x4c6a7f9d36725c61e448288ff306463c7aa7fc6a107721a1c75d431582460d649918b89062a2992a7ed02726ce40aaa7dc3b90d0e3ae2a7bce870a6253c617186a10cde53c2a79c65f0d0153c69b38e84a9d7180c92f8646a9bb1804322930f8bbe1a02171d4eb29e60f7c0cd82e3261e53dca6e85ab29e14e8664b93a11cd553e639982ff080953de98783df03360b8c3998ebea9eb1c848af54f3a61e0f7c0cd82e30b5615749d5873329d64c54a78d393178653be1d38e94a9db0ee485f842321d6182c45c54eb9d0e4c3e98786faa9230b9c5c052d1a5a24e3ca378c2c99d719e467546ef8dde1c9a987c3df03360b8c2d5855d261e4c549c99490a9d30784114549187be066c17193ab261e0fec2d5855d262a1ccc9b3813729d20a54308910706b25242a74d4e70b564d140ca817d04924d1c5a654e78bae179437c530f87be066c17193ab0e66048c98794e714d204f417391bb29a24772a73c3b917860e9c73d5367a8564472987c3df03360b8c9d5873325a24d9a86fc6ef0e4e175c9634531a1be14c4987818ea9cb013404854e3a3c24afa987d30f29c30ee434394df8cde3ae2a66ca5f0822293a298c531261e533453454dd8b3616ac1dc931507ee1a1c2b190810c9a19e456d907ca9af1c2457454d18e122e2aa67c72115ed531e80d8ef90402333aa61c1e10459408e7d0901b0d56408aa5bc3f7031d437e37d85318b5a14c42ae90df262a063a96cc13d25b152465e194798f5a2e2a86fd0df031d4e3e3908bc2a1bf4c3c1dc90df0cde4b4633c8b4ca1bf15748d08425261e3a14307942b0df114c61ef819b061a19bc9c0938f261e14c475d50cb8e422ffc96850298e422efa32dcfa520521aac81045318b5a13f4a1594490d021be432e865b21be438428b853121d61664865931aa8b31bc4a6a54498c12182c28b542b8bb21794340538f87be066c186866f261e0ee43438ebb261e0ee41ef819b061a0fdc9185381a61e1cd29b3c6871d094cce1d88557262d4c3e1ef819b0d420b8c94fc733238b4eac9ab4bff8b664712593cb27261d2ed62a6855717fd2c9e94f876d031e1bec38485a7073e4ccc1fb83eb20c20f145938bb50cf2153498b533382d64ab404081cb0df64cb294fd3cd0ac2519430785ad287e0ccc18486f90bc217b49eb817b02fa477c0b6816b0226051c94f835f09d24e740f6864b102e2bce3d68af2a61f4c3c37d8b890eda0d6c0b592ad01024cc60e5932d96922c6c994c1c31df54c3e9e6856128ca183c2d6943f0df217b49eb817b02fa477c0b6814917110b8e171830d261e2b4a993c04d0192525a987c9f90246167ca1452a789664e92944c08d254d1c4630681d2862b05048ee430d85c60c3438883150aa6167c2e0880b102a4c9c38a471185c60c3418a871125114c0ea488714a3df035c85c47118d6e0f242a9859f02464c0c1ac8a07065e28648f7897309961704a1388071016297c86887e3102a1f5427e81370e2147be44b8899076a048c18494b10b5a47bc9a0922714be046c0129427006e4c2e2578112865f0ec419792fea6070f241da85530b3e38244b984cb0b822024248930b14311c4638887150e26293c381852b0a4e18b42af928714ae45bc981815301214c2e17f91baa5130c5494440d181960342505c0d7021d0cc68c092ff14150cbe0e188570f4a0cc218ac553024652da186ca650d6e0b8c18a817f076a04f409182f50796169c2ad815b0ed61e8c8b292ff169208ec9b383930e360c34394832f0cd6070414652ff8cf20ec439552e38c22441a18ac123062946561fa8e88862b169c2ad8bbf2302216c89c920e85c70b8c569831505c6465484652958b5a49e687094c6a4d7182437b5195a32a29928f5c6fb205546563849459272e30aa896cf7b1eca098476d50e5886a12b2846c7ad177d0c56171831515a5422e2d68598862b0b8c18a8a649c130c241fe431585c61adc2ad85b30b4e2e2418a818f076a2efc0bb87212302214c42885230af611c42398c231bf3138c34d926a984f16dc216911096532d2497f8b1a862b169c18a8b29076a309a594c3150b4e2ca4613c13d0ab62efc60389dd00d2460494a815e97c716b45abd38f21bd2ca60bf94cf16510c5618a8bbf0e4205dc2d3813d0ab616cc8c0885310a2148c868857b033a11c423980bd24f2308a18ac315165352646154315a1c244fc20c83148ff718ec2d184110e0118ce05282c48b5f037c01242e385c6154c2cf85c110162054a1542e385c627e417186b70b5e2a347048633272e1fea319c5530b3e2adc26185bf101620548d287150a56471c4c242e38d6e16bc17185530b3e293c26185bf101245948f593970c651ffe5f1822e8edb0ee40c74633949e4fac52f42e38d6e16bca5d88091016459440a8b2916ae03941848c27272e154c2cf91810e2a1c4c383870511ea23e45d2876d0c66512457b86790cda0d643ff82e31cb1309ea5d880b234a04f42a9815f29320c2440a86fb0e2639a4743820306b22c5a5abc6b70b5e2d5c2d685532976202c8d2813d02be20248b2859f230237e49854b57a976202c8d2813d0aa6057ca4c8809215a300c03490e4965352ec4049165184e16b46fc912c90030ee445c45af8b5e27e42d78a8d16ae13f42d687490abe438489f8409083220046fc84e90aa61be48ca859f153e)) (q (ReplayFast.packedGroup 6 0x1ccc0b18af31fce3fc2579d3f10e66025492c813302c61bec8f9416382460e7c1dc92d1162a15342d1850b0fea215ca4a4053a7e24964099820d0e6602548248131165216ac2b2918f1fce4e0457985b502c6193409680528e1f17549874053a4861bec78d81b9220e00942ea85d900a61c3c6298544a0934fc4399820d24b204cc0988b290c9a02548c785ab0aca05c40a38fe727023fc457986fb1e353fc60dc91070bb648ea78dcff120920c8c78d53818266048c5a0d4d116812ca6210864d0df6048c1dc83f91d72072c59492d0a4b316ac2b285c902d6496422d93cd1d354cc6a4790b30bba06e4996c5e90d024f0a92cd3f129ee3a6a921c5e30bd61c3ca42510b8bd6179c2069242970318843224b15970a1eb45dd420da9e23a6a04ac5ab0e96513c098812d02460d6c8f886fb029215940b885ab0b924fc4399820d162a0fcc083915d00a2025423082e71d3a4b4258ac56527e216ac2e48733289e2c541ad8b809d3b3a742a68623215a210495f866f299e496274ecb170c6e407a5a0d335185908362b293f10b561724399944f162a04b40a4835b02e22e041f9820d22b92c56098812d02460d6c8f886fb029205c41dc83f907da3ae48ae81df03964b4458a845b08c22ca6594901b1ae212248074b298c6e2b7433993811fad2c5609192d10df619347598af38c6a18dc58446f38a9a4212115caf30df608ac75f432f895a1b14253422b9d3a05fc57982e316520fc41ad835f04564c8c88581230de64c4458a832f04762d02885c22b031d3a7657982e316521bec1ad8b071d3911fe2d981770e4211fa594cb290e694036192910a96532bcc37d822b05c640341e583fd060a0bfc0c7813103962ca2806caf30df608ac593cbbf074e3ffa115c22b15e64d5a115c22b07da0fdc57986fb07720ed41718b27201a4cb40989330a65b052495b816b02de0d542b38051012a00e4996500d85c60524806812d03be45761aa834f0e160c82806c149256e4572593cb07201908ae57986fb07be08aca7086b684572bcc1fb82e30e620fe437d83b9076a2c9c09681312662022408981090dae08b41158057019200929a8c08b26a1478e1fb88de95e70b8ca7f82e30ac204cc8f182e329e24f342b094650c1e04cc9cb85ad24a643aca5988df0df200ec0a485e102d62c1c5c4864b07d650f457954ff82661584a7b91e38e9251ac9e6856128ca183c09985ad287e1be42f691e2a9ef04cc9e6925311be00ec1fb816aa9e304cc9e6835f02d6023c01d9252a54b010495254ed884200fc0c754c38842107c875803b0c0a08baa37c069192d5056230864ca78300f4388536d8bae1764393531582360c828f9d18f263d448e2ad91f3224549968759444a4631bb437c85d50e1d48be2ae91a1249e10928c5c45b10be108a89dd0251f461ac480f48e985e623a274ec3f11d39448e2ad813d02b910c62189110a16f43542cc50518cbe09227f9c1b9037a0a2a7efc3231df53ae61dc8686960f2efc1e28b889173019c31b913a8e4b18dc583465d8e6a1012298c65d0c1616643928680862b11648c542f983d20d5a171c53105f20c5417185ab0e970ed49c942e382460b8c3378e9b0df63ae43508ff30e9642fc343928d0c9a22e47ef90768e973a6c37d8eb905c619bc0918ff3244e1d2a7f9cebf07f639a47f9946f249a1c8451c4ff3962e0b644eb474b8cde048c85f82fd251a025c45c811328de12bc58b8a5f180618dc9f2806d0e953f7ea378637162d3ae62cd8e9b8df63a1a73ac3b90d0e4092675c2ed080922e633785a70aea1c845dd8ba5098a499218ac53105c60c5435087351d7d0c5637d82f98a620b8c33785ad062a15749d582f9262a0fec1f888b91cea3ae409b85ad27264b8c14a879125c6539c3378cea9ceb0b8c17c88b90cde3ae417c835905c622e49d583f107f616b42ae9315025e19bc8918fdf26da19bc14a82071d363fcc5af8e75066a38f27f9c3a71d253f7e9c9934529ce33ae0ca817d049233ac7be8b2a91734eac1f883fb0b5a157498a86a10d0e4d9ca22860b27ba1a0432f828b0f16081c15f42f99fbe04dc17c88b905c61a8434393672212511430586810cbe4f0245cc2e307721a84918465d8c16197434042f9917215749e3868b025e04dc2d682e30cde1a84a7894451d721a1c30582f91fce1a0421185e908b2116ca6180249fbf48bc17148b991724eac171866f0d420ed41dc83f907da1a1c75c86a1031615749e385b5026e16b427e94e721be4d142cc90d51fbe51747f94fdfa13e1ffa45cd3ab0d1616d409b85ad09fa0b8c33786a1217e138485b8fdf0c9a41449c982e30cde13f42d681370b6a4eac85f868b09c21a8485b8fdf0c9a414481290bf0c9a539c97188b9032a05f41248ceb15b6406a828c3b50772062c1fc81cb20a23f5c83b93819b3e505478e5051a9ce437c2cc847b0026029c04b81089fbf0b8c3508137216e15749e3812f0b5a19bc828902527260c0ca73879127024d140ca817d04924d1c7ef8b2aa70322e47f381b926374e1c01250b78d0e4d9ca769444a0a30c0c9d5813705c619bc35083b50772062c1f686871d721a8434584e10aba4f1c2da85ad09fa539c86f859921aa3fce23d801d014e42da18ac531025e04dc2d682e30cde53dc9c0831529fe4e4c3508ff30d424204a1583212212) (ReplayFast.packedGroup 6 0x4a343a5896b12ca25a42088473085612c424685070fa61fc43fb863b0fc643043ef84990892122c06080c3005219e405990bd00dd1d2e275874b07121dac33c8a0d14222174507474b8e9628c45158a2f10bb10442588e9f25963aaa3f0c3c123fd19b603289730b5619b23b5d28d0b4e2864a668a5f075e5154395474ba51a293ca2b8a5e8e53019478d89728e0b12dc24c4631898e11cc93145d3885611cc262885110b621643f187d9106a126490886bb017a018416381088897019452243898b5652c2196c55d2341019692f806485c70b441d583e880cb01941718389065a0edc35086870e6e48a21c4c2e300ca0e241964419875e532a196c17f22fe048c09e93950ed645943d185a7075a1cb474e832d0e360ef48ce438980ca0b8c1cf83b708320e241b2844b1e363a6a225c85d1349106609e84190ba6131c034913d0ed61244a4c8b44883316ac2e9844b098e10645a6444b8aba04f42ad85d3098e112c034913d0ed21dac8d2874f21a21f8c8b287c110964ac41f48719059e18b456e8b3f214219ac39545d3966a128e97f91fd293910660588679059e4af21c4c13d00ca0b8c1db84190df63a741de8389057a2d0a1c4d49913ad0af60bf85ab0b6a13ac17b8e87187e17241b585350a6e077c1ab8389070a166415e84a3057d106609e85ab0aba3c6c4ef89cb1336112c97f899310b644e40ef82f1272a1d2c091939d245d019603284190d42158c85f85ab0e6e171c25784d9137e174c5f34419883252645f5441980ca48ec171813d08324c4c23a812323b9106631890bf027a11d40919395137e1da43f190d123ea149c943891508322fca318c4af109a1cdc85f89bf096e245420cc41917cd11d60bf917e80cb11d4171863124760b8c09e85a70cde01943828b2c80cb0ec403246318d421cdc2d58f1b29621bec8d14475a4760b8c23a8631165a26fca4c85a70e0a2fac2d58bd30aba19ac09e855b098e01a4225815f0ed21d3c86887e310964ac438c862d17e62c0c8508be68e0b05fc09e85ab0e0a45d49ca47058ed21dac86891650e5215e438d921f077a3fb2318c2e3209211d62d594b123c62cb2032d48b0ce6156c2d39495262e216c42b87070e0a44e43f087f9102a071438c86350c6226cc48088fd02be02c40328474a47748ec92fc56324b316aca3d523b85c60edc59691e3209304f482489bea3e7459497f50498ab62f4c2638069092241228f1cf1b0ab6245e48b87f325fd452e110836aa17b1d6c3a9476f80d202fc2158777227919b606b948c8ba719bc3b742e38ba60b8c336449b85b60eb424d466da28a52645dd449ba93e5252171c66d217e174c8a289b105c61cdc5e1884d0cde133426c876f17650b8e2e991450cda42fc4d885a705c652ac47b813d08322ecc05f84b70ede19ac33c8b2b05d6429c24d868d12260dac57b82d51cb1429e3f287ed22ca1df4a518579033910663a4855d278e10b434d946d214e211406f90bd292e1c2c21290e108321be2336c5d30b563c6c2ae91450b4e04f44d88ba5075a01a4263844b227a2bdc3b4876b0e9e43443f1916510964ac4a51872b0e262ecc335862d214219b49c750a185e2137c34d86e0a0931dac0af45218b6611cc05f84b7250a067429087450ee9245e2d38beb23b22f4a3b7c5a7027a156c05f876f0a4e4c0c38a857924ce20fa3b7c0bf08e6169c94284990af24e443f2466d8ab601a431a876e8ba752645f58f1b209219bc33686750ba62e6a489c2eb09ca190c37045d38b4e04f42ad918110a6244c48b89bf10b6215c3838705227220542e9815f241a1c6440f80690c7941263c385a7027a156c98187290a46214442d8b9b137e43445ff913902ee0674238847302be02f45f3806921462f4a806c12b22bd3fc61268f089e374eac3458b4189d61cda3c3c72117350ea62d383a88a170f0c5c442c9902201243c3415b85920fa2088c1110a1628840a0805302b62902285c1110a1521761e18b4107c61c2409e923d201a47d2285c13d18a62e240adc3c31d3904465328c532932014c09e855b08c2044439f8c31185619bca5783ad1d3a53f4395862d077a0dac42d885d03be44e43e2913d02b60fa40308123058e0b441148b490a163fb2088cc5300a604f423083d529321ce461583ad0b5a044478d83b705d608eca6990009e370eb4a4c8c2b0ab62d2497f885b10ae217489c88150f8a056c38983e9024618b416382c90dbe2c6ca2481df0d12197c15f4111875a1a3434d8c231d2e11cc1d685a70ab60edc5a492ff0cf2214442d885d262e1f8c89c87c50a4e44f41f4949d093a428403082c713ba02f425781109d3b169ca544c5380a62fba5a0d3990f812ca63f487f6962b2efc1e08bee88c3014c23047b78bba17b437c474b8ab6216c42b9139102a057c8a587128a174a5430892c688c32fbc5329145177d10c62ea925e85c704f4a54422b8abe44fc8708419278e1be42f686ed0e924f540be90b3108a10c2106cfff06523bea0b1c7b7230102562ed85eb0df1014e171822b27e216ac02983f727264fc402991e306be0254399816302462d0458a854d0b464cd428594e329ad058e9f894b700a716ac3a580950b5615942e493f10e66083492c81230266014c0b184610df63a745a04af38c4e07b20b1c56502e2051c2d59259026204cc106809527e2)))) (q (q (q (ReplayFast.packedGroup 6 0x18bc4138810857b0af409d83df0ed61bec2d58a470aca4fc42e487370dba0eb43b98e951cd227445d882cf076e2cf2523ca5322aa30523b5c2bd02760f7c34593ab0aba16a4257873728f6137c3b593d7296605fc0a494ab066d1dae52989d117f61dac60843d587aa0d9215ec3df057a15942d593f11682172215ec13b07be3c6c37d83ad1d7e3a5419b87731d0e1cdc1de8bb1057a0d9250ac71306a21caa508d1d5087614b2507c5a5231128365068bf90c762c3a506c6370c6a2c121f2c2db017e0f924fed17911f925ae273868a92cb088c75249018aea15bca5148fd8b4217023eec5a10edf154c995476b827a1dba392d201109519d6095924c866f0eb41f187c1102a47b4a548573228d04ee3b583df066e04ec39c83df0b4e0eb43928773162a26c42a985c1229e132c404880b102615e48b288150f8a1f7439587150e260fa45e1866b0a56149c31682c7250a1b7c34d8bb2866f1dac1ef83371e361ce42d383ad0e4a1dcc75f8e97162a23d447c83bb0aa617048a7824b05d2201c404880b0af21c7c38e8d1f1cd643448b288150fba1cac3898715178619ac33a84890c5a14ac38386e7103a3a8c0ce84e90ec2484c927413b8b7604ea3b5c3ad0b4e0cdc1ef819b0ed604ec2dd85530b82453c39c88071012202c40985791d123a5c8689165102a1f143ee872b25fe1c4c38a83e90cd618b429582c7033a23f41db8b4d29261a6c36f48fd81ca4f9c71f817f076e4f5c59181df06d521767358c9703fa38d2419c23b051d1c961d68e9d07c61f042bdc51f23d1123631a848c866f04ec37d83368a1712cc924433787be16ec088c7391d7d014e088850b0aca0cdc09993cd0b5617248d0860f231605b40a4840f027612bc029872528d2063c0ba817f073e15ec419885d11fa43cc42b936491fb1eb45b0485d971e5254879885690672d9c3d68b968af716cc26f93130b4e1e1c396885110ae205438a85190aae15ec2398bc88e4b159409993cd0b5617248d0860f231610243a4856502da051c392433782760cdc0298bea8fc3159492c47df98b214b2392c6f90bda4972336d3cd24a604cc01d816a8c4718d4392438b8e6e4fc209dc0530222142c9f887370c46044428585650b56172426f84e509d60cdc1c5813328d252cc0ba817f0276063ca55839f228d188e088850b0aca16ac2e484df09ca13ac19b814929660e2e60189d70cda308219bc0530222142c9f8873700a60cdc1c593130222142c2b285ab0b9213ac2d1854d095e16ac2728715108242b428384111366214c3118b9a87170cdc088850b0aca16ac2e48053071626fc273947309d62f4ca3b87de8717014c19b81110a1615942d585c927e21cdc27284df17a62f9c20886311652141a19bc0530222142c9f885650b5617245a0838b0222142c2b285ab0b924fc402987e1066d1fee2088506866f1cdc26f854d066e304ca2d89ca866f0cdc5b9866d16f91f8628585ab02221594029947a8717014c088850b27e215942d585c91682014c088850b27e21cdc28281110a1615942d585c927e2139436e86fb0716272c20885050ff6264c1ae94c320250e2e28281110a164fc437d85650b56172436886dd09ca168c7438e6906ba0b3c16a8add0fc22c242088ea1084243aca768af702620a3c1c581908fbf2f3c3fd8b008e0b11cc382462382fe153485684910c462cb409187d68fbb0eb4a4a433787860cda283c54d0b46141a19bc1410e1215342d19085066e1c52217c70d085d1f5e1db8196866f20fc42587a90f8a0cdc19283e28eeb182c20f46698ace04cc3a4946b279a1024334476b8786050474e474b86363fd4192832720aa3c841dd821b0392071c2138a588e8b0c049a84729876e063a38cc3d51fd91c5e90486430fad1c061ae92ac8cd342cc9eb45d38b4e4622285c0530e7204442858c0726ae14969e685ad0ac204cca32943f0c1e1be42f6874929b24f5a285c0530e72044421c8c530ba6142c99194671856149409d8e9c8ba710e40a485250df640ac1ae8c2b0b46104458d863b0e0114962d685612965128e1ee8fef1c320c9c786411180a60194088449b8e8e1d7223dc1df0451112e2b184d90b8d0b4631b871281871c2450d406f8cd211ea032c06f0186112c032849b14d101be91c806e818701bc03290bf12e501be225806500de0b4452780c3251a169c52f8a57299a18c459485068187030c2e98a688187030c26f84c7075a1bec251904114720edc50c42d180de112c03282d10e2e293a0d0c0bf08e6169c2d9817707821c840d085210eea14943a2471780ca1c5a336c5570b4e19b238bc5570b4e295c336c0bf0c621f9c8f490a685a30194527844b00de0b442e9c2db098e19bc31a86bb1066123640a85570e310b460328a6909be1a2a061c5a70fc101be2d3844b00ca01bc061866f0e5219b424685d31492291c27c8473219628ac1c48687141a0b4437d8fd7295e0bbc4fe45d3a51a19bc2d38635098a1d2c3b583890ba6517c20887dd141e1c5c2ba83af24a9174e946866f0c6a295450885d3075e52523b5ca3128be28ba3a5c6350cde169ca2694570ba62952336d28d0b4e25ac9678964891b01bc39b929a891718d475740c380de112c0328a4b01861ca452d40c38aae169c20894570a0e28d43fa838910ae106450a406f8b4e112c032866d0e52) (ReplayFast.packedGroup 6 0x10ac25884488187030c2dd80528793015c0f6430d8c161824287406582aa0192180c55b2599032e1008e34818704ec1868301018604ec065817f27ae0f242b3808b08da10ec394808b06b61bac3848b78887710ec380446d81860f24065817f27ae0c0409d8c150116159c0bf93d7076a16842a9843b0b7e20244059165102a4bfc23e87b12576479c0988541029211b459084e905fa197223ec35b265e1dba21dc4c90a0d0f2606180cb02fe4f5c37d8301076a04ec23f847d0a4a0f245bc870908764c447ff812307621db459743c9876a0f24a5c8e090c9a283480f4525876a0d6c1af85250e12296c988452596da2b841158b0f109111f60bf93d70df616cc29283b5079252e48dd8e0905fa11f435b864d15b61a1c33790768b670d6c292c5a10aa642bc5b987090f624cd4420812322ca1db497f8b3488ff030c065817f27ae305406180cb02fe4f5c37d83010b42154c09d847f0a4a1d2c9a685be8a4b0ed41e494b92376382417e86b70c9a1a1c337862320ed11fe2d0855306b60d7c3a585bf0ede202c384881516de08ac57140cb8602030c09d80cb0ace022c292847f0b661c5c394d2bb23ce048c0988541298a509a38bc5670b42154c1ad86eb0e122d5439083a72302457c42d885702461fe440a939f02d91bae2b385a10aa64c448ea876f0246103c2578cb08b6711fc04585670b421bac38084af0b664aec8f381310a8211b2380d4630cde141e28386b68b670d6c0458567095e49ec3848b5e88ff16cc1ad847f0ef516ce04585670b42154c95d91e7026215040a4846d095e1c5a23fc5a106b611fc3d68b8488ff0d6c0458b590e123ee43b786b7095e0c2408940cb8602030c38085050df6032c23f872917f510ee27c85a10aa616cc21d47298b42154c5d88721074e46048af885702462054956822b162111fe2d0835b06be1ca423f8b5511ca280223fc7ad230211fc57048e589f216842a985b316aa2bbc38481410c762842394cb9d0f5a2db2065c5a10aa642bc37588e711ca1ca447f82fd0eda048c0969427095e12cc0898b9f0196043a47fcb2525fe216c3fc91d7024605ac956808115da072c994472986b62d4c38487ad0f624cd4420812322ca1db497f8b248e030c0406187290e0219b460a47018b420d6c380877b96ea1eb45d44729860216842a980c30e5219b43a585bf1012459494e474b8986300a394c5a10aa60d6c3808ba109861c5e2df876f10121c248b2918116b11c061af835b279a530446f925321d6183c21883f50012020432581ed0226205c25794d70edd141e184935088fb2b2c26486b68603030c09d847d024604cc0968beb284e475c85687f51082215c1808bdf09924bfc35b874516590c062578301178e133c1158bdb15f611860448460860312bc2d08553215e132425992ff11fe240c35b8bc9165a0c043a681130197032c8ef447d818604ec23e817f0e522cb49eb86fb0a0e287c38b873f17b61a1c33890808a0f04ec061847d02fe4f5c2838bde88771c240a087b10ede475441f843b0ff9141e3948b2d0aa6245a23ec0c3027629643bd85070e0211f45c887ad16c51c0637d808b0e2e482495d947f0e7e050c3a58e1a8a0f16843808a8908fa2e445e38afb230211fe31d94ac88fb13e42d08553215e2e3c8c0847f10a2216c4048bff0ff216fc23e85068ef716842a98b9317ae1eb48c08b6510b62a248c8877b179529662d08553279a53042b08525249e51d43368081033205241dd836305f6044c25785bf0ede2024384916523022d4250fc7290e2e2cb439f868729912806384876e8187030c09d830d98a63062061c0c30276296458a8b2914a616842a9819b061a19bc26485bf28c6202c40a92bf0f622804a5c8a1e9653030c58a817f076a44a258aca5902762912587d19106b929662a980c314b20ed45248a5b8246063a52cc5a123f220248b28553018604ec52481230e522cb497f8bde88c30c1c08940c388c2030c5294a558b2a0652525d37d0211118623080c318311dce335943304be09ac7ac4461818616848fc880922ca46045d8433187621dca0cec3f507f23a220bac5a52019030e0ba84610aa6169c09d819b061a13242df880922ca067419883b905fa202c40a8a4b2302030c38a4a4b8d4219741ac9181257e27ea0cec5530b4e13242df880922ca19bca308a4882eb04ec52284610aa604ec09e94bb100e202c86891a51492057c0ba812300c21bec75f8e870e7e0dac0c78307073e0424954914e82eb16b4a5d880b234a201c8688809027a29240af812300c247cc5968a4b03220dac0ba8e89033a1cfc05e83010211292e17d8191021205d49234a498b4252d2523c5a7251d24e62ed8024926b481c1f4482782464c423b9c6710e551dae51784b1145518be25892b486bb154c47e422b8c761c4a09dc3ad04560f7c15e873902760cdc74483c30c5e30645bc89d10aa623f41ae881316221f1433bc2d507d118be1ef82bd0e723afc37d833707860eb4115813b1d7e3a2460c8b790aa623f40a4835d1016204c09a92e3162220543e28e350e2607fc1f4422b87be0af439c8ebf0df60eb41ef82bd0e7204ec6208e971d121dcc49a893914a630641b2836b176204f42ad85a111fa453c0ef83b728522024405871f0e3a38fc59e812322ca20548d2822b0e561c4c89e8bfb0cee)) (q (ReplayFast.packedGroup 6 0x51485d82a5247d457e2d2854b22bd1d963b287c2a2c74604428885b21a246448b1851f11f9494e1da92668cd319a49295255a71a4e4a926c1bf03760d3a869c61b0cae4932412d0ff21ce434c2e888249d8f495476381fb15dd49560e0820115dd31b60168c6ca43b180434045c1a43a1702902d0d50cbe44cc1244b5d87860f045ae40b98caa027c05c90ed046d209e3848826a1871404190480f8a9a168c3379311262e048ca23448fa5fe02c4407848e9dbf0f1492a47b3a18648123d5c145034d15ee76f899886fb0efc39083ad061e1c241be85732946214c428851f24c10df6384837d0f5615ec3d952bb82fe064295ac97d00a626d2958cd0b01ce3202957d42d12054aae86e80b8a553110c05a4a0d80a6283294ed29d1c414a8612f8ed0a53b390412b8d0aa4d306ec0de82c09dbf04ec4bb4ed59daa4d2c9348f5a9dab3b7c78182531da908361068e10a51f085c87446938d264b02943c02b03b6447c696528585064da293dc5fd04e24fa2937d1a5238d499e2d5938297af2f5c42d52638e664d8a92ec3d307f942ae85593a48e2f16842aa871720ed4966384900c82c71c840b152558e420c3c1d38162a4a31594925523787ae48fa917c1512121454e1ed9236a1630f4c91f407d828e01f4858513790be4942783c5a910be48ba778c12b22a51f3e20387ce9c93512c73d4e338796092237ec481087e104a18fc64d0c060c7c37886470c42157c37e44d78d4a125426b4e15864e38ca6ffc2391d160dbc1ba8e4686e737fc71a423986de0dcc724405d813e195411c405b80ba07b402d85449c1b1b3c89b46998d3226e2700cbcd09762f823ccce010f3238541918e0c9c03380478383251de1385670a879986520c9c7f4476381d6342a231d3bb279209cc12e8d22818b05a423180988143028489780c50ec61e5a3c7c78f0f3249360ec8005046d471e2ac91c68147044c0878195031e021403c80a2a4931ccc98e52478b4a53d291dc123289d46de85691b6830705140b88183020606060c081a6a46f054407081aca2a7454c28452298256454c0e2458589c216128c5d4c1279a183c09985ad0ac205ac8c5868aa43f15843349474a42f04cc9cb521387d60d92908c33b0635384e70983271fc5483e0f981fd1e6137fe6ff83271cf1482666e84432071481e23b84aca4071aac358907ea403002c900514987964522900c0a5196147ce25e84c9157147c61d98acaa3d306e40dd835f0449479e47788dd12961eb445451e38e121f7207fc4cb0162170c9e280fea29f453c71251dd846643c40eb401d803e00740098e1a8b7b154c31a92170b79476e42d919125cd24e60dc8939220d4756378831ca36f48dc28441a582ee05041e281a4a2b717dc40884130f961e22629cc5305620a2a629c03d22120ac41484529a2b6314a226c51f0a5211327ffc06b098e3232319c63304913f7e333824896fb3f847ef8ffe8a7b05ac0b881310a7614f40a38b7ca34716e40bc8b8ea34304c40c7519d86b647c28a8d23f26f20fac8a8519384fa0e1485083210036521a8c6c03903a145d60ff93e89def3b7477b81f91d8506ae0bc81aaa2b7456c8ba826104c636028bad15b1aba09b49e8515b84de09c41328d5498a7456c6298d2504e64f42629c26918a5456e7738d3304ce3c0a8a7ce5903fe3a0a313c62725a50f561e583d4a2930b9c1d983fc8b87167c26585c2a27b5334529512989fa140437f512582f2440e1da81948b0b0354a2985810b0a129c87bc541034d43ce300864aa15f180c218864aa14f101c3c4878d0f961d0c3ab8413015e01c2850c00d00160e1413e8249213b1794190509382fe44aa842ce891cb20fe473d5077877e4272824c2db24064c02806c55326b13fd62d085c29dd73bac1b24fb9a95651425dac553176914262a585089e97156c96e4f1b8a964aaa74ec55b2505386e0cc937e9c33169ca264d29878a456a671d0930b3a46a23bcc5a1235223f22bbc8070ef21f8c2bb4cb1852244241454c5384d634a261fc023002204e25ebd19111f92f2e3b491a521a2202c8fc8573243d29262aa8a48834704f40d14ba98aaa23f247fc63511fd2e862a9920e973f14dc1ab448f8cf2123a5cec56117c52e3e27f92ea970b16843974b7da16616625bac4bf17912dbe76d8f1f04be34e25b6c5db0bd61bf25b3c3bd057d1f5e0bf87d696c71c842d088fd21561cba16ac2cf05aa2b720f5c1eb057d2d86321846496a3134403491028f77154c3dd912510152d0e2078a468b5f036c2d74b2f8a7e017a594c55323b623f2592c06924dd1aee33882d30d7517162e2880922ca2c862d091808fd31fec5f547798ef243443f488072752126258ac5b70d2e17c439191b6961f11cc05f92a0889310b42244b0da5ce45241154aef99c63c440f98f4a95db0bbc5254ae18b2a0642565c2e927152a262df8a59a2920b42511c4c91445287e2ce812b285128460bf94209403048c8c6491783961e2c09b851691ff0184226437b807e0dea0f2c1e500bd239639e8e96909309c473247bb899e1712170c2e121ee07523bdc7bb0f1d1d2e1e08af68e53014c5864717a5921f0a380c03d03951bae64b8e3503e638fa2d9d179212514962a691928a0f0f045d2447f83ee4ff223ec1bf037a0e4a236c03d25c5112606b92ae818704ec0618bde8877) (ReplayFast.packedGroup 6 0xf94439886506b61cc443c4865912223643d6886491b3154c20493cd195e1eb446d88d924ee235a448cb35129d21ce00c84ff0336007c07280e3127a02fc20493cd16da36d227fc8b109fe0f9449e887323062242454c4b312592246471894f12761c2425987dc90e70f9439993a7263113fe1b684ff112216d42d5910b10e6224649e8891115222ac2e2c4bd0b89224644883e5230624cc1b387351d1124ce4c08933278d26061f287350b360f4c9db4933a74e0f92448d0b107cb4f144ac891907ca0f9e029842e87cb0f948fd83e7236221ce45188ab0bce17ac2ed8e710dee1a04a6f43e787ca4f149e843e5a78a47ec4ac8933123224f41f383e500a624bca20916d10c90f96a3c817707820e8c1f243e7a78a47ec499891907ce2e2c46e944110ca0b6ca5088d887cf4f148fd89591266246438483bf07ce22ac4a481790ac616ac92188910ab604fc8e487a9212d0f9e48c893312b247ec9e28873077e1c241f387c1102a497c4c0947d0a8e4e7a439c87320ee1efc8b292c928823864497487390e651044a443e785b60f9a973d3a525ce24b29e4c4bf097a21ca8fdc91912b247ec9e453d1a36222a29e4c9332472253a921c5b92485260683b89810f81119e85f8466a78b25648fd891896c3157c9cd44678812004420580190ac62d842728466a78722a49ddc053125d4ea6a528808860304fc180510b82f2442a835c0bf10f13c7e78f8da104ae3e2a499c91920d64ea42d5893d06da179c2f5872723464eec4998875034222b29ddc5ab0bd60db42f38727234604ec45853a98b6a0db427f85ab221605e44ac80c3116141ae48c906b123e47ec491506b927a253c25c85a120d54e7e9e3893e88cf024423353998abe4f1a2e2c5530b89490e0a292429d1710949a294449ce315749e34b618812102c2b184e516c108e674582391ce14b660bb92d88f2703cc3c950f9831643e2290c13d0a414e5e876940ca72b179c2f587270b56468a9c8c83b07c54b264398e1910dd3f862b2814525912e3e2dc8185171d38467f08e11064e3bea8c6c21d2319118ea1d8462923b12bca1a891ca717349c6a382591ae54e061e08bc2a6ff0a0c8804c1f8cfe307a9b4c27d070a521a9b1c21925c5476e2d091db23014bbe9778d16a37f152c8df535981d231829a6cd531a4e09346a352c3877253e28e8c73323852d2e42a885f0121230e02988c296732d2c0298b38a38f13ac3455097827e425a881c35b25852cd62b287332631266606a90ba932f2cd42bd85ab217e51744cc8997165a2cf44cd8b3f165606842d591c71505265e8e88b3c92ef265c4bb499982fe16ac4cc9103165926661ef87e0932f265c0298998a3a316ec5a791d124a7014c54151c782f20eec0ca41a7828a034c0d3457b966a494c8e3857a9c7b0aa415381aa8af742fc35086871c7a265c3378b2d0af646c49a64e3da17e2cf459682db0d421a1c3378e65061607bc9a6833303be38f474282210426087c7578e2f192218642fc9286a69b0d94742511fa23e2042929d2391699471e59e9253238d4cd61e981aaa4a72d3c2d3918314322c8c2ad92530e12214c59551c795062cf42dd8053169d45062ac91408eef02fc25d842b027a1ddc8e35105a73a4d0a313d1050c4d111e2a58411096210ac2234f9d879e100a79acf9d1e6a07c477a51cd9cda473473d532f9e6e07fc794532b8b220652994c037027145361e991ac941345340cf495f89b64b0227dca09028227921a4c347069213ea48bd101122d05864af8160a30f0efc8c34ef180d23bc2991c3810639387e2b0850e9a131b7439f45159c3e342412f866b0a2a3472684ce1f04be3424682531d90061a3a339c1fb0c32110c01685fb22b6204433993f2a5d7092c3314e1f9a12387c98e92eb1a12387c12591011ca54c76335856ea627092c987c0390395342612c82711a1139160fa861900964fd22a7d3cd0df5145612591010a2a153c1098e8504be391228ac5150426343a981c21f02ca0daa7a7c0391e9d43ee2f2860907761bfc2d6817f21f54c0624180f51381391e9808e1f04da391a980c25b04ae389a977ce4d04b63a42975c2131c894b36a738688a5074a0c684824d1a094a0e13182511c3d45be1288e46943f34441278d08926f1794344456f8a2a153e2a7826b04be39022a7ce4f04a2399228acd0b1a32094c68444fb83d2189a226c44d238d0c46384831109f510be2178515182910be09d8ac102f210bc9eb8a528a2b16942178a5302762b0491f83bd23fe465c5d8442f885e19d460a442f87be04ec560842f24be1a2c9d58bfb0e6e13ac4e8806924fa46c45bc442f82aa0f7c60c873906ba3a2421789d1259a0d9224cd0d70a2910be40591a5102a287c60a842f17f647b48e3442f9016469440a855b085e048c941442f901620545ef90e1227e183c91e909516f21c0c293842f02762b02217c5ad0abe13f44049165100e1f8c49d89370b7205e40a883db085e45bc0d78c11017a12fc24c856f08e216643919189176105d62a78174a59b307409d92cd15814b7639b9318a5ab14dc93352d38ac6136497792c0a5a34b540d852cfa4fe0642966c0d324694b2e18180890211275623989d4a2a316b4099856122a14b262dc91b124854afe3f1862ea57b16a4a2e4b0f896e2c3a21dc4110875499e06990baa4c3))) (q (q (ReplayFast.packedGroup 6 0xca46fb4e439d0e436c00692e29bff00f498a85d9220d08e611c8dff1cde0dc472150c38b56173285bc08102d542ae39b85cc9f3f3e7c7ad509b8ace48aa84bc14502d93d864a78ee71ec2095c6ae4b5d96ba2a2c1df8a9ca1170e5485b5077a716097c1388ed2865b5114651832ca0d724d40af47d587ee39aa315c5590faa46943154fe18bf600cc2094f9f9f3e03c407c8c749f3f32040778da89eb7398464680f31a293cde4e58bfd017e2ada794c5f9040234b2164c1fb00520b22783c5151a32393c12b8e2e8c8f181c10b86469def183414490869d874b942e44c5198a214b2737cdff1cdd3abe8188eaf1fd53ac60dd81bd057d3abe1ba8f7a9b03132485593649a6753549324d2786b24b82691c6050c06143a666c56116ad32ee28190c2995f116c938436986660da2656c1f927f1126e0fc849b27f131b636093dc8ba317449d841d78c36075a3e8d4090f2d1d863e8876101752fe601e819697ef086c0e84b8f8da21a025b8c43901312db627e850316a3059499448d988862362280c50109fa4312592c04701da01c226bc0ef0902135a586c61b28022bbe3bd8690941b093c6c049d593aa28346a2825d1aa92836139825f1eb527566ae8f6104b63eba3b9c773286609447b849818ee63e824a7c94f04c609ac1288ed6929f253c699824d1a95253e12982651a452526875846d0a1d251e2228784927f23bc5ef493d8c1244a2499c4d109aa2fe2496c4fd211524a67aa907d03f633c248fc54b23b1247648e84cd0992271248ec9c109aa2fda47dc581094916de21f9300894316dc29c84a10b3123be2178c1c8fdf186c94343918cae027c9fe90f1046d0e3e1c8838e89af1bf421f87cd0fde135a476c70b2235239e9a688e71dba094476948e784c6095c7ac48e3a5064a7246dc44308291b26364936e91b300b48ad48d78ab22d4246ac27d10d1218e2d3886288cf156423348d18aba3c1a37ec5fb0df923261319174806b17fc01a48c3a1424da245fc33b26451a4e0308c6c88ef11dc34940c58446031245ec6ed248122eea218184916700e49b1406f815601ba458c557164922a69348b70882f168c97b41358b4a460201ac035082d031e0a28135018d12662d68426870f440424c411f870e047c86d489184ca09ac682487d9df209ac693487990f232b479482031e6d21e643c81f703f2333243cccbb03f63e7a29dc8790a763bda43cd32f1d8514ee0f881f51f3d11be0de937b003e507c00c80dd08dd06a62dc85990a7606a2439c65f2269007e0de800b003e02942374869839a072c2eb800b049113d61dc933509ea029412485e5037a03840c2914d0b36175c46c48658a5649ba3fec5fd27d913d61dc9335014a09241e9937b09ea0fdc3fe4863896e27523fec5e50bae0c840e694e71c21171675885c50d4e1aac75745c59cca1a8c73144f5a1624cd41e9829b0806460c1b344479d7a36dc24a8eac8833176491143e5849214520c2c419030a0f941da80110046424c0c7418589ea0f944ac893d242e0614398859b1192171449f892f117a247c2d3863b088d17161f2921712b213d40c287310b3623245da835b123a4b9c40588150e2a1c24471418587ca485c27a83b5030a066c4ac893d003e006407187fd10e2275c2e28a5b284d1ff62f585db242e1bdc43944f5830a25642dd80531275119e25d9296883306144ac84670832014c482446792b216ec0c2819b127a007c00c80c301c641ac2334419830a04ec4ac43e587ca23ea1ebc563263106161f2818511620f5c9ca88ee830b06141eb894e830b22c420c84f50a6e061400880230b564f1c09c819089eb466445844199162465c45883d707ca3f8447743d791620f5c85883e5083213d444488e72306235493a93e310d11dbe384813f0ff913d684d8537278e0f348e9922522e2106400c8011012616ec4ac893d0bc6176c3b782ed05ea0a84173864b10c622dc27a93c9039e2bba431c8bb11664ba443e476f9dd646e22e2c4bf096621ba20cd3992306256449e841911b61c242d088a90edd106620c8959076a154c52d9156883325641f28889273223b48c192e911a90f5e1f288b111f60f5c4ac893d08124f349e3855f07b24dac2a98899125221e425c8b510a561f721ebc3d71232251c4ac842f0b3a2e3c38d89590aa624f49d492a687af160c48c893b127a25642a992a71016205440491650f62106447188d107ae3fb221dc069087515ee8c28ff489ff39b41938e2488cf1ce46db43e592b20f941b6893d09fe21942e2935b112239c4233928d0022008c2bd88630272063a431c5eb0bb61bdc00885e7003e0ee4124868903a63b64461457b8b561ccc2e684af238600442f3801f0bb60bfc18286d50492073c8ca818f08c6048c2bd8881252e218a448d35b117d171644885c526b625222e2c93d0b8a224445fd3bb09fd22de45b86350c7622fa45bc9210c6e22da448c86507ca39c41b680110bd6008c2ed832116da30fc73b8dfd1c2a3a1c2cd910690cb13fc1f284090bc6176c9e6886511221cc41af864711922db446b85bb141a3aca46bc409279a0f94448873106be23241ad886509fe066c1b6893d23ce235c92c88da91af14945c588b311ae12f4586489189fe066c49e801f0032038c44848d98dee3a1a448c409279a2db48358db490e702fc6da486589fe) (ReplayFast.packedGroup 6 0x18476346f382561bca628d305256203b49ac4b4b8e1a2d2a60dc6f119992e0651c83c113f12d2e29f870b24292c3624a8b0c95b7348c5c04acb8cc63a2a419c2eb106525ae239896a8d2b176c2f5869487a3102c20683d0949706142718d4a92d712c49394949a3be292a49ac4fd16951c163f1870491a345ec2e1430d89fa0c3487e46278cde189a431c863169d21560c2937c8b6316c495c46958d2a103497981848fbf09c46884171828e01d40b8476b926a4cea3b4ce371cc607ec64047658ed628b2336d16711f9189e26486b881f7019c1f4876501f517860a381708a5b1ac475244fb8b2616541cb44978d523eb2246c0f31cb1122e769853a87a312b40c2434da41a14ac9d9434b895a1504940430381c20b0a180c08b2135031e1a5834d0c4d016e02d85a923ca30d460d85bb27c6014c56b405b8b5247944b58ff10aba125c02d80c70cde12345fd863506022524400430192d616a48f2832d06b2425c5d883a707723fea063c05b12d616a48f2832d1fe21a2c27093ab0aba031c180835909150c064b5855d0b524eac34591e51fe20cb424b805b018e060c45d84e109fa16d44a4830111a2217c1e88303091744ec81194e708621a7a181c12300c20d6c1fb8097052a14a442a8a1915061c0c891430192d615742d48949275647947f8832d092e031c296848b1611031e18183fb07f20bf44a48ef920363ff46b9826d15b5016e24b896b0b5247941968ff10d1613842ae84fd0b6a0c044a480c700b6041c17e848d298e13ea063c497060225ac2ae85a91292479419681831fe222ec34584e127560fdc1fd8367018e3d842f0866f091a2de4560828d0f5a08ec5d845e18a5a2c2458994d715d229f42ab8635085616c40a087de8a5b18dc7e78ce903fa3c5a27dcb111612535c56e85a726651236338866f1679016e89d94e7086248c434f805b0a7643148114301892e25ac2d491e5065a3fc434584e106060c04246866d14a6293c3378635203512362ad913b29ce10c434f90230cde30445bc8bfb0b621c2409f863508563142180c4970d1613844b5835f09f619c43378c1116f22fec5298b3d0b6218d4215848d212e0c0442b8bb10ada460227dc49712d616a48f2832d1fe213ec2458b7289f70d7c24b896b0b5247941968ff10d16138438485e114a6293c52b85a70aae18d421585b110a64c5c62c8a39076214b4912909709f5178624b85bb27c648f442091650e560cc41d385e1212e17969298b3c8bc32ec40298a9e892f25ac9d58c1d0cde125c5c6876921d634cca2286f10bc20fdc1f8907727c62f147f28ad88bc31a2c27085a923ca25ac3b48d330bc2179434f855d27563fc41968c1d0cde2b2c18190228ed325ac2ae85a927561a2c8f28ff1065a13846128c1d0cde125c5c68acb0606302c693822f00c22344044812314d6156409f815d20461da434692be9a4f0c0c4b585a923ca0cb40c188bb27560fdc70d807729d12b2e60e866f18162c7c4a486391e2e406c0e183f7169e2b2c82283a71789125e34584e1184a3074239896b181610ac2d491e5065a3fc4257855d09fa16d46938b1f129218e424b8f170d1a0bcc7e781f11e9a0d248114d2792d616a48f2832d06b2349c8758e8b077252fa196c5a90aba427c691832c80df01bc2cc5097a0ee16a48f2896b1fe247c283bc5a912d643aca588e8a92934e744a492e324f1060e2ee87b70659031e06383f103053fc62ae9367061a0cb27d0c565212d00d696880349f1f17a42ee910c90f314ec43c803922111e660df81b90f313cee12f8cce99a333440fd8f3a8b8315542e04f89a0ee3dc49c582571df120ae34d80d509c612a44158f798b2a43da7b1cfdd1e4207f46784f618ac2059489b4f5986be4ab277ec0490c324dc276bc44305913b5634a82be9da73bf476994111f4a07c479e4ed3a5ae334a768d12d1da23fc47da4ed1a64a093c7764d4b8816103425281849a933b546a48d4b049e09a476b4d4b9dce09747684d499daa4d2c13794889a8335046a48d5304d235ca6a4c27304ce3e826a0cf991ad609ac7fe4c6f881610340c284e32531247e052810e8b47168c48f46958d36061434a4c6598ca07e40fb8c6e98cb31941018d40941b319c69d81fb1ab527564ea8d491a9609445064d4b9a923de41338d4a9a9309a413582531a91381e0e580390211129e27184a6989b31347ac8edc859b070c1668edc9a9b45741aa811b256d34960e58701216d224628a8e4e909321244488e2f04c63462424ce211092342a4a7c94f1a4933fe7b18d4d04d63e2267eccfd04a2097c7034cfd99fa094c67f49818e221dca0e9c33f2142074a3b9c7731301143e882850e9c2709341318d4e9a8b455c7764d259ec2349413892a09a4b349412c8d44989b50e476982531df130dea0c8c4d186d38167098efc98ab09946b94c4d989a099462a46218c42192a193cedd1c0a0c9c7c751579eca095c6b151299fb209c46b14d399a723bb41288eda90fb21f476e512184d63be219fc5d70bb20cfc124511b863a0c6c2f2801b04913d66a1b8f58a2170b1c9dc826504c63682737c60d0d0139b60bf83988af713542bd4a7180d229c2721d3ab27e204e2192c3251c863a1c3c88e6e9c87390c192ce7b1cda47341928df708da3a1a878c39322420e62862cb110cde2c72737ce7b1c4a)) (q (ReplayFast.packedGroup 6 0x32d607c8c94993b26c463ac72102e904d651c8a4f14be1fcc09a42d5959608bc16a8e5898d313ac96a924a96cf46f41b242a5859e46ba115d2390e6616ec15292510aca12bc27584df127e014c55b8985158e11cc115848f14fa2a0c1db8a9f06fa2a340a49470854b03bc09d82a5130a1ee62758112854b48e4399813b156e27e40778069190a48a4640836b06ca2b34167868b15061b1436b81df076e24fc1148a9f0b4e09f45b391fe81f7169c60a40ef8e6603ec5fa80ef0dba0a9407d87330f72030c5564c59955a014c5ef4969a18a27a23dcc0fb01de1b4c399829b05e20bac5968c5924721ee44b44b13962631a262cc6dd24a203ec3998a44939317242a088fa81f703bc36e89c901f50a961528b0c81f7494405e82c7073e0bc417b82eb169e278458f8a6b01f602c460e4b139e7632d24e4c2c70dba03bc17882eb054a2c3417b89c9017a49441cf813b14fa27e454180fb01622b02586c5ab212214dc2e440ef85e203ba56ec5a50e5929362d592570b911b1e2ad813d20d503be36e86d90da61b1c07786a12472135c5898a4d05d6323456e8c93192231d43298515161a0a5c63e4b13991a324c63a8495184929366468c93191e31d424a863b17f9272609d898489af135c255499586d63274667827118d125a628a8c9089af12a429981618b021722077c6dd0db21b4c363873305d605849bf90d708d20bdc26b8dc901dd135e86b846924a225a41b584d692d3494403585ab0b9214cc29b84ab217625a44ca8dea80d72724033806b149927264e4806d12e1265631d8f3692d3111479b8db489af405c80e8dd92036135c807416185d61b7436c86d30d8e36ec17b816101df48e4589899301de36c24b3c96712b505862d592512472172429984ab02c231646e080ef12d212544ca90751e320a5c6f24dbb8dba1b1c6dd82f7247237266e48b1296133ca45844b138b5649442e485330a6e12ac85d899313d636bc05f8b129b9311145844dbb9b761ccc10086dd1b9a3bd26ddc73305ee080436e8445247237246dd8dcda4a20daa6e4c0ef139531668348f1118b2096414b8f829b8337046f681f304b2372414b8dcc9bcb09647c24dd1813e42f266bc4c91369335621c864a8bbf335466b45d58baa177c3444d559bca130c2598bc891b700b446d411d823a0c6a66bd03b19ae110c81941819aaa40d46e8414b829606026aacd5519ed37466e880eb1f5535566aa80f11af944de00992f8a06b03dc0748de0817702ec65e8d5501ea3eaa6f2cbcd09622f826d5ce471a212cbe37694d4960b2c1464347fd84b21ff228dc6530a35150e2a18b2e99b301a46434825887213da3fec8250efe1ff2582cd1101ce36aa427c04f109d2476269891c931b2634582806913fd335666c9035088a335266cc43d087e33626decde519ee09c46de4d7984e235e281ed03d1e0209c46be5131813a039c4e7512d88861d8205dc0bb22590d4e92d90ba835f496c0d740bb81f203cc6be40b7908a0d4a001c0b7000602ea02cc0a500ab038c02a8058938700a40384969931e25a403689c2a25b31ac890c0f7191944360bd813887af4fc41eb809880ab015407150d3a1ce434a278c43909e1108e21c842295df186c57793fca21306f43918fdea20b00040ec467b8caa19ec3c750fd82ca025a85ec02b28163b4a78bc45921d5203640693a2899f133c499c4cb1265201630c863d100a1e3a3bdc47f0ef63c5a77ccef9217a2c927a7c60d050a3d3a05ac09d016943de96d80ba816b03ac05a4ec780664aac2094761806609ac24487611d8d271e1258710899f133c26489c694ab160452a504b82ca063a05ac43d090617dc05a49cf8bea122495449c184961a1a267c9cf099e270277cc09d01ce02ca651c6051946065a6fac6191df11f260468df50c861f22185c24b06152c66904904a94e313144e649eb94e227ac03589e294e3019c53847298e522c62876cc1900a630ca5bbcb7700a62e1a862ca3b00a6290a4b3c97100a6259a70cc05313a1026e70c92fb01352e060298bec8e3b1c7456645078a0e431453e898500ce2e02862c7b913d1141e853874b0a0e01b45c050a78f72291283bcad727022fca5a3d0ed28052cde83b8b470cde2cda38ec71d15b142862ec91308ccf199c3934e539ca639a41288d1ca1371454749509784c6389a3efce930fbe389a83bc6710cf2305a811c1130da214a27f8c85f04513f861358d0e9d9f07dc7674f9984c644827b0d30f039600f40b549378bb224da165c1c3059638827a6c6710cf229423f9c7f30ff5306e99b8e7a92034ffc1ff48198ac2306c28947b98f72262c03689b28f7301a40338af884871c8c12147b387f63a5a38fc721178908ae3d9822a8e3b2b5c5609477156d1c561f883f31f311c4e5f8866f17b91c1e4228c268a37186c0ec877b0d1d0f1e38f871d078e1c1c389872b0f7217d440c449d8f7a1efc3e087e322ca2054480849d0a36149c38a47258e4a1c52121c24307313ca6034806b140d3c5e30d86909df307cc94347d587ea1f5226bc02d09ad236e2fb88da870f1c041c346c9820a1b222bfc57f26551a5620586949da700ac7944ec789123f82439c28110e51bf601686fc919317e4464447789b611da722c029214d123e2d3848e9163134c458476f8ab61dba699c5f91c89349e30492cc98b3) (ReplayFast.packedGroup 6 0x169c0668bbb185e300c6109181027611cc4288acd0fc6113495140cd819a4c2460540cd8276033454f8ab7026b1fcc50740cda4a212bc2d592a3017a0b54091937480df013c02c925109d6137c49f83b7095e01bc5a789e1199e3092037c04f00b2494427584df127e0edc257813b00de2a0c5638ccf130901be8a18059809e01b4030839f00b20af4275924b0d16151c1dd874d017a24fc066806f0a9903362d390bf0b5605e42c2819102461c14066871f22be302a066c5a7019a04d215ec059009e01b409582bd15b22a7c4fc89850ab648e449f8ab70b4e174c429886510ad0af602c82bd14d645145e2412b8b5648e41ce40598b56013c03680610a420164275868b0b92151c0378acd018630ba037c5a500de2b644fc812b019b071406686f280df030c24e40598a42013c03680610b7624fc02c84df00de1a2c2a6ca5f159a0194617406f8c4648a40298a6a80b305fc2d5806d0b6a016427e855d10be01bc91c80930d161b74362940680b3148402c854d14be2b344eb8c210eee300a2a6c52100da0184311813b093b48a453540598df614841db804f00da01842da839f0ac6016452f8acd13ae2d143638c2e80b301841cf86230fea48a45358a57066e0bc431183c3077a29ac50c8973144e153416780bf293a077c3928c4f1ba61274381805924351fd6030930f06d648a477d8a190386281a311cad90cea27e2290c3b702fe16ac027806d247245c41ce836509d614848e38a4d077a04043118191169e2d144138b228d8f0b3c36346bb8ce219e455e4623876e05fc0c8803707520e0c7cd8d6d04d6098c8048ef71de511e611e84788aeb013c39b4525a4a215942d5806d29824f3442f845b249d0ea64c088e6873b05e41ce8019259d0e760bc92cf226e002400b804d06a505d638d839c809f0ea41da8733073e4e3c292804f00b605d2027c52507521ccc1da938f07720fdc1fc806d073e013c0bacc2d02ea29a2292c3a90e660ed41fb83ed073e48fc8c5938f186a2f0c56b8c2d0f5a15345c5923b26a90ea61dc83b50e660e7c29283a900b61bec2ba867129f515d650c8b2b18ea2d121d4c52507720ed439983f707f201b402783a907720ed439983f700da01841cf86fb0aea265c4cd84d30fe914961d483b9076a1ccc1fb83ed00da01841cf9251247e12bc8c586fb0fea1aec33890bf01121cac29294150c463aca35dd251095e0fb491f83a907720ed439983f900da01841cf86fb0fea19c439586bb011e4c3c75c8f1d0fff3f5c1318d9e8d77216441a852513ae300c31a86ba8a4b216c3fc88571e36475c5d28ab702461494a278b728feb265c5958b451e361c8442b8adc87530ee41da873307ee0fe4036839f0e3e0ea45358175185e016c027c687009d0ea68c587f513c242fc1d447f5969e0b4c33886fb0d0e3f5a2bac6711ce914860d581031619013e2d585b509fa15743458acb009e10e422d8997288a539c86f908b129d013e42f84fd0132024c3ff804f15b5105e2d38509082e1fd42ba88570e5d123e0bb8520875330746058bc5169e30bc24783a892c727e40298a5290c7365c67280f31f951fc6a568adc8fd731645fa47e59c2a39da3dcc2ad102d08066408e6304023882246ce5d1a2603cc644438da56a26f2166cc85091a343a165c97d13ae45544b1415d988e2daa036c15d00da0fe41fb82cd07720ed41c6805b15961ee45a689df05962c721c6c3f71d350b361da83b91d361ee4565805b09fa1f942d585b5073e0b3474394e721be49b48458c4d071a266a166ca19059a281a3dccacb0d16157427e85ab0b6a1ee41178d23288a1be4a7390df213e428484584390ee6265a3f2c16b02663a6a1c6d085071a32123dcc22f044a116431290ce871b0b4c1c645a38cde19c453f813b16750e36034899680df0e34037433185c647f419841a38346299a295cb391501123e42d87f90b45113605e9272854b092c1dd422b8ab640620d1c9f500a629420d0c63500d2134c226415d8e6e01b6036873317ea16ac03687330b76057452292510fc2137c5e98c5917be2f9c0bc92a327ae02f41158bea82bb16ac2dd839f0ab631645ef923902f2169c5e981a117d6471c34589bf095e137c0c8806917ce048c239848f165a0edc5cd918110a6216c295913902b906863fd90ad0fea210442b923d15ba2dac8b8878681df02f40d1406d80da1ccc2d580ef24a21f8427584df181630744f08c2503422b640bc92a327ae02f41158c2e834318c40d087e5178a1f6c1db886281df01b407787332472302c15287b913c10a965358069054a2d3c1db8bc5228a32145b38ad886fb320472f84431cc508ae4b591b70fc901b6399839f247208ac0bc806d24a24a8c7d093d7095e13ac26f80bd024624fc8a182d58b4e0b541be87059776308460191810fd625aa1bec54d26aa475c98887210fe2149c3828bb285ab275c2a68c1280db08ac91c80ef0e66327425784eb09be1b4436b893f06fa0edc8b883651b623a6c56582d5045e272c4cd899300da26526d8ca1914ae25cc667c473091d0df649f818502f216ac667818306fa156c6098191233e3142609c5a7139626c44e9918110a610ac239885118261f8c0a8919a86fb28e41be91bd144d333e37d8b671d0d327691c868b161a0f6437d839f127e04d46678113193a275a667ceab1cd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec516806f03460d344ff41a38b76068a1a6c63705b20e9c4d64311819a16ec02980a306b6294437d8311145a068c2dd805306b20d6c4ff83b905b20e9c82a83fb1f650c461ac835b0666275c4ae8961074e1c844b740cd8146033452883b906b20c441a68a99159e25fc53b83a713650d36528835907720c440298c1700a604f41ac89cd1e961ca2188c55b06224d6c2d0897b13420d32188ca5b14910336051835b06660ee452880cd12da261c51987b314c1033652880a306b60d649ad855313f628d452c88fc81470ee452880cd12f2028c18882fd0eda066400e805b1fe6048c097918f02c615b45128a8b14922e1a2b6c367061e0e9c50183f11fca22b498d416382c62ef2188c0a306222e321bfc3a718350c460518979062229445e28ad927560fc42d683b914a2203c7f24311814629441888ad515a2260c54e85a109aa46a47fa431194a203340518311267225e48b58bbd135e2f040b1855509aa048c47e88d710122e8c3ed9165175e2d0c89f4311946e27dc533897114c615ec0cf40a392f203341dc8a5106220bf43b6801d00b63fcc091812f06ce028c2b6855b0b7a2a1c542889b0b422c849b9837e8b7b2944066831105fa0ee44bc801d00b63fcc3b6812f06ce048c051856d149223749c38e1a8adb286c4428a2116424dcc2a985a106ff216ca5e8112814716b40cc80a306fe1c242b691610f46210484a456d953222743ee937326150dfe3848a492246479c0308aec8147268c54487ad146a1c243d687dd0b4222242de84af014628aa188c31106fe15ae54685bb15b90dfe1888a5106fe2a1c9ad8a8486ff2944066831117160dfc2ad89790ad61de45bb456b96b626743dd8a4909aa423c5a98123101244fc3ed9165081e291c526437f94364d6c510431192f216b41dc8a5106220dfc4078a9f061e0e9c97e437f8b76294419cc0530f5a2ec2188c70914a2092c54d813f0ab62ca45718a99114a229c567897f0e4222e40f78853061e0e9c3d8856b0ae615b441f88410ede1ea43d783110f46459419c837f06561cac30e86550f1e17f440e48b9917229da571cb2914a2423254dc0cd14a22ca44d14a89a4b2279a4d1cae5146525e60668eea91e71ee40844163946e292454e40cd8772237c1af83b914a2058c2dd85ab27e23f9c1f883fb101e03343b691a111763fcc2d2c12d1291033637d85a5019a2a244d18ae717160b641d38fb2901f463c9b0831a819b03345c583a71f6640bc407897905b229b2407d42305b22ba2066c709074e1eb40668acc8b4b2f142d28a8500a62d522d2c7090b4a2a6c54b880f152516960298bb082c70d7c1dc8a5102c62c3417e876d23423fcc091918f025a059465881090226029425785a511e62a248ed8b8295130c3c37d83a71fd123cea13925917162b8c2d08a888b4b169447989488b4b509c8f18b5882c7294459c8b3b170e4ebc5688c29074e05dc1e285a502c52cee0aa8b3b130e2e2c5bf86370e420e9c3f84b3b8e120e9c3d680cd15912ce654c8bbd00a62eaa586c6fb077253bc37d835f14a22c344d78af517820b6475f83fb1cd12c361af8a511652267456f8b8b0b4213545444ae593e628843d68a628f331edc3cc4a039fd6463c70b4987930e0d641af8a20930f280c1ad8ae492bb25741ad898692df25bc4b886370fe126b67d994eb1f591ece1d387b29343469c47e4201935a25fc3d689a083fb08040fe8c7b040638b2120cb0d0482483c767496392c629aa586c241195207c465942419992483c77641898312006c12043cd879a2c32599c06724511ca63948a7694a329441e582e704760ecc9c687d7196200f41454b1d87660f2c586c23b24a92a262a98a8883fb08040ff81fd191d1ece16c87b295bb014c5bc4adb9c322612540c5ad224929fe09e89e1267a302c870913f29363fb2528c59b0b5a52c23b8c555027a1dc48fc4a4d96522d52507c6590d3d0d3654d8a9d069a29ba506c709237d281e18484048e2b1c5480049bd89aa335a4d9c2d90fab1f543d94995807224e24c4c6a31f9126064c4898724b226424b3cc530211247664b8e6b01e6347a120c24121e11f2651b8b2914351ece3d98e5a860f0c1c3e447fd83e61ff2454c0e5123907960a981e48e2b0fb438a4695809e45fa2f7c5ef0d2921e61e888a890cb07ec77e4827927a43ea3fac04f1cb51fce6328a0c8fdf07bc43c47e98742461a392c1f30fdd1c16070818525651bce9a390510a511b9e26189b28d8f04ec5e2466d8496238c82888488c47442c89493b88aeb35147098d388a9b353c1388eda8a4b2a0c09d8b4e8a431684336449d8b422f5c9af447389a2132c5e3444d9caa0fe472043bb8a2a3aea1a8c2511f150b5633c8d9e81f7358c07d8fd8857b3a8c2448eba82bb2ccc3ba86e682573384639848919dd03ee2448fc2809f013c8e240cd8b4a51f41a8935e80db37c40748fdc80b33ee40ae404f80da013c02c80cd148a2d04928406d80da1494095806d00b2013c1cf87e101f61e1c396885b0ff22f7c5fa87e917a504ae02c804f00da16ec8cb87ea80db033402c804f00da16ec4b4812b0ae90336027873700b2013c2dd87eb18d203342ba40fb8b4a03ea066c15500b2013c03685bb02561faa037c5bb12cd01662ba804f00da0e7c02c92510fc2149425784eb09be32bc49f806f0df6) (ReplayFast.packedGroup 6 0x1bec0c3928921d601f4030913d202508be0d180b700d60bf400e8f59011247a41dc84050e62118496586d70da208b4a0d8057014a45a2106c4e3141505660a48d4d069d046605b801d258503be1d983cc80c32f2c0308ba10b3e307205bc3b9023101862aa8bcb23f204f40ac880700c24344077810880470034011811b016d067e06b88548233067c00e806b0eda0bf47f988bb0b5606542ca8597041a046485f805b07fa04e401e80371002259ca6e822e841b16ac2b291b30a79067e03582fd003a19720b9c4dd1d99051e0a384cf138a29c44ec414d8ac21e2c9ce92e31c3d051e49988a9180a131c60b40d1984e05343a480d10b5e11e2068c7490e0d03368d288151d3901ae03583b901a101f65668ab727d62b02035c2e700d62e34066856b00d70b9c106806b02e6051c00e83b92292296c03e4173819a083403585ab28ba051c00e8c1d184a2b642d391490e3e123c5e2414780d61c24066801d25862c743b68123212a47d44208ac115ae2a7c8b283a7292901f609f8ad9178a302c0cf8173228101ae06685bb12c603341dc85ab1fce0074961806b231649442578243163a01f40a3812305f101ee03d832485f330d460e8c2f178a302c33783a7082d051e9f0814712b20be203ec5ab28ba01f40c282f9025a45a418d86fb03722df217cc6950f3242ca121c0cd003a4b0c58e8243231616ec19c871c848700741dc85ab1fce4b0ca2e807d030a090c8b485dd037206f49964243803a01ac96183b926621a52106c0cd0b762b6c4f040cd85ce03341068243170e2b448b58bbe8487090c066820d14d6155447e880721a22e3456c819f178908361008243019a08345358ad90b42292409183cb14fd0336173820116520bfc2a983b905f2007406642ff8486289a173c3b9003a0b9c92e42f9877a23f440390d1151a504c1e58b5e841b0b9c1dc801d24ba0ee400e83fd0796083410042d999a2407a121c3b9003a2c740d194f104860b4637d8b2684870ee4a78820d841a1beca778bc4841b2ca49ad8b5e83472c741dc801d0649061e5be918f0419058e0c48723030e00941cb8319048501ee03d85e082bf057c2a08435106d057e85484ad0b2a06ba068c01d2921033648083fc80df1bb42a2406b8772468200ec3b9003a01ac168859a80d7058c00ec06f00d60bfc1dc83d714a2007403583590e522bdc9ad8b1e80d701bc528806b0b36033406880a315a50346068935b15b103465428b2915390336035859b06be01bc1dc8a51019a028c583837f177d033652d80cd14920b62066ca490f9101ae00e806f14a20d9c59a80cd0e5201ac9ad815e819b29ec53b8a6d24b229ba035cadf16522bd200ec06b0eda01bc17f83b91fe629440d1835b003a033454f89f9261a2b32066d1d102460be487681231492034200ec3b905fe3fcc3b68a510b5a066400e812f032a16540668801079e37e420081850da24df43a640d18b4205dc390812314d622645298553074e2c84806935510a2148c52f85b117fe066470d812f14ae11c421a80d1094d0be659c8a491471068e035806f03de0d9c17f83b91fe61db40f791a1025a0594658810924020ad4525894881471ccc9d5406b814601bc1dc81a305f20d6c03581ef06220d321ebc7331f210d361d38ad324c61ccc1eb89eb19b90c46876873323ed01ae0f78adb13b6498c39983d7074e01ac66e42f9834607bc1b38b35040343b456941c58402276a0d1c1c506b6068c16cd35b14d507169ad8ad902bf45ac5c640a3814601bc17f83b914a207bc0aa836702be2ce4931873301324eac20086fb06823f7467881f71ea9057e2aa88fd1016469440a85a11362019c3b8815f23da2a72051c06f14a2028c2d5924924c62cd43998a2f14561d9451b93ab145a10ac31d87d31461028e52880a306b628e2051ca5116722d7c5948bc480df29441dc806f014607141dc806f23063bac168c5ad270507161af923f22a20fc437d9055074e2bda0b1d18321620d9a051c06f230642c40f7836680df01bc0518359163e058c03780a306b20d6c52881c5077216ac17e876d00b642fc7f98195187e489c32690b321fa00f408487b90515071661a835b14d6071416883a713662782168c68b27560fec1f8855d0b5616d41ac835b135e019c16c8c81013224d442f845b0122014495e870d29ca2d8416294e70d3d07160e283a7261a26cc4eb41c5935e2ccc5dc41a38e4215541d3852082c701bc051835b077229443b6812302c60e9c39a8e9680df068c037876d05fa0ee47f980a306b20d6c2dd805b0b5642fc61f9227032a193485990fd007a042414582ad102e2c440298a7c834701bc17e83b901460f3c39a8400819b04bc1ac878b25c624e46ff939b02a614d41e782f880df01bc06680a306b20d6c1dc8a5103464eac1fd81c505a229f42dd805316210b461688311069a2b5a188c0670aba16ac2da813d241a1d3c42583a7212a321c381893485a316ec56d41c5838a2bdc54f813d241a1d3c42582d1178507162dd897b00a626a20d1c06f01460d641dc8a510df653bc0d18a9712f62ccc53741a3838a068c33a8af0838b19d45db41a3827a3d2c4eb93e523c20712037c0cd01460d641ad83b914a201bc4ad89f513ce278c39083a7069a18dc1fd87f1275627c2037c0cd0b76028c1ac835b0772294402983112756)) (q (ReplayFast.packedGroup 6 0x16c2f481bd037217743448d48802f007402d81bd03723c247bd8ed1049a0fbc38a400f85aa06f40df8393003a016c0dc800f0376005c17982ed10ce22d40e18eff1d8a0cd4469924d06b6221c0488067193d0b560de81bf0726007402d81b91ece3bbc16a81c305da22d21d2c35d003a016c1d283751fee0fec818435d803a016c1d281bd037e3dac1fd8eae85ab06e40df892a830b3fb402d41738b56013c9bc4147802206f497a4135a75a0a42088c011009e0a4c0c78131216503f61db805a812b00742ea406b80223d64044812d02622bb2008c1350bde004200cc3a3093900460a3806b08124f349e3855f1ce202541dc85a1002221ac44f8903111a01a43b8401180d610249e681471ce204441dc835d10261d9c0088019278e157c0498135027621ec450886101fa51ba0a3cc6f026b04d40a38095022201ac0c293c71ce214dc4cc83b9018622843dd88aa828f01ac0b98184826b01ac20493cd00d639c404a806b0e7e04d40a393c6857b0af468f414780d6102400885e30bb600642a3855f0126051c32284f720da418c6738d4b1dca110c346886d1236248416d83d0826b025439f85db0bce1a04035890b120a2434916939909ed025604a806b1ce204d41dc409582220d74404916500d610249e68095003a016c97f888e812b01ac2d6811108120b5440580950a2e048c06642d586ba0442169c01d00b60cbc1fc8060826b01ac2d685e70bd62a0439391a2822301ac2d68409012a145c0918e71129616849e3855f124614dc9e68895030a29242e088ad00d2266443a406b830a0444169929b27e2004400c85ab0896024c2ed85e3026a1914035804f0bd61bdc204907d19e2419c82a84431242248c43688b7075e0b6c02d82e51fb90b4e03583df0e6e04d61e6811080d704440c2813500d6044402785eb0bb61bdc00885e711762414340893110de007402d82d3118e0ecc7eb406b8222013c2f585db0dee00442f382d50d02102c1eb801d00b6231c8278d9f00d6099c0e782ed1fad102e2ed85e70d0204440278185081a13648518d4b05520ad414843d792222424481947712190b5608882d50e66246216ac2d5030a044426f85eb0bb61bdc20485e720ce41cc24090810d12007495742d5a472044616a85eb0bb61bdc08843d1901a189a16ac2d507a24f8c1dc43d185aa21c41e8801d00b617ac2ed86f70bce24bc34480b11b3d0f4600e805b0cf224ba16ac01d0bce176c16a86830e6a231c2f585db0dee420216acc6f030a103442382d507a2275c9f5886e87a3250c2d084d10b7e202449d801d0922016a16ac01d00b617ac2ed86f70bce21b4344891b01620b521e6c185026b137c09a43b3876601aa036c06d1b450f1e0bc829287734f0c4a542e985d2016a197c01d1092016a07ec185081a102c19780bd002200640498409114201a426891b501fa322c45186d1091232421d9c2ed039d0d9e0278e948527013c949406b80b6028c035852885232754148805a826b1a6c6a540a38526118c02dc36700b62cb409a835b233a3a6a02dc3670766028c1cf805b11fa204c3e28b4f02760f8c1de923f15050ece02d8553169d0e761e194a686cf0d9c05183b5165a14940cd805b01460ed4596836d073e232c4678a19169e0e5e2aa88fd10261f141f1880b102a20248b285a1212a528c59483c68673067c08440a38672233450c80a306ff066433440a3968a028c0c743398672202c52d80cd169d0d9e595805b26b62d3a1a6d17711f90ce65d4805a826b2c8c5a78b2900b5035606a810e8147016c091915880b72d245a780a3069a048c8eb87f721820ce402d8135165a265c2d58367169a2cd49248a19167a10ec59f436796922d3c051834d0246475c85688410fee430419c805b026a2cb44cb84d3141a22c48df8b231432149c2b288ff22050d365a48b4f0b56013c0c981790bc90ce65a489970a96155c2ac8b450622285a02dcb49026a2cb42d5899b23ca2d2409a8b2d00b62d145a78b49132e2cf4a3b8b4c826b2d3c09a8b49065b16ac0279392826b2d24051899711de04d4595431982ee3b7a0c1c5a122c5028e5a28319014616140c289970872013c0c1864f1c35028e051899a86332d144cb84390d16028c02785bb12ee13ac02d86870a560cb459686350b460eb482240a3809e237c4cb8439063203942d4804f06720d340348b4d1506028c596839d075a321a1a6c9e50b52013c9c1433986321574350833913ca4b74440887f22990ce603486350d4210e418c80e50b521a1c1968b3d150619bc1ce8ce8863316ec0298b3c8623013c46f42ff885612e42a8813d0aee4f62168c2c705a20b9a17ec13326f10be617c8fc51f9e1a947e842f985f21abc3548fd485f326247e342e792821ab4359907485a31aac35a906e84875074622422f845e33d41398dc2845f09bc1368cfa84030804137826d1a31080668282731c5d068e98793ad21d2275408482ad0ed21fcc133826b1d25061e9d6856e806b122401a41199a1634441308d0481df097c7b240b78cc6143a03ece47277a36aa035c29d05360f42030ce351d7609c468f401d823201ac05b82fd003a01841dc8ff300fa20ac32780ef030a386c168407d80c20464100406180d64f8c58e83b9016e01ac00e8e0905fa1db411781a3297e0ef40918a551fe64e1c6fc81851c36) (ReplayFast.packedGroup 6 0x50a053c06b02b204c4179814300d60bcc20281710aca1cd2035c2f3002201ac0098159001e04c42d2406b8022056400788e9003a016c8b482f300d6435405392cb1c0e239a035c01102b2003c179801f22d2062c098812d00d6067c08780ad0da221cc815406b82b2003c1798131025a007402d819f00d6381c4244159a16e003c3348e9a82870ff4202801d07721c448448f610522050c96541358a520a447b08147259501d61798074810340f419a826f04e634ba03ac08100ea007a040c1ef00ea0204326808b217e007487481350e6a10041558240810307bc00e80812342072a040c1350102412c479413580ea07bc00e81350d0e005a040c1ef003a3d840404143814a38ca066cfcf1f5a09cc6ad40818102007402d8529003a01d4343408183de007469282d300eb0c2403a835b079e100c06686d7010104861268d36819b007403a835b03de0c247b0914e810301d41ad8309003a0f3c8dd815900b6044c0878081055a0ea204acac900a630a203ac30903de007402d80950346025406680750612007402d83cb0802412c81140cd861207bc00e8f61028502561da8075801e007404a80cd02d6061c88d801107ee00741f5830903de016c1db824102ca01d404090b30242188c0a382c50d82043a1dbc2ad055e0f2431283b68793503c0844187803a03340b5830900b602541fb857482d7007418481ef00b621a40c340cd861207bc00e80cd10d204d2066c0cd06120074598805a819b0c2400e805b0a520c2400e86d1019a247c82840cd8d7e02541f8830903de007415f82c30baa0f2204ac309001e02540b58109026204b40cf409583de00740668f610612016ca078431012a06fa0a1d3df0772281a066c01d03de3d84184853b0286159ca41805b019a253c3008688819b07bc7b0853b0ace520c12480a5019a043a0a1c01d03de3d84184853b1886003c9a880cd0022520c184801d00b6043c9f780c90102252412485030286253c300862087730fb400e805b268e14a432f86d1123e38ca1dbc5d50dbd08ee11d805a876710e432443a18e7638121acc4ff1bed0d361fc82c7003a016c68f8e3504ae113219acf1304da3652100c2010fbd06a674782731a29007e0d483a1003e0cd41ac8f9c866b0ed40d483b7076600741698eb900b621a41dc401f8766007402d851507a20fac00e805b07660d341da8335009e2cdc1db82d310d2007c2cd835f0d764a545008f4c87a3007402d83b3076a0cd41a6830f074206a41db839f08060ef41e8823106f20f4c3da8a090d750f4600e805b1ee6094c7d243cd9fc239621dcccff04a6097c6b041a985a60ee41da801d03510ee600e805b0a2a0eca1dbc2d307660ed400e93430016007402d94e707c90ece75c8ebb07ee3ae474243a59f2a35941288f688743013c39a435d855a04220baccfd1c05007e1da801d02f206ac00f8175031a13d21a6c671171509c68ea902a849b093413887fe866f15f42c5819085a73ae416943358cf219c45d642d584c63152126cd9f04ca35820dfcfa31f3235d20d4c2ed10d1069e26a8c0c82eb43541588fdf0351033636b848a801f0334007890f001e03340ba888b049a06e40df87b70b421f94a144175801e033412687b7037206fca6089070fca4562066c24d019a04ec4578b2926b60b5447b40cd849a069c0668175066a17b42ee88af06ba0edc02d86f9066d069e0ba8123049a03341cf81bd0372069c1a683a1076e016c44b855525061daa1d0c1a702ea0e84066434d834e0b568b888e0834f05d4066818b034e4a4447041a7819a05d41cf824d11e20ccc09187210e2e0efc46281a711a20d340998c14834f069c44b4175819a0e7c12682d5074a0ef44578179247e225c2aa81bd037e1274290817511ed0e9612685a1019a0e7c1d283b30a9225142f68b9d112d0ece2d0839f27a50e962aa93d2869b0f8c1a687bd0a3e14742aa87a92132220a16ac24d03060e9416a81bd037e0ef44a288f7108605fc0ba43a5849a060c09d88f10b5a4aea1d0c3b700b60cd42f685dd02661bfc19bc1bd03723c1c47186d31d7d03363cc85ed037217740df80cd02661bfc98f40cd849a0cdc3cc8123019a4d6c44983ad0aaa1272066c8870aaa23f440580cd11e10d76091818322b223ac5248133110d0cde1268a110e36160c23e83bd066e22bc1d6884307c625143e182fd23222ea444b4337875a0cda19ac33511ee09344a883ad0b42412443b835d244a22ba1aec13b12a90cde2d083e30f7e20ec8b285790e590cd6126935b12a90b960a48356834f05e40d38876851b0b9402d424d849a2534027800f037a0084146833502f20cdc47b83d921e10cde48a88e1009e06fc1d0942e866b22bc007891505ab0cdc4aa428d801e25348de88af122a0f9c4aa424d929a013c00781bd037e0ef41c9891511ee1fa41e088e1245e22ba033c1bd03723fcc9a3805a802f0a346a4805a801f003c00b83ed07f200740de81bb00ce3e3c15f4067801e005c1fb83f9003a016c0de81b91899005e00b801d0bda17a42ee86f90d12007402d81bd03723b6200bd195001f007402d81bd037e005c1d885e903721774033800f06ba0e947578eef04b243bc7be4017803a016c2f681bd037206fc1268d49002e0fc488e8b7c802f007400b805a849b007402d83f3002f0ec400b4067803a))) (q (q (ReplayFast.packedGroup 6 0x30c0088063009e486456940c3810a013c06181a5098e301a0d2c0850022030c03184af050e0e92061c4cb0986272a008c085009e00740e580110d32132c3734011839600740278095010a030c1db866b002226e425b8be124322e045544011803a013c06184af099612cc2cf89b721724b0405e8471003a48644be800f073e03f44d38721170a21448688bff034a13e44cf89d705a600420e5c01d009e025404280c3095e19ac1cf8bd9136a168423984bf17aa4b0490c8471154603f45c88b630a32432a061c0c3039626e42668c308397132c26489ba81872f644de8bda810b013c00e80c3010a2f640618085095e0a1c02780630a1e2aea042c21100c6030c04a84af05020a1c02780fd0a1e2a641158113001e143c031804f280e0214045813513e64c34564810f03964f52115c287095e0074061821100c6143c0278ab30962282c1714211818602542578281050e013c00e822b1aaa2f3406b84c5021a30c406b82c1095618a416786e5042243ca115c0c3012a12bc027801d045630c425a91ef17c108ae0618095095e0a1c335801d04561b94167c04f0e7108ae027839f0c5a28545f640c3812a12bc143801d0a1e08ac06184c3099212cc25782cf00c62ad48f78ac4859f130c26484af144647bc5e740c38456130c2598287095e143c07e866b003a0b3c18080c314162f92180caa508922a82167c50f073e018c167855516c6143c072851708922a42167c10f0226035c558808b13dd08ae14384af0a1e03f4335839f04560b3c5498721170a216c8c88ba913da10040878aaf01ae12e455c42cf803a018c0618bdc84570a1c257850f0456043c55e801d01ae013c03182fe84570a1c257850f003a043c06b822b00c60c1a115c4af0a1e00741674095803a24fc1e1869b095e013c28e8c31099a131434d8659243a4f742d386090c160a1c335804f073e007407e83c120522f344dc872f06022d84287885b14822fb404a87f9045514761e1869b095e0a1c26484cb1416277a1e1c287003a0f0c28e851f09662f9a28fcbdf0a3b12bc031851d096612fc4e8850f158114766088063095e132c2814517952a143c4d5450393a6143c56343c3809e0f7c1e18c2287bf013c60c43c3809e12bc00e84b717de0f061438063074b013c569850f13b90e760278a7700c62bfa167d1f3059d0c1e02782ff060e0b3e16784b505c50c1e51184bd17a90bfe6188a2317b50b8e0278ac300c62f82167c04f1576018c5ec41d5809e1cf41b940c19ede406c12f8d7080c70304031817707820e7c2d0939082b7077c17782c08283003c281858d0b2202b40b5899511ce384449e828e827b0e7c923406387be013c39c80630d8e05fc9eb9356825304cc6664125873e19da031c6c700c60306027813b1865018e1ce813b1752204c3e2806301fa0b8c61a4063827605045c6839d02760e7c5d488130f8a0fa416385a10ee229240928129027a0ef40a083df01fa0b3c0ad80fd009e254c4ab873913c22c7c0ef83a5060e3094605806305fe03043a1878903aa38fa1cec13b14d504f61cf8555027a20f20a0c39f078605048a385730739145632f83b883d70bac007828103d609320c8c16b03210e9634d94da85f317d430c81fb0c790b9e7ab83a504be3542168c2f905a21ac4173450f81a6043a27fc6070dc113de2fb844310c90e565ed86b717e1092e125839483a7092c0e9405b849624da008c01100b511e623c805a89eb092c48b44dd84961bca05bc24b016d058e0b1805a8313062402d401d803a016a267c24b0ba9129e419805a860f092c183430984960c22248c24b15950cfe125833e891f092c745448b84964812237c24b08dd12061259050849b093402d446184961c02226c24b104d112e1258d268877092c89a443584964a3a215c24b220110361258e328817092c9a14409849649b2202c7d700b510063a2805a87e7244c02d43898712016a1f8c24b27810fbe43c805a87db162402d43e584964eb21ebc24b26890f4e125908687a3092c86b43cf849643521e5c24b21110a26144805a850b0a1402d41c7838e016a143c28700b50a0e141805a85030a0402d427f84fe016a13ec27d00b509de13b805a84f709ec02d423f847e016a13cc27900b508f611e805a839b092c0e641cf8496073a1e4c67d00b50bae175805a8773092c34442498496092214ac29500b50a3e147805a8393072402d43b78cfe016a145c28b00b50bee17d805a8753007402d83b11d2d0e5631982be870f1c6402d435f84d236621adcd0b04d23462068c0d106b6099c1348d9e86b73f5c1398d6086a743fc86940d19f663614135904e8023004406841638022058a19ac0110b5d057e008815e8613004488442f380220d4a0d7c011035d0b4e0088b4a84b30044476424d8022307a120c0111629072e008932683470044a4b419f802221120c3c0111c3505c600891ac82d700448b44159802245ca0a1c01121c504d600890b2814f00442f840258022009203acf1f16de09642a6406b80ea0d7c0354075801e01d400e805b00d61bec1d8935d1d2901d603a801f06fd01d603a80a700d60d6c00e805b163e535c58b947d1082459497f8b10814f1584184801d00b6003c1c3837f29824f5c69394e7072a253a035c01d02b204b4098806b014e050c34382f3003a04d402d41438612) (ReplayFast.packedGroup 6 0x65c969927e82cf09a426f804f0b7603143718fa7194a1ccc1f080f90719058602180d105360ab426f804f02c2059c0b78ec51d8209a476586cb218505be027816f1e5609bc79786cb1e6105be027826104ca3d0c3658f4482cf3cb476482611e81058626f869b0536010c052862d02bb1b8419684808233057408c8267212d057608c8e5b04da3882062c65f0c020ee2021c23b01c203140b080d105360ab4158801d00b207bc26f925106ca08941138f9b1de6401422e9003008635b2062c161047e0a6c34d84df037a059c0b7870b018a14cc26f924a818b0ac415684df0d360a6c0b080d101c2035c252858102ea190c00e84df009e0a54365884d0b8e05742b28c01018a062c0d28d631f9a332437d85b71f8106960d283e12072410c6c385b719b9069637d82cb196a218a0c5d05920ae337c2db8d8c82eb1a6c26f84a50b2616040de816102ce0a6c11f816f0562034415680df014a08a40ba81fd06ae1bd40cf885f0df505d60278317028e00dc0c741678866059a0b7c24d014e190437041678c7e079a0b0c0d105360ab415881bd02c205bc0b3869b09be0edc169801d06d630044e4835482df013c14a416d98fa32040f88c7a82cf137c9284161803a08ec070805901a20a6c15682b101ae1a6c26f86a106c6059c37087ef02c205b47798d6d1996401c8028947201505b6928809882c3137c4af856302c1059e0278295003a1b2c96983b709be21341b1841f0c961a5c2c085c70aca02640ba40d18536038415682b1014a1a6c26f804f02ce05b40b786e30dc21ccc0c584a50b0216540688bf903a1034634d84df01be035c15882ad01c20a6c0b3816d014a05bc37186e10e66034411f81bd07e6071c10d863f043a43ac0a380a7034a0c5c1a741a580b205d66b68ccb02ea40120c5c5b50a66150429c842d0c42086c29f854106aa016473e41758b6e400a068c29b0d3605b415682b1049611dc875848f1c460294068816f890209fa0b6c4df0d360a6c0b3823b048e0ee411d84df0d360a6c0b3804f0dc205b42c08697108e192c10d8d4082db08ec34d829b09be091c0b382b1009e06f40b684fb28b2034602780d082db137c0bf824082cf183427f40ef82ce07aca6a86f1009e1ce4077416783d60a9421581a5040e05bc205800b25d60f5c4618383031607f41b240ef82da083c0b382e701de05b497581671ebe06dc21581a50436081c0f7840b00720f5c0ba8cc71e5e3f3c08a8443009217dc7228810841f083c1358350841f353c1298da083fb14d45cf41eb834a0fdc0b681cb9a3e3aec1358e6a834b05b40c8c3cd1d09062e28886fa82df4bac2a7416d80b653520b3c42b1aba354c10d82071ab634ec45992eb18ce19cc6ac415b9d1e34541368e2a82831cfc75d40d99e1e110c653404381ee120c02181b0818f03cc0594093812625d2056d40b1a59025e3f28dfc8127018c4c54091809e28fc51491db1481010e9a98002802305b400886c10d7e05ba008c19100220a041438043067a0cec15f40438022010c00e8097003a004404886f10086013c39c8092812f0e041ee409381fa0362048c191002205b41db8281050e003c00e824d117e3b540f581e306c5021e02c84a2802300440b680870da20a241b94011812205b404386cd008600441408289050e007407e80930266025c063847b0159031e368885d0295025e0b286fb1f45024e07e809102da021c36686c10d42010c1408289050e00740638037280e025c0f781410126398c6858e21282e399a0a0c1030586056c1ee4097806e50c404b40c78122021c1438e5901fa05b4366804305020a24143801d015a11ec1b540ad803a0f7402c8ee1197e355c7ae8fb7091a3742048c01d050e0a24140804302da021c07e80910da21b3436086a1034902460c586d10d9a1b040079407039607f404884e909c6040c04b93db05860b040a0816702d602b42c380c715e502460fe80370da2024409991ea83fb00dc87e81652861072e01b81cb16da059410782bf0582040c945845f08aa0f741a183452589072e96f805907ba39f20d2c1fd192e3af472a87931a3d05be0088eac82db013c00e873f26ce3afa0a2c14513d1052e1ce814b00c62bf48ed8aea829729d48ed8a6e828b2a3c9868aa6823b01641ee906081b30164830404380860364a1580fd23620c7206cc04305120a1c027801d010e1b3436880fd2362475418d918f023a4dec0a59267056e0384277947f01b20d8481540d986ca089a043c0111d5a013c00e87388087007416781a501c203649c48011051200740e583c90086021c07e85b923620d9462b8210810f036406e800f028a46c40b591ab02de05b404387048087038406c938901ba16e4007852f0a6e46648d8821106ca05a40b585610ace46ac3ba80430e090846702902b0dde43e20e5c0e101a6013c9a741a5803a48d495183650323007402791ca81d34a8c1b240c38d360c0a04ace611a2a03a46d74087810e0d8a042c1790129004606183df0186004404284bf01fa2e9c9ad8c0e810b030c04289d0812b4a8c06e80d90321004604a84af002203842548f7909550046061801100c603f4549935b157d030e0088063010a025425780c3034a132c0e590a51309072e0d284b30996004403184af050e140a0d2c01100c612bc14383a5009e133461884b71846)) (q (ReplayFast.packedGroup 6 0x1bec0b38171025a2d4464a4171809e063a0b3c38b009e1f8418894ed24a24fc436b86fb02e206d40b38ea0836b1f841d68bd282e30c4437d836682cf110c7594161866a43940124125809e0e82040c08100b60bac178828a81ff175c12440d19d463ad464b88d91c7d020607f80810127494436e93f0810303fc17b83c70b760bd40408973071a0344477408181fe059c021829b0b560bdc1e3805b05d60bd4178809311de02c404084b7184a2b1c0328a56810302040b891cf1e6e02647948c72812703fc0b38043053616ac17b83c700b60bac17a82f1024a02048e780930132429c36a822f02c202c412e8d8681031b74369808082e308bc36a8cf8824b03fc0b38043053616ac17b83c70b76016c17582f505e204948e786d312d208bc0b084b7154a01945f2416197aa02fc5514125895e026409281611ffe12ec5ea4161978e12dc5e440ff80b60bac0b081c300b60bac17a86a1053a0a6c14b8253036a1b3c36a81cd1d2e056c14a826f02e210e407f8cf31a0e34cc68240ff84da03fa137c2f705ea111c4db425d98e209bc631425380b60bac369820083870bac02d81b50da6094c36a86c305ee0bc40e683ab1b0e3c2482990431bce03ac0e18495131d094e14d93be839b295425441b580b60804175416780b60bac0b0c161277d049e161812704e609bc69541279af23bfa092c1671315024e04c90a71919016e04982eb05ea0bc4093805b024905c670084d116e9049e0e18b0280b7016c09382eb05e20bd402783e508560f4435081710e72419c6d1882f210105c602787391f19049e17582f1039a1764230931305ea0a6414b9193018214d4905836a81830d8c172836a80b70bac17883e508564c4c1e8843500b60a5c8128e831cfe38e43398c848127030404982eb0386049671a82f5059d03fe0758da681830bc417580c101260bdc07f812700c6261456685b30249049e17a82f1024e49841b5412785d60bc41f2842b262610d4049805b052e0b6207fc5ad09e90306031804f15a6013c060926114c903068d8804f17120bac007804f05ea0a941ec932102e230aa049c04f05e22c6c17b82f113260bc4060809301c202f417582c701fe52748bc8ff5097e2c2a049c0c1017a018c17b82eb05ea0bc4163809301fe29ca060c2f100c6030495181270aaa154c5024127858e0e7c4fe83e881830bc453e405b9f1203043b9812700b62c4c94281b51a8e09746b541b584be09cc7b5405b824e016c3b98f89036a094c12f8f25054244c46e542539a7a08142158d74836b049c339805b8ee63e240da825f04e63db402d8f6a836b1dcc7c48d6f1a8e016c12e82c0824f1dcc7c48f711ae606d412d8ffd250a016c5899011088617dc812937f07ae07bc1028e0f1e72012440887891c8a1f2c09388da83db07b45ae8aab078a2da20f6cb5d1731071612d8e5482730ffc12083fc814b213c09a406b8cca1b7a02dd2eb0505006e1208d08801700744e082f50502197c00e8253076a21cc267805b0772120430686010c160cfc1698667012e007400583b507d611bc1fb80a50036004c027818d218e4e6c2cd813916a201ac8818c5103da0714494898085a70a0412988731d0d094e00e81190502197c129801c836f06cc0da81b71e450a0600e828105a605740c782d38502007416980ef1ca50b4e14088e300390b2e1108e0c85873c2c6c4826d20590b067fe825f1ad50906140824084ab392c74782551c550a567168d1704da3a42120c24105da0fe400e828b88c2063a144c03d031d09061fd82c7003a3894120826f1d090a1e01b81348503007417a89c084cb183401e81ce84c3197c129c60d077101f62cb807d09160802117c22f1b79092e36d86cd02e9091e65d85448047006c01142418faa4212115c02d09ed0846226801083a7074c13e40db81b611e2107c5ad05f907e64a7828e83e7102400841e7887600420eec40d003907469a3828a834b094c33d419783f220120c5c775254a05d6294829482df003c0bc87ab26820bca0b0d3470da6028a0aec29107e24d1a0acc6ed0df103c60268146812b02540788cf301ee36a2078c0f10ec5035e0e3829481a3261403289e08087137c34d84d709be0ab414d80d124a2058406b804303de0dac79a40d78b564922021c69b01ae0a6c06880430b56057406f816f0316058426f8c8d24a2038415680a5009e06f40ba863f0c8208941848197094212941e7815906c9065e2d585951d8505d626f92510b7626340ba897500a626420c5c04f239e1b2c294417589be4944584415d89be1a6c14d8043014a05720b0c4df0d360a6c02180a502c205720b3caf9098e2bea0b0c1610b56010c068829b01ae037c052869b0926013c350816f02ce05d4130826503e2031466d904d01f2012423f877b00561e343288757049201c40bf8439087e328c81b417582ce010c0b080c50d36037c06b829b01a2010c0b78493009e062c0ba8cc704de32f20c5cfb104de3f520bac1f30d422bbc32983b11f5d059e34d80df01ae0a6c068804302de058426f925109261a840b38c9b1dd2012430d8eed0e661b2c77386530d222bbc41681ef0e8e3b741b481dc82cf1a6c06f80d705360344021816f02c203841588493009e1a840b38c9f1e0a07dc57786531e061b2c784416f8b56137c92880a5009e1374294817f0d96) (ReplayFast.packedGroup 6 0x1ba092c71320e104862648bdc823f4d6c060411d806a016c00e804f072903a6060803500b609f40088279003a064437d908100da2fc49ad8b9680db3c842fe8da31fba1ac435386b320fa420c83982b51be201b404e804b03de50547b140d5813a012a060c05b003a013c5f74091810a016c00e804f01222e540608a41247e2fb43d68aa881230244060c155066600d402d801104f200740c883650242074c8138fa5204247543588fe3061e2e5a048c33300b6007404880c11452496452140c1810a016c13e801d247e067c2d681331032091a048c333010a016c00e8505012248fc37d80c081231674282803500b609e400e8a691452024418c84af09aa12f40a289bf01aa28f2042c0850df609b205bc3650481021602d801d04f2049415885ad006a048404280d104460dac20c8128810b003c04283db242502b612e907b20f21a9c7e940878066206c86e80b2809700c40564035806a021ca6080b70d42016c13e801104f200740c8836b06ca07bc0ef83332102368c7908f55009649ec15a877f210643fc0eb4087806a02dc02d827d002209e400e8191010e03a41998c5d1fba420479085fd023a0ad415686df0dc6420c7aa84af0e4a07c46788223029504760c8805b1b4609f47908031002242042fe8c5f04f23f7400e8df100da027403080b30eba1e0c9f481ef1ec607c41b5816901163d541068348809737c47ee806d1eaa012c17040e9816e021c01a805b003a03060c8811c810f016c00e8179010e48cc07440878b72016c11f801104f200740078191009e0ac415a80dd055a038491f86df06d60d9432086430c7e09640a88569086e073201ac6fb00b6004413c819102721b7c15782b3016e00d411e827d003a16b4043811f001e07f45ab86ed01823fc40a0408780b609f400e91d5010e0d9209cc0b7006a180c87a819100b609f41b940ef8df622f41b590af06c64f340a48453222102de09080b700b609f40088279003a064436f82b5055e14ec11381ab027d02de02d801104f2064415981210dbd016e05b805b0cbe09b404081f280b709b40c880ef016e016c09c8167031a0e140ea418d832202dc14d92eb26fe085421a821304e1059e05b819d054904e60ce80b784da02dc0c880ef806a3a2205bc26d01de02dc09c82a4816f002c05b4139870a091205bc139016e0fac0b34139876a1beca7384fd0b5a04e40778c37006a0cda05bc3b503220a040c68403109223541e583d30b36092405b936d218d0a060c88403076a212446a92950b3509c68109015204e37746bb913119a509be0c881ca84db064475f41d3832240aa092c011001e064413e838305660aac158823d024a1b7c09b82f307ba074c0c880351d7d0496008819105661b7c15882ab04fa04941ee826d06760752136c01103221b7c0e9d2df0a76196c0e9412583224a8c1ed921304e2049212ed2031fb21a8c3588fda84b700f45fb41719f56125c7d8413984921bbc1e7913280fb01f400b406b80d60a42055c18f221a065203ec04f0afe16ac055801d0b6a063c0ca939307a601f2055c1eb003a02ac248817108c2166c0278cea8157002c0f58139275616ac027857f0b9a1bec30a824b015504e69d585ab260e013ca7640ab83d64eac983801d009e16d4326859b027202ac231425383223aea043c011032200d42538081051e1b7c15a92a3010d091e0c88086848b06441b9424183223a22118cda10d62366a0eec1eb0e7d02ae2eb81dd015202ac1c7936d0b3108be1338c70842309a41398c6683db07b4108826704b63902108d16f1cb507b650f8d0a83d7064400e82410016079e0f38e931cca099c68c41e783ce09cc1ad41e79cb609ac6884191859e0fdc120801d03d6079c77b819083d707ac1678241065d07ae00582ce83cf0b3c1fb8241003a07ac0f38e8726ee0d620f5c2cf07ee090400e884903cf03bc74341dba19a047e08f93d483a729e40318b00839b091c1ab41c38aa61de45948a84837f0044031839f03da2a74509918910a2215c3d787a506f20cac11881c1051d06d61528010833f2fa45c9925916c9056614b835c827f2c0c0318a7c82433a241678121003a0fdc1da8241027e067c0fc81bf186e05641e786030a024b1c87c419f827e09041fb801d01de059a090d115059e00741da8241027e067c0e98120833f0b3c09f82410ade0072009c013002a427412440c78052031a0b3d0251aea09ac7d1415982b20c9a09fc6cb003d01ce2fa86b10c320124016844305f2207c410882321fe1f2c3ab81db08261054039813f090e48820acc2d510f904b610881f281a304246288061937e018c4c24035822204b41b5836503be42d437d804f026e00d477b88b317ee1ce415e80d0806b04b408883650df604dc1b581df00c202040078035002218249bb82a511c605641ea82450283067c1ab4035825a013c088836b03de018404086fb0a0a42d44248739006a3aea096c0610102539c00e81eb003a079c4244061a9ce07cc030801d07ea07ac4244061a9ce07cc08890b50df6013c39f836b026e04b403081ef0e7e14140a080359a3e3a8c01a8e34825b0d940ef873f11662fdc0a08d1f1d46122406841118df642d49e6409381020c2a03dc2e90671005e9f892510aca16ac027838b01261b4400b812d272601ec0884017837206f400b412d8622)))) (q (q (q (ReplayFast.packedGroup 6 0x377a0e6c0071ff1070e0039038837f001c7d441b7800e3a320dac007206506960038de0833f001c81f419d800e411a0cbc0071b05028e00380a2832b001c7134193800e327a0c8c0070329063e0038398831b001c81d4169800e3fea0b3c0071d29052e0038faa8293001c79f4145800e35f209fc00718d504f60038d108273001c780412d800e371a095c0071c7504a60038f32824b001c72d4121800e321a08fc0071cf504760038cbc822b001c6f14111800e33da07ec007073503ee003839281df001c7bb40eb800e32da074c0071ad503460038d86818f001c82140c1800e337205cc0071f6902de133826b0071029e0f58007075102961088cc68143001c736409196061d2c53e4087800e3a3a042c00704a901d60038e9680e7001c0c7406f8c321e0c3a391052489007e00f80070a2a3b42030d29f0b760f1c03089be80db001c0c94063800e237a030c9e107ce261202ec1eb0e6d016e88f8ed2800344bc3cb875f013a125407580b300020282027c43906f500e60038e92806b001c1d69040805f003c053401f8c123afa00ec0071d2100460038200801713342658c30800f00d40038011000e007400f83f50015007e017801f00c2001a00fc007003a007c1f2402f80b6001c00e8191018209447d2400b801609ba008c34d009d001e0c88d1f000e06440088027a16a3afa008c1911d7e06447518191006a00440178075004e17ec24480391d8e027c72a40398322001c01a8011005e01d408880390052013c01381230886110402e8f8722963dd202ec48921b21d743ac87cd21ce206c09e805c807306440038035002200bc03a803919e232a485a803101f900be01c8191192e06440428283238202141418027000e048c036803503220e7c75f8e551cd61e4485a809f00c639e47518761010e11041bb9354804f094c008c06d0369001e01c80350322021400880e9050601bc068800719de3e2c7ec8f53014a07dc024875d0eb21d1c87385d103b1001e068806f0482021407480c70506004401a819101221e2c97194d5005e009c378800701e601cc6248f271e9203bc04f89cf1ea101ce042801101d20a0c03780d1048202443c5802f018e4b8c01394d50de2001c01a819103ee02e40398c4b01dd001e01a81b703223d9470580fb1f863cc47cb809f21b2101c0248115000d02461418011006a06440f7821b016e00bc014811d1eca03ec04890d8823b00d40c880f300e63c9c7a88f49013e273a039c011006a064405c8f8100e63e1a05cc029023900be0088039006a064465c8c79025600bc05c40b78436071c0638611050600e401a8191016e32e46648cb319da19542fa86b10846065a05bc283032202dc7354091832200d47b280110eb2439c04840b7843600d40c8811f016e3e1a08fc0f3006a06442fa86b1023e02dc793411f8052443c43240d180de021407482830022090401c8035032231cc6a78da11ac6350c32a81f701a2086c1188d9b0bea01cc0cb910f1b25034604280e9050606446b1803918e601bc6a181f70022368461c8241018e1e2c0778d9300e6366a037c241010a03a40638011006a0644103836329aa0ccc19e83410dd201bc6a78da11a0636346b4865506ea045418987a1046901be12080e9040e0d8c04280c706820d1c97180270f160a0c01c80fd00de0ae40d680d081fb004401c8035032232e407e8cee80df090404280e9018e081c97180270f160a0c00880350322047c6258f8b1eca3e0407780f300dd047e04f811d1fb241fc5a380a4823b027ca0680b90f2e03ec3af80a4818f0a0c06340fd825602e2074c08500220904036803903223afc75d8c971c6a0dcc2fe91d503b60ccc19e86031c7e37d475a40c7802200e401a81911f1a33c47ee8da3016e4202060c03503223dd205bc09f272e029604f80c68123358ca028fd8810b01b4152406fa25a3e1a036c1911d7e03f401a819108960eea031c09f00521f4402e401f860a007a030c03503220eec00e40398072016e0c88d1e809f00d40c8857500b500e601a8039009e0074008828f04824c0c01a804f002200e41478241043e09b400e800f06d61bec0b484fd17c616b442f93d5066e1bb4052404f832200e401a85750102064401c803500ea090c00f812d009e095c71a405b80220a3a027c03503223e3201cc06103224a148c6803900b60044027878b220e17cc7358ebb1d6a3a8c32a86b10e81018601a81911ca9013e9428219009d016e4e3826e809f00d40c88fa51eea0944008828f204e463481086b1009e1e2c4179014809f409c2fa86b10caa07bc1048f3d0c32065c0d2843921d63dfa01ac05b0476021401a923f009e016c00e80b6809f02149178035810a00d402d801d009e01b40c8907720c1013e01a806f00c62b5c1cf806f00c6013c07480910df6168402d801d001e03040a4921f20920182074c555093a2a7a060c06313f1013e0378063009e2b4a036c05b04fa004413c819100da4202048c06f00c602140c8804f01222a1c54c83bf061e3fbc8ea819120c1024603780630386168402d8279003a06fa037c11d0182016c00e839f0b4201bc5cc85530f0e1cb442d919127462e42037c11d01d216b427e80c1012200d402d8011003a06441cf811f16d204840928bdd0e26360462d85470aa215545e88a4329824f34094814908a2) (ReplayFast.packedGroup 6 0x5a403080b111b20732075c0e5020a074c08a8ed70259039e09080c501ce0184075811d024e04ac07382c904b903ae05d805b05de4f3a05dc0bb046a004c08e82710482016c09f801709ce03aa09fc11d024f004c0db411d80b6047436c8074823b016c10b8093002608d410b864d0c8e139c2b19126818b016c14b80c5048103fe21a8270818b016c10283e4802704f4062805b002603ae030829b0485031605c803904be2242054c0810469004e02d80810026016601f80728027004c2108075217e0772009c5ad0172016c062810504b201cc11c8191001e4bac46080a9026a056400982990a86049c0a08058818b1a2c11a40bb8102016a05cc18300b5026e235801680b7079c0f689c1018a016c05c80bb09d2005c00f90eb013502ee08682b50dc902e6062805b0da2062c138405b83ce01844e0805b01761b4405c405b823a04fc135826304a200e40c9826101d5007607f86dd0da20c0c42481950256048402d801c860703fc0f584e5002e43ac0dbc121003a110c0db422b83aa08ac0eb426b823a09ac09f418b821a0c0c305851481ff07ac040827101fe1a2c0c540ff810242fc05d806080ab01540f580ff1d110bde0ba860903590256087809500c103fe07f826d054903fe17b82a501fd0bde02a807302661bec132c1eb1d7d05b636881dc82130ac40e840ff81fe019c0c38e9a81ff0b3404cd38500c101ee084816c80ab0a4c132817500aa16ac03e806700e600dc09a804d01fe026403d81ac813301f491c84eb013103fe08785c90ac6026202ac29304ca05f41e3805501fe0bdc08984eb03590bde0308c5101c6010c0d640ff84ca05d4304807d01fd073e0ac82ad02db314403040ff854a3a1a02ac5ab04ca05d403e800900aa01ee304860b039d0156033829301fe05ec004807b04ca16440bf85ab078e05f403e80731c8601840e885b518a20ac424680df055a05d432f830f00aa158c04882f702d90c3e29a8b8f0b910996039825708da441c12b807d0b56184c0e7d445015503fe0bf817d00e619b412b8265039e03fc10f40c18c3207d43d3409b8182026a138c46904e2005a184c4e9002d029e221801680c3029c0308309130906b60ba94f303a101fe03f801680c3029c030897300fa083c91f89d7077a0eb48be89dc80c30c3c1d6932113ae01844ee8b2913c101862d681790b7201842ae81ad13bd0c461d68234861f46c44d2430b885a005a0d6c30d035a2742184c13b13c10c1e2b18016860b0ad415481d086071b84180c2b5043d029e05389be85ff029c17f4059814e0162048c0a701210bf605387ea85f3029c4b442f7814e141a17ac0a721550bce053893e80cb029c0324093814e024a178c0a717bd0bb60538bd485d7029c55142e7814e2f62172c0a717c90b8e0538be685c3029c55242d9814e2f8216ac0a717d50b4e0538b92859f029c58142c3814e28ea160c0a714390af60538a44854b029c1b54295814e2aa2148c0a715590a3e05389e88517029c5fa4289814e2fb2141c0a717e509e60538bee84ab029c5cd404384aa0204021821e84ab137c12a86cb0d7a0a0a12ac25504f10a0e2e785cd0a6623ea13cc08125e1095635f824709be16ac76141f7814e0d920e2c1c51a3d07ae0538738838701b40f5817b02fe436a0b3c3ad02cd060e04089c082bf08f410f408b8116005a068c469002d030e75a8ead087a3a8a047c08f002d026e12a86d104e1006610f8e6f03a1005e00b801904f1005e053815f0032301c00b8a4f013645145d240198032057c04d81831749006655b8c0b0186293c04d8ba502be1c5c00c915316e5030e04d8ba5041e338c601409b8136057c06880c31815026e04d8c0881a3029c5fd8017149e302c03281c28137029c14181f7180e005c52780d102be0e245d2809b17f50a0e0fb82798386301a0fbc0a70d4216ec39d827902bd0346350815f075e19c406841ad8cde00e20afc0a717a5030e053813b00321ce4141919707b20204070869b01860a240fb81ad02be0d2c11d8c030a6e16049ce801e8507302c09d8ab680332adc0e18c0717fa070c00c8925124e0a0c52742898cea293a00cc20f176a0a2491b8c0700322e92144cc0716e61c243ee84b3085d08d6053823485072ea4404916516420eb41cb41c3878e2ada068c9c10071030636586cd018102e605c80f301a1031e11e81d08183070c060843f018d06be0bc81ae8503029c1b0427d814e1ce413cc3ad00e905c62c185970321007e00f8622800f001c0b84271800e177a0f6c00703d9079e00381e680d7001c03540ab800e02aa0ccc007033109be003847482b7001c0ad4119800e0462125c0070495035e00380d684db001c8254127800e049a0c5c0070315097600392ee82bb001c0ae4259800e4e0a12bc007051109560038b188353001c0d440cd800e0332129c00706fd09260038cd880cf001c0334247800e2952107c007041d0916003880e82c7001c0b14189800e062205dc0070175060600381808487001c5824241800e426a11cc007272508d600388e48463001c192421f800e0a42106c00704710806003909282eb001c0ba41fd800e39220fbc00708f907ce00383ec83e3001c9c641eb800e37ca0c3c007030d074600381d083b7001c8954143800e050a0ecc0071a7d075e0038d7e83ab001c6bd41d3800e)) (q (ReplayFast.packedGroup 6 0x4ed42188e68818703cc3538d18814b1a1405280f326ce3472052c1ed03360292056c1eb1239029e368891c814b390471b83911a1502560228027012a18346364095860201ea02bc07b0572247403d8055008a082c01b802701ea070c156860d0da207b409d81c7012a0494720807b00ae019c15b81e303be12340b18118812b03cc3558d16811b02b436f813a808b01147108175024a0c8c73493771cad01160ba803701e604f468283231a3a4ddc686403780aa01140ba803718f50116640812118c2099c0e3808d012a011463e82070599025610d82cc811b325c648821f1902009c03d808d056a1b5c07a86a702750236648821f190204846308267004e066c64786b102761b140e780f518fa186c329808d05be4c743ce408d875a0482022cc8f190204846308267004e066c13f8c7f192e027c30c826700f6019c368813b0d5603d424f82bb091a0dc403287c723ba1e54199874703124fdc022802526f6038a01bc121064632549bb8c82804f021412a80a501f20182000c1dd0001008e12e81ea800709740f58001810a0004735800301ee347a001c00100aa31040398171048e019c030810f006e01340468135125a096406182231d11000604a80810002325c0018d1f021600a414d8e55038a027c0fa8285016638d43ae8759217a1d5475a8601054238fc37583530092270c75e861f0765000e04280951d76000464b80751a3e01cc139848500061d743e686fd004e3a8a000c09500ea021468f80011d7609cc10840019a3e04046db809d1e9e38d405c803104f602cc72a875d00023af41518e3f00463ad430f82cb1d11025612190c3010a13542668c18810f023403040859d5a01740538e2b010e3a7c04a80851c961a84040819b03f206c43bf880303523a9475686bf1d52195c30b868e8353029c04a808103f21b2c756411986e20192043c0a71c56021c1948eab216a37ea053c119014e0854039846d1d55029e74081a9014e096c03941a98232084c3c540a79d4a32340538e9e8233015413082191d0102560ad81a90276020404a826100aa046415a826282b7021c0ad823b00ca087413d828d053a020414c8ea71d5204ec74c86a306de3a947398231187630f418f8eaa843b056c7158d15010e066c730809504c2042402a83051d32087475483e10f021e7c16f8e810d56259210ec8c91d4a088c74041a98d4206a413b827f1cc209847538055043a097a0d4c1a90d0a3a9a131c27f043a0562130cf5b00c1097e359852c82f305e409d411983ce04649a481ec84bb16ac18385c884ab3184640912100c10836a6a8e68814b029403041c380de087a0b2c11b02ca076a0cdc1ef00a9056616886e1027503ee10680fb00c904fe2d5813e82ab1604570406582b2066c0e1825500ca2efc5e283ad11f223d41cb4065838605541e3806484b300ec0e6413f860e04fa0e1ca39038601f45df41c3838628e20acc159153d070e0e1806302cf1bec0b341c380c60964169414d826616b40a681c284b34564128c12300e5085e10b813a8133084404c4243810204ea120c21100a908fe01b8077004904fe09f85c8827704ec188828282770f1c09d422f860e4c62072c0e509e108b607288248457039427940e381ca038a089c0e516e1018608980608217042c030410f821e018210bc30900c10236046806080f301e4030408b81160182108c2e900c10816270806083f713ac030410382060182083c10700c1020e041806083eb0bec030407780ee01820ebc2ef00c1033e067806081930324030410182020182069c0d300c107160e2807480df0a5c0e7402383ea01ba010c0210045074e21c841e839b10e4210401788ca005a0e0c41b002d06de26d8016832b116400b419388b6005a0c5c453002d060e228801682f3190c00b408d811a005a0b7c41d002d05a622b801680f301e400b415f82f2076a0acc6c704a9055e02e93aa82770a0c56b813b1869049e0938ce6827f005c27380608257139400b40898112018207ac0f51ccd01962dd82f312c62a7c0328bc482530ab4086cf9f021a018207acc9301e6346a052cc811eb603d4685401388d2005c05281290026330a094c43d088a3302052c469002e3f14662843f1f7900460528010824f41b42219062812f0c8404b411d823a0eac17f84bd096a0b9a08ec3ab05fe0bb426482d8816f047409380b7037d033606680b706be075a052c0a5042208ba093c11d016e09cc7df411d9ab2363c13481d4814f11a4053411589b2005a082c23f03a103f68d2862b0cc2055a075c043184903a66988cf5195a3482069c24701a64dac933854101d203ac07e84ac81d3034c040810f01d201ea07fc01f04c2072a07ec2b30d3a38f400c40eba6d6034c0bc829303ba03ac174829913820eea075c179052613b402a40e982f206442d68073006e040c0b740e78ace005a062c17f01f902ee674843f20c902e69e58074812705e4039803703b501c6353851a80b7050c0af81a2805b07dc11640139f76110c7e2401181720044009805b00e200b407f407180b6039c049821301d100b6257805b058e070405d866b01ce09d43cd8831024203140ec80490026075401680e5020a044407581d70456110c0fd80710ea243fca0086b881d7016c10b83e481cf016c09080c501ce10d4009805b04e203ac04982130252) (ReplayFast.packedGroup 6 0x4d401081da810f021c02a40a7814e0a52054c2e100a60b92053c2e700a60a2200bc307002d028e3508a0e8013002409d40a18d42039201bc0370275002e350800a812f07ec09d4065818a019204ac6a105ed0246075813a81031a840d640198d42006203cc6a1023901ae035813a80df092c09d406da32e019202fc6a1138101761c3806480b31a84186405784720192028c6a105e9013e126813a809b1a8490e404784020192020c36d242100f6350870e80771a84a1540298d424d9a013c6d102750096350869e803705fc03240118d420172004c011016e072c22186d7019900060008059001a002434581cc80130004006825c80030024040800d0001005613780648013010401282bf001a002400d8eb1058a01540168227045209b401d80f1093200540144009805a010401282bf1d620b1411e8009019e05d403981a316f5002601e8041004a0afc11e82c51d62011c013818b005a05d45bd800d0036055425280e30012109a023c00d0036074c0208025058a3ac4013c187009a009a01ec041004a0b1401e8072804b0094023800d00364bb2012c047007616b401680c7001a006c03381d1002a08ec158802500ca108c03c83a70301011e006802d03a20ac40864041805a0034020803b02520742020c1bb001a006c016849903a20ab4020814300a20432020c02d001a006c24c80c7037601540f081a302d600a200dc60b0c0a0562006c01b00820034095805c808300340b49319003500fe13d801d80de01fa00dc00d032a064c016801b008e0074015c2ad00fd0076023801d005602540068193009e035a015c01b005a011c0068193032a007411482af00565094020401d808e0254006819300ae08ac01f801b005a011c02b8095045600ac006823b00be509403281950326023400e802d001a064c00d8047012e025411d805f047a06f40d7809100d9015e00681b7008e02540c9805680db397464480ed1b59017e0c9816f02ea4e8436881ac808f006c14e829b01020254006818300da08aa015c01b047602540068183032600ac023822b00be0a6c036c2470959017e0068095008e08ac01681690326065400d823d0476070401581bd0306028411485ad00e200540368335216a017a050c00d012a011c0c9801b055a015e0ee93a0808f00340e0801b012e02540ca8193005a0204350823d047600ac0de85ad02ea00543688025274253a406e82b10122015a020c1eb0119007615583a7003900ae14e82b5005600fe36293a0805701941d38234803700b404a801b008200fc00681950326074404082a3054e02b40ee8f47005641746f48cdf0ffa3c32020c0410d921b040fc401b805a006c30580a28037006c99f80728037025406180810456006c06f800f030d006e007800d030602540618081045612b42ca858128da0a340c981690142006c023805f216a01b202fc5132982068c02f815305023a1a00dc00d0186020409d81950c16183c00d90c8814300340618081027600fc0ca829f0142182c0ee905b20be1a8c82e40a1801a060c04a80c3010208ac25685930b2a0a7c0c78581008e03ec0c381e90489011e2ca8581267e01b201fc02d007e011c08281f90c162e3c03a4047815200fe016803f008e02b40fc4047807e0284016800d032a064c04082a905460774015cedb19723e1c6e78f270056011c060403f8142030c0078081027600340ca803f1c9a393c3518e50807f00340c18095010208aca36860b014e00fc5bd813300e2126400a81da814f182c04a808104560a341de8097001a060ca4081850d02020490380a70121030e01681d081430dc4032802d03a20ef4050858f02fe07c40f9802d010214c405140ad8c1631b2053c0e10455025e04b80810335025e0068195032600b40ee8eb50196325a04ac00d032600b404a824103ea073c0e84095805a00340c98195042201fe1148054809f05b49d0400d801a084402740718b2a05ec0b0400d801a013e016804f02e90036040800c80b716b40c8400d845a0034027c60b084606640e9400d801a013c039400d80b616ac01681cd03a6003401f85d9080a025a014c02900e5016e02d81570dba4eaa02dc02d02e9001e03880070d6a1ab40ce4041893e08aa016c02d050a06e40208613254a108c3c5818700fe009c04c402d8f1602b40fa821f037201043098499254a005404a878b015a07d410f805b037201043098499254a005421180a7021a3c5c0c1823d004a07940f0802c815b1e2c14680ac802b00540978142815b009c02dd2a50c26010421184990f1606e410a807f00b502ae03b8060814f018c95240a5836e04ea04ac0cf028d024e095813a807b038401e808101a60f1c115800b078e0774756403d8126074401e9091022e48fc0af4093a122053c0a88117247e06ac0a38093007a01bc14d805503ee0892038c007031a1aac0cf40579b1a3c3482f878520b5002e09d800b0982069a024c2b50219010e021813a808b08ec0324037878e2b1c02980ea805300fc0554027804e015401b804500ae025407a8029014a079c0e481c7009202b4095842306fa1b5c48e4049833603cc68c8d07009201c2052c029014e009a014c055006e009c09d809501ea015c02280a503ce17140e481c7018638dc6858e650366186c0148653062a397c24485fb01ee1f3c374820c81ef))) (q (q (ReplayFast.packedGroup 6 0x4e083829300e601540be817b047d002e00281eb1d11001600880051d7d00063058085000100160028603001608842188036801700143018431006e086c04940058026002c0eb86fb002e1a2c00b802903d6024c45981cb005a001200bc00f0df6094c0fb94e7086200a40058017003a07ac0498b2f28b2081c0e580d7043e009406d82b30281007600994e708620814012401780520222009c011002e02e40094017801622cc109802929ce00649d082b50119004e005828d0125002e152814d0df50016009800501a2016c03080ba800b049c068400380be011402f80170bf2002c0ff800501aa01bc0018021003a065c0a2800d03aa06c43bf90ff195a0abc0ec402180be4d2413d8092803b017c00b85f9001607fc00280d50006365c006805f002e17e400581ff000a035419483231a0235d46b38d91023606c402087811b161e7c1f082dc800b002c0378021003a040c6d9801d0042005c0118021003a040c005801703fe17e402f81110062012c00282af018204b2011c05f04f64d240498055010601dc08181bd06520c8c6ed8da51bae04d40b2401d80be4d2413d862d003900869a4800302b5005e001934902b6002c03793491c62197c03193491c520abc005805f2692005c70e802f1a09005e9a480170206369a00bc00b00de017c9a4827b0c5a008400b800d01b201ec15c807e802f002c03793490006005a010c00b00de4d240018021002f005c78a40218016017c9a4827b0c5a00340108023055e32ac0158c771942318c64c802f8066126c88c402b8c5a1a4c0158cf51b723b5c6df402b964a1d443a990ff0eb64464074402380de3c3c6538dc51a6a00cc1018ef88043017c9a4827b0055002e02f827b00164d24710400b80be09ec685862d0016017c9a4803e8017017c13d9349012617e402f827b0016027402581ef005e022c1528fa28017000c02f827b1b52017c13d81031f95000e02d80030016017c13d865f2692018c77181bf06463f049bb8f92802f017c13d80488017013c023800b053a3ada005c05b009e3992001c05b009e12bc316840f087a002c01c802100063f6400b825d00f1000e001862d081e12bc21e80d10016011c0278101053a37bc05a8d9c8043002c257843d0bee013c01080231b41002e21e85f700b6011c02f827b0042002c6af40218006120c01990f68017017c13d843d081e12bc31682b5012e005c257843d0042002c043409780b6358c05a8dd4804310f401040178616005c0f540638c16018a004c0a3001102560508008800f001c004400b80160022049c09500110206040800880330064004407980f2002202fc05f001102460d0800880b30164004405180a20022026c04d001100f601e8008807700ec004402980520022047c50d001102262e28008810b4fec0044075889e0022037c6ab001101b616d800880d70b5c00440658cde0022031d11700110186359800880bb1314004405b8d6a0022027c6af0011011e3548008808713340044025804a002201bd113001100be31c8008804f18d4004401180220022010c4af04b9007e19880088007002425784d30005002600480210aaa1de400f85ad00ad00860108036803f1bec00f8264801300bc013820f00420b54021800905e2132c8ed806c8087007c5328027006e083c0b34037803e09e2013c02f0042007c0538291006e006c02d802700120bc42e18809215a0a2c3fd82d4804f002417884cb004e0294042402785e2009c12180e70012170c40387e309960b8c0cd8085017e142c167800d0852023c0bc809a806f0bc400485c3100e1f8c0bb90d1161e132c1718063010a0b549f580a4804f0bc400484cb0162170c40487db0cf215c48b28026805f008415e402787622e12010c27d003f16ec1e3807d12c6009c00f802100121ddc12e4027878e2b0400f8021001212dc0424021878e010c2dd8021006e2ae200fc01f078e010c563801f004316ec17980530121007e1e380211582008403e83c713f2009c049800900d2007c25785ab005e157407e87c10fce52744b5862f001a02f43468511026e04bc1d683e907c60b1c1de83ee805f008404983c700123bc45664027812600240348021078e2b6493e8a8c8043024c2dd800905e6014c3bb807d14d5007e049807d078e010c004801f05d60bb43bb82c2803f010c00f85bb078e02a200fc3c70012024c00f86310521007e049807d078e16ec3f6877d00420be400492d9003d00861e38290803f119c00ac12300290026013827d00ea090c00f800903a1007e03a82430042087c004c0450012007c1d381f7023d008612b80270012034c00f866b269200840538721074e034c5c2885110b61ebc8c88ba9051e0b040bb8d28804f090c04b80aa804305c403980650236011a004c0210486019c129805500e60224098815d00c203fc10b8027039a0022010c24300ce0154044807b00e60264064816a803f090c010801f015a07aa010c073015a090c03380550042031c0f5802f00ee068c9ab402f84860184037847a804305c402e824301a602b4053802100c2085c2a887788043090c02a81c904ae019c8c680210e1a1c2c027802f03d601aa03ac0ad048607ac00fc01f00ea39ac12782691caa4d2475d40ad8b76034c17e40ab80ce0154039829300c202ac143402180e6022403b82190412) (ReplayFast.packedGroup 4 0x183400081b5028a0c140d2809d0012003c14e81810005003e002800f01dd0006008801f0001003e00882f3003e08cc11b85d30ca2195c42c8019106a0b1c047821080130044019803b003e1e543cb87cd0ebe02cc036814b050a04e42ff84150a0a49ac01a400580420044005801f0012025410880670026008c04c807b000a04d40fe8257021100363008cd4801300441798009003e00340058065040a003c00b801b0746094420b401b801616ac02b401785e6002c03e85bb002e014c52e801b0021005e0088017001601f44f8801b875a0044005807d00da007c3fa828d02260922007c011003e036c00585ab0b6a15742128137001e01c402c401585e6004400585ab00da16d4047883122ca174c00d80270aba0162004c011003e003401e800b0d1a021432c8609288a009400a8009040a009e61782f3002201b404788390fb244e4005807d0b76005c0488962804b002c08a8024802b0bcc008868d007a002c004820500da023c41890ad22ca14242e9801480470a4c005401d833e03bc0da81450292027c01983531051005e1e3800a8023002c17980110b7601f417e828b057a034c0b98123003a009c0348075002e0b52008c00b0b760bf400580d30b5601440088095045d008600585ab060e00442e5401d822a097200bc0112755)) (q (ReplayFast.packedGroup 2 0x51400081b5003e084413d80af0012003a003c011000200f4005801f000e0844146807d022600341384007802200f400f814b000e01b40358601009a3354040865f04160072001c01105e6001400081b5003e1a3404286590c0206340098411002a08440018018802f052c036813e802700140428601031a) (ReplayFast.packedGroup 1 0x179800b0002010c02e813e80030bcc008800100ca0eb401c400180220eb400880050016000c003801700220bcc0028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27942 : (runProg 6 (evenMask 217) (s27942,get4 s27942 0) p27942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7740 u28 28) u64 64),(R u1 Z3 1)⟩,⟨Z1005,Z4946,Z1005,Z1005⟩,⟨(R Z1675 u80 80),Z5803,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2549 113),(R Z7200 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z4064,(R (R Z7851 u58 58) u64 64),Z178⟩,⟨Z1130,Z5218,Z1130,Z1130⟩,⟨Z1955,(R (R Z6767 u16 16) u80 80),Z1955,Z1955⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z385,Z4555,Z385,Z385⟩,⟨Z1243,Z5378,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6915 u58 58) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7455,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4780,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1493,Z5694,Z1493,Z1493⟩,⟨(R u109 Z2315 109),(R Z7005 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R (R Z7762 u28 28) u64 64),(R u65 Z31 65)⟩,⟨Z1033,Z4997,Z1033,Z1033⟩,⟨(R Z1779 u102 102),(R (R Z5842 u63 63) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),Z5268,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2035,Z6786,Z2035,Z2035⟩,⟨Z2840,(R (R (R Z7381 u16 16) u58 58) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z455,Z4608,Z455,Z455⟩,⟨(R Z1305 u90 90),Z5448,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2216 43),(R Z6932 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7488 u58 58) u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1520 26),Z5719,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7033 u64 64) u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3557,(R Z7648 u28 28),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7785 u58 58),(R u65 Z71 65)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z1852,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1852,Z1852⟩,⟨Z2667,(R (R Z7320 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z315,Z4328,Z315,Z315⟩,⟨(R u87 Z1197 87),(R (R (R Z5291 u63 63) u102 102) u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2059,Z6822,Z2059,Z2059⟩,⟨Z2869,Z7399,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z531 43),Z4680,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R u107 Z2239 107),(R Z6954 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,Z7534,Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z4868 u102 102),Z883,Z883⟩,⟨Z1575,(R Z5747 u124 124),Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),Z7077,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,(R Z7671 u58 58),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3984,(R (R Z7817 u58 58) u64 64),Z141⟩,⟨Z1106,Z5047,Z1106,Z1106⟩,⟨Z1882,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4510 u63 63) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1224 u23 23),(R Z5355 u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2084,(R Z6868 u64 64),Z2084,Z2084⟩,⟨Z2889,Z7426,Z2889,Z2889⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4740,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1460 u90 90),Z5663,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2272 107),(R (R Z6980 u58 58) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3380,Z7574,Z3380,Z3380⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4902 u63 63) u124 124) u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1627,Z5769,Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7139,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,(R (R Z7695 u28 28) u58 58),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7744 u28 28),(R u65 Z19 65)⟩,⟨Z1018,Z4954,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5813 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7236 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z184,Z4080,Z184,Z184⟩,⟨Z1139,Z5254,Z1139,Z1139⟩,⟨Z1962,(R (R Z6771 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4568,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1247,(R (R Z5389 u63 63) u127 127),Z1247,Z1247⟩,⟨Z2177,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2177,Z2177⟩,⟨(R u43 Z3009 43),(R Z7460 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4788,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1499,(R (R Z5701 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u109 Z2320 109),(R Z7012 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R Z7628 u58 58),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R (R Z7767 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1038,Z5002,Z1038,Z1038⟩,⟨Z1784,(R Z5854 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4236,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1184 87),Z5272,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,(R Z6792 u64 64),Z2046,Z2046⟩,⟨Z2846,(R (R Z7385 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4620 u63 63) u127 127),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1324 26),Z5460,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2223 43),(R Z6937 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z7502 u28 28),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4851 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 Z1528 62),(R Z5726 u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2356 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3572,Z7653,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R Z7789 u58 58),(R u1 Z91 1)⟩,⟨Z1093,Z5023,Z1093,Z1093⟩,⟨Z1859,(R Z6400 u64 64),Z1859,Z1859⟩,⟨Z2677,(R (R Z7324 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z329 87),(R Z4360 u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,Z5298,Z1212,Z1212⟩,⟨Z2063,(R Z6828 u64 64),Z2063,Z2063⟩,⟨Z2876,Z7406,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z548 107),Z4696,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1395,(R (R Z5502 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u43 Z2243 43),(R Z6962 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,(R Z7551 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4873 u124 124),Z922,Z922⟩,⟨Z1599,Z5754,Z1599,Z1599⟩,⟨(R Z2483 u80 80),Z7090,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3632,Z7675,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z4008,Z7833,Z159⟩,⟨Z1110,(R (R Z5053 u63 63) u127 127),Z1110,Z1110⟩,⟨Z1886,(R (R Z6721 u28 28) u70 70),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z356,(R Z4524 u102 102),Z356,Z356⟩,⟨(R u87 Z1230 87),(R (R Z5362 u63 63) u127 127),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2094,Z6874,Z2094,Z2094⟩,⟨Z2893,Z7431,Z2893,Z2893⟩⟩,⟨⟨Z611,Z4744,Z611,Z611⟩,⟨(R Z1464 u124 124),(R Z5669 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2294 u124 124),(R (R Z6991 u64 64) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3432,Z7584,Z3432,Z3432⟩⟩,⟨⟨(R u87 Z979 87),Z4927,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5776 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7151 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3684,(R Z7703 u58 58),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7750 u28 28),(R u65 Z23 65)⟩,⟨Z1025,Z4960,Z1025,Z1025⟩,⟨Z1742,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2557 113),(R (R Z7255 u28 28) u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z188,Z4108,Z188,Z188⟩,⟨(R Z1145 u70 70),Z5259,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1969,(R (R Z6775 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z2810 u23 23),(R (R Z7365 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4580 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1258 26),(R (R (R Z5396 u63 63) u102 102) u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2203,(R (R (R Z6923 u16 16) u70 70) u80 80),Z2203,Z2203⟩,⟨(R (R Z3073 u58 58) u64 64),Z7474,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4796 u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1507,(R Z5709 u102 102),Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R (R Z7020 u58 58) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3517,Z7634,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R Z7775 u64 64),(R u1 Z41 1)⟩,⟨Z1042,Z5006,Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R (R Z5865 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2639,(R (R Z7304 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨Z263,(R (R Z4252 u63 63) u127 127),Z263,Z263⟩,⟨(R u87 Z1188 87),Z5278,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,Z6803,Z2050,Z2050⟩,⟨Z2853,(R (R Z7389 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R Z4636 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z5477,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u107 Z2227 107),(R Z6941 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7511 u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4858 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7063 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3591,Z7657,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R Z7793 u64 64),(R u65 Z117 65)⟩,⟨Z1098,(R Z5032 u102 102),Z1098,Z1098⟩,⟨Z1864,(R Z6549 u28 28),Z1864,Z1864⟩,⟨Z2681,(R (R Z7329 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z333,(R (R Z4368 u63 63) u127 127),Z333,Z333⟩,⟨Z1216,(R Z5304 u124 124),Z1216,Z1216⟩,⟨Z2067,(R (R Z6846 u28 28) u58 58),Z2067,Z2067⟩,⟨Z2880,Z7411,Z2880,Z2880⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4718 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨(R u43 Z2247 43),(R Z6971 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,(R Z7560 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4882 u63 63) u102 102) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1604,(R Z5758 u124 124),Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z7109,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3641,Z7679,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z4032,(R Z7839 u64 64),Z164⟩,⟨Z1114,Z5199,Z1114,Z1114⟩,⟨Z1890,(R Z6727 u70 70),Z1890,Z1890⟩,⟨(R u62 Z2749 62),(R (R Z7345 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z363,(R Z4542 u124 124),Z363,Z363⟩,⟨(R u87 Z1234 87),Z5367,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2098 u102 102),(R (R Z6883 u58 58) u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u113 Z2928 113),(R Z7442 u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4748 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1468,Z5676,Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R (R Z6996 u28 28) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3439,(R Z7593 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z990,Z4931,Z990,Z990⟩,⟨Z1658,(R Z5783 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2521 113),(R (R Z7172 u58 58) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,(R Z7725 u58 58),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R (R Z7757 u28 28) u58 58),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z4965 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1771,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z7271 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,(R (R Z4120 u63 63) u127 127),Z192,Z192⟩,⟨(R u87 Z1176 87),Z5263,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,Z6779,Z2018,Z2018⟩,⟨(R u87 Z2820 87),(R (R Z7371 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4588 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R Z5409 u124 124),Z1299,Z1299⟩,⟨(R u43 Z2210 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z7480,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4810 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1516,(R Z5714 u124 124),Z1516,Z1516⟩,⟨(R u109 Z2328 109),(R Z7027 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3525,(R Z7643 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R Z7781 u64 64),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5011 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1837,(R (R Z6100 u64 64) u70 70),Z1837,Z1837⟩,⟨Z2647,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z272 u14 14),(R Z4284 u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1193 87),(R Z5285 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R Z6817 u64 64),Z2054,Z2054⟩,⟨(R Z2864 u64 64),(R (R (R Z7393 u16 16) u58 58) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4647 u63 63) u102 102) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1384 u28 28),(R Z5484 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7527 u28 28),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5740 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7068,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3609,Z7663,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R Z7807 u64 64),(R u65 Z127 65)⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z1875,Z6673,Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4484 u102 102),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1220,(R (R (R Z5311 u63 63) u124 124) u127 127),Z1220,Z1220⟩,⟨Z2080,Z6851,Z2080,Z2080⟩,⟨Z2884,(R Z7421 u58 58),Z2884,Z2884⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4728 u63 63) u124 124) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1444,Z5657,Z1444,Z1444⟩,⟨(R u43 Z2251 43),(R Z6975 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z959 u23 23),Z4894,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1612 87),(R Z5763 u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2508 113),(R Z7132 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3658,(R Z7684 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4048 u63 63) u127 127),(R Z7845 u64 64),Z174⟩,⟨Z1123,Z5204,Z1123,Z1123⟩,⟨(R u109 Z1931 109),(R Z6763 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2754 62),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z372,(R (R Z4551 u63 63) u127 127),Z372,Z372⟩,⟨Z1238,Z5373,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6895 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7449 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4772,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1487,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1487,Z1487⟩,⟨(R u45 Z2311 45),(R Z7001 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3464,Z7601,Z3464,Z3464⟩⟩,⟨⟨Z996,(R (R Z4936 u63 63) u127 127),Z996,Z996⟩,⟨Z1666,(R Z5792 u102 102),Z1666,Z1666⟩,⟨(R u49 Z2526 49),(R (R Z7179 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,(R Z7734 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7741 u28 28),(R u1 Z4 1)⟩,⟨Z1008,Z4947,Z1008,Z1008⟩,⟨(R Z1676 u80 80),(R (R Z5806 u63 63) u127 127),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2550 113),Z7223,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z4074,(R (R Z7852 u58 58) u64 64),Z179⟩,⟨Z1132,(R (R Z5221 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1956,(R (R Z6768 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z386,Z4556,Z386,Z386⟩,⟨Z1244,(R (R Z5381 u63 63) u127 127),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6916 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7457,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),(R Z4781 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1494,(R Z5695 u124 124),Z1494,Z1494⟩,⟨(R u109 Z2316 109),(R Z7006 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨Z1035,Z4998,Z1035,Z1035⟩,⟨(R Z1780 u102 102),(R (R Z5846 u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4224 u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1181 87),(R Z5269 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,Z6788,Z2038,Z2038⟩,⟨Z2841,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4612 u124 124),Z459,Z459⟩,⟨(R u26 Z1312 26),(R (R Z5453 u63 63) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2217 43),(R Z6933 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3150 109),Z7490,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4846 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u62 Z1523 62),(R Z5722 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2334 45),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7650 u28 28) u58 58),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3860,(R Z7786 u64 64),(R Z87 u70 70)⟩,⟨Z1077,(R Z5018 u124 124),Z1077,Z1077⟩,⟨Z1853,(R Z6312 u28 28),Z1853,Z1853⟩,⟨Z2673,(R (R Z7321 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z318,(R Z4340 u102 102),Z318,Z318⟩,⟨(R u87 Z1198 87),Z5293,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,Z6823,Z2060,Z2060⟩,⟨Z2870,(R Z7401 u28 28),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z542 107),(R Z4684 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨(R u107 Z2240 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3319,Z7535,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z894 26),Z4869,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1578,(R (R Z5749 u63 63) u127 127),Z1578,Z1578⟩,⟨(R (R Z2459 u16 16) u64 64),Z7078,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3618,(R Z7672 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z150,Z3992,(R Z7822 u64 64),Z150⟩,⟨Z1107,(R Z5048 u124 124),Z1107,Z1107⟩,⟨Z1883,(R Z6716 u70 70),Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,(R (R Z4512 u63 63) u127 127),Z348,Z348⟩,⟨Z1227,Z5357,Z1227,Z1227⟩,⟨Z2085,Z6869,Z2085,Z2085⟩,⟨Z2890,Z7427,Z2890,Z2890⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5664 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3388,(R Z7576 u58 58),Z3388,Z3388⟩⟩,⟨⟨(R u87 Z969 87),Z4921,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5770,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z7140,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3680,(R (R Z7696 u28 28) u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7745 u28 28),(R u65 Z20 65)⟩,⟨Z1019,Z4955,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5815 u63 63) u124 124) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7237 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z4082,Z185,Z185⟩,⟨(R Z1142 u70 70),(R Z5255 u124 124),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1964,(R (R Z6772 u16 16) u80 80),Z1964,Z1964⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7362 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4572,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1253,(R Z5390 u102 102),Z1253,Z1253⟩,⟨(R Z2178 u58 58),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u107 Z3041 107),Z7464,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4789,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1500,(R (R Z5704 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R (R Z7014 u58 58) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R Z7629 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R (R (R Z7768 u28 28) u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z1039,Z5003,Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R (R Z5856 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7301 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1185 87),(R Z5274 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,Z6794,Z2047,Z2047⟩,⟨Z2847,(R (R (R Z7386 u16 16) u58 58) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u26 Z475 26),(R Z4624 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R Z5463 u63 63) u127 127),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u43 Z2224 43),(R Z6938 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7503,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4852,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1530 26),(R Z5727 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7059 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R Z7790 u64 64),(R u1 Z100 1)⟩,⟨Z1095,Z5025,Z1095,Z1095⟩,⟨Z1861,(R Z6448 u64 64),Z1861,Z1861⟩,⟨(R Z2678 u124 124),(R (R Z7326 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z330,(R (R Z4365 u63 63) u127 127),Z330,Z330⟩,⟨Z1213,Z5299,Z1213,Z1213⟩,⟨Z2064,(R Z6840 u28 28),Z2064,Z2064⟩,⟨Z2877,Z7407,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z551 107),(R Z4700 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,(R Z5503 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R Z6967 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3335,Z7552,Z3335,Z3335⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4875 u63 63) u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1600 87),Z5755,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2484 u80 80),(R Z7097 u28 28),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,(R Z7676 u58 58),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z4012,Z7834,Z160⟩,⟨Z1111,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1111,Z1111⟩,⟨Z1887,(R Z6722 u70 70),Z1887,Z1887⟩,⟨Z2734,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z357,Z4530,Z357,Z357⟩,⟨(R u87 Z1231 87),Z5363,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2095,Z6875,Z2095,Z2095⟩,⟨(R Z2916 u58 58),(R Z7432 u58 58),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨(R Z612 u80 80),Z4745,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5671 u63 63) u127 127),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6992 u28 28) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3433,(R Z7588 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u87 Z980 87),Z4928,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1652,(R (R Z5778 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u113 Z2518 113),(R Z7161 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3686,(R Z7704 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R (R Z7752 u28 28) u58 58),(R u65 Z24 65)⟩,⟨Z1026,Z4961,Z1026,Z1026⟩,⟨Z1754,(R (R Z5825 u102 102) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,(R Z4110 u124 124),Z189,Z189⟩,⟨(R Z1146 u70 70),(R Z5260 u102 102),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,(R (R Z6776 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2816,(R (R Z7366 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4585 u63 63) u127 127),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1280,(R (R Z5402 u63 63) u127 127),Z1280,Z1280⟩,⟨Z2204,(R (R (R Z6924 u16 16) u70 70) u80 80),Z2204,Z2204⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z7475,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4798 u63 63) u127 127),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1513,Z5711,Z1513,Z1513⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3519,Z7636,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7776,(R u1 Z42 1)⟩,⟨(R Z1063 u23 23),Z5007,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1827 107),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2642,(R (R (R Z7305 u16 16) u58 58) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R Z268 u14 14),Z4268,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1189 87),Z5280,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,(R Z6805 u64 64),Z2051,Z2051⟩,⟨Z2856,(R (R (R Z7390 u16 16) u58 58) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4640 u102 102) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1360,(R Z5478 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z6942 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3310,(R Z7522 u28 28),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1547,(R (R Z5737 u63 63) u127 127),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7065 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3593,(R Z7658 u58 58),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7795 u64 64),(R u65 Z118 65)⟩,⟨Z1099,(R (R (R Z5035 u63 63) u102 102) u127 127),Z1099,Z1099⟩,⟨Z1866,(R Z6550 u28 28),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z334 87),Z4470,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1217,(R (R Z5306 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2068,(R (R Z6847 u28 28) u64 64),Z2068,Z2068⟩,⟨Z2881,(R Z7413 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4725 u63 63) u124 124) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,Z5654,Z1410,Z1410⟩,⟨(R u43 Z2248 43),(R (R Z6972 u28 28) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,(R Z7563 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4888 u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1606 87),(R (R Z5760 u63 63) u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2505 49),(R Z7116 u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3653,(R Z7681 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z165,Z4036,(R (R Z7842 u58 58) u64 64),Z165⟩,⟨Z1115,(R Z5200 u102 102),Z1115,Z1115⟩,⟨(R u45 Z1892 45),(R (R Z6730 u64 64) u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,(R (R Z7347 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z365,(R Z4544 u124 124),Z365,Z365⟩,⟨(R u87 Z1235 87),Z5368,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2099 u102 102),(R (R (R Z6885 u16 16) u70 70) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2937 113),(R Z7445 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4750 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1471,(R (R Z5679 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R (R Z6997 u28 28) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3460,(R (R Z7595 u28 28) u58 58),Z3460,Z3460⟩⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨Z1660,(R (R Z5785 u63 63) u127 127),Z1660,Z1660⟩,⟨Z2522,(R (R Z7173 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3708,(R Z7729 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7759 u28 28),(R u65 Z28 65)⟩,⟨Z1030,Z4991,Z1030,Z1030⟩,⟨Z1772,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R (R Z7292 u58 58) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,Z4208,Z193,Z193⟩,⟨(R u87 Z1177 87),Z5264,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,Z6781,Z2020,Z2020⟩,⟨(R u87 Z2823 87),(R (R Z7373 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4592 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),(R (R Z5411 u63 63) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2212 43),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R Z7481 u58 58),Z3105,Z3105⟩⟩,⟨⟨Z724,(R (R Z4812 u63 63) u127 127),Z724,Z724⟩,⟨Z1517,(R (R Z5716 u63 63) u127 127),Z1517,Z1517⟩,⟨Z2329,(R (R Z7030 u64 64) u70 70),Z2329,Z2329⟩,⟨Z3528,(R Z7644 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7782,(R u65 Z65 65)⟩,⟨(R u87 Z1070 87),(R Z5013 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1838,(R (R Z6270 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2648,(R (R Z7311 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R Z273 u14 14),Z4292,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1194 87),(R Z5287 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,(R Z6819 u28 28),Z2056,Z2056⟩,⟨(R Z2866 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4648 u63 63) u102 102) u127 127),Z512,Z512⟩,⟨Z1387,(R (R Z5485 u102 102) u124 124),Z1387,Z1387⟩,⟨(R u107 Z2234 107),(R Z6947 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7529 u28 28) u58 58),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4864,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5742 u63 63) u127 127),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2435,(R Z7072 u28 28),Z2435,Z2435⟩,⟨Z3613,Z7667,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7811 u64 64),(R u65 Z128 65)⟩,⟨Z1103,Z5043,Z1103,Z1103⟩,⟨Z1876,(R Z6700 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4492,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1221,(R Z5324 u124 124),Z1221,Z1221⟩,⟨Z2081,Z6852,Z2081,Z2081⟩,⟨Z2885,(R Z7422 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4734,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1445,Z5658,Z1445,Z1445⟩,⟨(R u43 Z2252 43),(R Z6977 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3373,Z7569,Z3373,Z3373⟩⟩,⟨⟨Z960,(R Z4895 u124 124),Z960,Z960⟩,⟨(R u87 Z1615 87),(R Z5764 u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),(R (R Z7135 u28 28) u58 58),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3672,(R Z7686 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z175,Z4056,(R Z7847 u64 64),Z175⟩,⟨Z1125,(R Z5205 u124 124),Z1125,Z1125⟩,⟨(R Z1939 u102 102),(R (R Z6764 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2757,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4552 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1239,(R Z5374 u102 102),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6897 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7451 u28 28) u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4773,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1488,Z5689,Z1488,Z1488⟩,⟨(R u45 Z2312 45),(R Z7002 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3465,(R Z7604 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z999,Z4941,Z999,Z999⟩,⟨Z1669,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1669,Z1669⟩,⟨(R u49 Z2528 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,(R Z7736 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7742 u28 28),(R u1 Z8 1)⟩,⟨Z1016,(R Z4949 u124 124),Z1016,Z1016⟩,⟨(R Z1677 u80 80),Z5807,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2551 113),(R Z7228 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z4076,Z180,Z180⟩,⟨Z1134,Z5247,Z1134,Z1134⟩,⟨Z1959,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1959,Z1959⟩,⟨(R Z2783 u102 102),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z389,(R Z4560 u102 102),Z389,Z389⟩,⟨Z1245,(R Z5382 u102 102),Z1245,Z1245⟩,⟨Z2155,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2155,Z2155⟩,⟨(R u43 Z3002 43),Z7458,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4783 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1497,(R (R Z5697 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R (R Z7007 u58 58) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,Z7624,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R (R Z7764 u28 28) u58 58),(R u65 Z34 65)⟩,⟨Z1036,(R Z4999 u124 124),Z1036,Z1036⟩,⟨Z1781,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4233,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),Z5270,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,Z6789,Z2043,Z2043⟩,⟨Z2843,(R (R Z7383 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4617 u63 63) u127 127),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1313 26),Z5455,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2218 43),(R Z6934 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3151 109),(R Z7491 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z750,(R (R Z4848 u63 63) u127 127),Z750,Z750⟩,⟨(R u26 Z1524 26),(R (R Z5724 u63 63) u127 127),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7051 u58 58),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3566,(R (R Z7651 u28 28) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7787,Z88⟩,⟨(R u87 Z1082 87),(R (R Z5020 u63 63) u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1856,(R Z6348 u64 64),Z1856,Z1856⟩,⟨(R Z2675 u124 124),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z323 u23 23),Z4348,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1199 87),Z5294,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2061,Z6824,Z2061,Z2061⟩,⟨Z2874,Z7402,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4690 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1393,(R (R Z5498 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u107 Z2241 107),(R Z6959 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R Z7538 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z906,Z4871,Z906,Z906⟩,⟨Z1584,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),Z7079,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3619,Z7673,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z152,Z4004,Z7823,Z152⟩,⟨Z1108,(R (R Z5050 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1884,(R Z6717 u70 70),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,Z4518,Z353,Z353⟩,⟨(R u87 Z1228 87),Z5358,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2092,(R Z6872 u58 58),Z2092,Z2092⟩,⟨Z2891,Z7429,Z2891,Z2891⟩⟩,⟨⟨Z605,Z4742,Z605,Z605⟩,⟨(R (R Z1462 u90 90) u124 124),Z5666,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R Z6988 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3397,(R Z7577 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z970,Z4922,Z970,Z970⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5771 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7141,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,Z7697,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7746 u28 28) u58 58),(R u65 Z21 65)⟩,⟨Z1021,Z4957,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5818 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7246 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z4084,Z186,Z186⟩,⟨Z1143,(R (R Z5257 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1965,(R (R Z6773 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2787,(R (R Z7363 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u70 70),Z4576,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1254,(R Z5392 u102 102),Z1254,Z1254⟩,⟨Z2201,(R (R (R Z6921 u16 16) u70 70) u80 80),Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z7467 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4791 u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1501,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1501,Z1501⟩,⟨(R u109 Z2322 109),(R (R Z7015 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,(R (R Z7632 u58 58) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,Z7772,(R u1 Z39 1)⟩,⟨Z1040,(R Z5004 u102 102),Z1040,Z1040⟩,⟨(R u107 Z1815 107),(R (R Z5859 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R (R Z7302 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z244 u70 70),(R Z4244 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1186 87),(R (R Z5276 u63 63) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(R Z6796 u28 28),Z2048,Z2048⟩,⟨Z2850,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z486 78),(R Z4628 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R Z5472 u63 63) u127 127),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u43 Z2225 43),(R Z6939 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),Z7507,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4854,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5728 u102 102),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7060 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3578,Z7655,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7791,(R u65 Z115 65)⟩,⟨Z1096,(R Z5026 u124 124),Z1096,Z1096⟩,⟨Z1862,(R Z6456 u28 28),Z1862,Z1862⟩,⟨(R Z2679 u124 124),(R (R Z7327 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,(R (R Z4366 u63 63) u127 127),Z331,Z331⟩,⟨Z1214,(R (R Z5302 u63 63) u127 127),Z1214,Z1214⟩,⟨Z2065,(R Z6843 u28 28),Z2065,Z2065⟩,⟨Z2878,Z7408,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4706 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,(R (R Z5505 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R (R Z6969 u58 58) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3337,Z7557,Z3337,Z3337⟩⟩,⟨⟨(R Z931 u90 90),(R Z4878 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1601,Z5756,Z1601,Z1601⟩,⟨(R Z2485 u80 80),Z7102,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3635,(R Z7677 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z4016,(R Z7836 u64 64),Z161⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨Z1888,(R Z6724 u70 70),Z1888,Z1888⟩,⟨(R u62 Z2742 62),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z359,Z4532,Z359,Z359⟩,⟨(R u87 Z1232 87),Z5364,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2096 u102 102),(R Z6877 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2921 113),(R Z7433 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4746,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1466,(R Z5672 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2298 45),(R (R Z6993 u28 28) u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R Z7590 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z986,(R Z4929 u102 102),Z986,Z986⟩,⟨Z1655,(R Z5780 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2519 113),Z7163,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,Z7708,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R (R Z7753 u28 28) u64 64),(R u65 Z25 65)⟩,⟨Z1027,Z4962,Z1027,Z1027⟩,⟨Z1755,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1755,Z1755⟩,⟨Z2574,(R Z7263 u58 58),Z2574,Z2574⟩⟩,⟨⟨Z190,(R Z4112 u124 124),Z190,Z190⟩,⟨(R Z1147 u70 70),Z5261,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2006,(R (R (R Z6777 u16 16) u58 58) u80 80),Z2006,Z2006⟩,⟨(R u87 Z2817 87),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4586 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z5403,Z1293,Z1293⟩,⟨Z2205,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2205,Z2205⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7476,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4804,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1514,Z5712,Z1514,Z1514⟩,⟨(R u109 Z2326 109),(R Z7023 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7777,(R u1 Z45 1)⟩,⟨(R Z1064 u23 23),Z5008,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z269 u14 14),Z4270,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1190 87),Z5281,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,(R Z6808 u28 28),Z2052,Z2052⟩,⟨Z2859,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z500,(R (R (R Z4645 u63 63) u102 102) u127 127),Z500,Z500⟩,⟨Z1371,(R (R Z5480 u63 63) u127 127),Z1371,Z1371⟩,⟨(R u107 Z2229 107),(R Z6943 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7525 u28 28),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4860 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1548 78),Z5738,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3595,(R Z7659 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R (R Z7796 u58 58) u64 64),(R u65 Z125 65)⟩,⟨Z1100,Z5036,Z1100,Z1100⟩,⟨Z1870,(R Z6556 u28 28),Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,Z4472,Z335,Z335⟩,⟨Z1218,(R Z5307 u124 124),Z1218,Z1218⟩,⟨Z2069,Z6849,Z2069,Z2069⟩,⟨Z2882,Z7414,Z2882,Z2882⟩⟩,⟨⟨Z565,(R (R (R Z4726 u63 63) u124 124) u127 127),Z565,Z565⟩,⟨Z1411,(R Z5655 u102 102),Z1411,Z1411⟩,⟨(R u43 Z2249 43),(R Z6973 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,(R (R Z7566 u58 58) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z957 u23 23),Z4890,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1609 87),(R Z5761 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),(R Z7117 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3654,Z7682,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z172,(R Z4040 u124 124),Z7843,Z172⟩,⟨Z1121,Z5202,Z1121,Z1121⟩,⟨(R u45 Z1898 45),(R (R Z6732 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u62 Z2751 62),(R (R Z7349 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z366,(R (R Z4549 u63 63) u127 127),Z366,Z366⟩,⟨(R u87 Z1236 87),(R Z5370 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2100,(R Z6886 u70 70),Z2100,Z2100⟩,⟨Z2942,(R Z7447 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4768,Z618,Z618⟩,⟨Z1477,(R Z5681 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R (R (R Z6999 u28 28) u58 58) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3462,(R (R Z7596 u28 28) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z993,Z4933,Z993,Z993⟩,⟨Z1662,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1662,Z1662⟩,⟨(R u49 Z2523 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3710,(R (R Z7732 u58 58) u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7760 u28 28),(R u65 Z29 65)⟩,⟨Z1031,Z4992,Z1031,Z1031⟩,⟨Z1773,(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2591 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4212,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1178 87),(R Z5265 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R Z6783 u28 28),Z2022,Z2022⟩,⟨(R u87 Z2829 87),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1302 u90 90),(R (R Z5414 u63 63) u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2213 43),(R (R (R (R Z6930 u16 16) u58 58) u70 70) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7484 u58 58),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4838,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1518,(R Z5717 u102 102),Z1518,Z1518⟩,⟨(R u45 Z2330 45),(R Z7031 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3545,(R Z7646 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7783,(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),Z5014,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1849,(R (R Z6272 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2651,(R (R Z7316 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z300,Z4296,Z300,Z300⟩,⟨(R u87 Z1195 87),(R Z5288 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2057,Z6820,Z2057,Z2057⟩,⟨Z2867,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4672 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R (R Z6949 u28 28) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7530 u28 28) u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4865 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R Z5744 u124 124),Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z7073,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,Z7668,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7814 u64 64),(R u65 Z130 65)⟩,⟨Z1104,(R Z5044 u124 124),Z1104,Z1104⟩,⟨Z1879,(R (R Z6710 u58 58) u64 64),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4496,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1222 u23 23),(R (R Z5326 u63 63) u127 127),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2082,(R Z6855 u64 64),Z2082,Z2082⟩,⟨Z2886,(R Z7424 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R Z589 u28 28),Z4735,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1447,(R Z5660 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2269 107),(R Z6978 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,Z7570,Z3375,Z3375⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4897 u63 63) u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1621 u127 127),(R (R Z5765 u102 102) u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2510 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,(R (R Z7687 u58 58) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z176,Z4060,(R (R Z7848 u58 58) u64 64),Z176⟩,⟨Z1126,(R (R Z5207 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1944,(R (R Z6765 u16 16) u80 80),Z1944,Z1944⟩,⟨Z2764,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z375 u16 16),Z4553,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1241,Z5376,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6905 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7452 u28 28) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4774,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,(R (R Z5692 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u109 Z2313 109),(R Z7003 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,Z7608,Z3467,Z3467⟩⟩,⟨⟨Z1001,Z4943,Z1001,Z1001⟩,⟨(R Z1672 u80 80),(R (R Z5801 u63 63) u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2529 49),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R Z7737 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7743 u28 28),(R u1 Z18 1)⟩,⟨Z1017,(R (R Z4951 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z7234,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z4078,Z181,Z181⟩,⟨Z1136,Z5253,Z1136,Z1136⟩,⟨Z1960,(R (R Z6770 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z398,Z4566,Z398,Z398⟩,⟨Z1246,Z5384,Z1246,Z1246⟩,⟨(R Z2176 u58 58),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u43 Z3007 43),(R Z7459 u58 58),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4787,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1498,(R Z5699 u124 124),Z1498,Z1498⟩,⟨(R u109 Z2319 109),(R (R Z7008 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R Z7626 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R (R Z7765 u28 28) u64 64),Z35⟩,⟨Z1037,(R (R Z5001 u63 63) u127 127),Z1037,Z1037⟩,⟨(R Z1782 u102 102),Z5853,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4235,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),Z5271,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,Z6790,Z2044,Z2044⟩,⟨Z2844,(R (R Z7384 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4619 u63 63) u127 127),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1315 26),Z5459,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),(R (R Z6936 u28 28) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7500 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4849,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5725 u102 102),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3570,Z7652,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,Z7788,(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),Z5022,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1858,(R Z6364 u28 28),Z1858,Z1858⟩,⟨(R Z2676 u124 124),(R (R Z7323 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,Z4356,Z328,Z328⟩,⟨Z1201,(R (R Z5297 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2062,Z6825,Z2062,Z2062⟩,⟨Z2875,Z7405,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4692 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1394,Z5499,Z1394,Z1394⟩,⟨Z2242,(R (R Z6961 u28 28) u70 70),Z2242,Z2242⟩,⟨Z3322,(R Z7545 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z921,Z4872,Z921,Z921⟩,⟨(R (R Z1598 u23 23) u63 63),(R Z5753 u102 102),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨Z2482,Z7086,Z2482,Z2482⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z4006,(R (R Z7832 u58 58) u64 64),Z158⟩,⟨Z1109,(R Z5051 u124 124),Z1109,Z1109⟩,⟨Z1885,(R Z6719 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,Z4520,Z354,Z354⟩,⟨(R u87 Z1229 87),(R Z5360 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2093,(R Z6873 u64 64),Z2093,Z2093⟩,⟨Z2892,Z7430,Z2892,Z2892⟩⟩,⟨⟨Z606,(R Z4743 u102 102),Z606,Z606⟩,⟨(R (R Z1463 u90 90) u124 124),Z5668,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z6990 u58 58) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3399,Z7579,Z3399,Z3399⟩⟩,⟨⟨Z971,Z4926,Z971,Z971⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5773 u63 63) u127 127),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7144 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3683,Z7701,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7749 u28 28),(R u65 Z22 65)⟩,⟨Z1023,Z4959,Z1023,Z1023⟩,⟨Z1731,(R (R Z5820 u102 102) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z7253 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z187,(R Z4092 u102 102),Z187,Z187⟩,⟨(R Z1144 u70 70),Z5258,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1967,(R (R Z6774 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7364 u16 16) u80 80),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4578 u124 124),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1255 26),(R Z5393 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2202,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z2202,Z2202⟩,⟨(R (R Z3047 u124 124) u127 127),Z7471,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4792,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1506,Z5708,Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z7018 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3506,(R Z7633 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7774 u58 58),(R u1 Z40 1)⟩,⟨Z1041,Z5005,Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2636,(R (R Z7303 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z251,(R (R Z4250 u63 63) u127 127),Z251,Z251⟩,⟨(R u87 Z1187 87),(R Z5277 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z6801,Z2049,Z2049⟩,⟨Z2852,(R (R Z7388 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R Z4632 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R u26 Z1331 26) u28 28) u58 58),(R Z5473 u102 102),(R (R (R u26 Z1331 26) u28 28) u58 58),(R (R (R u26 Z1331 26) u28 28) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6940 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7508,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z776,(R Z4856 u124 124),Z776,Z776⟩,⟨(R u62 Z1534 62),(R (R Z5729 u102 102) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7062 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3589,Z7656,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R Z7792 u58 58),(R u65 Z116 65)⟩,⟨Z1097,(R (R Z5028 u63 63) u127 127),Z1097,Z1097⟩,⟨Z1863,(R Z6486 u58 58),Z1863,Z1863⟩,⟨(R Z2680 u124 124),(R (R Z7328 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4367 u63 63) u127 127),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1215,Z5303,Z1215,Z1215⟩,⟨Z2066,(R Z6844 u28 28),Z2066,Z2066⟩,⟨Z2879,(R Z7410 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4708 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,(R (R (R Z5507 u63 63) u124 124) u127 127),Z1407,Z1407⟩,⟨(R u43 Z2246 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,Z7558,Z3339,Z3339⟩⟩,⟨⟨Z932,(R Z4879 u102 102),Z932,Z932⟩,⟨(R u87 Z1603 87),Z5757,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2486 u80 80),(R Z7106 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3639,Z7678,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z162,(R Z4020 u102 102),Z7837,Z162⟩,⟨Z1113,Z5197,Z1113,Z1113⟩,⟨Z1889,(R Z6726 u70 70),Z1889,Z1889⟩,⟨(R u62 Z2748 62),(R (R Z7344 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z360,Z4536,Z360,Z360⟩,⟨(R u87 Z1233 87),(R Z5365 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2097 u102 102),(R Z6880 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2924 113),Z7435,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4747,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1467,Z5674,Z1467,Z1467⟩,⟨(R u45 Z2299 45),(R (R Z6994 u28 28) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z989,Z4930,Z989,Z989⟩,⟨Z1656,(R (R Z5782 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u113 Z2520 113),Z7167,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3691,(R Z7711 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨Z1028,(R Z4963 u124 124),Z1028,Z1028⟩,⟨Z1756,(R Z5828 u102 102),Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z7264 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z191,(R (R Z4118 u63 63) u127 127),Z191,Z191⟩,⟨(R u87 Z1175 87),Z5262,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2017,Z2017⟩,⟨Z2819,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4587 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R (R Z5407 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2206,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2206,Z2206⟩,⟨(R (R Z3077 u28 28) u64 64),Z7479,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4805 u102 102),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1515,Z5713,Z1515,Z1515⟩,⟨(R u109 Z2327 109),(R (R Z7025 u58 58) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3524,(R Z7642 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7778,(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R Z5009 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1833,(R Z6044 u70 70),Z1833,Z1833⟩,⟨Z2646,(R (R Z7308 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z271 u14 14),Z4280,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1191 87),(R (R Z5284 u63 63) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,Z6809,Z2053,Z2053⟩,⟨(R Z2861 u64 64),(R (R Z7392 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4646 u63 63) u102 102) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1383 u28 28),(R Z5483 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z6944 u58 58) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7526 u28 28),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1553 78),Z5739,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3596,Z7662,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7802 u64 64),(R u65 Z126 65)⟩,⟨Z1101,(R (R Z5041 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1874,(R (R Z6566 u28 28) u64 64),Z1874,Z1874⟩,⟨(R u49 Z2694 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z336 87),Z4480,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1219,(R (R Z5309 u63 63) u127 127),Z1219,Z1219⟩,⟨Z2072,Z6850,Z2072,Z2072⟩,⟨Z2883,Z7419,Z2883,Z2883⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4727 u63 63) u124 124) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1412,Z5656,Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R Z6974 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4893 u63 63) u127 127),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1610,(R Z5762 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z7126 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3656,(R Z7683 u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4046 u63 63) u127 127),(R Z7844 u58 58),Z173⟩,⟨Z1122,Z5203,Z1122,Z1122⟩,⟨(R u109 Z1930 109),Z6733,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2752 62),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z369,(R (R Z4550 u63 63) u127 127),Z369,Z369⟩,⟨(R u87 Z1237 87),(R (R Z5372 u63 63) u127 127),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2101 u102 102),(R Z6892 u70 70),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7448 u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4769,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1484,(R Z5682 u102 102),Z1484,Z1484⟩,⟨(R u45 Z2310 45),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3463,Z7599,Z3463,Z3463⟩⟩,⟨⟨Z995,(R Z4934 u124 124),Z995,Z995⟩,⟨Z1664,(R Z5791 u102 102),Z1664,Z1664⟩,⟨(R u49 Z2525 49),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,(R Z7733 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R (R Z7761 u28 28) u58 58),(R u65 Z30 65)⟩,⟨Z1032,Z4996,Z1032,Z1032⟩,⟨(R Z1778 u102 102),Z5839,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1179 87),(R (R Z5267 u63 63) u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,Z6784,Z2032,Z2032⟩,⟨(R Z2834 u127 127),(R (R Z7377 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4604,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5416 u63 63) u124 124) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7485 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4839,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1519,Z5718,Z1519,Z1519⟩,⟨(R u45 Z2331 45),(R (R Z7032 u58 58) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,(R Z7647 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7784,(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),Z5015,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1850,(R (R (R Z6286 u16 16) u58 58) u80 80),Z1850,Z1850⟩,⟨Z2661,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z309,Z4300,Z309,Z309⟩,⟨(R u87 Z1196 87),(R (R Z5289 u102 102) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2058,Z6821,Z2058,Z2058⟩,⟨Z2868,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z522 43),Z4676,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1389,(R (R Z5493 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2238 107),(R Z6950 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7533,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4867 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,(R (R Z5746 u63 63) u127 127),Z1573,Z1573⟩,⟨(R Z2457 u16 16),Z7075,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,Z7669,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R Z7816 u64 64),Z139⟩,⟨Z1105,(R (R Z5046 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1881,(R (R Z6712 u58 58) u64 64),Z1881,Z1881⟩,⟨(R u113 Z2714 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4498,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1223 u23 23),Z5352,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2083,(R Z6862 u64 64),Z2083,Z2083⟩,⟨Z2888,Z7425,Z2888,Z2888⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4736,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1456,(R (R Z5662 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u107 Z2270 107),(R Z6979 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3378,Z7571,Z3378,Z3378⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4900 u63 63) u127 127),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1625,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z7138,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R Z7693 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z177,Z4062,(R Z7850 u64 64),Z177⟩,⟨Z1128,(R Z5214 u102 102),Z1128,Z1128⟩,⟨Z1949,(R (R Z6766 u16 16) u80 80),Z1949,Z1949⟩,⟨Z2773,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z377 u16 16),Z4554,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1242,Z5377,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6913 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7453,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4779,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1491,Z5693,Z1491,Z1491⟩,⟨(R u109 Z2314 109),(R Z7004 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,Z7614,Z3488,Z3488⟩⟩,⟨⟨Z1002,(R Z4944 u102 102),Z1002,Z1002⟩,⟨(R Z1674 u80 80),Z5802,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2532 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,(R (R Z7739 u28 28) u58 58),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27942 ok27942)
