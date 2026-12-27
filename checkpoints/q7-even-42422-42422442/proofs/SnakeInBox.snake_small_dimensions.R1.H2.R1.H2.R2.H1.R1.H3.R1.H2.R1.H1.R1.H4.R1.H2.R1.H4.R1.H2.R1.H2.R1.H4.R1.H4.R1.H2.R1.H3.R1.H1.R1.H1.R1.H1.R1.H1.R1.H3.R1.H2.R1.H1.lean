import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 846773498377797674) (lf 57349)) (node (lf 126456052383911) (lf 109961766567966) (lf 126456052383911) (lf 126456052383911)) (node (lf 106115489988768) (lf 9298086854736732602422) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040927463) (lf 9002677717688710758412) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261243017) (lf 3506487) (lf 104466221613112) (lf 110512261243017)) (node (lf 130304007577771) (lf 139649252048936) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 950340894362599432) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144620) (lf 792721504877281294) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677893651) (lf 3457393) (lf 1677893651) (lf 1677893651)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1071972720797663268) (lf 1728711) (lf 1728711)) (node (lf 8255332403) (lf 8781713109969049321492) (lf 8255332403) (lf 8255332403))) (node (node (lf 2080595987) (lf 113259898847256) (lf 2080595987) (lf 2080595987)) (node (lf 12819341483) (lf 136353267253326) (lf 12819341483) (lf 12819341483)) (node (lf 16980353237) (lf 15571083368) (lf 16980353237) (lf 16980353237)) (node (lf 113643491687329514818043960) (lf 13154648132) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 8707800044979138199594) (lf 4630585349)) (node (lf 26940786647049) (lf 9297969747952281223198) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 136352327729216) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 6493992581253686394892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3227973) (lf 16375513144) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9371765736944066543656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223439) (lf 1004396184787566604) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574827) (lf 103364831641620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954846693886673028) (lf 3375485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675319574676) (lf 9371954890327439704108) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288921) (lf 14966669354) (lf 6510288921) (lf 6510288921)) (node (lf 68727329169461) (lf 11007164452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88521357615247) (lf 7084369463003828371480) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126003272882405530) (lf 100067638165556) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 123709890896033) (lf 78074452492296) (lf 123709890896033) (lf 123709890896033)) (node (lf 8523833451) (lf 7674611236765148987428) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 1062946276330897456) (lf 13221798021)) (node (lf 128104984289445) (lf 9298059819944828796958) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 136352864600136) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 93467883945996) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301854223) (lf 3359063) (lf 8781713156148537688168) (lf 5301854223)) (node (lf 106114751766697) (lf 9150593959243499175976) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 950350790772703252) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 846770198366470164) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893319) (lf 6641539518842936737816) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 1098994319501459506) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 1062942981286101034) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188531870) (lf 138548666662936) (lf 123158188531870) (lf 123158188531870)) (node (lf 69823350956063) (lf 123157382692916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 738665109437841416) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347548) (lf 97867541135396) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7305658333200028598407) (lf 3260715) (lf 127555160834096) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 9298275992726942973982) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443753096) (lf 138553498501216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255299691) (lf 936852085981970444) (lf 8255299691) (lf 8255299691))) (node (node (lf 3288440841) (lf 3260771) (lf 3288440841) (lf 3288440841)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 14966587448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 97866467393556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954929301) (lf 9371702677753190219800) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 116012436914256) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 11946688562) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229502117) (lf 92369580261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356228145) (lf 9372026952319524274228) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 936852085713534984) (lf 15906709733) (lf 15906709733)) (node (lf 14093884494345342271550) (lf 129753378816036) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1161938600137375748) (lf 3178761) (lf 801734195918815274) (lf 1161938600137375748)) (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 1459221260487139332) (lf 9298276005921082507318) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577847527) (lf 765699906978791436) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793297612932) (lf 3211583) (lf 1098982770468175928) (lf 7379454317793297612932)) (node (lf 103915460059277) (lf 7600869298665473605672) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 1004399483054063624) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639725) (lf 103363622928398) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 3178869) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 9298059827641410191404) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023647) (lf 950357389050527782) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 747687708834709540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 138548666662936) (lf 1269907) (lf 1269907)) (node (lf 12685041819) (lf 139652204838996) (lf 12685041819) (lf 12685041819)) (node (lf 1040479) (lf 15839518828) (lf 1040479) (lf 1040479)) (node (lf 136905641238745) (lf 1099008062188847212) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 130853293113386) (lf 2483200005)) (node (lf 57727112224777) (lf 8264961087021922041886) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 9150512907644345892928) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 7674584201973245181964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 106507) (lf 3211591) (lf 15570796648) (lf 106507)) (node (lf 8707709976289488437388) (lf 9298023796645367906344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 950340894765252622) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 6272631656766815633428) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 9298276000423524368428) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 122607358115888) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 91270202982438) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191075032088930599054) (lf 9150404799263056248856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123837) (lf 9371765743541136310324) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764448) (lf 8707529810309797806088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072827) (lf 6567833613938326896676) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 855787295105073200) (lf 2617319431)) (node (lf 1044931881915957412) (lf 136350046027806) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 9371954905720602493000) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8707655913298387664908) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 86871016292486) (lf 3440987) (lf 86871016292486) (lf 86871016292486)) (node (lf 105564995944616) (lf 9298239969427482083368) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 116011094409236) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 6567833605142233874452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546503) (lf 8855148807692109463576) (lf 10671546503) (lf 10671546503)) (node (lf 1107986125593821334) (lf 1490998) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007691) (lf 14966816824) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 96767761121328) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 29140078370853) (lf 9150593950447406153752) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 139650057355316) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 8560036922513145774088) (lf 133056612319460) (lf 133056612319460)) (node (lf 139104664527037) (lf 1044925280483213348) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1677795333) (lf 3211569) (lf 134152230699056) (lf 1677795333)) (node (lf 26941055131661) (lf 9150359772062875484200) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 138555109113976) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225005487863463944) (lf 3211625) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16308920467) (lf 8264952087519248678956) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 950350791846445092) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 1062930883168108564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119913) (lf 139650862661696) (lf 66524279119913) (lf 66524279119913)) (node (lf 1663131) (lf 130856045215854) (lf 1663131) (lf 1663131)) (node (lf 16712130743) (lf 127554087092280) (lf 16712130743) (lf 16712130743))) (node (node (lf 1026919682362613892) (lf 94568603549726) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 175926223028272) (lf 105565330604086) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678942) (lf 846773498109362214) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 936842186350592042) (lf 1138823)) (node (lf 57727112241189) (lf 139648580960286) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554284229) (lf 7600959383852160712768) (lf 125358554284229) (lf 125358554284229)) (node (lf 15503777959) (lf 103364831576076) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3408193) (lf 13959299128) (lf 1006739467)) (node (lf 97318390243469) (lf 9297969753449839362088) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 116011094310920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 12617629710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 136350985551916) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 122608164323366) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 90170691354660) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 156136825372692) (lf 7379508360984463310872) (lf 156136825372692) (lf 156136825372692)) (node (lf 12819259563) (lf 139653010145376) (lf 12819259563) (lf 12819259563)) (node (lf 2089183) (lf 720652915320127496) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933528) (lf 747687701855387684) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 8707664940288851722288) (lf 10000343173)) (node (lf 57728185999369) (lf 105563719991326) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 91268860657676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9463480452) (lf 3359055) (lf 134153572876356) (lf 9463480452)) (node (lf 4362477613) (lf 9371846801737359360040) (lf 4362477613) (lf 4362477613)) (node (lf 132506252353743) (lf 116011094360078) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 846766899831537684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 3408255) (lf 3691192343) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 14161412144) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 1098969579281874982) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 9150449835259330035736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 8855301945472603127860) (lf 106115557138605) (lf 106115557138605)) (node (lf 876645) (lf 747685508200841224) (lf 876645) (lf 876645)) (node (lf 2056435) (lf 8560081973902582349860) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 12617908272) (lf 10134560903)) (node (lf 1400875) (lf 9150539910550412492830) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 123159127523406) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 8707664920497642422284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113260302033030) (lf 3440993) (lf 113260302033030) (lf 113260302033030)) (node (lf 131954281685160) (lf 105564659515436) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 8707655917696434176020) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 131953610063926) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 129756532932664) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 1098975076840013872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773348927599102173188) (lf 9372026936926361485336) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 140200686117047) (lf 9298113875234985246772) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258181) (lf 96766150443016) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054572732) (lf 1062952877159186468) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 11945836594) (lf 40134926082057)) (node (lf 59926403964941) (lf 109962437656616) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 9372026976508780085344) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 127552744914956) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 9371756731943835041836) (lf 31339638579221) (lf 31339638579221)) (node (lf 581655) (lf 950357388916310052) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 1062952876085444628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711134356) (lf 9150359763266782461976) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 14161526846) (lf 6510321749) (lf 6510321749)) (node (lf 17114783927) (lf 104466222415934) (lf 17114783927) (lf 17114783927))) (node (node (lf 1324114369164148775) (lf 8264916051025648255006) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 106115691421857) (lf 9298023804341949300790) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 936839987327336486) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1089541) (lf 3522833) (lf 882808892466692138) (lf 1089541)) (node (lf 31338833174537) (lf 7822230222052832739358) (lf 31338833174537) (lf 31338833174537)) (node (lf 125358554259588) (lf 9371846814931498893376) (lf 125358554259588) (lf 125358554259588)) (node (lf 66528037642341) (lf 1062937482385784844) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3522881) (lf 1071986461069115448) (lf 10403029131)) (node (lf 103915460010125) (lf 100066832859176) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1062965519663857672) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399415980) (lf 765699907515662356) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460757) (lf 8265096202707324796972) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 1098994318696153126) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867061) (lf 936838893184614436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960965571011592206) (lf 8855247886883911794712) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 138555109113976) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 846753704886501384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849851) (lf 6494019616045590200356) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 103365904629808) (lf 11074117765)) (node (lf 97318121824393) (lf 9371810767442782191646) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 9372062987713613070400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 846770197829599244) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11543879812) (lf 3391829) (lf 8781713142954398154832) (lf 11543879812)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (node (lf 131955422773448) (lf 1071972719321268238) (lf 131955422773448) (lf 131955422773448)) (node (lf 1144046262788374758) (lf 90169885884436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 116560312827956) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564270233) (lf 950363986925699122) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028021) (lf 93469226237994) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123708011454617) (lf 113259898847256) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671898681516) (lf 9150485879449511854132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942187) (lf 1044923083607834632) (lf 942187) (lf 942187)) (node (lf 14020088513050675347548) (lf 801730897383931940) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 8781587024572645507120) (lf 11208351879)) (node (lf 1342130966025822218) (lf 9298167906335885885470) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 7969930299079227113608) (lf 131955623329876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1062926485121597452) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 3539297) (lf 5435940877) (lf 5435940877)) (node (lf 11289920813158069854226) (lf 123156845821996) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002018649834406084) (lf 14161182740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 801722101290909716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573011789929414664) (lf 92369177608216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 109964048269376) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 1728568) (lf 1810587) (lf 1810587)) (node (lf 8121147495) (lf 855781796473192498) (lf 8121147495) (lf 8121147495))) (node (node (lf 125905692598437) (lf 6641584558137745408030) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 9298167918430513791028) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 103363220275208) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261111943) (lf 3506485) (lf 8781713126461723738162) (lf 110512261111943)) (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 9372063014101892137072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 666610813934665742) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 8855256905078282829868) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 1044951123033391140) (lf 1827033) (lf 1827033)) (node (lf 1085498367919390896) (lf 107762072190996) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 94300641436780481776877592) (lf 1966192) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 761941) (lf 14966980688) (lf 761941) (lf 761941)) (node (lf 66528306077753) (lf 129754989854828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875314855) (lf 9371720695450234617886) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304816) (lf 123157516910646) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449944167) (lf 666609714423037964) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 114360350015526) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 8707655929791062081578) (lf 90117)) (node (lf 126455112851590) (lf 1294366) (lf 126455112851590) (lf 126455112851590)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309476966532) (lf 3178809) (lf 114361826410552) (lf 756688309476966532)) (node (lf 103915460059301) (lf 6715425583125804515368) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 116009215262728) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358828) (lf 936836692953399310) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5704425491) (lf 3482023) (lf 5704425491) (lf 5704425491)) (node (lf 11363446580124630417428) (lf 8265042159511796252716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023635) (lf 14161313828) (lf 2023635) (lf 2023635)) (node (lf 111830139851395719213236274) (lf 9003074038853966594068) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 123155503644696) (lf 10671579283) (lf 10671579283)) (node (lf 12819341467) (lf 138552290541646) (lf 12819341467) (lf 12819341467)) (node (lf 138553499295956) (lf 1071986467847127148) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496543862660726840) (lf 13959954512) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 127554758180906) (lf 1409392645)) (node (lf 57727649128485) (lf 9371756724247253647390) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 6567779557548658819084) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3260741) (lf 12752224318) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8265006128515753967656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965263) (lf 1062972117002059788) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574823) (lf 1062937482922655764) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 9150666019036560490540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 950357389721616432) (lf 8120901705) (lf 8120901705)) (node (lf 112434676557187077582389300) (lf 765703206855852070) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88521357582479) (lf 7379517368183718068248) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004372394033306) (lf 8264961099116549947444) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709622460577) (lf 720657313366704136) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114833147) (lf 8707628904894762926116) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 1071953475719856176) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 9371846796239801221150) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 138551887888456) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 6567833600744187363340) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593097067773902854) (lf 3424599) (lf 134155988795496) (lf 9961593097067773902854)) (node (lf 132503030833321) (lf 9298167911833444024360) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 950356288330924052) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 8707628896098669903892) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 6715326495137909162008) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 139650057355316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761883) (lf 14161428530) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 1098971778305130538) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823216672799) (lf 131953475846196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (node (lf 1711436585663037532) (lf 103365099323428) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1122313) (lf 3309867) (lf 8781713125362212110384) (lf 1122313)) (node (lf 128654404575370) (lf 9372062969021915398174) (lf 128654404575370) (lf 128654404575370)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1062952875548573708) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435924489) (lf 3309923) (lf 5435924489) (lf 5435924489)) (node (lf 16308936883) (lf 6715425585324827770924) (lf 16308936883) (lf 16308936883)) (node (lf 729171) (lf 14161510560) (lf 729171) (lf 729171)) (node (lf 132507192107185) (lf 103364025581588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 127557510332520) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 12617777208) (lf 16712130803) (lf 16712130803))) (node (node (lf 810742502202318980) (lf 8264898036627138740254) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441187619047669808) (lf 9298276004821570879540) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 12617580552) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 130852890460196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8707664936990316838954) (lf 1106053)) (node (lf 26940786663461) (lf 131951999451166) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 9372062982216054931510) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 792721504743063564) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812294652502150) (lf 3244351) (lf 12751192120) (lf 900812294652502150)) (node (lf 130304812884139) (lf 8264952085320225423400) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 950357387037261832) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 936826793187803150) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704425477) (lf 3277173) (lf 5704425477) (lf 5704425477)) (node (lf 103915996995733) (lf 9371846803936382615596) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826967) (lf 116009617260582) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 765702107344224292) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 139648178307096) (lf 1269899) (lf 1269899)) (node (lf 16845873331) (lf 131956428636256) (lf 16845873331) (lf 16845873331)) (node (lf 778271) (lf 1099009165123027054) (lf 778271) (lf 778271)) (node (lf 1121531563521933528) (lf 15839002732) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 134151828045866) (lf 4630683653)) (node (lf 31339370061833) (lf 9150404802561591132190) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035941177416278150) (lf 9150539929242110165056) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807751488355205487591464) (lf 8707601870102859120652) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 106501) (lf 3342663) (lf 15839232108) (lf 106501)) (node (lf 1450033) (lf 9371810772940340330536) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 950349690858405902) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 6493992585651732906004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910035) (lf 3539325) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796967) (lf 9372062976718496792620) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 116011094638640) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 103365234393126) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140627843104918) (lf 9297978751853001097240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 105565196386356) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714698912) (lf 9002677715489687502856) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114816755) (lf 792723698129174564) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 882808892869345328) (lf 2617368583)) (node (lf 1044928033423917192) (lf 138549069316126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 9150666034429723279432) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 9002803818478277361676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394254614662) (lf 3318163) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 9372026945722454507560) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 950363984912433172) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 792714902036152340) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282224791) (lf 9150296712871999160344) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 113261912113206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 614427) (lf 116011630624824) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 103365905481776) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773132750418941878276) (lf 9298167903037351002136) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953575583) (lf 9371873829932193398836) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069)) (node (lf 139104664395965) (lf 1062939679261130788) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2751668233) (lf 3244337) (lf 936846584397103154) (lf 2751668233)) (node (lf 59926672416811) (lf 98967321215016) (lf 59926672416811) (lf 59926672416811)) (node (lf 128656686538890) (lf 139654889193596) (lf 128656686538890) (lf 128656686538890)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331226124) (lf 3228009) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1089971177462849682) (lf 8855247897879028072492) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 974931) (lf 1004393987374891044) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 1098959680723943444) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119307817394313) (lf 7822194189957278826520) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279119897) (lf 1638472) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056347) (lf 1728700) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 129753110380600) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026919682631049348) (lf 6641602572536254922782) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441187619047669808) (lf 7822284278442500816950) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 846754804666581004) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443547838) (lf 7674638259462424887334) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1062942977796014122) (lf 1204359)) (node (lf 31339370061863) (lf 6715425577628246376478) (lf 31339370061863) (lf 31339370061863)) (node (lf 116561655931012) (lf 8265042170506912530496) (lf 116561655931012) (lf 116561655931012)) (node (lf 9076870068535266164902) (lf 882793497290637324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3440961) (lf 1062977062656868408) (lf 2885787659)) (node (lf 130304007577765) (lf 9371756729744811786280) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125265038) (lf 122608164077576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399416036) (lf 104463134605326) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 950363986120392742) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 103365100175396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 156136825372684) (lf 98966247473176) (lf 156136825372684) (lf 156136825372684)) (node (lf 12819194011) (lf 136355548954736) (lf 12819194011) (lf 12819194011)) (node (lf 1826975) (lf 6051162634893771505672) (lf 1826975) (lf 1826975)) (node (lf 136905708339416) (lf 7674593222366639472676) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 8781451916583824146480) (lf 11074084997)) (node (lf 97318121824421) (lf 7822284265248361283614) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 6494019602851450667020) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 94567463469188) (lf 3457359) (lf 8707908152260916215888) (lf 94567463469188)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 950363984509779982) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 7674584206371291693076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 3441023) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 109963242962996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 14966718512) (lf 16711950553) (lf 16711950553)) (node (lf 134706483601589) (lf 11141382182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 9150449850652492824628) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 765699906710355976) (lf 942181) (lf 942181)) (node (lf 2056427) (lf 8707655926492527198244) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 104465416306736) (lf 11208302727)) (node (lf 163830185680906) (lf 9298113863140357341214) (lf 163830185680906) (lf 163830185680906)) (node (lf 119311039013001) (lf 131955220676686) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150634525732254580904) (lf 9002812825677532119052) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394254614662) (lf 3473761) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 1409068) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1062972117538930708) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 8781442893991406600212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301641) (lf 6641584554839210524696) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 129757338239032) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 11812470832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773348927599370608644) (lf 9298275989428408090648) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 140200686117023) (lf 9371900851529957670964) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 801715504221143048) (lf 7047258149) (lf 7047258149)) (node (lf 1139548160517701820) (lf 1098981674178215972) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 12617924658) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 1376296) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 9298276029010826690656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422773267) (lf 3195245) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864371) (lf 7379517379178834346028) (lf 64325255864371) (lf 64325255864371)) (node (lf 974871) (lf 116009483042852) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 1071960075340202004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972861642219094152) (lf 9297933715856727310360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279021593) (lf 1687630) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 1044951125180874820) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 107764757299268) (lf 16577781943) (lf 16577781943))) (node (node (lf 1324114368224616454) (lf 8855211861385427648542) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 106115691323553) (lf 7600959378354602573878) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369543845) (lf 6272559594774731063308) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 1044926379994841126) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 872488965) (lf 3178773) (lf 1062952877561839658) (lf 872488965)) (node (lf 57728185999399) (lf 8264952079822667284510) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 113262583201856) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 1098966279404814348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3547567) (lf 1099008059235991608) (lf 11476770955)) (node (lf 130304812884133) (lf 8264961092519480180776) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 1071972718918615048) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598572) (lf 792721505279934484) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 8855446056262632734764) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 14161330214) (lf 5973385241) (lf 5973385241)) (node (lf 66528306045013) (lf 1044925284241702948) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777399830) (lf 9150395792063801491480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004373065187498) (lf 139654620758136) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348696) (lf 76974940848136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389615731) (lf 6567806592340562624548) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 882802288551723056) (lf 13221601413)) (node (lf 128104984289447) (lf 109961766567966) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 113263120072776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 7674611223571009454092) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3424597) (lf 129756331606096) (lf 1171471)) (node (lf 7583703081) (lf 139649252048936) (lf 7583703081) (lf 7583703081)) (node (lf 131956429430990) (lf 14161133582) (lf 131956429430990) (lf 131956429430990)) (node (lf 1080995317913796814) (lf 6494019607249497178132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691175943) (lf 6198817661073102192664) (lf 3691175943) (lf 3691175943)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 950367285460631602) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205973) (lf 103365502828586) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105563922088088) (lf 116558433779736) (lf 105563922088088) (lf 105563922088088)) (node (lf 1564735) (lf 9298059832039456702516) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 1062937482117349384) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1711436586065756268) (lf 7674647265562168016932) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 114361021104176) (lf 13355835527)) (node (lf 163834346430474) (lf 9371954882630858309662) (lf 163834346430474) (lf 163834346430474)) (node (lf 8560226109437932765320) (lf 136353669906516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255283307) (lf 1098955282677432332) (lf 8255283307) (lf 8255283307))) (node (node (lf 3288457225) (lf 3162467) (lf 3288457225) (lf 3288457225)) (node (lf 1378164161628233746) (lf 131952938975276) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 8117540287063797563540) (lf 14966489108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 7674647256766074994708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573028832560988180) (lf 7822176175558769311768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 1572928) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 1826872) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 936846589766008882) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517145063557) (lf 6715371534432717832222) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200551833759) (lf 9371954894725486215220) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1044909887320424456) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529118) (lf 114360215797796) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 92919001325701) (lf 3522869) (lf 9003074055346641010738) (lf 92919001325701)) (node (lf 97318390292645) (lf 131952670539816) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967755) (lf 9372081028500401651824) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930667) (lf 738678309348737038) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 9150404810258172526636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 1044957720103157796) (lf 1777863) (lf 1777863)) (node (lf 1085498367650955440) (lf 114359142055956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 94300641405253634983526424) (lf 2031736) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1024093) (lf 1062977069569114216) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466164312) (lf 134153036365940) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127004935774343) (lf 98966650126366) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304800) (lf 136351656640566) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 846758103201513484) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 127554489745446) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 9002803834970951778346) (lf 90119)) (node (lf 1035927981128999046) (lf 113260301500446) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459221259681832964) (lf 9298167919530025418806) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638257863) (lf 738678309214519308) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 3227961) (lf 134153036005432) (lf 900803497552822404)) (node (lf 95119232770189) (lf 7379508369780556333096) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 1004392885984198664) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 792711603501269006) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3556974613) (lf 3539313) (lf 3556974613) (lf 3556974613)) (node (lf 11363716797751741530132) (lf 8855337969871575646252) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728663) (lf 14966620196) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 129752305074196) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 131951596797976) (lf 10671579275) (lf 10671579275)) (node (lf 16845889725) (lf 139651802185806) (lf 16845889725) (lf 16845889725)) (node (lf 794719) (lf 1099008065611399276) (lf 794719) (lf 794719)) (node (lf 13872496542763149099064) (lf 1062977066146562152) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 9003074050948594499626) (lf 2483134469)) (node (lf 31338833158153) (lf 7084369466302363254814) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 8265069192104676802624) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 738667308461096972) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3293509) (lf 13154877508) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 8855301938875533361192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 14161117196) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 1098966279941685268) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319459988) (lf 9298239971626505338924) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973286937) (lf 1004400585250062384) (lf 5973286937) (lf 5973286937)) (node (lf 112434528969722038816768052) (lf 792724804620124198) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 105014166282383) (lf 100065759117336) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559221) (lf 9150404814656219037748) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 6567707497755597504520) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599027) (lf 9002776810074652622884) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1098975073886732336) (lf 1105927)) (node (lf 128104984289417) (lf 113260301500446) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 792710503989641228) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955787) (lf 3359067) (lf 134156257230956) (lf 113810124955787)) (node (lf 132504104607917) (lf 9371954888128416448552) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 950357387842568212) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 9002776801278559600660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 86871619387416) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 105565330604086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 14966734898) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 11409817642) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188531864) (lf 9298113859841822457880) (lf 123158188531864) (lf 123158188531864)) (node (lf 1432179870104207390) (lf 136351522422836) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1990887) (lf 6494001586253917896712) (lf 1990887) (lf 1990887)) (node (lf 139105067245757) (lf 855774093315080228) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1677795335) (lf 3326251) (lf 9003074054247129382960) (lf 1677795335)) (node (lf 1417261) (lf 9372080983420424912926) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 136355548954736) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1098981672567603212) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219405) (lf 3342691) (lf 5436219405) (lf 5436219405)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 729159) (lf 1728672) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 855765297222058004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929289) (lf 6641602569237720039448) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728667) (lf 127558315638888) (lf 1728667) (lf 1728667)) (node (lf 17114800375) (lf 104464342564920) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026919682631073957) (lf 9297915704756752678942) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1441187619047669808) (lf 9372062981116543303732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477)) (node (lf 140204578889919) (lf 134151425392676) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 9002812842170206535722) (lf 1138821)) (node (lf 31338833174565) (lf 136350046027806) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 9372080996614564446262) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 801728703997820940) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294652502148) (lf 3350935) (lf 13153894456) (lf 900812294652502148)) (node (lf 130303739125901) (lf 8855247895680004816936) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 116007603994632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 9529917454) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704687637) (lf 3252619) (lf 5704687637) (lf 5704687637)) (node (lf 134702859460787) (lf 116559775957036) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 122606687027238) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 792723705108496420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 156132396138508) (lf 6715425574329711493144) (lf 156132396138508) (lf 156132396138508)) (node (lf 12684976283) (lf 136354475212896) (lf 12684976283) (lf 12684976283)) (node (lf 1843423) (lf 15973638254) (lf 1843423) (lf 1843423)) (node (lf 136905708437736) (lf 16375873652) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 801737494453698608) (lf 4630814725)) (node (lf 57728186064937) (lf 9297978755151535980574) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 9002749775282748817420) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 368653) (lf 3424585) (lf 15973449838) (lf 368653)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 1004392886386851854) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 6567779561946705330196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930791) (lf 9372080991117006307372) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885013) (lf 122608164405296) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320629) (lf 1044926383753330726) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 7822284277342989189172) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976446263456) (lf 81372987424776) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17114816747) (lf 846773497975144484) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 1062952877964492848) (lf 4765048839)) (node (lf 1044931881915957384) (lf 139648580960286) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668906181) (lf 9372026963314640552008) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 96766418878476) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113259295359110) (lf 3375457) (lf 113259295359110) (lf 113259295359110)) (node (lf 131953275011240) (lf 98967589650476) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632900) (lf 950367283447365652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 846773496901402644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159239) (lf 9297870665461944008728) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 127557509644344) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618382004) (lf 936845490254381104) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10773348927599370633253) (lf 9371954879332323426328) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114341567) (lf 8265096207105371308084) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 792708304966385672) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 1098968476816965668) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4899151881) (lf 3162419) (lf 1062947375842525234) (lf 4899151881)) (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 8707800028486463782924) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226120) (lf 3309929) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 778263) (lf 1004396186398179364) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 9932570644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 720660063086346376) (lf 8264916047727113371672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953443865) (lf 131954818023496) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956932425629850) (lf 1827004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880247) (lf 134151156957240) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 175926222979120) (lf 8265006136212335362102) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676901) (lf 78074720927756) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 8560081975002093977638) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 1098971775351849002) (lf 1204363)) (node (lf 26940786663433) (lf 7084360459103108497438) (lf 26940786663433) (lf 26940786663433)) (node (lf 125357748953220) (lf 8855337980866691924032) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 936836692819181580) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3473729) (lf 1071984262045827128) (lf 2885804043)) (node (lf 103915728511117) (lf 7084369471799921393704) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092016033906830) (lf 950367282642059272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 738678309751390228) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 950367284655325222) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 855774099891798052) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 156136825323532) (lf 7822230218754297856024) (lf 156136825323532) (lf 156136825323532)) (node (lf 16845889707) (lf 138554572243056) (lf 16845889707) (lf 16845889707)) (node (lf 1843297) (lf 6124949611188743929864) (lf 1843297) (lf 1843297)) (node (lf 136905574121688) (lf 8560036937906308562980) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 9002812845468741419056) (lf 13221568645)) (node (lf 92919941079177) (lf 9150449838557864919070) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 9150666030031676768320) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 6567806579146423091212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11543879818) (lf 3539279) (lf 8781695128555888640080) (lf 11543879818)) (node (lf 7583703085) (lf 123156577386536) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670280) (lf 1044957718626762766) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 8707601874500905631764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691175955) (lf 3473791) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 1474612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272217) (lf 116010422566962) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 792727003643379754) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123705863954585) (lf 8265042148516679974936) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 9298023803242437673012) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 792721504474628104) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 9002803831672416895012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 8560226095687728234544) (lf 13355786375)) (node (lf 163834346438699) (lf 8855446048566051340318) (lf 163834346438699) (lf 163834346438699)) (node (lf 128107132035209) (lf 138552290541646) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 97865930522636) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1006739465) (lf 3490145) (lf 1006739465) (lf 1006739465)) (node (lf 1378131176279400466) (lf 113261241024556) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 134705007206549) (lf 1071972719723921428) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 9002803822876323872788) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 138550679928886) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 130856044576824) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 97867272749106) (lf 2023543) (lf 2023543))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 8855446060660679245876) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 8707664918298619166728) (lf 7852630117) (lf 7852630117)) (node (lf 9335178535360133824700) (lf 12617809956) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 92919001325703) (lf 3309875) (lf 8707908135768241799218) (lf 92919001325703)) (node (lf 59926672416805) (lf 113260972589096) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 9372063005305799114848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 130851279847436) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 122606552809508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 1098981673104474132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 972865490711134344) (lf 9371720692151699734552) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94298575369917379513745432) (lf 1736788) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 794717) (lf 1062965523690389572) (lf 794717) (lf 794717)) (node (lf 9372063017957968363702) (lf 114361827065936) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10847144912192706764806) (lf 9150359766565317345310) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115557105825) (lf 8265042165009354391606) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041038983332) (lf 6493920523659648335884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 11140530214) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1409359877) (lf 3277077) (lf 1098981674580869162) (lf 1409359877)) (node (lf 57727112241161) (lf 8855247890182446678046) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528711) (lf 116561118134336) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642281) (lf 10738565132) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3178821) (lf 15838576696) (lf 13624254603)) (node (lf 130303739076749) (lf 9150404808059149271080) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 1098994316682887176) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399366828) (lf 801728704534691860) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 9150593961442522431532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288969) (lf 1062972119015325738) (lf 6510288969) (lf 6510288969)) (node (lf 66528305913909) (lf 1062939682751217700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399822) (lf 9297969744653746339864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187482) (lf 139654889193596) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1585320401457348688) (lf 720654014831771656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8389615723) (lf 765702100364902436) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 936845484885475376) (lf 11074183301)) (node (lf 128104447402121) (lf 8265042151815214858270) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 123158724870216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 8707628891700623392780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080497675) (lf 3490133) (lf 130855843250256) (lf 2080497675)) (node (lf 7583834161) (lf 9371873823335123632168) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 14966439950) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788374734) (lf 6567806583544469602324) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268893331) (lf 6346391613663047041048) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418983) (lf 131953475846196) (lf 135801968418983) (lf 135801968418983)) (node (lf 9150593986187708924056) (lf 1062965522482430002) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641205941) (lf 882798996190953514) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 123156108132504) (lf 131951596797976) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738356211743) (lf 9371846808334429126708) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1098966279136378888) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756252) (lf 8707664933691781955620) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 8707908134668730171440) (lf 11208417415)) (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 9395699724) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435940873) (lf 3195235) (lf 5435940873) (lf 5435940873)) (node (lf 12282405043) (lf 136350985551916) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 122606553661476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 8707664924895688933396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988168) (lf 8264898033328603856920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136297) (lf 113262583201856) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056415) (lf 116011228954686) (lf 2056415) (lf 2056415)) (node (lf 8523800691) (lf 1062947379332612146) (lf 8523800691) (lf 8523800691))) (node (node (lf 125906229469349) (lf 7084306415907579953182) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287656606) (lf 9150666023434607001652) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 1098953083654176776) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902398014) (lf 127554355527716) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 110511187370117) (lf 3359031) (lf 129754318340146) (lf 110511187370117)) (node (lf 103915728511147) (lf 136350717116456) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 9372081032898448162936) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930661) (lf 747685508603494414) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9297978762848117375020) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 1062965521542905892) (lf 2023641) (lf 2023641)) (node (lf 1085497268139327664) (lf 8707908119275567382548) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 221203) (lf 109961363914776) (lf 221203) (lf 221203)) (node (lf 94300641436780481776779288) (lf 2064508) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 15101305045) (lf 1099005866588143720) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164280) (lf 1540256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005875298439) (lf 100066161770526) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194305052832) (lf 138550679928886) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 6567833617236861780010) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 96768432144426) (lf 155655)) (node (lf 126456052375686) (lf 116558836432926) (lf 126456052375686) (lf 126456052375686)) (node (lf 11953940565910847266820) (lf 9371954895824997842998) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257831) (lf 747685508469276684) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812293645844612) (lf 3277113) (lf 1540152) (lf 900812293645844612)) (node (lf 130303739125925) (lf 98967321215016) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 950350789967396872) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 96766553096206) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704458261) (lf 3359091) (lf 5704458261) (lf 5704458261)) (node (lf 11363716796102272647188) (lf 9150485875051465343020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1827015) (lf 1004399485067329574) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 134150351650836) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 136349643374616) (lf 1302683) (lf 1302683)) (node (lf 12685041835) (lf 123159530176596) (lf 12685041835) (lf 12685041835)) (node (lf 778319) (lf 15839420524) (lf 778319) (lf 778319)) (node (lf 136905775554793) (lf 15570567272) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 129753781469226) (lf 4630618117)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 8855365002464456196160) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 846766899294666764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3342661) (lf 13960183888) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9150449844055423057960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 14966423564) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291535) (lf 10738630676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087250813060) (lf 3441021) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 9372026947921477763116) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 116010288349232) (lf 8120901657) (lf 8120901657)) (node (lf 112434676557187076642734132) (lf 801732003874881574) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 105014031999119) (lf 8264961083723387158552) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 9297978767246163886132) (lf 12953559213) (lf 12953559213)) (node (lf 8302034753247350751392) (lf 666607515399782408) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599019) (lf 93469494558756) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 11811618864) (lf 1006706695)) (node (lf 792726454291169416) (lf 131951999451166) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 8855446071655795523656) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 846773496364531724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955783) (lf 3391835) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607913) (lf 9150666016837537234984) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 116008409301012) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 93468420816916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 8264852997332330070040) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 109963377180726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007699) (lf 14161510456) (lf 1007699) (lf 1007699)) (node (lf 134705544077493) (lf 801737501433020464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 1432213954964668446) (lf 138550545711156) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1990891) (lf 747672308692598792) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 936838887815708708) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 22541666164743) (lf 3178801) (lf 129754184122416) (lf 22541666164743)) (node (lf 26941055131685) (lf 94569274638376) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 139654083887216) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 12617613324) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 3178857) (lf 5436219401) (lf 5436219401)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 1826976) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 936830091722686484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954912905) (lf 6715389545532692463640) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 129756533588076) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 114359947362360) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026915284316102788) (lf 9371702681051725103134) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 175926223028280) (lf 9372080995515052818484) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388927) (lf 792724797640802342) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 97867943788586) (lf 1204357)) (node (lf 22542605918217) (lf 138549069316126) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 109964048269376) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 87970325921804) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3375425) (lf 1098992666072973368) (lf 1138699)) (node (lf 103915728511141) (lf 9150395800859894513704) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191291231262545068174) (lf 122604673761288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 936852086116188174) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 116011094556710) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 801730904363253796) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873453092876) (lf 7084360455804573614104) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 16845873323) (lf 138553498501216) (lf 16845873323) (lf 16845873323)) (node (lf 1827023) (lf 16376291444) (lf 1827023) (lf 1827023)) (node (lf 136905708437720) (lf 6494001601647080685604) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 8560090987698906873904) (lf 9463472261)) (node (lf 57727649128457) (lf 9371765731446508404766) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 90169349013516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567463469188) (lf 3457353) (lf 16376103028) (lf 94567463469188)) (node (lf 3288703017) (lf 8265042157312772997160) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 122605076414478) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 738671706507608084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910023) (lf 3383707) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 1044957720908464176) (lf 14564368537) (lf 14564368537)) (node (lf 139104664576213) (lf 1062940782262845478) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843072142) (lf 7822284261949826400280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 738678308946083848) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 7674638258362913259556) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 1098981674983522352) (lf 9597689991)) (node (lf 1044931881915941000) (lf 9298086841542593069086) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595131529) (lf 9372081006510169096264) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 801717703244398604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113260302033034) (lf 3408225) (lf 113260302033034) (lf 113260302033034)) (node (lf 131954281685164) (lf 100067101294636) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 1044951121959649300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 8560081965106489327636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 9371657641756916432920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 127558314950712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150688575524852891828) (lf 1062946279820984368) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10773348923201055662084) (lf 9298239960631389061144) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 106115691372703) (lf 9150539922645040398388) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703804) (lf 11006312484) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4899282953) (lf 3195187) (lf 1098976173398360114) (lf 4899282953)) (node (lf 59926403964965) (lf 105564391079976) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 9298240000213807661152) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 114358605185036) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331209736) (lf 3342697) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 31339638579237) (lf 9297969755648862617644) (lf 31339638579237) (lf 31339638579237)) (node (lf 974919) (lf 1004399484933111844) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 936852086518841364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969714099905612644488) (lf 8855211858086892765208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 1098994320306765886) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 1310776) (lf 17114783975) (lf 17114783975))) (node (node (lf 1324087979945549830) (lf 94568603549726) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 106115691421873) (lf 9150449851752004452406) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 720657313635139596) (lf 16443547845) (lf 16443547845)) (node (lf 1148553160883421374) (lf 96768163708966) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 80273610948740) (lf 3457297) (lf 11408965674) (lf 80273610948740)) (node (lf 57727649128487) (lf 98966650126366) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276696404100) (lf 9150485886046581620800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66528037642343) (lf 1044923083876270092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3506497) (lf 15570108472) (lf 9597722763)) (node (lf 130304007577741) (lf 7379517376979811090472) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1044951121154342920) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 747685509006147604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 9298086849239174463532) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 1062965521677123622) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 882795697656070180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 8264952076524132401176) (lf 1302559) (lf 1302559)) (node (lf 12013887643) (lf 139654083887216) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738600517712) (lf 630578718380752904) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 91270471270436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 97868346441776) (lf 10000375941)) (node (lf 128104447402149) (lf 9298023791147809767454) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 9298276011418640646208) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 765688906225369100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 94567463469188) (lf 3375445) (lf 127557308317776) (lf 94567463469188)) (node (lf 4362477609) (lf 131952670539816) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751240) (lf 1062965520066510862) (lf 123159329751240) (lf 123159329751240)) (node (lf 140203773452495) (lf 9002749779680795328532) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 3506559) (lf 2080563207) (lf 2080563207)) (node (lf 105015642841239) (lf 113261777895476) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 116011094655026) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 801734202898137130) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 123708011454623) (lf 9371846792941266337816) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 8855337974269622157364) (lf 139100905971885) (lf 139100905971885)) (node (lf 942183) (lf 87970057486344) (lf 942183) (lf 942183)) (node (lf 68727732084845) (lf 96768029491236) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 8707800048277673082928) (lf 10134610055)) (node (lf 1342130966025822218) (lf 9150593953745941037086) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 8560262142083443769540) (lf 139651802185806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 103363488710668) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 1378164161762459699) (lf 116559775957036) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 134704470204565) (lf 1098994317488193556) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 96766955749396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428896601853558792) (lf 7379454317788934766616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 139650191573046) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 134154579509304) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 103366039699506) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552453) (lf 92369580261406) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9150593965840568942644) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 1139544861982818492) (lf 104464611000356) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 110511187370119) (lf 3391797) (lf 8781695112063214223410) (lf 110511187370119)) (node (lf 59926672416781) (lf 116559507521576) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 9372081019704308629600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 134149814779916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 8264961094718503436332) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 116011094540324) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 12617678868) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972865490711117960) (lf 98966247473176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94300641436780481776877608) (lf 1835104) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8389369941) (lf 1098994320709419076) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 127555966599272) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 9297933719155262193694) (lf 100616656707719) (lf 100616656707719)) (node (lf 869299194305052832) (lf 9371846809433940754486) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 6567707499954620760076) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 12617826342) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 2483101701) (lf 3293461) (lf 12617859114) (lf 2483101701)) (node (lf 31339370061861) (lf 9150395795362336374814) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736546106405347334) (lf 131954281152576) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403045515) (lf 3195205) (lf 15972810808) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 9297978760649094119464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 1004392886252634124) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 87970862792724) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 9298167914032467279916) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967257) (lf 14161362986) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 1098968479770247204) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777367054) (lf 9371756720948718764056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004373065121946) (lf 7084369478396991160372) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457315920) (lf 846754804398145544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523833459) (lf 846770199440212004) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1044931877552980016) (lf 13221666949)) (node (lf 97318121808009) (lf 9150485867354883948574) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 131954818023496) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 9002776796880513089548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080497671) (lf 3539285) (lf 134154378182736) (lf 2080497671)) (node (lf 11216124835161333661736) (lf 9150539916047970631720) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131956429430984) (lf 950349691261059092) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341966) (lf 765693304271880212) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671562903) (lf 86871619387416) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1062972119552196658) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 1044928582776586282) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1008911880453079192) (lf 136349643374616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823350956087) (lf 113261777895476) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 10738532360) (lf 1925349) (lf 1925349)) (node (lf 1711436586065690716) (lf 9002812838871671652388) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 8781695110963702595632) (lf 13356032135)) (node (lf 15772000427) (lf 9372026940224896368670) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 136354475212896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 882808890453426188) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219407) (lf 3228003) (lf 5436219407) (lf 5436219407)) (node (lf 133602945179827) (lf 138550008840236) (lf 133602945179827) (lf 133602945179827)) (node (lf 9002984002601856041108) (lf 122607493185586) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 9002812830075578630164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 9297915701458217795608) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 116561118134336) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826971) (lf 116011631607876) (lf 1826971) (lf 1826971)) (node (lf 8523800679) (lf 1098976176351641650) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413499013) (lf 7379454321087469649950) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9298239976024551850036) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 9127264264) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544365527102) (lf 9003074047650059616292) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110512261111941) (lf 3424567) (lf 134152364916786) (lf 110512261111941)) (node (lf 97318390292621) (lf 138549740404776) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 1004380791356112904) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 765699907113009166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 9371765739143089799212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 1062972118612672548) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 8781695095570539806740) (lf 7852679219) (lf 7852679219))) (node (node (lf 221195) (lf 1245208) (lf 221195) (lf 221195)) (node (lf 12819341491) (lf 2080894) (lf 12819341491) (lf 12819341491)) (node (lf 16980386013) (lf 15570985064) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466033208) (lf 1062957274937262148) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 100066833784966) (lf 105563719991326) (lf 100066833784966) (lf 100066833784966)) (node (lf 106115624206496) (lf 139650191573046) (lf 106115624206496) (lf 106115624206496)) (node (lf 6912794663) (lf 8707529812508821061644) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 792726996664057898) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492629b86450f25484e90988b8a48f2334922c92f1259490e06a818ea4831da40a5923f85ba0d1a91ec5890ec20efc3ee523b830e164c86c839d028a052c1755239821a485a91bc8cd136148d62c4876107861f72919c3d502964362906c3c12419486690c8832a46314842cd522f8a5a15f42d4522d8fba48ae496892f111e0f9a914c57323b2485449184e7124a233c2cd52278ec20efc90a52038b1a480a912c42108bd488e87b87bca4432494491521f924e22ec268521d919e26c290dc8bd2433235c49487bc9177245445d52178af2130428a84d1220226c290ac5890f3247643ee892324272494498521189a2056c907c8b9124a208a906c5890f3247644918925107224c4905c19b09e61f72904c7af0eca481e2c883cd0fd5481645c89251071480e29991eaa403134445d8915105e06428ffc6010fd147f63de859b21ef43dc49151fb8eca164431785c90f5a1aac3f451f9828605c28fbc2dd077147d638787bca3e71ca439a85c8a3e3235c41f51ef8776066a8f6d0f9032120b6492882ca3d715fc2d451e98956018c07651e78efe479646a88d71231478e1de90dd23c30f9c8efc83723bb24bc44751db82861dc41a351d98f321ef28ebc17b21ba47560c891d3906e24bc41551d1827e4362234c4690ad91a762c6869ca39f1cfc8e6c52d0f1d472e01681cea3930dc4293815ca38f026c89951c58c22183c28951c38ce61ae28e0c7af237f1dc43f551bd8b8646ee0298202a37300dc05b51b79232209e46b8826a36b026c05751b3900e210a8d8c5e10c9d46be2f1864ea32b0cb42fe9194a35b181c8c151ab8f9217a434d51a98c1a1ae205cc5e90fa102d605a800d0171469e29b8512a27f1834339913f040d46962888172a34717bc3a551a18cca095a42ec607047645aa427c04b109e07cc2d785b5039a463c12b484f909e214448e891f108621740e685b104ad467e53682dd14d522be27d84fd115d467630086b884af025412b519b8afa13728ccc769232f14dc3258790a32b08340f851938142098a8c8c5810fa1463e42d8842914b232c452518da2d2210a8c5c7c907714626265840691ef211447b82bea30f14ac2895107807e135c0924795807e441a3c6c78d09fa1e52475c90d11d546160c58189002d460e02c8206a303217c3fd912e8fe71fcc004517f80b2098c2e18206a2fb06241ce517b86560b5a3fbc7f7001145e62f68694a2ef1b3431248f5921a23d28bad15f0d3545ce2ed84cb081121b601e831503d520a629584dc900f247443647d7900e20a23e7c7cf0aae1f5a8b8c05f0a2545be300864e9217228c3fec8fb12151fd607886ff113a228c3fa87fd10da207448582d90e4a0d7c087516d80720a640f151318cbe44c28b5c059040523de48f8868900b201447b5169923a213a898c093226209628b3c0410be607a2429c8f10d011fee3fd8852a2c7458c32f886511cb16ec40288e4a2cb016c245860b0855458e32f8254a2c31a4c8afc6690cd615b28aec2bf22b7213c48e8866a2b3172400b81fd0b92005c3b99157829a0d2a8aac5f10e0e07ac00782eaa2a7024c1348252a2a321448a7c91f10b94536119914b03ce45062de85bf2281452e005800d0406170c13151498cda098a16ac0f105a921ce3fe8872a28f21b448e8882903f01042f984149003043c400881e90b7247442d51458cda1a5a8a1c85110df247c437400784360cac230800705b14506101913f8022098a89ec4ff069544ee02085f303cd44e647a8847921a211a89bc5d90052074a46fc7fb11be16ea89ac0a1226719cc13151318d02216c48e88f08d3b15f429485a68d331a642df869ca25f012c0f9512d925e20da895c5e50c9944a62f587cc81a313d441d89151185033e067801101a1449e38383110e9d42c68588c3f094630ea858c4a9093a314a6f4cde9086a42c2892c049160f17ec0f94a6994d2187c5835123849a091c2f3864ca243193412085e1054d447e38385e30e9137a66ef87791bd144763ab878322370fac4898915112522be2c685a30fd2159c2464657920622ba32ac6570b7a195288cc2bd1309445e2c684c30a52144a249c58f0925445604d827f015d1136226843f0a25444e33986baa2231f9c35e510f874244363d987b10b91442e87281b12213061400b44618bf607d222dc46109f6116a883c4d70bde1062337c6710cde15b2882c53902e5440e29c8174a203233c316c925117118ae31685af0c5543fe2bc84cf21fb063c45d8915105d43ee2ba818f0b3243e641690f7924a233a87ac467092943ce2c885130fca15b2877c5310b1a12b487785550b4943c608d817289db13cc27687dc8927108424950ef88421634256848ea1db1ebc3f64dc58f521f5235fcdc51b9a086c6e746bd8d7e170c35e50eb906e24bc41050e98a7605d2873c7dd073720fc46b893682ef19d42b6416d82ee13fc0b64399873615ac1cc50e5828a060c0d850e38d6a0332870c5e30c99437e1b283e6a1bb162c0bd8ba4a1b71a2434885c8a1b3061c0d550d78a1a13f4040845ca1ab149c1af877e974b0ef486949b18b0a14542b8859a9337266c5d28bef06a22eca4cdc9b113520d3c4cd4ba586c60d5c5d250d38272066a868c585095614842cf50cf8a42165a04ec099013a15b2866c5bf219700f40f550c981f20baa863c0370161) (ReplayFast.packedGroup 6 0x4e8a9d7c17b2515487e260857b243d4eb645e8928a7571c3c3c653a98bce19429d3c14302e5487e3de810d243d4e963b2878f0f261cb48fd52318b0a48c23c0d2df0f014bb6293857b25d94e8e2bd9352a74304fc95d459b8b0a166a9cfc35d0eb61dfa9ced27102ad4e6e0ae91b70f054e660da9232a72f16340da91d0a72b1d5c3cc857b0e320d143de53938b1604b40cd535f89324d7a9c8c4a50db54e3e07f9278a3bb03fc0b843e5a3ba0f929c6c88f07d14e2e3d387a50b9122b648a88aca7134a4c0ab53858d164e12412c825122a224c1f353878e724c5241ac89b10694e1634285c8a70715fc9685381863205c29bfc783121e24b64978589125a1f729bec58d23d521c64868870a6f747943c153798ed21ce43c7520ba41613a427390e6a6ef1da43c953758e721e329b9c35d26e31d6c3c152b98a5e4ae28dfc59307b646fa267c4c1099d136626c840b0d2d4dbe99783eca6db04142bc871d24214dae2c681bb0b514da6083921095ab030456a51df8b16477a9b3c4f30f054d964168890a6c7199c96b53618c3a1884582535f883610ea9aed2eb16414a7e296929ea6b70ef494e52018af248029acc53b0f1d4d5e07f81c124a94d563c986050a254d4e0869200a6a31d943c7534f807a04829a6c10d03214cfe18f933f06411ffe00488cb0ffd4c761eb931ca53b15d40bd858b25394ae63a292b8a69717842e45349825a056a9a3c7410b911376261858109b947be2c5875509e647bc1a3534580d605729a1c2dd063d434e2c583c321a54bae2c892eaa683130407f84d0a67f00f40f3533d905a205245ec8d71179206644d8818916324bc458533b8f520eb439c87d0a6731ea41d6925ea66f0b248235335805e02ba999c57f02bf16340da85350b51055e0af84e902ad4cc62a6854103214cbe0ad932da522224a94fc4c3253d4cae27484e706654ca62608519021a1c742bc84d0a64f22641f6524d8b0a4afc92690dea64b0adc1f6490192062402991c4ff0a221e3a990c7670c5e1e2a98fc13125294c7616e91daa5ab161496a531b8816136298cc5910eca1faa414c4c30b021d1441452bd8ee24af493d53158f9e4c543c7529f8e6e4a7a98bc2b915b54b1628d92c4a573130c2c092b88d7f3fb411886bea62b1a2c342928c91ab235446b889707d94b5696a92bea3c3162c8f0492389864ae21a2c77f068a248a989c57b020a4ab4937815aa57b1ebc1eb8187257a4c2a873c58921cd4bf629392fca6234b7c3bf522d8b1248b2987c79926114bb6260810725d94c3608e8115002d4c2e2c9814b030e06c2984c71923f94c1e287850d068d4c1607f8320a60716043ea53018226005a8f3c51f13621c748f352478b0a15cc3cc9246a5ff15dc45c52fd82b646dc3bf52fb821a15e438e9200a3830f242c691c0868b24944884343868614441a252f99066235c49448b98f321d5c26085190e2e22e297bc7190f79439e873819aa5eb1dc496552f3828614bc0b852cb8b224b2a978c5570ab20e72977c4c125db1c5c26852338b2648ca975c3d723814ba62bd85270e2e49928efc19b23be0faa973c483019d4b968ee83e8a5c7035c1f452e187ae48fa45cc4d1117222f449288d7122224c4494877b0fb61b143dc52df8c5a244296ec71d0efd4b6e3ab9214a3fb161428f857323f921f6497887ca5b324443bf48c1925e230427a52d78ed61dbc2e452d5a49a0faa969c54d2469137629784dca5a3163425985310b49226644d8898a59f24d4459c90311654b36083871724214b2e3d187eaa59301b40ae51918e8a4642963c50d08b94b16083815aa517162c1e1928aa5871c643bf52c18766100295fc51f0aea166a923c7dd248e166a95ed135073d4aee2c983d921b14ae608d84dca56f148c30d87828b2f14742528596a56b0b741a452b3898a15b2958c6070ca14abe3b4878ea54f18ec95385c8a50f0ea494352ad820a0642470c8870b7623ec47052ab89e20562954c06d02b14a9e34287a70f994a962f381e4a543164c950528b8f324a2c86952a38a3a129c2cc52a18796436294fc58109b949a6497892d247948c62ba9230906f223c44b892f11ae20dc46a92690335466e261919aa53b48c409688d90336210644d8840a5373d8c7bd82fd1e254a662b587d0a52f20ec197887f922a21fa94ac5750a4248c40ad929391a24a4648a8824a51f1c84908528d8ece1d8c2e4528b873648d28f0d1e103354a263cc922aa50f1ea43e85285911e225c49788d7106e23540cd85430b3548ae1df922b247947768ee892ca507223c1f252818b220f4c0d5856b0fd5495e92b8836a4ff1eb43d585c8a4fb00dc08f8015016d492e26287ab0e1920fe41f924b07d149ee2c887af07b21fc293cc4c309b949de2f08694a4eb130c26c527391ae2352938c19124df20b4411526d82f604b48ea819a811b43ac0ad408b8116002c046526b8afe1f428fdc63b23f549a6274859aa4cf1cb439e85c8a4bb1d942c887290e6a1e8c92e5265820e48062609200a4c71e4c2f18750a4c30b741cc525f85ba0e7292ec7e924b71aac35785c8a4b314ec0b8520b8b12482a92bc92f1199482e2cd88cd125e20dc496920aa4ab14ec8fc52298b1248a2906c57b241948be2c6922ea4a7235c4198190a423146c2609210a4a326c4927c3e7249b2354925c8d7112d)) (q (ReplayFast.packedGroup 6 0x52f62e2874aa973020425986490a6a52e422d8795290152ee2f78410a9731924259845ea96f0eec86c54b5923252ce939859aa963050404354998b021cdca4c54af86a61dfaa56c14302e952ae210848ca9534e2c3e654a7919e4fa6416922127d14c5e45588ad262d52960bd8190a94701d40a0947aa7671a2c9d954a18ec61c32a4fc53b292e52762888170a937191c9ba54998a764a9aa4bc53b292b191c3c954938c8e1e329f9d3f309a152463bc8f6aa91f18849b9548d8f520eb43ea48538b76214aa45c7650f25522692b8598a90f1e8ca42c7650fd1520e173870ca90313ec2878172a8ff1d849f6547d8c821722a3dc53b02e551e62f98418a23f0c7488f8324a8ef14440ba54759166234aa39c13f02e951c62788472a8df1a94a36c47708ea13c4a35c54b033151a621084baa8cf100c267546587761a7c3f854638cce1a5aa30c0530491517e201870f24e95176053806301d1516e098835f258951661ed81aaa8af180435d5311a6221342a2ac70b2191514e28881aaa7974f2c26852ab887a10ec26592aaa8a315dc084872109a1513e0fc87730c255136295873b081649d2a25c0bb0361512632586410829511e0278084a88b0f64a1f5443810a5106009811ea87f1ebc3f5543d8e1e1e3a9a0c70f268150e626881590e1e13c4a1c878ca8771e643ed54398c2a10eaa1bc36b02b650d6279877ea8671174a18c50d0f2550be9078156a85b4ca438e9310a8571db416f870ca85315243ed54278a9a1f72a12d12d248a4b4e96990d2a8470dac38e810925f9442e294910aa83f149ca0f5421830e0b74985839d07321ecc8c9541f86d64e52a0ec6590b9a189ca0dc68111b623a2a0cc7990eae1f6a8dbd40b236e4dc2a0bc187036150560188084a827005408f54118b8a1d22a07d40b236e4352a06c7570fb94e3e387938e891319bc244846aa6e30d7c9b8540b82620d7c0ae54098eae491aa03c41b08e550163129403918623a2a00c035082502de04b80b6a7ff14cc2d650fb829a43ea9fad3f5116d4ff629985a4a7f715ec08390fd25d94fe6096817b033113362b887171362440426653f78aea166c0bd88cd27eb44b40cc53f38c5a233c2cd53f1828a005a9f7c75727db1e643ee53eb830e06a29f4d3310f794f9e29b864b250b4a1422e53e5924e1ef29f1c06302b11d4e2f784148e9b1d4c2e0874ca5b3146c38b857709a2484431684f325b14f862a58472a7bf166488084d0a7bb183410353db877606c29ecc4e1103e0c929ebc7a30fd94f563ff88c4a7a71dc43f553d18bca10529b3d2911156149c9b392c4a79f149c08392ed2797483c0ac515783ee455a98bd3170ef54d4e02085f303d54c5e2778438a57f20b447e52a38aea4f2a94ac2dd06854a162868790a4db00fc20a52658ed21e428e5c42108ad433e1ad90cea26300c401a84daa24b0534890c0550a25442e2be85a4a1ff00f426f50fb828e005a878d1210ca9136626184d8925f14ec9d249258af24d4a48fc585252924762c29284922b162c93649138af2499241bc585106d1fd617987f4921b164c8854907898243fa481c58521f523f62bd92ac91f709c489848f9855a4c5a479c585254523be2ef91ca91c715ec8ec48dd8b0a4afa46bc5d70811226e10e91248b3f14bc878419d8b1606722c3c5850b3d11ce2c3847289a3130426844cd898213322cec5850b391f762c487dc8333162c0cc419f8b16067a3efc5890fbd1f6e2c487da8fc716243f144798b0e11e223bc58708ed11c62c3847088eb161c23a487b913621ea419c8d710651fe648687f8910b243444248c3923e230a3fbc91f0fed227e48f889e908b247c42248db923e23ca40bc903102d13d648a84f49157245448948a9924a22a243bc92510ed1c0e4978702911b24bc4554803911a200a465c88d11f9232644688ee914f2234453480d91962032443c8fb110d207647d881c8b7724742dd47f3923a1fca463c91d11f11c0e48387028b77236c2dd48c591c616ea461c8dd0b75153e464854e915723142a748a9918e153a27ac8c309e9107e454841e900722ac20f4009900600223fcc7f90011165e2c28596a79b04e40cdc58b03354f2e29085998b0a16623f0c5890fc143563ad90d4974b162c5d2531b8b024c6a8ffc59123fd4f2629d9376a3a3164c8e851eb8b2247aa8b9c02b22e5449e2f89126a2ab0c448aa53c78c1a444a876c59121d943d62c790f48e1b131438640fd898e03f22d5c58d0b5516a62c685a88b4f16342d345a58b1a1692270c4c309c1136e26184da89bf130c26f448f8b1e123a2d6c58d0b5912462c78490891b163c24644958b1e12523f8c5910fe11fa62c887e88fdb16443f653c5828643a20d7c593035d06a62c981a8a1b3164c86c41ab8b2606aa0d6c59303591fae2c887ea8fdf16443f7530b87aa4c2a98cc7a326314bd61e892f4a4971dac925514d84f64532872c59321c94f0e30a878ca54f1e3c3c693210ec64a9a0d8c59303614f062118512a19f04c4290858502ba4a4c86753bf8a6e4ef6322878aa777178c3a485c50c9d4ee60988332a637130c3a0931aa3ff1dbc8ff53b78e821cbc92d53b58f4646fa9d9c68525ad4ec62c784210a253f0e17f83011f85111e2238512a63f0f540a58346a43f1c8490f48f58b0a0d6c98f48a18d0223d445053a38e42) (q (ReplayFast.packedGroup 6 0xc7c190803d229a048400984c701ee051c8e2839d221a07742f38a670106187415d806b1b9d53a60bd851b29ba490c387954b16524e8c57683c905ba0e94a74554b8a664aba921c12d02f6146c08385792796134445b88bf225a20d49218198aa8b08ec166480395a2200ca89d1c113f1200e9fa880315a15376aa289630a36041c2bf8579036e1b0ca6e951313da1d84aa689f506be552aaa6c1070afe15e4098933b250e27ac3879534aa272bd4083857907862452a6ec51b020e15fc2bc81b729ba27b44fc951313ea0d7c3ad954baa2a4c42a89c57f2a255376a6e817b15ea041c2bc927128b55376588812d02f6146c0838579162a4c64a6e83bb0e1e55260cd920509a1544e2999512aa8b55144b45547a4421ef2aa2c107036e5514a9fd3f527f543ae87590d2a7f727dca9f89eca7eb2b7c9e7c12d02f64fec97693cf01aa4fd2aa2c1b710062c4e4f7817b15ea4a2c58948039622482458a43c595ae258c56c8ad12a8a0f144d888cf0c5a200c99488891599002605480089007200c588534f807202ba1e2c3c52a8a200c58c8ad9020e15e44d888cf105a18b4268870f2a8e4ca456883c9294a0ea49a789eaaa8f52944fa554590060f1458c81bd12c62b4456c9545159e0d7c56e5545936223449488107075215e4467862d09a21c3c0ad81290f52061c1e5839f0362464c33687cea2ff02848bf55439656516c57f554187920fe2a9ec5e10f9d5446578835115fd537698c83f10f1a1f3c2f087cf0f461d94a3187e890072b441e28b19100606f4a6e89b115b153762bc88cf0c5a5374a9e870f0e725444268553d82961da41e79421069554460868964a9bb233c316814b0ed20f3c1a58579020e134438794218f1a2c861e783a9261621741fc48038af206f4401896d15ee041c0988b210e1e1ce4a88921096431b0c1d48b210f9e45162f0878c900725a48a28acf1362233c2bc8107105a200c0c8514587a64c62590c7a90752061c1e5839f228a1f3a30cd20916410f1658c94dd078a2b5c5688619284225b44f88b1f163a041c46287171222208ca1b888915d1508656889b1119a233c46892450c5a22aca108b2913ee4ca44448aeea84348843168579118a24f44b88717265253844b28975074a4af2462c62d25da51444fa8aed11130f3c1d294208c3318644b68703963e2bdc58e81072a7d18664d888d125221864a9e89728c3326c446888ab119e488431688cd248a15e42608889127a25c44b38717099a5384994875b09a225d44b2877b02160f4c3d783a50c36186430b8187073a0b4c381879b0f3a2312381c7b90e0619ec46248899362234494888cf0c5a20b42bc810725da13442678afb0e3e04c40ac806900da01940c8817d02fe002600488a708090f1656b896329ba2c641e2888915b12c2e24184bc91871e6490f488995be2b4491888cf0d4218b4a288769079e052c1a382dd15991a862bc81070c5a134438789f728a227ac1e483a52a6d0f16a6e8b1915b2041c2bc9231119e2344316929109a21c3c1e28afd026223d448f815914ce01b4a338b08878b2b449048579020e48c4467882d032215e40839231119e18b42688715099e176c46692450a9a200c57f8b0b09e6491c3ed86a30d42230c44483c4961715e40839231119e18b4268870f11a24a4448f815900d601b4533946715e5200e0bf817d0a9a041c2bc9231119e18b426784d10e1e234494888cd248a1614260813111ea247c0ac8a670042519c0368065161600243b087db11821a8c3528802a2f319b48bc553f86be4b62a9ecafd28b62ca2a9dc607029a080a8f6c1070af205ec8f69230aa7320b40c855378ed2540416e879106860c8418f803d0bce08dc0f3553586a24842a99c5550b4954c61d9873907f254bea9187ceaa5b546c5335439919e234431688ad252250e2a95c35102b54d161b99344aa53026c1315527a84a2332a92c4970df9548e376878caa43129c580551f806a1062a8ec5f10e91546e16383f8aa33236440c80ecaa2f15c42cc5257a4ae26c2a8ac70f250d0e6e1cd87e0aa271e8c3b293190fd20fc49a887930fa61cd4394860129d954461a88ae8a4c71dc4a88926326a154463b4935107a21e4c3f587ef0e7a543e300927eaa1b14440d8550b80da186c8db55098fd61fbc9a887930f5a1eaca83c6010bc61722a82d27f0fd1540e33a80a504c5540627f84fd079248faa7fc88110fe47c4969c93325a553f60c39338a69f0b7499c8321063e03dc9a754fb807207aaa7cc7570efd53de2df8262a9eb18e432185c8a9e71f4c2f492cb26c61fb2a78c5e90e9d53be2f494ed8cce1722a75d1e521a953a61fc8343063e539e8a68398918b23144528404a9cb0b74a71c7af073953863cc87570f721dec36287daa8d70304a358474a9bf192c3c954dd832e06f2a6dc0c10331519e031815528ce4f9a198c8d12522233443e813102b6057407f80630642093416981ed066153660f3800b0405535e11090469633535c4b585211631535e28d851512d9433e03590cea9ab229c42646b58d6e1ad42e454d3a4f249d43e6811929a317ac20a54c58fd21fac34f83bb298a11daa67c185018a06a2869c17b21a553360bd819aa99710ac28954c9821a3bdaa63d2df0ef5531645a88410339530e3a694c18e42043477a5471a8e20662a5fc5e321c2) (ReplayFast.packedGroup 6 0x4fcaaa8d4d50809553e175801504c500260558008aa9b04c45795543890612eaa9fc131123d54f604d9537805e02c2a9ac20700260bac1ce552d821a3a9aa16c519285954ae34787d2a5f7146497d55138afe53c2a88c18905d553de098812d142553c696587a30ed61f44a7887d2a7e305249f85453820e146c0bd808ca503514c2d484fd09fe4a0243dc87b0609514e2ac855707a6514ca79c3d30fd553a60828ea693ef19e44fb47818a321e0426854a9820e3a9a9b4c57902624da2a52c17b2725519e4558782a8731a3c3e754238a6212cc2d6496582122592a10c5c70d2d507e235856c811b04e404693cca437486c2684e4b9c9609b480253fb8eb61d5c6064bcd8e321c5c5e653f58d1e0aa271fce3f27f64fd480053fb84ce09cc71c53f584da391a71fcfad1c7e3e7a80dc26704ea406a9e7c26f209938fe1348e26829f099c1398e3e81eb03d40a753cb807a4eb62f881eaa6bb04b4046939288a315042cd444388a2110c289521d8c0a180c28949b58a2a146c28b89b4a203178ca9e4dad84ce23ba596d0af20e60bdc7ea4b298bda0a740f54b258262056a590d3ad23b12c7e3ab875b13592c7629388ab25221e0c279815a9637003413149658aee259204ac09504a52c6625885aa851b0a348a44b17813653da589c2c105512c2612f85c890f721ec48d4b058a6216a24e2c71d0e322712581c4ab0b392c062ba94a495fb15d4a3388dc95f302040a19102860f0c1c56b4af7aa3e115a579c105123d2bc63f587ed0ed64ecc92d8aef8e861f3a575c8050d012ba642d825891730414a954307860e258a381c3c9074a0b7497843c5905a064a183cad1060e06dc1e2870315de22e24fbc69f0de927ce31d86eb295122e6568857911722c4c4f98ae913ee27d497687990e2e486a574c51b15fa2b7438b8ade93e7552c387924313dd22e64f98ae915ba552c3879243117227e2574c9f327ea544a4f9cae915ba14cc57589f30e1e490c9d289f895d7041c2bc8aeb13ee27b44b289ea95d7041c2bc812d24122ca45964ae9820e54fa4f9c53326a22c52381c1b713e6490c3878703164a15fc9434703a4861c3c0bd93cf164614ccaa5935115f24a2c5934307860e258a350c76924911866317878c860f0c1c58c8ad10e061a8430c4ae580d6055a350cb0f16320ea43504971905a4872093c1071dd9048e093800f02451a860de83cf0d42041ca8d897114ce01ac9c489b092e3546c533837316211a8608385790ed249244b88129025a1a8457289ee8d431da492481070af227bc1e79531068e0d2c35082d328421c3c26888bf10f60c124b8c7692492041c2bc8971037a2b961e795310d420d9c53383a92a3525ce031824e8d431a8457249718ed2041c2bc92110e1e1e343c784ff037a0f3c590834a8f830ea4aa04619961e2b443e081bd0c3223144b88afb06e6299c1d4896e92e30d441ad835f15da299c1d9896f858e23d61e583f8918b041c48f47c18c32041c2bc86a10f821c3c26893cb0c5a018c03588cf14ce16641638647092e1bec37e824d0c1a199c8f947c18f1a19145804703878a2b6a30cc131159d0c1e1e28ad10c32258c58c8703060e2b7a350c06d11e6129ca1c430796320c1c57b88c5163a507c4b78ae8860f1e6458c88f50ed249243508b03020e15e41e4896f15d24e8ca28872102f605f40bf88bf117627c443d87d7106a249c0a581950f820d1c055806d05a605640ab8307025e0d9c2ec87ff1096073a4b7c88903791a8658c88f50ed249243cc81070af226c48f6921f119e1a8431683cf029613441a3870f0f1a1e3c323808b2a020b94572812300da36b247ac8f515b1259609887212a6923d608385791362233c468862d115a4a44268870f0f1a1854323864514ce23d457984a700d64aaa381c1070af22c6c59291010f3226c490f88cf15d618b4268870f074a1c0c57c83c92a6d1c0e08385791362233c31684d10e1e133c4689291119a162426081310ec223d448f88c102b22c14533461996320f14568861912da25cc4b78975241225c438b89b1119e234431688ab079a4bac994896712ca4e7ca79461996320f1456887030c322bc49758b2c95e34d74462c9b123da231230cc107163215e43b494e92492186458f8b2d16120f443f587ef0f561acc8fd8b170f1a126438793de8c3318644d891ed119e18b4350945124122224578470396320f143818ad0a51f181c1034b29aa224a3c5784afd82f6244a381c1072a9a440438189b111a24a44aa191ed27f60f4ca968b2928462bf2a96c9b1119e18b408392ed28a22beca968aeca2034404591554d837a53a430c81070af226c4467862d09a21c3caa6954f15f9553608389b1119e18b4a28954caa9f23d4a498a66aa9b48241e58aff15e254b647a94f3874a54b2a74d209164d53762bc89b128cf233c41694a4918b23144675101963644045924af795ba508c57b910115f9508e098835f28454fee9fd89f4960b10c4a338b04a20326c488092eca847041c96c891f163d0f161e28ad6a4c71e8c1d483cd29e64a1a401c2e705ba1d421e2cad1078a200c4b18aef836e15fc4f495152485200e401896291731dc41e887eb0f5614cc931480395a20f14a6e81b7100627bc2c4810729ba15e42c6812d29d222e43ab942324862bbc38782dd074a0f24a8083430732)))) (q (q (ReplayFast.packedGroup 6 0x32261048cfb1a0e57f46444d6580a607fa688c2131a21324e1048d2d1a9208ac1168c931aca57f602995fb8c0e080aafcc6cd057d57de3cc920a83fb07f41a455f580925792af9c23900a6183410155f18b1a164c0e055ef865a07c20fac04903e957b63328258abd71b34af4c5f90c4d579e02595e58bfa07ca583c04b160d578e4669516abc31e4c3c7862f24cd545e28a9516abbf1d8428a9246abbb232442c518f8c1a45aa6a7d18f04b133ee67d8d4f1a52088c67a55db8a6a16a2aecc139078653fc19a4fd38a761e4a697c2fb1fa533ee67d8d2f044e33ba67dc21f045a33ea044c5370a76022207ac16301e9575e00f81ceabab19b41409192aba71764ae795d1a2721a02ab4c5f90ba655a4ae7c025039d573640f8415006a093aae5c44b103d57260498258a0d714d40dc81709897147c28e8c4a9dcf1c1c1754eb39d663b9c7e382f520d556260179588ab8f30fc24c8c529f77178c300867321c21cac2e44edb85f60bc47d44eb39d663b6c17d8fba9d670bbc1788eb281f703ec19b82eaab8b126c61e4c3b893e129461d55c38cce1a4aad5cea71e420bec7b74efb9df63f6c17d9090ab5314b42c0873724e9553e358842709194a1629b9284a8eb0164abe53178a46186c98b4471893e1a94aa787db09ce13bc2cc947508e1553e49a8937116649cc23884e50b3141367238fad04f24132a9ac6410f2145ee37f917aaa2700d42f2844f08294ece33685ed050e1a5a9b1c61d0c362aba9b0c285269d498e1a88c029df30a04a2a4ef19202234a6feca8d0c362a1262dd0511faa09cc733439787520e5c1fc4b23801e02c255bc6b3096e1bf21cbc3a925961dbc3b584fd0f4654d42e5910122524eccad4954f072e436c16087cf0e8617bc2f890a907521f3c38787a30fa615fc2b7855925961dac98c92f5073a432455b8dfd16f2187462f8c5b09562c8a6fecb3d0c3a2cfa55bca87156e2acc0868eb91bfa073c42588a51de21b4477d8ef9097e10b42024b23821a4f7a534ca6726c229a45914545806202221cbc3972a6a0ea42a2945526c515163d183a92b850e5ea8995352a9e1e8c96583a9220216fc3b5851125ea15148c98263072e0b3493181b1002a15fc17583fb0e8607740de832502ce092aaa7c7a325960ea42df876b0fda4bd437182c52a9d56a63d19535075256a43e980b504fe5152ad4c69101694ecea9a92cb04ca56ac9d980b50f460ea4ad585e90b7e440496584fd225217b42f595c52b523f52ae2c7a307521f442bf855504ca4b2c3b7876b0a1a1fb497a85452326098c35d800d002a123c17582cd097e435c0908324ab5709942df83a925961dac3d192f52a9f1f4c3e7874328aa553c2a2553587524b2c3d187ed2a6a4b5aa89c3a90f461fb4a8995358cce19cca2a87d2aa270ea4965876f0ed61e8c97a92d72a26436c3e987cf0ab21d0ca9a55138f464b2c27e91290fda4bd40ca83a90ede56ac89f82012afa08e400580132a26570e3a195c1a8aa1f42a89c3a907f64b2c28884fd26324d8ca8981250ab205cc0d881bcab7f003400a8120ab7b002c0098120a3631b7c8d841a18342027c06455bb83ba1d0c18f55b982ce020aadbc5ed03cd56d614083f89bfb00a401680251bf956ce16083f8a7bf14549ef55b1903223620d5c1b3035556be28a8924ab5b0d7483755ab87520fe2ad4ce6704da407aad3c1b926f953c62f881e4a6c70ea496584fd0f461fb498c94f10fa644a49b14fb981ae0394a4481989c9f099c13582691f7241b45948e4eab4b02748dc55a3a06e411c17982f105de41a476b93cb1f6d44a62c08741225249d287cd0f903253f7e7d28fdf04d63ed2ad0cfb71c5e09dc7f0559f85de3c82acec07b00ea005a837c51f0c3a4dec2cd4f159eca0bbc78a4fbf847e078a76fcedf1f7e40c41338fbc9f7f09ac1378fa89f3700540924edfa0163ff413a8f9a9db302740d780ae9d5b3b6476f8fbf05fe3ab276fc2fd05f63b7a76cd06f1db20c047dc559bab36388c1338e42ab3709b41348fa8ab3338d47fe82731f351e0638e8780ab2f17b40f25183806e04920cac60d230506360c6854303291dd63018774ab2b147c2cd55938b021a2c3a087ccab231fb43f7876f24fd563e0628016ab1b02d470e558b8076562604b80b0ab0f026c05855858a42129c03685872526502aac1c4b72b031bf424186f4a807500c313557f807a010426d557d840e1dbc30687f0aa4f549c2cd557791564a44abb458b978e19fc573454587320e740c5826289eb20f4459883b0b16030420d84f50a8a11caabdc52702b555e6294857d0b51542e293950aaaef149cabb90d48a9315242385577a71e056aab8c5290afa55bc38390c92ae155d62f4874aaadb49d4ab69278aae7061c0de55718e9617bc26d556fa4f249d407c956d807e047aa2ac5570ab20e7a1cdc3c30736434a884d1c5040d24368729109036224342b48429091d44262878149091e119c00b41af806e00ec26d41ad873e51541cc4183830606bc0d6814922112ca601c8b28aad7416c0708e6ea40f1ebc90355698c4e559e464884c87fb0f2c1fe55658c921beaab1c3cb030e0e72ab0c1870359557e27f850f08b9495e92b93ccaabb43548f29230aab746340f955598bde1172aabc5c70e9d55563b092468307060c0a281aaaaa71c8490b53f38ae2) (q (ReplayFast.packedGroup 6 0x1002b75d2450fc151e60209478add31b843f456e786d60d7c5d356e5807a07a2b71d4ff07860cba65ac06b19695b8622a8654adbf00f4b5556dd81fe5b6e0ea8324adb3025c06456d78ee61db486d4079a8c201e412756d58852144ab69c81f2c895b460ff820100ba4712b67c52923361d4cb0c56cd840601741a356cb889644c420a4425884a461aa10c5c128415b261729158ad8f4914a0653d98e8a4f62870c24f048e181c87051b780d618748db4b1383aa2c4ab62c6c30c3a37f29e8c44927a15b0e07c839ca5df146497756c18cda1a4ab5fc5e10c9a5af62e18692ad770b1420056b989fa13fc1a356b78b7e171c3a556b5ad5e55d29e9c04f01051ee63cc87b8a1330f449e94f6ba1323daab52c5f10522328a84ccea302aa36ea4aed6a5132e0da44ae5093a082424c3669098ad130924b44824e8e935abc3a4433786720cdc28947b98f724fbab59c4f90ad95ac6383968cad5f17042e38692ad5b1c64b4856a184ba5a82b55c5ed03d502361e1808cad5309741cf56a78be207a2b52c36b06e62a2a3a4c5e90e914b4e41d92d2ad47163c2109186ad4307dc00b569f879a43b2a30d461049d5a763a68eeaad370b141fc56998d0e172289ec4fd22795a5eb1181d528c351840424ab7956e1bd2b4ac3cd07f55a4e1e683f8ad23147c2cd88d111564a44a1b546988ba51a422d54af8eb652bab47c053010d5a362f8874aad17124424a8421097d2a361b9836b15194f669ec9278a9cf0f2416e83f90686539c18e53d98a564f62b44c053040d555e2df9556ad0f1c7426856858a4e05743c180630c2a093226cc52b09b15a0e898816ead030acc4b1567f80160034064567d8a6212b49125677878259dc274911c91f323e41588a66acf70ac41f65235878247842a6922c811b04c40ad808d104215349229234acf31dcc2139116acef1d5c1e083eb23be223c2a6892caceb44b4922819d0a9a5032b39c52706e21e0a65ac527196930b661687190e2e2eb2616cbb50e3a30b2832c1d5048d409673b82f71ca9401617080fc9fbf3f7c802827504ce4092802d06504de401207ec13d01f9527627e949c80c305040305671ab2e07942f887cca097412c82784cb1d9942368508eed0996423220cc45f08b2179420c566f809e59b60178086a5bb146496e477d8efa139c3c2566b8ee21dac17556698a6212b42d345478b12491446085472819574e13c95d2accf15d4a9355ad8eb656b245cc13111714d162939344a81f149ca0751b78a4e46dab12c66d2c49572613495c8ab8f30ecae355c5893e5712adcc0312b7159961d895b2a2f70bcc8bd53df8ae24f7a697c2ff1a5d4f3e13393ce899b145426654e587ae53929b8c52726e1502e293940aa41b05ec90656638766591ab0bc5ef2c2d59863cc923ca36318048d841ab827e06aa07ac05101e94d8604d93609f7f00cc7df54fd8a664d42a2cc14b28b151461ea94fc91af146ca28470b804e235a384c7090b8e171435d870b0fe14bfe2c492fea54304fc95056198a525862ad3c5352b4d4a060db9280a7970c6c9e5565f8afe4ff298dc52b263559763d4965b875a4642925c2e324954b362bd92ccacb30d648f156578a32487a2a4c6a50a921f7aa6ec10d29b959563cc83c12415594e41f819caca3234c48086dcac3f0b740ee81db2c3d593e0dc9578a54306cc950564d8ede1dac93f925b0fd9461e2619186890b121435d44898ada028c24452e18ee24b82b25c1430102167ab24c325063a1c1c3a4521fa746153490f56478e721f3a90dc72124351ee649892210f715916294857d24e942d60b18512a16742cc82a86c921693ade7568eeb05de3adab21c23f03cd59062b587d2ac7f557c881563d89e6066ab1dc2c70c8e09321c9c3930ad958e6b1b901304ea3ffab1bc26704de4102b1ac517124958ce3d487d2aa9315e4aa4562b8ee258aab18ce451cb209ac71b53798a764de2b17c2411a3958b629684daac57050c2895629827e4962aa4c10d02f65522b13c14b069558961408696ac470754160824eac4304342bc91d6aaf70dc4abd561f868607dc0fc9185221a0e72b0ec3ab03aa0c7ab0dd5c30d2619a43f451cb895e472ab0cc57d09b5585e26b8416aa13002c08f547d8c6e51f2489c51b12251f0e29987652a111eee3dd85410f8547ae29a91ea95ab163c2c98ad513d158562ba817b2bed034e2c785930016003406954d98c0e08cc2f394d8ac27081c125428d81360a32aecc7612bb146ce8d982daac23014c04155b7807256da68ec5e7194700e40f34ca19a3a32841378ca29a3b09b413c8d1cac1f327c676827119fd3486690826d194d583669482771aa5582e3038200ac131bfc16d5607844609cc5334d8984f23622b02d18d03dd4e6e9cd8ce6ac07179c12196018066079a696c23d1a5957fe16e83dcabe3231c473539b87be57c292fc5c30d2d352622a8086840b181c10248fb8bae23ea696c60700a60812688c65f04b134361d58d6c996b04b49cd4caf8d4a2e0a656c60d040131fe1048caf195a089c1128cb52bfa31fa649cd2d192634446a44d0780b207fa67dc6590d0133d61e083c3168933ae2af855d24bd323e01880869913181c2e44c8599f632146478d29041a08946444c8599f608246778cf5042608ac67595fd1909323e104820b043e088468695fd191d) (ReplayFast.packedGroup 6 0x14ac40f564dac9a1faabe7d29126915a462b881090e3a5a42a32c75528c9309e24c8c26af9b48b4bd8d7b107cd5f2e1e08b96af930f747b857c7919a44b4be2d0dd12f15f0e1ac8371134d585e01f9616af832c7444957bf85660fa2bdec2791e9d5eee41b83e8af7312942c357b7919621629c8c61b27215ed626d875324f1519ea3383e6a96b52cc44b5467a3c2519c449537f8eae4dfc3c1854129694dfe3ab937ea00b00f40f1411182224012bd9c3c116ad5da628f888f112e49149399768af6322444169330acef0ae430e96769de33bc436d57af875a3df2bd6c70f23355eae0bd810526b95ea63979482af4f0854afa57a58c3a0ae436d53d98d6a1fc2981c7452605220e2c093d886eb220c1ba57a38e325ce2bd0d28b17d15e7e3f4924b24b55e762f585e924e95e6e38c94ae916b22d44208198af3349bc9a457978b861a52bcad7951231484e9f7921325dd5e56939977aaf2719e4b18827104ee3ffab8dc5772e355e46399942aaf1f013c00b548f8a46523abc6c3e926ca064a7b2c3dd1ec95e2e0968139135506060c08b7caee7007c0e8576988a25032802c18920095cc60c08988ae5714fc0c952e380f6045c0b651f9877a477e09c91dea2a70ae453f45bb8b7624228a1c181171d3ee60608b82830306044ddd7311272226449b91f1126220b41e092e291035cac1f34181937606044409659169d2656455870f286922060c089bb17223ee498e899483033ee44ca82ed0a3e15ccbb588cf105a454c0c0888102f6064c7be83ab015a2bfa440c51f2ed6236444c88cf105a23348968afd01fe5274bb492e290030b5407888008303147cbb588d91132234445588cd10fa44b43ad8359077a04e44409773174a0ccc3c183eb033e1c440c0804b0bf6085c16d914303e5454e28f976b11b22264467882d0ae63ee44ca82ed064e050c16e8f6102f62bf40c98f7d01fe0b54a4e8873068e21841dd838107d2454c7a24fb9937647e40bd96591f72269c1b8812d2e0647827dcd1f91f7259644bc4fb98af605ec28f976b119e20b40c988d911320dc40968fb907d947e6bbf92eb138547767c68f870ef23dba4ddd1f9137614d4aed856f2e6224dc8f88931105a0f048ee578791320fa2b80c2bd07d147e64ca89bb2e02146438b817b240203fcb2c853523f25e2405a97871c395e261d58f7caf0f02b457a5701aaf226ec4ca965917124c745a652cd85b616cc0e94801900221d24ddd2cd2e0226eabbcc2b107d14b8e0bd857b03264b8c0ce49bba59a55e4bbc89baaf0b0b7418e82cf03aa0b42bc1d32d07d95d7e0568192a59b5d7cabc898b06e204b49668b88af0319fc3dd577f86e23dbabbec05901915dc60d780b0aedf103489881af2afe010a41fc83f03355d7eb2c8f6f06e25d7abb6cb190d6612c42aa8557091a14343f4575fa5d625e26a2c26307452656bb78b412ede1ddcbb89731126e49cc4ca977b2ebe1d346a2575fae6224dc939977b2e02265c498882d2ebe0d645d1976d25e55dee28f976a932b5dc4bb789950a6a5cc4498882d2ebe0d645d0814302e25db607f817b2ed94bbe2bb92ee932b5dbcabc89952ef31c5c9064995ae022652bb8d7712ede2d0abbbc2bd0182594a8eec17b0336064409491dcaeeb0dc44bb5771aede4bacb2c8b2e91031d6c09c832f110249cc8f89770aee75c644878919225a49ccbb8cba50a86166abb7c3651edd5db62bd8190aed715cc2cd5769877650fabb3c3bd16a95cb644c88bea86b13a4a1a572bae5a478221cc439057a5caaa33c4f328cd468e26d91a324f15d9697c8192ae5b224c274972c8873186c29188ab087213bc95b576385720fb2badc5190e3a5d6abb0c10712ed5d7e3ab83c10f3248b2baec3c116855d6e0bd8924aeb30d641b2837113195d5e1b7906eaeab0dbcba9c2b707d55ce61b49738aea30754154442582821092743ce4d1ba2035474353c18ee64f02ba7c2bd17155d361b78359153546d614291b4ae970adc53c55598a7202040ea94812c920c9488f9558ae9344c40b957478ee20f5c3f7574582865d0e0409104ae831d0c39885c8ae7f12c4885573d884212b42988af708ae17bc3c287d4ae7714c425685a4ae7318743be511ba2361dfab9bc3c113155cd633a846aae670af41f6573187824fbab97c2dd2c395cb64559434ae57224c1f6519b8a52466ab94cb950e322cf222cc531084212b422c572785622b82b92c25f221d5c8e1b5835f173d517e29481af2d9d2bde25684210a622bdcb3e47858bd6178422b4439915622b43c2945f08715c8615e8b94ae3f224c1f553e381fe4f8a58cc6b309622c6445785a4ae3b1dc43f4571b8212486ab8cc75b06b21dfab8bc5e10c995c5609c91e0ae1f0dc4455929110fe4dc486a957b23920cbc19986ff01e25c3ab89c3c1077a301a56ccb8b05662b62b88cb8b057229e2b87c2db2286226ab86c3250bd25922b85c7170f795c261e08b90ae0f214443782daabff0e84aff839eae0b1dbc3f85703877a2d3a42bc7ff10ad5c063ab83c10f321f7449b91f1294954ae3d1952aadff00e4b5354bd8b7a52f2b7ec207084e183424a56bd8b7a5af2b7dd21d0c995be612391ad049d5bde8dd8174adeb0d745d153118a324c42b79c0972ddd5bc611f96a4addf013c0644d45979a3e3266dcd0519b60bd46a256ed8582))) (q (ReplayFast.packedGroup 6 0x1eae8fd87ab2909509e1b0976288a3223c2288837248a139ca1358b1828201dc881415b82620d7c0ad58af86ae48aac56c75706e248b2c55c7a9075e1f4a431c7ff10c54e361e0981f2719477e1a791deaf6b44c4bda58a98afa44c4b6758a7857e21ac3fd95e6a303460412b51b38eca1fba2d8c5b10b7246cc0e958a58c0e45aac51cea11ef60bfc7b147278bb61c9ac50c65f04ad627e2198404b13b1124208589b8a6a16b2485c2650d2d1c9e265918912161c9ac4cc4cb2312242c39252cd90be211c43892ccb12f050c29c93c0b12b232c3545139a272074ac49c011001a021ac48c2872c05623e008800d010562363648cfa821f03c408742d98dfe0b62c35c32b30d5622e10681d0b1132164432988783e6001412c491587822452592c3571649541635992d72a094b2629292c8b10b0f4c1cb588385ba4a541a3860f22d550be0dc95da91af0424a1788d6a96305c4a58816cadc71d84b7158818532347240ec10f103a1022770cee105f60bd48384ee19dda0bbc770587f9d4e0bd47b0587d9bc610d4852431386264322c3dc5370a6612fa24ac465092961e60098015019961de0ca860d019e1af435d91bf0b7e49fac3ac57b18c161ce41688cf0b3961c628f93f6b0df0e9c20055b1ab6203aa8fad1f5233561b61ec8187287e43b42889135036161ae8b4880703ea16dc16c51e584a645440f845978a3e186c2cb91e50ef561a601998678bce07a2b62c4c7098604926fecd7f1ab2363e3bc8d8e976f5b146fe8621176d5a0e29781192d05619618d96e4886f17342fd84370da2189a2e8c5d11136618e202889f10a161862509832aa1b4ca408688bf106a0632723c00d0199389e7238e2689e31224a86443b89d213c421d5475aafa51d40a481b082a7149427881530875248e2978922aedf14acbb7585f906a24ac8ec52198f3215ec90c88fca61b0f24b0f82dd07320d0c18e831f03f207dc98687470e6609842e4561f8792587aaf7c2132bdd24b63cc83c102f620fc1f484f31259617698e81bab0b722c49228474b00b15dcc1457ad8a4e0dc43bf562d81fe5eb2826c7670ec617248f998048cd319b4334839e9f931234248842901913c7e3a8962d0e953abe7d58fc9042e3e42731ceaf05f23f32723ce47209a09cc7314e4784f209d47234e279fa2389c8264f179e3e3a542658f16b0b34714a65526b8f4649aac2bc3df2eb2266a199c761066561560828914ac8f0edcb235471916244b4a3854299e0e428417d8fe4a59f03dc08f48b5898613143a847c3836a04fc9f545438c9614fe040967c89df0f5c3e144778ee21fc223ac47708ea13bca144479894222d446685430a7d067e0cf819d09e213cc2a5854d08f24b3c3f158538f5e1fa2c28c01b0b9a10d4202584f850e5aaac26c5810e6e4a1ac25c3bf25ca5982c24c3bd0272611e0bd883eb08b1d94a4b5843857a2354581584189ce4852c1fc66d232560f6083935c806b136c93c81732e8a00d43a9551daa3a0c82c1dc5750b3560e61e898378ee250fab66c3430b8a1db4b665835829a0d1ac14c107122951b61e0946c87c70d3c1f1546da48a44b4c1448b5916244b4a36453f8b3a161c29f88b4b06715cc2ce40fd831203f2a41c76d290555de1af9576a55714949554ed989863b62a1bc527286d534e2c094d2acab15ccb2a55a385da568a27ac49d09e95fde29697f6b0630c44c12c7070ea15fde39b92aea86315ccbfb44fb89f650c25c0c0c11701578e30691c2a1cf04e487353e189424f84af1577d81425df245ac4e91169150e2a1859c916b030445a8474a8d7030425098250b3a0eec46687f1225a22c434f946ab05f5e1c46c582d84760b42c15c63b0f214f8625093e0b05306740cf854d09d9609e1b083ecb04b12842ce93e11199608e2508c6cb04344cc1d15547aa8e2242496c92d111d607e89692450fbe1f842a6963c923b17c43a844518782223c44b891d248a49cc22884ecb03b1e641a7922a9c4f09dc713581b8ece1e4ac0cc0d90b39605e466859cb02b51f412758138bd21d42c08c2e5068d5b2617396c8b01f1e643df580d8e1e4762c05c4c7098a0baa613c35507d530562dd87228a931f842778548982330446138c1498231294608580780d6601ac04c4ab219d439e3b090e6b00f0d6c0ae58058c761e329f0c8b1225a03040cf819d09e24f82b91d74516d515c628f857093430204c02498fae46263c1a989a0aeeb0d94bba463d86ca0dc44cf46318c7a18c2c02c5392abe05cac01c1d5063918c631885c8b003059c126551daa3a0c72bffc4ab0b0d5baeb7588ccaffb3e9c7f082711c5d5fee03a93a69bd337a486157f98ae6476207ec2e501f95a1e03b91048ae315c4b4357f7a1ee1efa40ec81d11455fd633f87bea5870d9496157f385620adc53357f180c605cabf4c2c52d2551be060946ea8d75fa4a3557ef880a5fb644f88e8a8d71284a35546d818251b2bf5c37320dd5fa62788476afcf1c4447257e58e2e1deaab2c2c72ac94ace2e4910d25655f8e3b883d10fdd51c60609470a5bf1c7499492df0ef9309e2528c26a98f531c2684c11893e3042bf0c4270a255f7e90e864eafbb14bca56547789fa51dabedc61d26e55f6608384d0a6db04b41b5936cafaf0d7cabb92d2afab0edcb6d55938f46564cb2657d38e1e53e2be8d27909c2) (q (ReplayFast.packedGroup 6 0x3de47048309062a1c2a73fc011015d384ec4980ae9b7708ec958480b81e25822023c073008e02dc73f47f384de3d120fac26529e24f2c2f893ad29f6082400c80410066202ca388dbb31c608cc7098f411d463e247c28f6b1e5e024c2fd804900e620248b487f303ea03c419391551eb9384e1388e991e7a3cfc79c8f23086a61440aa8049114e203c039480b841209946f78c571c32384c6c898e30466175c70b8e071c1e10d4024815500e665dc4054f799ef23842cbec4cb1f0164062fd99008e173a6479b8f390996009c3fa870a9b7736ec1388db2b2f71fd420456438066590acbccf3b04da3c4abf7c5c70ea13dde13293cb10da0c542e585ed1eed3dfeaee86289eef0994c71801b007a3ddc0f1820904665fb41388f851efe3e2479785fb2fde18a2cbbc89f08095fb67a08f3f1e7a3c8cc2884350bf65fb2cbac7c92d6e1a6a7c4cf85086a3dfa7bbc265007a65d47c48f790bda079c1208f631eee1de47bd4f8990da179c2f68f88b2eb099413899751e8621b42f38f3f29231de479c4f899f1252447c24f799ef265d61388f3ab2e765cc70482671c0965ce13982691e1565c6cb5996f9c3a3d4c1348f44b2db171c34d596b84ca02d2cb4c26528e202d462b572b862e4eb2a38d47104ee09c479a54719e8209a47a74c579c1638641358e08984f0adc6134815818205ec05682b101d6204c40a9471105a5caa239c47318ad501e62b80d7280d659e03683710952186c1f58893115a4a4421dc43b25914b6608392d8b2cb0adc55d596386c62bcabddc17b0aea5eeacb0d13b09bd1266622849918ad657ebda8172aaef04c4abb55338782607a41ec0ad21f2167223ac841127220f445980c10d4a11d2a55c531095a54cca5554338a6e50caa6ad4d511dd657602c80ccb2b707140e0813f282d514e1de835728a56566261852d0a260d2c3c986050c8e45aacabd3f10a2565563b8834ab2a70adc535559582f620fc1f484f3111e2244922882d26621f72a15c7a5285553aea759594b2a315d405682b13225653e08384ceb29b160494f87372b521f3401f94d0b2970f0494e56ebadd648c2ca4c71727e5651e3b2943ead5b15ec08296acb28b17e49ea59438af25f62ca0c371286a55ea9f2c8bb0a9a4f92c9fc10506c664fc0c6882f105a4a44448815701ce0fb2c9fc0e501c664f61f6993ba65a055ac9cc9111232246c4168827113204141b1818d321a055ac9bc57f267564d639787a921920e72c99c02f010a64c600880b0b25f15e4083818eb25b0ebc3e8592b836e4df2c94c7652889649e2c0856cacab05ecb2a5241a5f2238a8eac57b078205ec4969241241a646c06b82ff23aa0672c92c5350afe169439b95a9253e0464c91d3d10f19648689694ccb23f20ac4169245119e1f74273859ab23b436cb23591b82f60f040c9882b225a4914a6684f327d95d96bb291d8b23301ec0b959178e7e248ac8ac8dd06de2352c89d5b10b396446bf880ecb21f0eec1f458dd83aa6372c86c0e107d9486e2bb8517243519c6338846aae3f4a44b8f590b8bca1e2ac84c13d24b1117e29b845eb0cb120c35e4f1f8be261941cc945506221c1c8b38f1eb20f17c4c325905830e1ebc1ec839eb10f17f43329886b20745a442d912f0b6a095ac80c1f32bba1892c7fc7570fc15c161008cad2e0963f634798aab1f70f6498c56518bc21a4aa06c2bd160612acb28514785e6451a972c79925ca5032c7cc7690a764f243c785e3304963de0409102a7134e242cd5343ac3e4d0ac7ac71d06d64c42c79d14d07ed63c69279230b1df03540ac51f982f647e29ecc3592455026604c80b094a329449ec5797848a05b2bb9c143069605d40b88053191d23e647c8ad1055e0ad45524a1f94a2287a9ecd7731441294e05180cc94a3294c530872114a1294e38c871d14a549fe93f93d8aee71c5c50c562b8b2258aa890c141224130de61b8f0c9f3309c47cc57698b7a5e5a61bcf3504da382a616cc2d186e30ac3908bb2888b111402a842a8bbb1774bb953cf8cde11ec23552dd8eae4b72920c3c102f61e6491684f323c132d630e83731969469e1ea9240a03703fc0c650018ed2473a226d76907d1105e301921d089a105c29686549fa319443278769234d3e7e7cf901b279e40027cfcfad1fa209ac7cf58eda5162e3ac75c35b210d63a68438fd5041a3fdac73c6e70f5563968578779215142161f783f31ef93f0e7718fc32109638e12092a4b1c30f2486458df879a0e5ac6ec2c12c460924029957c80ef01dc03e98db802e5aa68c296a895df1a2c57758d9869e478a9a6c5792699576e29d8765027e164c0da95db0aa6155c2ac8513290a45940d458d7836a626aa6fc53b29bd635637287aaa9431724327910d0e5a0b8ca5058d3834a033a8a3c37b228e0b62c68c01d0b9e10d426584072fdb5fb4314518d803e07d48c681ceb19f0a3c7df58cd8bb209e4ae756e98afe5ba2c65c769068d63260a18346afeb15ecbfa58c7a4aa4f140188124b18b16f430387510f21630e0de83fab18304940b958bf876a5a6a9c3c53b270d62f63479646a813147ca0454b3a96a0fa2392c4e7296516ee1b185bb0e4962ee38788e2acef0dbcb3b56e9add2597ac5cc799315d62de1528315054548fe3b4923eb16b1d841df97ccb167017c10156e98f461d94b74925d0f99) (ReplayFast.packedGroup 6 0x55e227ac52309e91c9e259910a8c571cac92d462996321acc2e8c557290901068af87cc803b199c371869680331fcc79080191f02174400e826b1ea6010413285f303d60c2489d82092e5621b41389643048208cc05a8d911c1e385c70d8def1c1a381c195877902aa03c48a345d18cf2099405a8f78808f17ec31395dd225d00663f98f21003200741388265008e02d470b4047808e00847be85d7003a09c4135867904ca179c436862918ae383c6f798e302aa0bb418b83091c361744706462984ca179c43680210bae00e468e94fb2e56090417683091e923a6c7a88f4702aa174626580f11039011e00c801d04e209ac1328809008e36d46c8962f1b71011e132960332d6385a015c8c70d5100667be801d04e2197c13587f304ca006421684350056011c7868e051b5e00dc05780b7011e624c73d8209101e012c2fd81f310a2096e8a7825a808f011c05a8e0a808f0c5402344078a5e49d2015c019086a10b47be801d04e209ac3f9802b1d2a368c74f8def1d3608fc01998cf2de2022c04394b106123a94a4e8053028214ec74e87791d2e0d2410d832b153900ae3f9802b1e411016a4e8fd28057006421a8f7d003a09c433c8265005665a4023d8cf016a3642015c019086a10b47be801d04e209ac132831700563d446de80471c3500ae00c8435085a0074138826b04ca00ac6db8f491c1e011e11f80331c2500ae2658f7d061200ac2eb801d04e265accbd8e0c80333df400e827104d61fcc1328019080a3c34705803922da5cac17683151ea23a6c0238f48880b00647be801d101209c4132996b080a078cc6781e5001636442de820303ea381a202c2ed062a0c5c6f78e1b008e383a039cb811419011e3bc807280333df400e82710fe6099402380190042229c202880f0bf608242eb827104ca08fcb958db70ba236f489787791efd101610485d704e209ac1328f0d1b6a5cac11a862b1ea23c947a487790bf63dfc89740479efa0074138826b0fe6099420285b70bf6101c7868e0b1e4a00e411a972b1e9236d47a8804705da0bfc17994fb1d363d1c2e080f921920cec092811f0a5e05d2203c4050bf616dc7be801d04e21fcc132880d101e20241198f291c0e00e4b958f31008e0bb417f82f329f63a5c79385c101f2432409297dd023d10161048f7d0bae0074138826b0fe609943fe84051e1a382c31580390ba25cac7a48f510ef263443148e9b11d20c5420344058ffa1c9c00e827104ca20241198e07080a39f2404c7f31e411ff610487fd003a09c43f98265225e20244518233114f02d470248a3816a381a407c80d1b6208cc6d7480d847208fc78447fd8bae618a393c1f5003a09c413587f304ca1744315823f1c0a39ec385c02f016d18ae1328f0d1c163a0401980b68ba309946d78d911b3a101601c80b683eb10d401085d080e700ac2eb80730e4e6264452867f0b6e23b431140478ef2175c0108231080a228c45287fd11da1c8c33f862a803b3ce400e8f3d0bae1c2c21687f31e1619e4132880d03ea3d0c79d804703c6079401e80330bce3a646d9963f1e7e0bfc118815512a507d613281f50be2011c0f380391ef1203679d8209003a3cf42eb870b085a1fcc785867904ca011c40481f531c6633c1198f431e7e36cc79187790bf65fb431498d11c1223a474c8039080d202633c996880e700ac8c4404792ae0c540158e98803b1c2c21687f31e1609942f98041227607ac10482ed1e7200746d996032c8608d479f8f351e46173436985fb0c4e3cec473972b061245a44038f431e6e1bfc003401d9e721fcc785804104ca00747a1972b1e7500763f98f0b008209942f9913b04121c2c216867900e63c8c119823728e23cd479f8c570da61de479d862b10da23b474c880d003a055402340738fe63c2c02082650be607ac176913b04121c2c2168049101e3a6400e815500e6202444f8f3706123cea44fc0f130d5203e3f98f0b04ca17cc407470b8fe63c2c38588a6901f21b479d470b901e1fcc7858ea304823cfc1198f230bf61c2c2e682090cf23cec6d984350042100c79c826512ae07d47a18f2f0ef200f47bb86291c1223a4203c89f080d255e18a83171d323d0c4ab91889d47203c3858db30fe63c2c33c826522763cf42eb80211d463cfc2f398e31a3a079c7bc803d062e3a647a1895722e53a8e3f98f0b04ca3a8c01e81e3062a3cea751c70b1b661fcc785826522763cf421a80210bae203c33c8e991d463de4704985112ae53c47a18f2f9d3236cc79c816d02aa0bfc4c84957862e3d0c26589569d4744ec79e85d700725a940f18f430996462479d895786123cdc3fa8f38901f1c2c6d987f31e1619e413294711e6a315c01c8f3b101e620489d81e31e7e3cf418a8435045e3a6479c816d02aa255a407c2650fe63c2c33c947118ae00e479a8f3b2e563d0c2ea870b1b660824407886d062a179c2f98f3f1e7a10d43698407114a23b4a48862a880f008421a84070992049400a91b8901f1fcc785870b1b663a6440788a7903e3cf2407c01d041209943f98f0b0cf251c462b80391e765cac7a185d509963a8c453880f1e7205543fa80471e6e10d41848f3f0bce53ea751c2650fe63c2c33c947118ae00e479d972b22e63d0a385c67932d21fcc78582652c063cfc2e680330cf23efcb21823f0be217cc7a18f3d1c26))))) (q (q (q (ReplayFast.packedGroup 6 0xe4e1ca8392a86303e40904587a862161a953d2a732163eac1348f9cb21709cc1368ffe986f65cc61b54e3830e538aa5dc4112976642ac87c2b532b562a6c879318b13f025c241995cb0eb1ba4aa1445187821142c2ac57930a94dfe28f937e9c0b00b470253f38a2a4fca0adc52702b54bfe2bd980e9b23028497f47ad8f5a3642bf7c14332a95ee628d994eaf5314a4c5445df8bae627a204c5df08115e7e13598a0a2f30a1c8bc480b85f2202abc2c51b32855cf62ba9874a8bf1ec4a2f41818f6a0602adbc29d2b6d5cd60529734adc745ac2e19192ad2f1ebcbcf560587925e12aa8c2c12d2d539e2bf973ca8df128ca3754c78a32531a03cc00b00f1151e3ab8546a9a714bca69548982725b8aa41c51d2f71517e3b697a89fe715f4a2f4fed874a539a7dfc315007a047a204c02d0811315e3b386071fa51d462de85c50ece18dc62b87509f6315d4a444f9582f65d7a7c8c107133d3e3e3d894829d5f3824cb04e058bbe55444774dcf800a000cb0281ce9b9b0e243374dc984ea09dc7024dc79f9609dc71246bf9b9a371c35f822d045637226e3cdcd1b8e3f9c1178ff29b9b373c6e68215042e376a6e6cdcf1b9a087481f4dcf8426086c10c8dce97032e047df8eaf0426086c7d84b819f1e2e0410f82271fd93e3e7c88f8f045a3e527dfc20b04223efa8d5cddf041e3f3a700c66d235537762df97ee8307003405081829b5737746d582f11bad37de6fc8e0105e637dacc1c5d92bad660685b87792121456e19682bf22b607c2cbfca3714661c5c51a597ba576144493d418f8af202ac085818eb2ef0ab4c8a57d9874a5f62cb4c5752805447e0ea911ea187186c86154438afe63f22d5c57f0b56510c29a81bab2b702b407559498a225112c7ad2750636136ac68c3cb074a0fea9f9c10727e55586cad9560afb30b74a8e43458eae0d14471571b8a3615e441c862d2e365f620cec17b03395d8e2bb976288eb128c23a578386ae5e0c5925817b0b6605ac4cc76530a562061d283f8b0d7041cc34c0ad1c05618e1d3969ab0b31474aaa57f181fe5fc2c1ec3bb299960c61ab88c4b053041c5925827a48a598295fd2bf119d601e27387dcafdb0dc484357e5acb22d427f0cfe11ce609b481357dd80da378a87cd01f20a209ac8554eb7ac324f2cb224ead815a43e2731ceb71d5a0bcc17b8e62afaf12d485d5489a9125332bccc22b04323fbabb1c721244d4dae2bf853326d55c6e38794fcadef0db4bb15349a4e24d22b78c51b2e355a961df9554ad331cfc7bb4fcd8a3e6522589c3b116253dde2978f769d6f3ab475b82f105ea3f32b20c24330d158be28b93a2ac13158c2ae8512abbb15442a9921ca6bf14749af55b1a2d60d2a636ca5f018231b271bce251c6e09bc72c551fab621662a87c5592c81512e0bc944aa9ff08f40ba48098a4e0dac40454a7af320632a4ac58124e952461d483a70d3151c63469698a88715fc2d248cb9196219293bd15f24ed50ae01e831503c5500e9188105294d4d762f89830a6270fe420092ff834a5bba96cc27b2c854af61d88f7ca563145c30d97e49c8f04940058e46a553013cc4980cca54f391471282671c6d4a3e5bf8b7b16ea484c5be5283862e5a9a91bd23712a201b4538523780d601bc4be51f7aed6139c9f648e58bfa23928f2c49731ad1c2638482eaa3a7087c7f751b3848e4a3c1275189a48a20b4998923ca2e30efc09892c90a8e20828b6c5fb23c9453e15e83bf0a924a0a8a3c2cf1c9943a6082993ca07b4494898808292331a9484f443b80da186c25492b7122e246432b882708753fae082857931e90f1606b83c49f7f083481f4faf8e6250aa7c9c75706ca5f327c4d943329e30562ed8c149f0b1da479e4f7f8ed2525279cd30b030e5d1c3d78f389ef31db417383469eef046c26f4f6b856e609a7aed533246d3d661ac91f89e8704b4beb4f3f827253fc1994f3d8a6652520cfc4a3033d152692288b10d4a128c2a44f3b82f6478279cd2bd226a47dc1d14f37810243a279ad84915fd3c5678a8f58833f0f0435284750182067a798c2cf1ea53cbe1b892d89e5b1c6c38994029e4f041c97f4f2382463a9a785c36302124d2222fc53325a212cc32292490afa1e34286845e9e1314949544ea3aafe4eb274cc3711539117e22b845f0bde547a74bd17130b13a561ab93689cfb442c8cd9645007e4f420cdc17b1602474c0cd4e7b88aa12fa0bbc1770745386e11e95fc86271c1c1894e179e5a089c7844e1382865bda706c7670c5e1e4a704c31729e1381e3b387630df537be6f7903d1fe2082c7e34def9bde3ebc1098f929bdf083410f8fea8f2b144486b80810f2a441237dc6fd29de1bea6e0cdcd1b8e082c6e040418b02130cad48737253e1e348e685e5007e14243b38763259e17249c580409b5f1ce46d74dbd8062510a6dcc3a91b670f241fd4db18b0214b439b92a69b5f54bc2004da3a4de4b126c8c6ab0ced1e8e28887a330da061c1ec9417320a1fb41d183ad0d6661e4b354c578a5a1e4a5c0cff304463f9a58cc7652366543c3f547ab8eca1eac7e94a9d82f6146cc1e49578a4222e2476c521118f04c4c0348a78af66152451c17b27451e0608687808ae304242b8481dab2e53c43e747818af21e02407c1b7246520362bc9828901305ec09693128ffb05ec9ae47f38376) (q (ReplayFast.packedGroup 6 0x614c28187af31a611f404f858f0962168416782d1072628ea02bd8d3014611f4240858f066e0cfc2d085a300ae13143b6856d0a2605340d04057834a0fccc69858f013e028c240847d06721ddc19b92e7067e168425684b1059e0b441a080572e3a0e142b6819d0e9a37f21c2c8af2cfe068402c804f070a06ea02bc8af2cfe130c2b681a100b2013c02b81bb222e1db41c2cbd304950d0604f81a501464b9cc69848107e60cfc25882d1289e0b3c2d098ab0682517c86d4341866e028c19f85a1034a0fcc97398d309620b3c1d787d131561a44344809f09020b44a2785a306721ddc457967f0376050c1a09605274e1d3c11c876d0e0e0d221a0d74102490cfe0d283f303810cdec6980a3034a0fcc19b833f05a10cde19b809f034a028c97398d30902513c1f9910d03b20b3c19fc4b103810cdec6980a30902027c19b838504960cfc1a09608870b069405183f30b46070219bc0a3034a59fc1f998d3009e1d240b581a531a60fccb3f80a3009e1d2404081670ac6155c19c87770902163c19b962b0f520e1418e81c109625b3c209874d165a119a3a4c1c3095a0212233c3f3067249d40d2809f0556059c0408749179e119a3a4c77716b230b48618bb08673634c051847d013e0694457967f0b1e0fcc0dd81c1096214d42d084ad059e0b4429f87e70a060e4c3f283dd06721db41a08bd10f520e145e9824b2de6059c15397a92a3a1d242b78b3e97a714d411f81d5103e5a349d3964502492f463f381a507e6028c04f81bb31a6070425882d10a6a14fc3f283dd06821db428182cf095a168423e88af2cfe163c2b681a1070601d4bfd824b03aa207c14981d9024a59143e9874a8fcb06941f998d30b1e12040e085a10a0606ec29a847d0a220e4c25882d1059e4b9c04f90f30fca068402c80751477092c14981d90cee4b5a3f3c1a501464b9c1f987e730a60f723f3c1a507e6027c0dd98d30146070425882d10a6a14fc16785a109024b9c457967f0b1e050ca2796090a26445cb8e84c50aca06740928b3f274e08fc2b7874d21b662aa2b7cc0f06fe398a0cec3f305a20b3c0d2967f075657fc0ea95d5222a0fcc16781a5054e5df451d40a387e606940dd80a3013e06941f983bb01761f9c1ee93c916ca07042d5910b0a6a16942b78bd118462d9c9f7893723e206725e8ca39146e65fc96d47e78146027c0d2967f31a6163c1f981c10b566554bb6910b0a6a0b3c16885a50a7e2f4420985550aae1f9c3f4848b2c56144c0ca816504960754616874d16b237a45b24bd18a7202049124a3b87e60b44167809f054e36441254a19895630f23f3c50d0fce123229fd90b0f25028e051809f034a0fccc6982ab077602ec0dd81c12eda0b4429f8a1932163f4a50ccb791476286425490b70c36292251dca3b143305ecb2940a3834a0fcc0dd81a507e60f7404f98d30b1e0aac1dd93c9028607042d5910b0a6a16942a985550aae156450c81731b22028c2108af729564ec419b84570bde17cc34f87550646398c1f4888f248a1f845a140a3ade6013cb3f82ab2802021c11c823f01460b0c5e887490e9a0eac1534bd187ba0eec5e883ab06fe0fa41a48e63111e143459f9245091a1a7cc7f8b7e97a357fc6078467167e2f3ec72908c81470f7415583bb17a20b741bf874d181e1d34051908d1cce63945e74bd185560d24286875507d21234447869f248a1f845bf4a1987e606940e0910b0b560f7404f93c914312f3e0568adf162a24b44fa4a1981fe0eec94744878b1e1404243856c81472f445e792e517a5027e1f998d3034a217404f86ed0de21b9c20c81bb03825db488594ab0a6a0f742d28555091a028c7e4446797a228644968bd2814714340a188af2cfe0d2416e80a3024a119a607cfc31a5e3ac417e8ef488cf624ca4044198b560702051c6470c6618fc3a680a31f92119420c40a38142028c8868677083354142e48f8f07b9027e0d288af2cfe0fcc15583bb059e0b441228241013e0dfc1c283af07560e0c0dd81c10a6a119c2d0857d024a52049d3817308320f7409490f129fa1c3c90e8eb318b212a451d9847181d31665238c59187e145caa4521d9756611c50b50f1a97e398c59f8ba11756596450b48af80260054064446787e606940e081bb0a6a59fcc69858f08ce0f749d396c521e215b2233c3f3034a07040dd853531a6163ccaa994f0ada22bc23380c8915f015c02d88af21e743cc878c47d0b49027e1f982d10482091416798d3034a06ec0e08535013e05cc28280570342032404b80a101460a9c2f095c32c35027e1f981a50376070429a82d104820914167967f31a643c404b80a1013e028c15385e12b86586c2b199552bfe5b12878c3f3034a06ec0b081c10a6a2174c69995d023643c42819955256a0f72878c1a50192016c1f981bb038214d41688245059e59fcc69858f0a264874c85995b0aaa1684058848d08321f9c8e190f0b2b7642c167967f32b56576064805b00260b3cb3f858f024a5b1488b857d243a642ccadc5a50b1e11f42568393016243c2caac5630a06154c1f981a50376070429a87e9329f4b9c2d2561b838206ec2c7994f0aae16842be857f091a3f242869481001a0054b0d95ff0249653e2b687a922c1650e2fe918cab87178497385a50afe570a1cac6650729642e3b4876507b90e56afa915104b1) (ReplayFast.packedGroup 6 0x181c16a83370b66087c6a887f501ae32e23fac2ed0bb244dc36486592ba116ce10498a501ae32aa16ac4c505a912060338481043e088c6a644818fea33e2033c5b303e2009c68f85b30ff2082440584811922326464e828304ee44ec0338c948903202c0138d1f0b661fe42b182090456351c141913b1aae35446a582770901202e18b8c910456351a3ffc4c328f11fe6262866d0bda17222d9c6070b6608ac1178d4c8b73132c6b945b38c0e16cc64b822d191916ce10480271a3e16f401981e70506181c6b18209004e347c2de803303ce0a0c1168d468ac7158c3038ccf045a331a2b1c56303e232041158cc68ac7082465f8223199e62942d942d58cda4d2a128c217160d08166ac80271a3e19cc10281c70ff2099413b913510160b541318381072200440478cc91ace32c46b18d3704a2008c11680f11a1e012c42b8b0685ab08142b2856305aa0c5c188839c85ab009c68f87f904ca44d413b82ed05aa084c2dc87fe9017131430085e70b9116e640585b91ace32dc6688d85070e1d2469e885101e221bc16c45b99b1e16e23ffc2ed0ffd202e195832d1aba0e1c69c47ff842632ec6b883e1065a1d241bb888710a90b5616a83211a1e0b7489f42d5870e0b5468d47f9840a009c68f8d6b05060e1c18b913505aa009c68f8381074a2b441f08d131966332c6b78d390122012c011917b01e21ffc43a42d58a06141443042058556029c3fc826510160c9415482d50bee183418e80271a3e0bb41c88871040a33da438c84322d2343caf78d5c90170eac3fcc0271a3e19cc281850510160e1c19187f910c344fc1c083468ff31fe4155830904922e041398ce90a0614141868cf106922f3a405c0271a3e19cc155831d064a0b7489f87f9061209cc67b47f9898a541a184c2491702299a022c3ab15a1009e6ac80271ad60c24681826901260bb40228204804b00940118cbe8feb08b467945b9915e35fa013c0271a8516de3fa88428b63355c2658d4a8b4717e4116877922ed0b5626294ee84a319e4333886083e308d48dd41d384260cac2fe81f0804f09a4049802703a633cc6638d47062e09446ab41d3804e09a404982ed004a074c0788cc683a716c49668258808b168c421402784d2024c17680270b46210c10285b7004603c40e9880b05b60b542dc83270656096442f87f9008a4f7444e4861898a183410185c903ba0c8c2f48cfc8b6f0bb41348093004e168c4218205199232fc18b81d319ae1bfc176917b05ae330419381950b67035c65445a390b6094a013c02704d2024c1768cd51ad203c42d18d01040a210c42d880704b216e416d45a384d2024c18b8d8b04a3202c0e9c87310c2094a013c2690126094417684c32bda217c42385b703a633241028cbf062e335c013947919990816012821f0395074e438884704d2024c176802301e2202c16a82db064e0cac2d981d30ff201142d18209040a22766878d19062e33a22d1c0d70b4632ac8d68ce88b6f09a404995ed10b6219c2db896b10be21c4423866505da22746678d631afa008c078831705b633e42d9821f039d25ae11695f8913b1bfc4058ccf045a1b342fc85cf0ef250122dbccd9012609a4af6885f11d621c442382ed004603c440582d505b60c9c195835506b216cc2db81d10ff201148bb8d030b46358c18b8d7c8b47168c11b81d503b6343cb958d188b47299c10281df1a1e4a0c68c4481898628ea033c4c314763202013c89d0bce347c26182ab04d2019c24080e1004e079c586803d09963202013c0a7004e347c04982a5316e0c2464085a319151fd642d8d108b47132c3fa44819a3e22742f381d501c209a42618b0d099632044368c9080cf347c134889d0bb6024c261850509ee22bc0338209046e07542d18ab301fe132c0b9896b02aa120464d8c830bfa57b4183885f06ae1fec0f84ab3846e082468f826901262acc18a8cd519020e546604ab3846e082468f8269012635a433295ed10ca2acc6408c87061e239437f8c8a956709a404983951a1d168e6468d55072a342a033c89d115e347c03382690b46038464845a3862a0a6c6638c810456299a033c269004e024c261850509ee03fc26581730b460c2414d896b14ce019c115836d060e320a033cc8d1a6a355403380f110c657b22d1c0ff09ee14140b984c31a8e32442d1822b12b522766b582432c06130c147831506120a6c1d8889d16b234d46628d091a46132c1098ab296b3140c282889d0692090c5ac84cb198e330c6608bd184262f3e1958a9896b3580c1328243004e347c04984c3156630743fa8cc319a20ae447d489d848657f23fac5db22e622743fa885b1a223542596c5d3042217ec31348af8c0222ba51dc4cb161922be26285e129d91f9e37186670d751f9611c95fc8b5f08340f881ef0b5e0004c454749809607ba263c02f098e025cbc745a3999205546484481990e0554660447d89ee5aca233c5fd2bce5edc354441384ca09ac71c886d1be50e16bc9963104d2404a1a0d79320810cfe19f827304ee09a47d1433f867238ac1338e3c867309ac13a8e1e866f09cc13b8cfc833b207cc839274829b078418f40a38b7a16fc35c409f894e12ac61f4057834a634c2c783f301464b9c23e805707ba1ebcc298503013e06842b685a10381027e0d283f30382013c02c81a507e6015c1ee80a325ce))) (q (ReplayFast.packedGroup 6 0x41429394a69ad30aacad0827504e639ca6b3c5bd2821358e885857d0a52130c2c69131010a5cec225961912ce4b3ca0f4d619f160fd48334d5fa4120f34327916f0ede1fba6a5c6072376352a6aec3d12fdd355e6ab8e171e5135661ad8b529aaf355c7b4820d1e35355e108821b1e21355609685211f6135461608a789a374af468d4d4d895654648684d4b82864f1488186549a6b4a54ba382dd0c1a34d20d5c4ab0db9061602780cf019a06140d5988e9a7747148dd4d1b9a360f241f782c114d6352c6a68d3b3146003c7734b238f520a5c13f87cf2a1e0e847738015164535366a598e106261704b72929a9a973d8c7ab82ef05e60bc47bd8f13320e3a8269dd8a32d4e34ea6a3c0c521e935066e7916c9a773d8c78982fb1d4134e64948833031934de28f94ae9a6b08041018771306934be2f1845c9a473c647b382ef1eb507a62e081e89a370e9c1fd4d198a564f02454c5811b89009e0138a6c90a70504b43470d8eb659ca32ec2e30e1913ae2ea8852866f0f049f6875d0ebe13ac3cc85890af605ec906892d066e646c41c922111524bfc32e8d178baa09dc429433782f60cda68ac7af2c99344e5aa931916ad343ec3c8e469a17389c1548ad29023237446989010aea0dbc15c97572f4a519496a40c381861fdc4084d09a6621efa680d59d02d933e62ba975f2ef265440bc8cf899fb1da49ac4cfb8a5a499267cc0bb27b533ce679947a99ef05cc679c16d19e304fc0e04ce9876e5b72672c57b24e255ea66bc7af0745335619f8fb3200609b47244ccf87d2223c44b924524e647da666ce551f8209b48074ccb85de0bcc7f24cc9824650c418f4cc784c63316a81818b0ad9330e32190d6998338dc13882791f3913c628184f0997f32fc660903505de3ed2660c2fd05e63ea265fd0451f560bdc8164cbb8a6e1d949de4cb98a0619bc9464cb78af64fa2659d64524da466a658c1b52c5132ae1ec94e29953013c2418c96993b0c44b534c9b8d8a33ea64cc6c52839325e05080cc992b32546f28e8301b63d3264acc9501be039c6ce4c959b6a03747404c9196e20f0450042298ba608a40e74c8d8b7a497a640c093041e09b41ca45ad8e521c320d3c0570dce16b424198652222033c2c881a719ca110c25c45ad8b5a562c6404c8b96c2282459d8b872c422d3a643c0191c323d041368f1c99034214373805705a209146404c838afe59a2640cf831b7e038c70e4b738bce090432745ad8b5a1b9c02b8f8309562de22d6d0850dce0b4412285ad00ae0aac1dd8b7716f22d6c9ff989b08b22dec4bf996716d516b6373860100ae1aec2df85ad16ee1b9c02b8b7916e6127c7c145ada7fe16b4298864c98b34084736826d1fb1308e2558a7a983b17b414d886c97a715d4c39818c979f56246f14b598e8e49e2586c36b17192a365ee8a8d13312c1e294956c957f20ac27499209567002ca204aad9f9e0bc47e04a3b8a2a4e8a4d7c1f9069525ae0918ef692d3043408289ae92cf0034a09495bad1a5b4a478d1c5069922be1798f6e90eb14b443a489d8e42490a43ac8710e761e2a439c51f0e325e54a57410986d6042438e8eea8fff1ffc95748718bca178c93a486f801e021a430c57511e5215ebac908690ab06fc7be4827857a2cf240dd8e914cd202e3b2853329fa1ffe2f187928ff341cc84387f585e23bda3cbc71925ee24a44938827115650da392c529234518ce29791a28c630eec1a346138e7654d22dcd5472e6516ce2bd87970aae20b49108191271e1ef22d8c03d30cd168e3c98fd30a6606fa2b1c2b714fd120674b834a866f0f04191d63d27d90c5e36492fe840b0f9c9168725112d074e09194c8821f176489c868081e306940e040678a0614141a3402795020f0c4eb4025877e2e5a003cd6b000e009c68f802505160e1c7008322804b08141768067000e0094078810f0396213440281d285b31794c4e41d39b1a361c2ec988c821f001c68140f1800e09cc68140079ad6043c0138d1f05060c5c0e9800701e219b42f6848081e30cdc6bd400783a613dc08783170a061e440138d1f0506019c10284c30a02001c89d8abf01e217b43fc81e72296184a078ccd11b0a132c6ba400783a60c5c0138d1f070e0a0c087820505da158c6bd8cd11b0634f46c28d5101e21bfc2e785a311ce45a440382d9000e0c9c68b917f046a32dc06a8c988ac707740138d1f050619b4240c3ad0d350cde6c287791aa1074e261947904ee043c18b80271a3e0e1c1418067040a0cdc53384f70a061e440e384c3161a2c442d884811b1635f46bb8d410d9219642fc85cd283a1a0421a88f1193a45a411a81d3113912063bc85b8866f13dc2818791199e335c66382d58ef22c42087c067004e347c176850509ee0b543ff8d6b05060e1c18b960302e6043c13b8a67046e0cdc0708c80866f140c28283490902325469d8d4b066e3452240c4c3161a25a426585b102aa3272087c4f70a0a05cc3ff84c319a232646ba8d3d1b0a354401184cb02aa043c4ad881b046e227c68b42d58bce019c0138d1f098a19b43fc828731220b5431986310dd644ec34d83ad1922357c6b0843315590cde0aa832b12cd0b560138d1f22f20eb46b5406780ce082c1098cf300ce085c10a8213004e347c6468d470506580c6a640679a36082410280271a3e158c0338481314a) (q (ReplayFast.packedGroup 6 0x20b49108d08a95704344c65465a8ca24faa53c9a731b2265aa4ac3bd24ad5196a3285152f8e60eaa32c17b134e0ef4a084b39821a2ce2a2cd4dd12ed295652a944f96a204c4c18544191a24a4459289fca853514c60297033009507e59d8721171d50769338f8f2a6a1722a09c97931b225daa08c97924ae260a412c357104a2c92a02d4cf2803031c00b47ada5ae097c3d6468d8d1a18fc37e53e9838a48ca578c3ad15e14f6e13b8f04a7b30d8c87447978af604143cb49f7a83227dc97f53bd836a4e829d1c3d92ac14d969b2818c960b06ec582538f8f5215fc278534b8af63ff29a1c04927a94cf62438512a64f0eacc01467788ca19da972c22f26e54b363b68346a57b191c0ea9688a56b02048d9529bab0e0a82947c14102e94a0e0d99232a4eb49c48d9445788ae108c3605271801664c2644c25f1911497e1d38f7ca43b02d47335205ad1612ea1f5c14b26160f2c1d2888905ba620c0ea83eb063915a62b38569073947de1e483a5318512762aa85670fa1106e1dd904c8183030420d849d298947c63cc9178a3a715ec7ca871930bd46fe0568e1ca33b0f3c1fb517f879e0fe28bec18d267a03ba8bdd05107e6428a8bcc57b2fea4be4baf51778a761e440b98e1b069515aea2c856b237d45ce072859ca1d70d248758013040545b62ba8b02a29702b4158978ca27302046794fa99f522c0a89bc7572fd5444632c84eaa0e3196483851038b2a065c9ab8b00a1fb0f44ca350f58f324f62879c36507d943c6a4b930b07aa56c2875c53b1c1a525c84447a38f465112861c70f196d42d61a79842a11b0efc5a65089840646ec00598c0a10b07047be483d895620f283fc08b1bbd41c62fc84eaa09f4d1427997eaa09b0ec4b4d5021893e616a80ec36715c94056467983aa02716f4401878ca01f0dcc843500d8a2213fc3238790a013623c99a50038eb60d7cb424ffdaebe1534bfa43e5877e0d5c29083e49f830d5c7e04fdf8a0a505a7ecc79f042a5c1cafa4fc1877e14841f38fc1315d197694685550aae553c933865d0b913f2e1d3986c9f8b61b4c824fc3815a06321f5c8890792498412e90c707920b740338ceb2a024a540c3814b26160e748e2916b221a4d0c2f48b1287cb0f941f58fc18a8252d27ded94925753ece3d784f09f6343aca0544f1830e164c1ec944509e243b27d4c2bd305d1756c0898c68b771e64c5685730a4248a4bb59247119a233c46c875d0ebe491491088990fbe603c1f385d50cb216ea1f2d23d06ae0f927ced41906e24c9c49c419d9f3a06727d2c2a9053e5e74b604fa3ae6a0e4a7cec81f31e93e6e2be8529297e21c46594f99995e2e727c1c38f14a70e34b9a856c833b55fc0ce96a72fa1140629496b52f3a32ca0b7c535036a04fc0b741c383863d4a243c05b0a0215b42438a52881353542044e3f9c7e0a7c5334f678072619a7adc35506c23d6a696cd2d17013d6e1b6898c9c6f14849c44cc19982404c71b826d1f953d3e6f991829db314bc76c4ccb999641c47e08f4d85fa41fa7a0ce231f5209dc7de4f29867e0c2278dcd2d14cd1fd63fa90729997332c7e782f721413ad6acd9598997f4a9c75a8cbe8d171a2cad4928d007e4efca684eb585de0bcc6a94e7f801639fa1d0c7a90741370e8288eb5203d34b66e18f1b1a5a3ca4823820b1fe93ca610691d29b873f3c7db822b0426370c6968f969e3b3c6c7e78fb70456370a78dcf1b1bbe087c6e84f1b844a535a78cc2e122f93c4e94693be9e232c6c0f34ef58dea44fc1244eeb875258ca772c3a90f9d3b860969785116e0fe4896983c8f4b48e44a0472f8b021e9439787d09b4705ec0968da3325d3b6ebc292052949186639c86189d7b413c732826920393ad61348e669a4b34947554d8b9b163f7a6bac4c3324d34a66948d749d6714ec70691f3209a4d620b4c1692d8a42d2758c013001604926e4cdc90136335270cc10d0af243f49944d759aea3eaa705c52f1d01372600c8e0b1b923d3a705c0191e8137261338f1c99ab33546e48f1d04e6386266acf0d2f7a382a59cd76116710cfe19f8cd49d47048ca544e838066580c9d6878c9d0316049a98ea3292913862c084e09c9309a47648ed505e63b2a723c2771ff937d66fa8ebf202a0be48044df59bea3b14178900c9beb0bfc1798ebc870b0e1413482711da10e166fa826b1bfd0d061c283409c7b3a8c93a4e398ed24c8c1a54e3384ce09cc7204de99bd23eda710c6670dbe467266accd51c4209e47cc4e219c4209bc7194d29ac7234a26a9ce2d04d23e92694cf9d04d63f2a692cd7304d63ad22dbc0930b6e633265ecad51979327e71c8d25193d2ab67708aad1d71349669282751a7e0bbc6a94d259a520bbc6924e39ac1a38e467f827719dd38e617782791a7d38ae040864b049d387e29d870f255d385e0568a669bfb37f470b8ecb05ea40b270bc2fb05de3b226fecfab1db63aaa6f9c015001e02ba6f4d00704da39326e7d0671b6b09e47264d9d801a3e6a6c8ce2f1f6e09a47d34d8f82ce00c408f4d8da8520c061808d8b85fa0bfc75c43019dda0c047e74d87a1123b941808fc49b0b179c4364d83816a39726bfc5f129f52ca6ad1901704ce09ac1348fcf213a2ca472e4d7d846e4a926bdd56b1bc935de1378ed09aeb58dc7ff4d739d863aec13a8ea89ae302b4a864d6f86d6) (ReplayFast.packedGroup 6 0x1c84b4e41278246049a55fc82d24424d2a060c0c116f51a36161868c950b1ebc5784a3b82964b82497c70f27e5213e2bc92c5241e5ee2314c3af2a050f6e3b883db2c4d17467508f7309963dea263c1c51f7913161d5990489170f648764477a88a0f64288941687070f640c383a2818311dc26383830eca03047e941e5805e624c05840c18c5263542c887650a760f7c264848b125e1ebca4286af0c8a47ec2628a3b2976639c2e8863b2dd2033cca383bb308a1b0c9758cad03ca53f43878707157e0e0442796ff320e0304542890515130d841a789da8183033c54480c1021a37e406b8e7881831ebc15b80c09513391481d8fff11f64102427c2650b22132415191831512213c890966c95132ab4542c7af01820d545d0484f819e213c0868dfd1cf2036c6d3484f819e1ebc42780c11b820adc06e8e84818327645448a8502f60302427ce8b1f8e3fc48088def109d2afe55f825d17ea59048538de319af03747484bf5855202c48c1802f17ea1fd483998e91fee0cac5414bf59bb2420c06e8e88870711dc1c184c6957f0a847b382a4870724bc26487af290a1d9435986af0d56651cc228591288a3f4c31d92490a760f7c75981c11efa0e0c2c192b308d600346ce94b09477004c09e94ca83cb0ee40f28a3b1e36471c7134a3b85423e7c78d46dfa702338a263c477098e2afc51d86df328e0eeca7e870f167324144c94abf8dbe2afa592c4c916712afec9489448dbf651c1dd86df020e146ca7e870f2f0a22fc3eb8b250eca51149758a268dbf5c6ca5245d18dd61b7c2e893fc947714cc9d244c788ee131c51d92eb0992048c1ef8197037e52a44bb810d2c423a7c7ad89550eca49244da84c90246651c1dd83df032e06fca54817b29261c3c492899724ae263251dd2eb098e64a4405c4c902460f7c0df880b12862504086834f1d3d202e0838e9f06c60d5c50944c7898e11da396d2232ed51aee28a851b128d131ec4c86af0d56131c933878c8ad7041c41244c78eca626435786ab0c76499cb4b44778ad611dc263872d16a233f438786bb1476651c1dd890516791cb635d94cf14751aee2bc8a3b29fa1cb43b2853b0f26202c98e985316a21ad43d791ff30a61aec889866702f6437441c882d2ebe064c053947d05562b6c1d582a49477122c50544c78ad6131c23b444388863a5a482c17b157d131e26392eb328e0eec51d8b48898f0af43b284c70f5e1fa434f99470776122c29d87930c2a2fd4b2f849712092fd615e994707760fa444894fd0e1e292c50b810d196d2afe9a68abf1249241636d978712092e96a7f8d4a898f122c3b2853b0f261854a7e872d1016651c98e98530776131c5d2817b2eee2fd25d2c53b0916202ca7e872d0eca1e4c30a84c7328e0eec51dc139057a611a263c76530a6651c1dd82bd0d3e0fa444a89010db6128c35a8a44891714ec3b28591027e576cc6b815f0aa6144c22184fa88ef15ac245847707be64a40e084c9098e53545a844778ad611dc24599291749122e23b85150ad614ec1ef85790b36234c48099290382122c15e84ab14764c64a43869f0db6185429f4a3b8af2132451d9255318e03e48ed8c3d87763ea2245c48b09560af498e87af0a2a15e42cd88d3120214ec3b28fa907761fbc34f86db0c2a1e4439e872d13fa51ac5fac6b51695122e28a85790b36233489690dd140511de5c5856b07be1324a7184770382122c263d8c724aa03e41eb91da8917322c23bcbf507b64c6429d83df0f5e11dc3b2813f06965d3c26495611e72122cc1695f319e6343c24192251782318490f85171879122e1ed91db05ce0b949d087650a7604fc1a594d722ae4c64245838719ae45dc9d3974510064d748b285e90546131cb154cd79b3a059c09290e303ae6052245d9051a564f1c245962a97eb04fcba783df0f5e14ec3b2818707b263ec93d956128ea53b46558cd7077209f4141944117463014086921f0e42145c65b8bf51122509c54d864b04915106a208b8ea9db1644c058513091661e438454419676507c086834f28812a2e1aa834f1515412681c9049065a3fa2a71c56b263a64a4ba78b4f30922822a6bc3db027e18348c782030362017c2b2962aa9ab282ca67d62116792e9698e8b510a2a15e42cd88cd225a43745054a3b8a2a15e42cd88cd225a53140bd8ba5165e28ec5aa54c593f64c9c5074c8b87be132464552f9a5f21eeaa3ec3bd027220faa32c10d069e1c84a20c3ed196e2242a14cc0529ba2e9a996ca29142628b4993c10d2aa515ae2b5897f07be1324083992903765312795c357164a4cb4b99456ba85215aca3291190af2260c28a859b11b22264c5485150af2166c467882d127e05ecbaf898912c6487cbdd8b0112ee0eec07f82dd264e34d2792c2bd309115aea1483df038a15ac4c183df038a061c3d783d928ea14542bc859b11b222644bc911907d20fb41ef832d069e3c94795897707560b3aa14d2eb285264a4083851b246247b4a205429a5d61d94c29974f3252041c1ef81c509923a9c0e1942902460b4416787392496591c3c6866728f950a6a148a08a99360146024a5594aa514c5a854c59d4e048c7be831929f952fe12f947ca96b146c90f810706ae2c946848823252219e433f882d112606341f680a716762b4c1559711295f0eacba84d09820e146c2bc8b251046)))) (q (q (ReplayFast.packedGroup 6 0x4fc0da83bb017605d41f48063112a205c8f280ec805b030401280f3005a2624060802501e600b4264810703a2048c5a083631dd9074601280f3018200b45ce81070af2469c48a8a0e805b00b44bf87690a6615e4083851b287a2c82016cb971316041c28d921f057a070c01681cd0e1e2f248d382dd2c3a3fc44f341cd8af219ea016c2bd020e13241ef802d02460ee41678ecc805b146c90f82bd020e070c19383df234e0b740dd82cf1e8e3d2c74d8319062a3d4478687150e3e0b5c4038843039a07440568c15005a153448340f3818213042ee8d3918f6273c5a885890a360efc3b08f9f02620d5c74a882110464a44427887d248a230431688930bb60cbc19985ff01e65c841f140f38dfe146c2c4857909823e2439187a112121f8c403866305b603cc2a74e8b8b121304098851b0ec23e7c41088c1077e0d5c43e83330bfe3a5419786ff104618b492285791f8e3d9c91e4d398bba34e44c44e85877e2b4c1f4914b1bf3223c2a692689a7317740608b9d057a2d54637c3bf1f3e0d5cb8f4c3d86da01acc9d9732974b3f0c56945dd818217745a88ba5172d17762bc84c90bba1e6415e984b12f2041c28d96f1182a070c5908b2f159e29b438783ab03aa0c946648031007e4f9cbee8b46982b02b469c97f4974b62e488c984a8bbb03042ee8b56922707541d583e9112248843df80ff064a0c7438783910f761ef433c854d054e029cbc647bf83aa0eac910882d196e4cc40c6870f0f7e029cb0e867907220a9a33dc91327ca5e122eec98b020e146c79541c386da01acc9e40a9821a37e2012c4c907be009429d80a90ed24f2467e85e30286200c98f834903822e92054c025018202a40e18b94899f26c4467862d0a2a133a2c3cfc7168115ae6028fc717b1070e01281c3018202a45c7856b0af23ea2267d217182a133a2b5c3bf16a9070e0608025015203045ce40a98152070c5a89661309624dc93989b12e9d070e0e182bd30962d3c9938b2e83871e641ef82bd30962d3c28a89b10956161c46688cf0cfa19fc922922111c61c3c38a93590f1a1d543b1943b0d46458c0e183ab159d070e828901f05a252fc56740a9972e02a40558c0717b60af4a3240aba64e2d0a054c57901523df41d580ab038626c446782bd157e3cd44fc41c3980e3c9452d40aba3a230f45c840a981520eac5c889b1119e2afc57040a987be070409f853b0af22e444d888cf11b2234c41692211032240415e8fa9095641441dd95610176644407680eb01fe02ac0548cb72662064438787150e3e1efc0be878d0cf6185442e86db1fee17f49a14025818200941ef81c5246615ac2ee8e85038631bc4e791ed14b93a161ef8a55838a3df22eec4c902463a9c0868107133915ae1ef81c524663df42b58a5505da0b740e185dd1309295626481231d4e04340838e8b2caa265a0e1c3df038a48cc17682dd07561774b4082cf038515ae1ef81c50ad6274626481231d4e25d60868f908ad70f7c0e282dd05da17744c54025818200942b58975117a26ac51691ed180922f61df882502f6514c92b89ca8ad700942b58a55138e2524b2a89d08ad715ac35d88bd0e1e1c8475093c31d093a8678d932c9d0b0f7c2b586bb038a3df42bc8f0b075628a44f6867f28191aeec5c93af0d763a122b5cea1129e1aec51781071e550096012856b18de513c4e7456b804a0f7c0e28f7d0ad60eac56f82b31e6125d64ea8c7718f6303486892931f3d00961ef81c51efa00942b583ab07be07142bc897522ae22f4387932321b230f45a751578f3262e4b30893124425fd44b1456b8992048ca96856a92eb0f7c0e28f7d0af23dbc4ba88bd180e1c3c7d49323296d25d61ab834f139a267c58183ab119e2afc4ba50e393ca0d54516508386aa48aa70fce1f16a10c5e922892b062e1f7a81dc5790e4261044615011877e25e25fac17b0a362fd22eac1430ed248fc2ea4b21964213427f8c17b0af2041c28d81911fe22a027ffc1f904913fc6417836d2f9d03463b0858921a604e40684fc7821a3d6a7cfc51b305120961df882512993dce4a6836d13c93d9e3d08f889eb70d3cc5a4f398ed2050cc7c83469e3705ec78d83c11e722e8cb2a94289e73495c9458bd89e372f6ca4a8ba89e1715e41ef81bf1efa0eac75083c1101a3c2c28a95272caa26aa785c96d134e0accc244ea182f63a848f6949513593a86b89880d139917767b78f610ed20c9c264810706da3a9cade8319062a3e343c693231e421bfc1a482d70c0e201c1018843047a17746df4e8b89923a8c4a04e85928e253c4a696a5128515ae0128b2f0ad634244d88131119a267cc13899c9a1334244cf899d132e0efcaef4d0986ae209446283bf17b522f62bc88bd1d1624a42a68e848ad715ac684402596a2009441289cf1d42271a412c1070a362092745c579122622f44d589ad125247622b5c7b70ad6146c4e54d099d1631dcc5789ca8ad71edc63b89cb077e15aa3dbc799139a34243db8e949d431454aaa925106ae2742745d4b513053a163de8c0527e626aa45ed273117a26c4bc289a69cf30ebca1c4e27875e0b3a6fcc721196d37be37782ce9b830b0c82847ad86aa478a398c731076e54ac3478aef0aaa496c3d698528e631cc49254d4b877a05ec8a54cf38b7a18fcb444ce3822e64625facf0b24de4d32578c4c90f6a) (q (ReplayFast.packedGroup 6 0x3041ef8b7f0bb6260c9f489b1119a4914467882d0cba2c9430cc9b1119e20b446692450c311976264873928a20eb457787cf0d0a42bc30c84cb214a3c4c2084619a66248f44d245db89a213241ef81070bb6048c0e28ea68bb700942ccc739075a10743e7861927091266c5e8ad30af2146c63185db0b32125c39c83ad0f9e1a14577933b251a19749df84988bb7041c467882d1f85145e231849089a3030426885170bb60f7c9f48b548bb7176c4c1932712ed176e2ed87992de22cd22edcb9d0bb6267c99389cc8bb7146c90f8bc88a2f134406085171f8e176c745899c8bb7145c7e383bf0ec262e4684899709d2491a28bc51713aa31dc5f3854386c6553228bc517264e3424098899e8a2f2f6c4e687b72de1134626891a71691134606087bf09a22624b30893724e626c44c144d1826262e41ab88c5171d05c61ab835512c10096060802502e2597c26885170a8664dc37f8b3d0cc6282a2a1c02502e2134428b9937130a2cf45fa8a0a8a2f1344012817126661a8c33d84c9024615fc299858d0f52145c5a885db1309145e0c3876902964c2c2438cd90a251346012817101821c8c28b9937120e15e426483df166a043415e854319fa1c3c26893c902861da4299834706960b9462b982d21123b5c11e89128a2f597c48399370a2d244e1a3834b05ca60b48c181252cfe3a1a28bc57914222d0c0bd9621021a2d5c0c88cfd10561c3c896892509d2145ca6d8b71095a2e12483d20307be06ea391c02502e20304351933316fe1c8c99984c902462c9466c857f0a6616343d48187120e1da40a58909a67a4c2a483c4c902460f7c4bc82bd020e3b5c7138ef68e473f1c4bb882718dd176e3d4857f1d2a176c387992c8d4705c4c9b802482e305c45bc44cfa8a22d420b8c7231212241c0128b770a761ed40b894dd140505c60608913139e050c2bc83df13f605ecbae920b1eba1e843cf86a3099e03fc0e08170939f14542bc891f1f8e53744fe491f93f6549c597491396862e44a6e8a10920f1c8c09f89090a7600945bb89b111b22064483930b0176244c387921701fe04340b9882723d1244e3b4931f05ca0b9c985813f07aa0d2c29d84c90f2245dc42e86072306049401e8913075e436c15449139362236444c88cf105a12ac67c8ad2920f03045bf890716ed24261ef890901820094391937907ba0eb45bb89b1119a44b43da8913122a07047b8491587be0efc67a89fc92270f7c1ee8a1121ba344a484c02516ee03045bf9451120f15e47d483bf1691201e3b498c88fc71da40a1917687371d841cd47238e46201c3f1898328b224fa403c807004a1c8c3f180c113160eb439c82ed0f6a15e449f817b2e6e482c7ae94110f421e7c35182dd260a133a403c9830fc71c8c06087e3100e47b45014807820e15e448a8a088fc72e448f68a108e471f8c0608723100e241c1ef93e912f1241e7e38976900f03043f18723004a1ed4745880707be4fa42bc8b2f10270d8cc21480787be4fa45a7472393160f7c39193e916ad1f8e0129451169200943da80c10f7e3a2c4bf47bf93161c8e08383570262247c5c843e395a62e94158882d11220f8a24ac49509711bfe52f8be102f658849a68b51105633f4896870f124a13a428b8199189a12b4636467b821a041c4cc46638782588470f890487c70efc1f145ff855a52ca2eec64b0f2a537a2edc1071f3e16b69378ba489a30eec1f4888f11224914416862d2662601c2684543a6660af42d68fc70a86289a2d6cba13092285a238c17b078215220bfc4a30b5905f607f8fc28187152c2a6817f02fa11c406145adb21e1a94c2d88128b1302d47014587acce26322a7d621133d10763d4876305c616b218bc3c12b29072e15b81c281530564071992e805b1e644158835062d00960548b95015200b401280c1057a2e740e5841d141e2d042a1c3c1021a565220ecb9d27320c562c38b5483970304012802d01522e7415e85330b1a0f7c18a81cb05a2153c5aa876902860b741a48d3105b5072e5ce83150a6615e40e58a0f02f60f042a483ab16aa1da40a182dd19c60d24b0e81f903ee1cf493391852e49072e1048b9d062a0bb415e857909820f7c19383bf0ec23a141ee826507560754507817b25a650941cd88bb105632bc0c7854316de145c06882d7083a0b4caec95e510a221140e58fd68a9f0af452591f906aa2ae22a4d14b15a50c5608882bd0a660f7c8d393970f8604fc0da8cb1077651cc08b8063062a3cdc1688f4915720d545fe4315857a02ec5b7940509522e0c076854910250b5e0ea961d01e74d0418e40a9805a009406080a9172e03cc16b8a0b125a475441342d7a72e4e641dd8b512076209cc2540f38182009401680a9172e15e407982d716a2050c16e923f07760c540bd920d125a452c38782b714f65874569431581520304012802d172e15e40798a0a85af4ebc50540f38f32469c9cb8cb116a203fcb30922b309624c41aa82b114f61efc56940a9805a009405482bd125a03cc50140a9805a0094299858d018215e416b8143057a0c545a180a90a9e2244a138a808a9f4e643b480a9243e224428b83e929be324218ac2bd0ed20f7c16e923f06920eec1f48891157e2b4c1d5891305a234ac16dc513238a62ca16bc0c1004a00b415e80f314220746c248b5681e70af429993970f86) (ReplayFast.packedGroup 6 0x736264812307be06fc40594a9039a145430c9667295507364cb9621134d072e0e581cd149a0c544e18bf517910c5639c98bd075a0b74577933e839b29340e689ad2c4216644cf41cd839a64dc24c41cb87be191ca4d94930e1e072c3b485a313a1072e0e581cd0a9e26b20e6cbf528a62ea20e5c94f1d2a28ba0b8c02500de030418a8171039a072c351893f0ed226c44689291020e4fcc38793bf06f63dcc52089e500e2055a1bdc5791362233c9f98107244220b446692450a2a1b0c3cc980f0e2a06341bd83bb199e491c3ef82770ebe44421bdc3df0b2a06fc1bd836d13c10dee08384c9118a3a7c094923f0245072e4d888d1252216540e586a71286276c0838662839b0304012806f062a05c41bd8769039a14cc3c7870f0a8a0f049068edb138115164a297851176249c4718a4a839b1da40e683c11306601454e836d158507361ef81bf099229644a389e3020e07341b68e9f0e1e56f49df8a3d0a8a01c46db437b818201bc18a817106f60f0432e86ff13561eb44af46ffa75e25e232ed80528a62a741b68a9e86f7289c412928931720d5449d417182e219741bd86ff23da262a37fca65129e279c993836d14462314c788129077648fa32ec1710ed214cc3c7870f149a490c4e1437b8af22b1452d89cd06da05ec083851b269105c6526817b17fe0ef40b89714862b01bc01280c10e3e0c5432e837b0dfe1a8eb2a994b13110dee060802500de1c7c18a865d1362233c910832704121b0c2bc82ed06f519767c2856b0d461c3c32e972f283d197632e894713e2041c05693652ef10c56060802500de1c7c18a859503961a9c4fe43158182009418a871fa9261c3c63581cd13851bfe03794c48d770f04a6246a7acaa652c4d5437b8d4e1aec1bd965513110dee4d888cf2442233492285150af2253492892470f324764c0787150e3e0dec3af87df0cb2238235dc9b1119e488441688cd248a14542bc810732964fcca59818d26621f7c3ee875f0eba1aec97f8a0e8d77196468b46a787760f0491f8a0f301a403216bc3ab05ad1a8e3518947241a272a351d785116e22ec8968927294a238c52c465d901a260a2b5c3c114110c56012806f0af20c54a498f3d0e1e1d5448a92150cba490c74a8a2c862b05bc0e58a292992269a0e5c0c10d7622f20b7c3bf078228a2037c0c1004a072c0b7806e83f7191c3ca416f80fa05bc5bf831503f626c446c88990ad65de45698e790e1e485c086995307d115ae1df8b2f1ed629b20fdd3332e960cd427581fb075e2cec08690811ec63b8c81c81a502ce2c8c7448dd901aa395a275ca8b15360d845d14335877e2d3a18ac16f2666191ca4b94930eaa1c3c18a83351362485c46688d9021a491444c87e12ef21a7c566868f05861bd219ac16f26662fe49998fc717810c561df8b4f24722cba0b7c53b1c1a04fc0b741fb87be4cda0d4c0ad016a39120b7c76921e101f61d6938680df072c01284c900de01f409f81b502be15640d498d70962508c687816f293e4aa203ec13f036a057c2ac81a9284614ec6589473009e323ca4983191ef901be0e5807d00dd023e03d958e80fb13248d383d51e7101be060806f00fa023c18a89b1119a49149939661165d023e2b58b4f303a2cea03ecb9101562e72037c1cb004a03045bf806f0d4614544d888cd119e23649229221103201f45aa8025039614544d888cd248a233c91088d91132206403e862d105a21f41df813b022204fc29d859319c6023a03ed66111c61c3c0fd8111027e14ec53682b7199e0eeca0b80bb018e031400b811728f6644403e84a7168d07ee3cc8111027e14ec3238ce30f2214343aa92470fb60eec34f94171a8e500209ac3bf2f1a37e41f4406f827e14ec35189b111b2226409a806f16aa0efc09dcc2714fd01be4d888d1115a233492286c32cc213ac30a864514da2d2c5a3806f26bd04d64d888d91132233c316882d119a491443e8515022204fc29d85930d86191c67184eb16aa023e32385790ec20efc91e97790a9a1e8456f818f0756075416182d704924af416981ed03f6471419a8017026a04ec047825d1a3e218c12c44eb9362236444c88cf244220b446692450f32598447192ff0e1e1c543c887550fb619645a584a10d4e33e427546a38d462e3cba5984b169d1a8e2bc8b8f169e191c29d922730961c3c15587910ece4af4342c2b115a513461aa9324869b0b0c95e41cb804a030426881cb069a597c24b9383288664dc56986851f0a02b44c989b312b20434158806f22f91a164c989c3134a04341f1434d804a13441a681ca8bb74c844f9878a869b1324c9b812328862b4c05a986a8397009426885330b26030426481cb0bb61da40a591a707aa4c2c7c289c30d0a12cc96886450aa61e2c9e093b122d60d3440185bf0bd21b0437946859382264c4d98799021a486a2edc1cb004a176c32e89c1134a256433dc799210519762bc94930e1e270491389a48bb7072c060898a8397009426880c10bb619748d38f85020e552c3879785117e22ec3eb892711c6072c55c836315c9072e0e58a868cbb3e148d3845f15760db46358abb188a2f2403788d68bb703042ed870f1d2a5e1445d892717fe238c5fe45db81822dfc0129493020e176c32e466386da2b9232ec1cb1531176ec5c8f9f06ae0efc9488ab911265d4a268c02509a2))) (q (ReplayFast.packedGroup 6 0x1c3c39d88e3221a24a4243927309aa23ccb9144d996fa0efc3b0813f0aea14b43cc9661309619ec923991f126e1474939859d01ca063407f817314e602045b5441187be0714919861916aa18641ef81c5246616640038b7716ea1e644bc92310822233426c924532c604a4a5b84ec882316ec1dd841121b118662cc8b770c323f044c446198b3262e44bf45ff8e7e046cb4c947b2a261e322edc521246264fc082836311b22f4c9c48899321916cea8987908b471da4484408f86960b948e282db0a9e1cec886848709aa44e40b9808f1d2d1666c948b7e88c7130c2a584630b6615b2206c40d09bd0f96447918911210cbe28e8b6e820348c44689291119a491443e85210ec20efc1ab813107ca07f4199923d2dd60cbc0ae81011fb115be1dd834a8aa70d5c5a7454f8ed247322a2c363165d13667e08b2e882314448e74335820a0d8c19a840baf6248b41f384f309ce4cba1f1c1051eb50f76261979d22c10f16c948b88855b4a7c39b85810986164c0c387a9055a1f443e683af22be1a2c26c4355a6a643fa18dc40b09bd0ab63d4994c83fb0d5ca9f41f78a5a1cdc9a841cd8a3a25f20b8d15f0d2905bebf880e880df050c16e83ab02220754671806f2bfe49848c2807503ee52b4123834900ae1434030414d89fe505a003c00716f503ce0568ade8183156494c40ab81e60c7a033c2dd24c20d0cb5c806704be47142e4406f84be09742e480170ee607f2012c7430299001e012806f02e214ec0558007018205bc1e081cd120a40ec3878cfd26420ab4b2f857f0bb61d8c2bf87a906334e143e642adac422ff20e6c16f099207340e5857928862b4c6a58ba0839b05bc26481cd02762e820e6d0dd108224e4b308bc682df132450b816f039a072eb2f93c90dd615fc75987a70fa61bc47c2944303960e1c56980b52ce20cfa0e6d443021a0f8c513416f942e132409d8a272ec6292a09dcf8531f2072a060c0ab018200940378171000e04ec0b780ab078226c4466946d1362233c416817b0a2a15e4a5980d7032505be26483df19161da4a4b81cc827713241ef816f041204ec0e6c1cb05ca0704c6341cb8a7638340a1876921d504ee0b7813b0396322c2bc85151362236444c81cd15a639e43879217021a247a0e6c2ad29660fb41df8361142504ee3da82b702761aec667416f82de1da467e94970e1e278c91c89d882df05bc4ed8fc713b105be1ef949729261c3c0e0949d01fe485c50d816f14520d3c7b241cb94423f1c516413b943615ac81d400782e24e6c055853b00de00940038e0d039604ec3b4814305ba3e1467e93c906360d2209dc45f00fa15e40e6831917fa0f0486e912d111e04ea18cc53b1c1a01f41a68adf1a962d520e6c3c102f615e4264920d0e1e646c9d7878d26b202b431d875515ea10449f683ab214a24c42659538839714ec9cd81cb0ed2050c16e8f8519fa57841a491bd05b607340b941cb80fa292c2bc81cb144e4a241aa89e083973cf4a4987550e1e245490a4007804a05c4055806f0396001c1e24315822e077c18e400787be4e6c18a81430a761da416e834905b633f4387817b0af20c644d883dd242e233c07f882d000e064a18cccfd0e1e483418c43c581560304012806f02e2072c1e0817b00fa15e42a2854f0a2a26c4a5988cd119e0f14a36454f87be07046028d4b15be0eacbe44545acaa12669d78b4e863301f45c741cb83960f7c9cd83150a76050c3b482dd06920b6c67e81c10dbd073618c8d6a839715e40e689b1119e20b4466924500fa245492881cb0e1e48a450741cb80fa27f41ef9661247a438c998900d01fe072a0e6c07d07be05bc52c8a2928fe489c94483551262612c38789e3105a4884155900d0396603c07f8679031a029c13b94af13e102ae0b8806f004a0304055807d0f5215e40e6965f0afe510c05a8ad3015a29340bd8193105644b486e8bff0ed2050c9e48f850dd61bc495287d3067e0dee1c08387068d0736055807d07be07343b48cfd24921c3c526817b06f6145467e870f26ae48021bdcbdb2c6a3122055c53b099207343b4814306f602ac2c68f85279233f4c7c863b069222d416d40ab86f628440558c7729ba2f9a055c37b142202ac5ed872117b65c24482437b839a050c3b4853b27360b741a4837b1f0a4f2467e8e0d06370b6c10191bb0aa6002c008947b27fa02c418c831b0dd61bc4685437b839a050c3b482dd06924e6c508853b07be0c5416d837b17390f7628a8143247e0eec2bc94b286f7050c91f83bb172205ec2bc85152ed65eec467882d1602064c07f8006862b050c3b482dd0692044429d864719c607dc0fc81cb0f22461400b941d06321cf4130910e839b28440e68bff2c422f220e6ca110af20f7c0e68bff077a0f7418a83ab21020d5455d431582f6437441c882d032602b43d68a66839b14ec706834d2e4e07420e5c1c124b1072652c98b9145105c6012806f018215e426483df02e2072c9b581bf2f5e048c0e68769249226d40e483c129520c5438794931cf21e3456992a50c76104478b837b05fa15bc6c3437b92a617fc4cb431587822ce20e4c3df26d606fcbd781cd0ed249242648123062a1c3ca498e790f1a2b4c952863b08223c5c1bd893b039225021bdc1071d3e0d8c50b43158992048c1ef81bf062a1e944a34315820e3a7c90b83631435) (q (ReplayFast.packedGroup 6 0x43ec39b85810a5a55bc0fb89fb253e03fc3b48a4d068e0eec1b6893e85732dd450481f7253e03fc159834f18c50ace29685810e6e1da43c888712b524a7ca2f83af1b8a49b431a90da840b016c0e4800703fa2dd410282b3253e03fc15c8b5106c32c0441688cf22d90ae62ba929f01fe475a159d29f01fe0d841598b511eb62872159c9fd253e03fc7ad87a92b5200fc39b85810a5a0f9415c82b313b227ac1d794490faa1e44bce84d886c307dc508420583ee4a7c07f820503ee1aecb89929f01fe05ec1b0854121ce2fe21b0d1d7169d08165148a1b1eb6296a0fec73903fa2dd42968581253e56a49328871023a081439c83ad05ba0d8499f4205a53e0474296873924ca5124ad441fd840a07f45ba44d98d124a320fec1fd09b24a7495c897e89b31ed41dd83bd0782344a0feca27253e03fc95c81fd127d0d8639c948d0d12534431a94a0869f2b6418b4205869e2e1c50492b909b1072602d800707be07040e484eb0a8a2dd4975820506c2166492a80ff0aea0f7c881882d119e166c274819b07822e721b0c17b0a5a4bac2ba876907be0704b2a854f0286495488180ff105620b48968891119e5dacc19986111e613a40cd81990776037c1f685532ee65a8c5e583611579154e57c8b708a9f59545a1856b1315081602d8a0f00b6001c0e484eb0a8a2dd429692eb098615d43b483df0382154c0a1854f0b3a1e644fd89d706c2338410282db0add167651189e706c23dba2a7c55324aa03fc2ba854f15f21c3c65b88cf12625dac47984e7148632449f6456b8aea176a2a9c54f0e1e1a2c2b54545970e28249758b8f0b76153a275d00116e90d3e8008b868393016c0038553069e13ac2a281c907be07042ce87230cba59545ab459d8aea05ecc229899328e32b41dd8f7d1e6620dc1bf83e707d22f447b044eb8a8a07242ce84eb0d7647542d144ebb08a13ac33d4545839228245ba8a27149615d42a28a17303a28422a2d8453132651c35586af0776198a1a7c00700b6154c0e483df03820d3c2a285b30aea1c8c5a897b31f5116ce3d787650aea14ec3918b511f520af4581984309560eec46788d30fe220b4480869f16021b6c07f861524b205b43c8813d1dce2cbc17d82f11e1e3d5cc678f468a8b154c02d834f169e5d3cc24434f93fa28242ba89fb069e610c50541c98a8a2dd40e4862b0d45150e070815683932dd42a281c90a8618ac51685b3145d150e31585431f822504c0e894c8c5714b431541c98a5a0724315c76531324d44353862a8a8b1c5438f85750e462d44c21854528251c8e2ba817b21ba20e44168193225a23348b998488e3f136438aca090aea1c545a889431026284a38ac5750e2a252485a89408e2b15d41ab81fd3086041450e45b3928a62e4513455380b60f7c0e080070aa62dd429d873f02365a640b6949d0b65154e38a855309b11c5602d8a028dbf478c5ab46bb980e63645ed46a78a5a1cecc15468baff224a4939868a8ad715d44a78a23280629921b1ca5b020a0d8c2b5840a8d471a8c35d965532961a9cc6c899c8d771aec4cf98d913591aee096935b32c62ea2351d7130b3a529c45385a28a87253c5118543145d1a2e918893e89031cfc24041c9928e072452d467ba3c62d3a331c9fb15120f9c44b92730b3614745008cbb0e561cec2e4465d96aa63645a0463b8c5e283a2ffd6a3149a285c4f08a450572509c35285fe8c5f2934513981d142d18661cc9511073d17fe44a89010db6127c52245bb8e1e48345c845a397464ebc5ed459d97b2636460245999312652c096996317cd154e4bf935b169113664c1970302f604b42a991e089034c8c2ff408f9602066c41684e92029016e003808f00b5057e05a8e4c80b7001c0af805a88c7130c81e436d86c6102a0afcb750afa057c5be8b750afa130c1b685330b26118c9fe92d1096213643b4814b07aa120226cc57d25a211cc2cc870f09b225e22ccc57d0a6632cc438878c8a9761e487245258afa4ff425892d10f0e18bc215911689cb39f43c6446386da2dd42be84c30a66164c272854b08c613942cc82bd0a4916665a8981d1331152e1b68b7509ca15f426185330b26152c231c76902960f54231454b88e60db2272d1a709ca4464292d84b12f113968d38473b1722d22231c411319655bc39d910d238a0d2a1b6d92906da2e240da922e878b06d4abc436db252262c1e285993252118c635836d020a2f221b6c57d27fa12c424b92d108e61494272836d06c62ea47c28a9289cb13940ab452580d601b45588f8517ed1396948889317fe0fb47c2996488e7311409883570af601b429292c9273a5e0c41088230a9622c441694070319118ec948c6b030e64a42c98463179204141b1847318ce0af461e83ed15762ffc44890c3233111ce63382bd327a01b46224463979204142ce8c67327e04141ab857d0a660af41f68c3d1e5643a4447889109ca2aec03188b1105a118c325818d2cfa0354239459d98ce3cac2928c448b3315f439f919b2c8a0474c9193fc89db0d8c082840a89b315ec913405b800e023c02d4411830e164c2d143e5877e0f941f4408f855a2dd202dc1870b32164c00383df16ea130c2968b77082204fc26c84ed16aa1da41ea930b068e144c02d808e89db14b426c813f0aea130c0c3859316921da41ea930b0a260d2c8e2916b0a9e) (ReplayFast.packedGroup 6 0x224c8969245196e22ac9f79435299a07f2275c9670a9654240664445840a1dcc478430b87ce4fbc31e41d183a2067c393976d061606d49758a0f03362ff43ad90dd0272315427a8c4283a3067c0e884450615121606b8da0888b15f449187470e6614a4393811b24b65ed48d298528617066c0cf976d0eee0f7c18587f283a3074421ed2eb033659645a441d1833e07440da976d019e27ec0cf8727033607440da92eb09de1ddc38c843d01fe059c65b8ddf1d1a224406d90f2887b15f4b0c919b0c66207c3838aac83a31ebc2be83df09e21fca0cfc529033611140da819f090a074463d8a5d062e2f7c08d843d274e5f9221ed619087a442a18bc3c103360d947c990df1e7603fc44984e9233622acbe941d1890a067c22281b5141600b45cb419f888a06d42be819b090a074429282bd033e248c38784eb057a4fec5328a2d06b20efc8a7911b149e148cb9d8a40833f15f415e910b092e066c2728f59181a067c600973b062d149688584450a52050c2928445036a12140e88a4b0afa14fcb9d8b7f033e315229fc445036a12140e88a4b2216125c18bc17b057a066c29f83c1062e0fa441f80ff112613a4b0c919b1156100c38794f9262e0d945dd453f83362f9c62783650871149608d961902e610f622597a883a3121422281b5087a0af4292802d03a114960cd8b7f21ea289a277c35906ca284a21ec19b090a442c24b8445036a15f4294814309de248c08d870f2c3205cc2018063089614940bd802d05ba2dc430d8523262e10f441d865723de245c3bd45258afa248c387811b2c32100c2bd819b14024c5c49391d9142113be24284ef005a2dfa277c445036a12142bd819b16fe285c3cc83650e3216e221cc19b0afa14a421c44eb9eb22d52272c1b5149512160cd8445036a1ddc1ef84851692596450144d986b20d9459744858f5e06d42be85290b1a130cc2e974707ae1dc4b1581430c16632417391a302320d2c02f91850ada19bc2424489a1e625da222c44509b22e5426c898903360dc45ce87570876442c24484ad16dd13665bc82bd16fe25fc0cd87570af60dc41f68f9d1122224c91088ab301e1b14b3944898d7a3e6484f4443830e15f42c684c307aa0b7498f87730eda0812185c4c30b1a15f422181870f5e15b41ec9735061655c41c1447f8da642a2228d3531d6d11162be83df1f6606ea221c1870f5e4c2c244974688830dc430e97c12ded10fe0cd83710e321e5c082854d196e33944889434882f04e494b90dc861b4a9c3778cc0861715f4261858d0ada5cd41d1839f06160c348cd42b390e21932089c3e5112103f608980fc805b15ec0bd920d0e1e466c07f8191105600b415943e58af620b4910901b23e90db6356825f0ced0d5e2c787732fc10d3e1ec9592866f0f7c9f442cba4620d5c46a427da5ae49ea014c3270a5e054426182ed02360b7494a8173238a07c48dd82391dae3edc81b8029100107de63a8c0314ae4ebc63941c98f5e0e0c3148caa833b51143b587af030e0f649759475027e505c9d0816721920e0c655986d04fa0a0c7db90531fde411c81b96f91e3a0cb41778a828337001c5bd408f8e8a5f5202dc7411b89001e003805b011e1634299819b03922dd4261857d22164b4425884e503ee1da47bf81432792110c1a4819d222e3834378852506961114005801101620e441bf8f1d1c7d07de27287370e1e12040fb82cb0782483419b83c102f62ff455c8bc7056e477a19bc4e50e6e442c258853307be191c29f80cf1f723a4a165c1f70fb2139439b84810c7507de29983370596442c240817b03ee65945ff8b43077a477a19bd84516fd0b2e8858533142207de3d794850dca522a0e4c3df0fe62dd20cdc08f00b6066c0fb8a0303920b2c3878737069e48345ca870f241a1cdc3b48143222e14cc1b69153062e4e3407f8caf08520cda1b6c70f241a15f4b90831701fe58649d3974522621d4a1a7c4ef16fd0cde2be961902e644c42208086859707dc3b4819b011e07240a191170afa14cc8cd96450f220464438843f08290ace9228336807f466cb22803f0a660aca15cc87519650ace88593d10f15081688681770b9107f64a78105144507de047819b00b607240fe8b791e4a08140fb82bd05660c5c07f929f17f90acec928c0c83ef07dc5aa42059e4a081415e892d03a108160bd8765328e1ebc3f4910b07760af4bbb98470252445c23f8b4a83fb282c0fe9925141d07f60fe857d322e18ba0fec1f7141e53f4395870f22161d942be87af0fd2651c1dd88750a660f7c2bd81fd105a488465b87bd01fe1534b0c8193014e4b9cb6582bd1d0e1ad416894df097107f64489700805b0f04016892c8393066c047805b07be1fca047c1c9011e36c40cdc00716e9023e0e4805b000e07f41028b75253e03fc0fb82b903360accbe5808e85674a7c07f87370a5a1da43c882b31602023c41683c11122233ca1394831576192c5b842b38aea0acc5e483c108a25efc566419b94164a7c0cd83df03ee14b42c087370ed21e4443881432b5200fc26182b31d020d3c1b68651082e275c1658c8486db18540a187690bfd0d3e29687370ed21e4494f95a9007e51220cdc34f253e56a401f896721f61cdc2c0852d2ade15d40fb80ff0ed20db4580882d119e166c274973703350db6318929c869f4a7cad4803f12ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c91e98ff06661e0c3d086cd0bf2085c345412b82562df2205c19b020e0dc4205468b885e3cb22d0ce99033510f618b8976825f04bc21e8b7e89db19fc97c84f0825f0f14097812b141e1684b9084ec8c5f041c1b883e28b430f647de8d151f66168427682b10ac61a3456944eda77a00244c4412b878a13b4501819b0e2e00b4003812a89db18bc4bf43e3a42213cc988412f973a0f8c1e2802d0336001c38b8a11025714d409f81b51f1a3df49c0874c8013066c1b881070af214649b783ed09e604ac097889111264c44416862d25224d9c38d818d0bbe055c21a800887c70f145ce862f13150f160168b74862f00b418b862916e90c5e0cd8365005a0c5c5ba97332e5a4ca218bc19b06ca00b418b8757285a2dd218bc3c507c6066c276950d015a2b4c18b8b7e89db00b49998a0687c7066c1f1857926524bec45d854d124e2dfc97b93bd14950f8e0168a07005a4ef45c443c583360d94176802d000e048c5ba810d0e3a4ca445f883516fe2e94b4e83178afe510c7d98a46861b564c508402d862e0c3401692b916690c5e1f183c5062e280a1f1c6ad09da0f8c33bc2bd30922d22276c3c514050f8e33b830d005a13b49c1868b16a24bac95c83e3172d1a2e01684ed27060c3495c819b06b21a8c33bc02d09da4e0c33b44ed89da00b418692b90d4e0f8c34546a789da1a9c5a886ada5d62dfa353c19b06b213b4016830d25721a2c351d8d9104e47e2345c4ed0cef0f1450544ed805a1ea418692b90a5215f4261858d2e7e510ca698ad31d023b6405684398f52399c71787c91ce609bc5298e4087c70c5c59e43c5878a0c36186965d00590c361868b34868b2c241cf430d887215f41ef8b0503360c344bf802d07c613b41dd87570afa130c2c687a9030e15b429482bd32720d14bd683af0e1e55bc2b443e38afa3ecc5bf430d8cee04140cd85270afa10e41b2802d26360c3429484c30b1a061c7d98b7f09da0f8c1dd8b5102964f04a2f820505a655bc387887b29f119ee1d79086887319ec3458b6b03360dc421c468b861a2de233dc9770cee066c1b28439136519de186898481d7125c0754439895210e2186c02d2cba066cbba802d07be0c32331cdbd2f511696294857d035e02c44b38ff2861b14a42be85a52e7e1fcc261858d030e1ea4b2e94430ada02d45698e812e6a0c3232ec3c31e7d195e2fe86a88b33083c8c6453f8ac216621dbc53f143d00961db80248c7b173464d45b784de16da19cc277067118ee3b487fe8c6b50ac757455385e2154a318d915033510de10e843687074b540cd42298f5e0e0a00fc01f04510a2e1458e0086230c44b58462f9e5e066a2efc5792f71008601085de8c5759640cd4629aeb6066a2ffd24d033517ce01d93d08bb723740cd40078eee001a2e2c9bb033516ee098970e8b731da4cac45b38e8a64d22d1c5c53189167605093128b3315549e7456f874a587a2b5c3c93105154e10c889e8a9f50843e745458bd265d229fc77714a1148e2fc8c9889e315ec7ca44e595fa066a235c57d0a520aa4150809b2ee100b60169578882b0d644bc41fdaeb23d8a0e8c979038710fc597419f857a282a089c359175100b60e1819f023658642be89230e8e00b40cd852902260d641b78b55274e44c453f964b0829044e08981fd09e1067e01684f102260c5c5a04113805a13940e1402d89e2070c016819b036a1d5c2bd857d12461c3c90a83bb122a15f449187330e8e046c294858d0986050c16e93a7252a11148988053230900b6278819b005a070c0da811306ca27ea089c4f10f3200b40e181b503a2067c29484c30226066c3ab8799245a15ec2c6891508d62b4c0a18719272a47642918921124e24ac50092451156226425993c128321df4879869f0c2a0aac15b86f713ae51c4a5c8f8e88e70274bb8444386b22d5a0e1c1c316f90d160cd837107da2244449882d11562e94b1697ac83fb0f040cd8757246a5f341f380ff112626548cd41c387be1fcc0cf81fd12fe13c40cd852706e20d14387919b01fe59143cc857d0a5211cc98584432b165e742f9819b06e2044c56983ab05520aac16181c314e513c60e88b7e86171ec4bc84113acf602b408941fd96fa066c0e8830b0a8a07f43878719233603fc278846baeba27ea0fec1d103360c2c2a281fd08d6149c21f83452eba288a235c1d1061615140fe9737127d0c2e0cd977503360c2c38c8b34861715f418585290a9e259cbb880ff033e32dc44883ed0aa612cc72d80e5211d0c2e0cd9775033607442a780ff0e1e32dc18583bb1222135c3bb96b7297a14a40cf877d0c2a11ac985853f0aa7066c2a780ff196e2444411994103a2066c4be898b0a460d12235c19b01fe1c3c65b89110efa185444883ed05560c2c1dd88233282135c4b381870afa14a42c68b1f0efe148c2a991cb08d64accbce85f10dea15ac259845a8ad72acc2be85292262020c6c790e5032a09222a9c9a3251226da185c93111220c2a2a7c1870afa066c3bb81d1033e1634b0c919b0e4a52f4b5b85ef0f621c1c38292b30aa6153c1dd83a32e7e5cd22a7c54f07cd154e98f97588a9f066c447924527de2dfa2a2c19b06ca0dc431e802d128114fe8e584ea8a4b149c8b844f58772421a278c57b03360f9c0fe888f11221c64922882d27de06440bd8a2283fb066c1f3888f1122) (ReplayFast.packedGroup 6 0xd64a0b8aff154202ec0ea82c327ea5174b7c43378336176c46c889902260e0c46888ab0a3e0cdcb9383e1075e1a3c5ab8b430eb65c648f3870f11522e221c1c38303360ef4b9383ab16ae0d6484343bd8bb6236444c819b0c620fb41ac8aff15420eac6e043838bb62344455819b0a3e2d5c5a1979b1739044e0cd90f302260fb219bc5ff16850cce9758134862f001c5a741fd86ca0d645d1415f800e2cea09ac007172104ae1ac8b4e80df001c5bb40258f325fd2004c025001201bc2ed88cf105a15d4095400980de066c003800912da251c05682b102f60f04bc697790a82169a037c00707be0714919806f0bb6236444c800920225de44b1406f8336001c1ef81c5001225b405682b124665f0c4d3922b0a8204d2012c06f0bb6233c4168575004a04ae095975f02f624fa095c00912c503460038336804b001c1ef84c7131500260af8025033600243ab812b00de176c46c8899119e18b42ba97570a3e034418b89512cba0b740fe42d78d4a40820afc19b001204ac03785db119a4914808897931fe0d641c186cd26fd04ae03785db11b2226446888ab119e18b42ba819b0a3e00940af8009062e1ea41d78985127e04ac34783c112ee4c0cbaa82dd16ea0b5c4a84317927e17144c4415f801201bc2ed88cd127e50944bc412b833600243ab8365272a4b743bf898916ea1c3c026c3af0d1e22a2012c06f0bb6236444c819b0012001c1ef81c52466404402640098012262c01283af0f5e066c003815f062e0f5cba3869f0256498412f8983095611e4408898112a21adcba0972e81a303440cd431782be0c5cbe385da862f001c79289a682bf057c49f41fd85ae2dd20afc3af00de641412e800707be07149d1997b25760524066848309563dd2095c19b00de176c46c889901a312243619118804b001c1ef898b004a0eac2638854804b262c97580248013002406885db119a44b44c592eb2f89034600480d1075e001c1ef8197037e066c4e689c70e624bac0fe40d18336001c1ef8197037e5cc2004c009000e066c1ef80d1037e253c4a492eb0e6200b2068c98501a24ed44c540d1875e03440af898a81a3215c0cd406f800e260a026c41507cd002600383df038a5e24004402daeb23dba004c00707be07140cd8009246624fa012c007033600264bc8977130621cc4c4400782560024003802d16ea15e423883c10b421f640cb83df0f520ebc037804d1f5e0b7401295bb077a25fa012c007001200940cd967714e501360048007005a2dd40268b4880df0c5c59a404d89820f040cd817b06b20e6ca4490e730921984380804c804b04ac19983e91f5e001c0cd800907821f640cb802d07be1ea41f182dd16ea15e42058471130a034429a836f004a01ba1f4c317167a0024003812b005a510c23883c58af22dd2037c06f14f50cce003862b066500263568008877b14d40374009801219dc00340098d5a066c0048359000e0cce0cb812b07be2d44a2185ab15a6125c258881516950026356800702f604ac016819b00120eb41f18b7516a214642bc875b21ba0ef420b9849107220ec2a482d3056e18b4455877f0e1e49ac16b8aca8013001c18b862b1741001e0038a0302564ccc0168b75078a0ccc15e8008878b04ac18b83c528a225da1e2c19b082a0f1488c812b0f520ccc1f4819b005a2dd428c831712fa25dca2883ad12f240448a7911d13021854a734333883204ac0168b75078a0c5c1999451167910661e289bc86670ccc5a843e9805a2dd40cd841906e2041c1f483c50eae04ac21d806d02ae208c3eb862d1236177cb39842f0a4a133a2d3d6c7111d10661f4812b28a20f14016841916e9151e05a843d815a399a20cc19b0a32446480889bd0c3625e41ac911c87d30f1421e819b06e21d5c18b843b17850f161e283e302564e0c0168b75062e2644a218ad3056200221e2c3c507c704aca2185ba878b00b45ba812b062e066c4c9977500da041ca2185ad02ad04be2bc862f0335001e0958317000e1a14a218827078a04bc07593bd033d0f16a28819e82bf0f6454240eb857a2e5a003c12b062e066c00380eb25d6057c9cc8a230b763ebc16e92eb2732050c29a87a90b1a0f7ca21802514be01bc16889e706de187469397df207d057e09580eb25d60f1418b815f28a200244a7415f8012267a075c12b062e0f8c32e80eb07764e5c2dd89fa81d7197409585bb0cba0fa444a881702562b4c1f183c5033614643d4857f062e0f7c07591eb277a10645098547015a1c3c0af8def0f9903ae29a8a23036a1f0c05685a7017603aa32ec3e302561ea42bf8317075e19741dd939713f6284493592cb0fda62ac3b786672e81197609583af07c6066c1e2851916fe4ef4935870f13fa151e3ad835922350f8e1e2812b025e16ec016819b02465d645928eec825f0f14095819b025e19740cd812b075e041c2bc854707c519764c5938f127d16ee56980ad075a4872097c35906e204ba2a3c70f24d62dfa097c9ad271e250a095c12f0256042e2e28b7c81a3066c28c83c102f61d5cbe691e1110248b41f3810b020604dc389871b0f42223c449981f2cea22ac05e99450f0501361cd865d0bfa4b4c45587570a321dfc3c180d10e36085c02688e510b207ca199c19b020e0dc42bc83e30a321d5c1df8c6f28b604c42dd88210fae151c427893310fa)) (q (ReplayFast.packedGroup 6 0x5b6a075cb350226008c27280ff0bfe0f0431480eb0052002400383df25d62e240e092f2825707040c041138052280a075c0230bb6233c41688cd033615d4075817b0326044c1e0967501ae1132089c0230bb603ac466912d21ba044c5a880230bb6233489690dd11b222641e3819a8227044c01185db119a44b407590dd165e008c27280ff0bb6233489690dd033600241b285ff0c521b7c1dd8b4d27ae4edc26e4113804603ac2ed88cd225a437459780230bb603ac46888ab0336147c1b285ff0dbe0eecbb387af25861d543f540eb8046176c46c8899033600a427783e7122a03ac01185db11b222640cd802909de0f9c467862d13f64ca408980290046176c46c8899033e0fb2089c3bb061a281a075c19b0052008c05bc9fb141e21cc4fe40238052001c1ef81c100465ebc00383df016d008e0cd802306ca057a011c11301d60f040bd819b0eae48b41f392352f9a22042a087a10f3e223c44884e9026604dca999675105a519c2fc81930b9e008c04893d482270ccc075862b062d03ae0038029141102de0e0819b22862822014c009016e00a4037404d93ee066a014c19b02260d64026817d0336044c09a83e1027e0eeca0b80bb06b20dbc02685db11b220644679221105a15d42c98b4905ba4a541a396b900b21dcc0b78203025603ac3cc970b00522b5a09ac19b02260d641b7804d0bb6236444c94092ef205f4095cadf14fe03ac5aa41138256013415882bd02260efc09a817da8a22d2209ac19b0bb62344455851f29f21d5c3c188cf244223349229087075604d456f404d809a066c1b28b34809b013459a4135a8324bfc3889070825723542ed404d8bb6236444c819b21e60aac28f93950eae50b4095930b009a234445594f90e1e3e3c91987830c2a15d41ef82b1308604d433d8ad70a5e1604740838324f104d605d84f52e52421c09a86fd2b021bd424b8b830d3e605a09ac29b1ffe51c2026c04d033a29aa026c19b0bb62344455851f29f21c3c46c88990eae50b49ca90f30aea0674c2185632fe629dc0268a7a8257066c26c85db11b22264b3d819b0bb62344455851f29f21c3c2ba875702260efc5678b2f285a4e54c21908d16aa01345a84113a49e176a075c13f02220b741d583d52d720d0c1cc8ce32d4102de00480eb016e176c46c8819119e20b4132813f0256044c98583d5263a0b7405d972702f9044e089813f026904ae089813f02564bac09ac5db11b22264467882d033633e415884ab07da0d645a8412b8bb6236444c88cf105a066c132972721e604d45f04113800e0f7c08992eb274602ec2ed88d910322264467882d033604fc67c82b102de128425383ed09fa14e41ac927b0d662fca089c1130bb6236440c88cf105a066c2ba851f04ca04fcb9394b30776505c05d812b05ba05f6b5c816f815a05bc0c6412b8336176c46c889904ca5c9c1f683590256233c416813f015a33e40c684a701fe5d0c5fb41138256176c46c8899119e20b40cd8265027e0f7c15b972721e6044c0568cf9031a129c07f9745177904d62558cf88257066c2ed88d911320ac41f68359119e20b400383df02564bac9d180bb02fa176c46c88191132233c416819b32ee04fc0568cf9056203a42538063220a2a5a095c19b32ee2a0205bc1fd000e03ac158813504ca066c1ef818707b21ebc9d18a3b28ea02dc16780ad02560774726412bae9a411a05bc13507b207f451d87af030e51d41ef8007274603ac15882650012066c0d480b7015a07740958e4483bb1c2c04b934f048d02de1ec87af147609943f584fd07be001c9d1813f19c602dc0cd812b07b21ebc3f5876b04ca122cc3686e324b6077466041a99476001c0cd974d04ca0f7c16482b1035107f609a80eb25d6001c15883df066e066c0fe8265059e411a19bc26507be0ade3d781870f460f641dc986d073d067615b863081d71ab4037800901d60ef40ce81870f5e0f64a3a8b490bb6236444c88d11156066c28f875b06b213443c1973307da29ec30a8adb05560f8a0cec19d0f5e0f640c3947527420cdc2ed88d91132066c5a883c7857a43cc5d043378bb6236444c88d11156233c316819b0a3e1d6c1ac971909a25ccc3c183ed0e1e29ec59e861505564ca4124980116ea1604be8419d833a001c1ef944509fa122c34f93a30176061c3d783d928ea04fc2ed88d31202236440c889903360fa45a882bd09565cccc8886db01fe046c3bc921716e9067600383df288a13f49d180bb0bb6236440c813f066e2d4415e84ab033a64421dec3d9077a1e8c9eb8a85075e1acca228cab0a9659aa1dec3bd0222061c3d783d928ea065c1f48acf098a0eac12e83c705560adc536959d20c90f1e17685db11b222640cd85750a3e52cc31883ed078e29b444582c303aa211c3fd8fe90b5e3eb21f4c5db11b2226446888ab0336147c3ad835909a21e0c1f68615055629cc56983e383aa09221dec5db11a222ac4679221033615d428f8197066e2d5459792f706ca17fc96187190f3a1e6c1e387590efa1eec44585cd11bd0cde0cd8b3510e62df2075c00900de0cdc2ed88d91132066c075844307d90e0e0b3824e866f0e0c19b83ad0bb6234445588cf105a066c28f813f077a0aacb93996503aa2d5c9fa9719014e1c3c674818c877b0eb42ed88d9103222640cd85750a3e52cc31883ed0776) (q (ReplayFast.packedGroup 6 0x15f415c422f800e306a041c17b000e020c60f40eb80de034400481a9000e03ac61688e3125220cc0bd822e81d705ec003857d01d63082117d34d16e903ae2bd80eb0e320eec471815f125203fc92941d1800e2fa2037c0d1000e01bc5b341138e4249049a6408388ea1a94a6d946f09e622cc49a943a80df05ec00397a0806f01bc01b811301062cec03780370226020c504806f006e044c0418ad302a20ed408081d12fee0f3c1da908707f20d9c1b582c1158107461da815102fa0ed40828151035a07440918ee283a316041da81050796061c77b85b3250d06b61b5926281072b4c1da8083033a14a4c9589fa833b054409b408395a60ed40a881050106054456983b502020674294992b141906761da836b210d044e095806f006e044c085403f8ed21cdc01f416f82a2001c0dd9203146a071c3f98a328227001c568819d075e00a40a8816f0246054408280831dc60dac089416f82a2001c5688529029615fc2c687a9030e517c1ea816f261506760828151075e020c843818182a20dac4cd4083808225aa01bc06f0046020c01b8b3a828b44341a2403780de008c0418b8f030201bc0118083141200dc569412f87ea3dba01bcb910f325bc45ba852d098604140a883a70796618c0a2814b0ed248cc985819b06960d1c172812f006e5a8c27586bd0976067201bc59305b6016428981871d2e459425f80c5002e075c0ce8d8f006e605433482a8833b3bbc7798ecd0d9e2e2a0a2c3a703a204141e587992de22dd41fb814506a22fe20a2c1870b2605447718ab3035a097c0ce822f1b7a363c0a280f90a964bc42b496a3289a1d9c959422fa07237648d980e1050a395a0ced5b9033a37620e8c2c1210e07261b38351153506760358a78830301bc0118083171e06045c6408383a207240418a16826f04dc5ba408383a2072452581d10392020c52640cb874e5502041c9ef0f325bc45ba857d020a14cc0a8819d2e760e9c77b896715665dc40658e671d22035406b8de320a200c41608082833b04140a883a7033a01b403589df0582421c1fc8351079227f20fec0d51ccd07260a881b7245e07220e9cb3d0d4a2cda0e8c1d1142e074450781d1030229220e8c1b702a2070c0e4cea316e9071e3ab8fea838706dcabc41a9800e2d9a0cfc51b243d067677b8dbd1bc5066e3b682e7263d060638c8105196e2444411943682fb61340804179800e2d8a0b7c487073e0e7488b825f2ade1dcc9a3406f80de2b4a0afc52f028618cc93c876d0e0e0d1a097c2c11ada0b6a095c0071661044e0038b6480df044c037898325422822089c06f0217001c5b040eb8e3203aa080c1d316e903ae2bd92da81a3001c5b4406f80460e9c037893f03723df2037c1b71ef900a600389fe8047001c5ad400992f6001e0cd8009000e04b403785db11a24a448e4837111b222641f6817b0aea233c41680e10325001e0cd8007001205441ef8023037e5dfa011c029004601ba026c773135d008e01185db11b22264004819b06e259ea011c1870bb6234494888ab004600240cd804d07b21ebc51d9475159e1c34a0582cb00c61854155822f049a299a026c5db11b2226446888ab119e48842ba82ed004600240cd837115c21d5c0809673159e514456f83ed301e01343698ada805b35d45ba4029833600240a8810b0052034400383df037e4bac01640d1a5d6061c1ec80d10f5e51d400485db11b2226446892911156066c1b883ed02260aaccbb8a6b165e1d6c098968481a31ebc2ed88d911322344948819b0aea00241b885ff020a255c0af90f3077638dc58e817900c6185411792eb055651d41268a6c8053042c5018009005203440758b2e8227008c5664029830e176c46c8899119e21dc41688d1033615d4004837115e65a442ff810521e604a45ba83bb1c6e2c740c681b100c6044c1558009020a061c2c9802303360dc401487a91aea540c1d182d30606071cb7c96068217042c975810b000e04bc0958a08825f00240cd8007025d04ae3d783d9030e51d40958591004600240cd852706e2001c1a78d7515b207241f682d311264a440b788b9167505be004819b06e20fb444888771126001c5d18b51020a4f642208b1d0606018c54d8615038e092a085c009000e042c1b18a1a8217044c085415f8bb6233c4168575255a002209bc123026b041c77b412f96ea04bc38e8b3a8047001c1ef819b00120dc40a88023037e3dba011c113004503460a880d08227001c1ef800902a24fa2026c19b00120dc42ed88d911320fb415588d11156233c91088cd248a1d5c02686152ce5008e004802303360dc433d410b8012001c5c88335167502de0ec8cf28047008c004819b07565fb2011c1350216044c00485db11a24a440cd940b00c6149c45580230c2a22e4466912d21ba1ebc46c889906e263c41f680b707760aac972818714d651d41264135800e2d3c0858009000e18ac0a883df098e2822095c009000e2cec21f8b8e82272d540e18008821700240cd8371210e0eac014c00902a200a407581d116a903ae2ed88d1252200240cd85271f8222e45a14029800e002459d843f020a31dc7ad8c0480471d6c1ac8782801303ac00483ad0052001c09a400981d6002401185db119a44b408990dd033600a400383df02164c740958b548217044c0858b7e826b0f7c84241338756) (ReplayFast.packedGroup 6 0xfc09780f302fd04be097814682ff2c34014414784ca3bb48238967028e3f3c7df90cd05ca098c59440f384ca04140a8817f16ea048c0d6874d1e0e1c8407941ad879214cc3b4954b0f2618ec4018aad1afa0d0a079c26501e616220bfc2650b1a04140a884c30afa14a4228817f2af2442c1fa81ad12ce46e40dd87690f2618ec0e386eb0d2a49dc3368389199a0bbc6c841c784ca0cfc6b481c3870e568a0ddc26512ce46e418b41ad9d722ab476b818d84ce0e1c7634181af3a05c20bfc26508a204140a895791dda3f3c1fa8147208d00fe02083a9007d05be6c293cb0f19051e132827302dd00fe0c08037005201040a3810502fe0d440e48c07180a1e6460a80ad16a20634a498835007d060601480370082051c0d6817f806e0994014810502a202b4776816fa4fa39720a3c151028e0ae40b78b75024605fca74810507ea067c7768ed706ce0d445168a9f24860ad4387949316a105fe0db94e882df051c15c8265016a02b4199414782fe051c5ba83a90a36054409181050e9a04240b788c314c20a6c604414787520994228817f02a255c40c0836b06a2051c6048a2b036a1c3c66541818afa14a413284510b523f3c1fa904704e6360a0bfc10502a206dc0e18f2282df051c5788c7c808300a401b8181021609941dc87a9020a05442bf816f240601040918cd9037614cc0a5841082df08bc13283b9020a0544003817f037605bc1b58a35015a05ec096818d105620bc896929129b63c246148c83182d05be0bf8265077205440b787f316ea02b46d1417f84ca0ee42bf87a9020a0544003930b07aa052c05d81c706ce0dac0cd8aa7009a02b40c6882f106222ec40b82ad16ea177cbc284030e1e05fc18c8c3482ff02b400382b5321e05fc07484a91852018c22c8c16855b061c3d4857f0b1a09942618451016a35d415687410b92119421c41c7a61602ec082800705a62dd40e380ad031a20bc94888bb02ae177c031806d0806305c22c9383185205fc61a42d3830e1ea41ea814b0afe1634082815104ca130c294945f1aea0ab43878741088a0b4c1828879056f20cc7e142ad8a52061c1ea956f2a060e8a117c2650772001c61c836b000e15fc2c6810502a202b46b7818d2a1a28e44178c2f07aa061c0a588ab2522130c294945f286e055c387806d2ade306498d8444830300dc014810b04ca0ee408281510302480c0dd82ad024608ba0c0c18104ca02d40568e5c83c753c40e5c35503c503462e0996c805300a40e5803701a202b401b40d184ca0c32014c037056e0c0c0e5802901a200dc19a80ad066e5cf40bd8193105650945c781b50e1e33f45fc43378052072c18183350052034401b8b8f1782474c62f433583662822181c0291305072e0858029806e00a403781ca8573569c0be41cb8572264c0e58265016a02b4733833316ea048c086830286673294299858d04ca15f4228922f1c5e0fd472e82ef1c9a39546b483892f3a45d20e5c9770396099405a8317815a099422895791cce38bc1fa8e5d1c9a0bf46b485451ced0c3605a83a91ccd0c0e132822f815a16220e8c9bd0cfe27020e5cb750e9a048c0868f070e4227144e94113836e2512014c0d1006e00a40bd830d045e0c5c1e28113015a064c41594250606072c0e84317b24a044a117c30d045e0c0e13280ad016a05e415a9146845f0c0c0038b75175605ec003822e8607099422880b5015a0c0a0dad24109e100a601b8007005200241869203036a28c2186c2650772020e1328546805300dc004830d0052020c00381b5142a28d46b88a32861b00a41328007077230b43a68f7b000e06d450a8a35146e595c5194029aaf206d401443038a521ea489484c30afe16349c1973f087232ca068c037172203444e182b983720ade132819d815a56320bec3a902f901be13283a90a8d00de5698037166900fe49598ba806f00dc037803f16fe2ddc15c82b7074e067215bc3a70a5215f42c6810502a2065c15b8b7c8597399c0d48de2857305440bd819f11fa2dd441a857d0a5224ac471870f2ade0e9c83982f3210d0ade77587a91dee1a2409d89671566358c7338de3019206a606a8e90828f0dac1a88c0a807f00dc03780d1056e042c0038b31057200fc0a38151032e4dac0d44147800e067c5af403f8572001c01f8b6702a20ae42be853302f6229c47e83bb106a24ac0a388e28573001c598800705722dd49b68b64857305440cb87f2828f1c3c583956f028e632a15bc03700de001c06882b7175e2fb4082829a856f054400382b705720b2c07f8105020e2ed494f8bac8597065c003829b26d62fc215cc17b000e4a2c5cf8cf5114d0ade00382b705722ed45d98b9f06be19ea15cc007020a060414d8bef0a4e33d43fe42b782f6001c9458b9f10122fba158c17b31da2d3a037c06f16ed0a6e0bd829b284a20ac998406f80de008cad3897e85370f0c873422fa5f62d9209dc4c308e5044e90181970375020e29a937c80df00dc037808312fd03ae0708e6681072b4c0dc925e80df04ac03780d101d600240d481430ed214cc0bd857b0106492467e870f11c624a4419819101fe05ccbd4813a8107020c0bd800702262d7a041c7690286445c2be84c30af61634299817b010608bcb51967908520a6c387873b0e56238c88685c912521194419856d0322461407f97488537)))) (q (q (ReplayFast.packedGroup 6 0x5b8421f865525b2429c856844f203e1b1c47d90a484b3095c73390ab31d23fdc10c8de304b20cde19b90a884b31b0c0038ff70de21b9c2f39603214e42b496c8265058a17f432c901f012609645b088650942625223ad6432c0617c43c6446d896e1bca12bc46d04ae09fc16643e7800e30c212bc46d014e0aac8558ff7203e197c16682911faa094c12b80bb07ce29e42ba8c2332250f9e1078bce84af3fdc851829104ca3a4412b885f0ff663a41f3874888db11b4239c27f016911b62368471852202d2236c023058a42ac80f8fd504de206a233c05d1fa111662548a18889b197cc4440d99bc2366406c8d9e889745acb3f85bd03cd111610081ff0b7a002c0f34089806607c402980891c19110e2fd85d30c4a559cae7416b82d6059428944418e56473221fc5e722dd10eebf982af14dd10e63a8878c886b164ccab4433a7e206c2217d2eb227d10a6124860d2d110106020824e883300ccb084417a8f211248854415882a366406b8d9e882b036c0708dea8823021c045853b2241102e8ae97a687d31764ae89982830b57cc7fb823f0dd2061474883e9203e0fb632f827123010fa613d82cc830b1ba424192e730ca0b441e9818487cf0cb484343e58dd24b9c0e398650c1251121f0c1f52149015eaeb884322d201247be805721460cb40f743d98ce60f5212dc25b10a20864afa43d584fe54a212ac85d1d22468442f884704aa660a1e3c70b1d210f1614291c68783013c043430588aa0c12109c213210d0efe32f8aeb31110ef60d296f2876f1834339820725d61ae20e7c1cf21450dbe029823d06dd0eb630686730906065497586c0870703647484371a8f246449a94345852e02d219bc21b210d0cd6224881e863308c484342198432421a182c6e506090a6e02c8c9681670a6c05941c9816a0a447ea827f203e09942ca8de30392429c1a299831086216c18c98a11d210c6605a826505223f54cc1884d1192210c42d91690bb209fc80f958b30ea42948568335310e12fc7fb842d10ba0cdc85441f38162025c06d8e90839f0e4483940018ba617ec59688e711d245a442281f30002073a001d5ed0006073a156c0db1bc50a6e18682ad215102ce0179115203e09bc2ec865f061a42a4059842d0896429418c88ef215a2134464833681670c34854802f222a407c25f86e9215a17e4059966f010e3a4402991811fed02ce0179115203e08e41618ff70166460414d430d8de239ea023c209005e46d480f804704cf42a4117c22d210d011e32f845506de12fc25b966f00a61b0c372846d1d223fdc856979f1196195a015d051005e42acae590a50bae46d480f90f9045e10b422a802b21523a44369979f008e217c7fb88eb0c4e17dc0f8422f805e46d480f9051215612fc25b846d061a3a44133979f21521bd442f86b10ff607c411742678d86090c1b786e500a6099c856436f805e35221b1c5bd040500ae85590a90b9a41443698039012e02cc142901f0cbe0d647fb989f215a1bd4af585f90976239c236802a86b317ec31388c931110d3eac184be868b3f5412a8de2866f1b14af443358d861bc437490a9215a10d4af441c99faa378c19a90a504aa00ec2ec8de33306213440284ab222a072434043359faa378c21982551c0903968288e6701ca429a199c5ed0526590a18cd8752be63a447fb82113206210c477421f843e421a18bc0d71d210c36019804f2b02090c04343058c02090c9d441c98cbe407a048c0930122072480f42d38b2a12fc169430381c2378a169c0e3214d0ae60718e66855b089c8434255844a421a129c2d107e663a468d4021a14a00848534095a156407c32f820904ca091411f823921520a9c7fb95890bf646047484005a2d2216c04a825304aa3a4400285b50cca07cc856918f1fed0a6e04b8e9084cf3fdc32c8466845f09447fb41c9abaa3a420e3c483222506ee06f80db214e378c04084be835b0b0c05a417180d605c20c6d5f10c4505feae28c5082e301b4557416f91de3f520a3c26d1ccd04be25f90a6807f318401f8b0e823f34946b982671aed03ce2bd97648107047c96796c2806f00a40418036808300bca30403f8cfe3172014c03f00520ea40954029806e0104014803f167609941dc8b75020e15e428d812f101e051caa5870f248603ca0a3cb75020e15e428d815102461d3478383b702f604b40c88ea7105620bc1fa912d2522051c76b412f84ca0ee45ba81070af2146c0a88123025e53dc75383f5142e3b5c0bd8191105620bc8969291028f4fe406d8158825f06dc75340f394422c845114041806e00fc0148041167609941dc880f142e04b45e4910b178e02b40bd879922f20f9441c94db178612c45df4041806e00fc59d8265077255e40db8a1717922f1c9d78ba0807f01041d48037007e010401480f3025e2dd40cf8b8e825f130c01b8029008200fc0798265079204140a8812f06ce051c3b4852d0f1e1e4c31d870f02fe06b47bf816f07ea090411d8ea719ce0d0c93e84d507120e1c0b88c8682df09940c6927d02de1a640e341ad9586278c562817b2431063629687690f1e099476b818d0c6a35fc7bf8e030d324f6a0c6caad031a3ae20bfc52d0ed21e3c395863b0f26130c1e482650b2648cc0a5818707ea0d2c9aa8d7d0b9202d40568e03038e13548af4147806e00a40a881050082) (q (ReplayFast.packedGroup 6 0x3a448b49135215a650c8ca832b039d00ae2ec826f0056015c74840499fee42ac0008209009242a42fd809520a21b4c0808e6704ee035c7489087000e3df4078915b2145040602490a9012a3fdc000820902024d8485590510da617342fd901f21f20efa080c049012a092400040e3a1564144369800721f2040204ad0ab009242a47fb85fb000e000410480951cce038c11f8fd5210e09e4c668ad110860b0c1539169035a1b1436890ad214e32a48978e90835b6334426880504f2173422183e70ef2574c341865b23f9038e04a8e671fee012485485fb215600041048de301c606b436186c50da242b485381bb203e0fb474892e7320a61920ddc6c304f60b3a0d6c007035a407c13d80ad15a106b6003827115a20b0c0bc40e3812a399c02490a9000e3fdc855800104123f5413c98cd15a2213415388051192035421b8e91214e0f9431e90ac812b012400390ab0002038c11f802f222a3f5480f826f012a2b42071c4711bc642a47fb82091faa038c36286d1215a429c1ec9875203e00ac74840e3835a05e2024d0ab01c6414410986d5214e1b2485680010092192c32381bb0486378c1288b0b1d21094606d905084270004024864702f1012600390ab0002038c82880491cce09dc56882a903df090c181404981c64144855800100921b0c36486d5215a429c0dd824306ee378a0ddc60120a2001c85580011faa09d456882a1038e3a447be81bb038901260038ff70426090c6f190870092094461a936120a2001c10490f915a20afc0ea886b17621fec1a981ee84a3090c6f1820926c2414400390ab21f20d3c12b4213a1563fdc82881e51d22001c1048fd504ea2b441508bcf01cb09d4003834f215a039c85386e501c9079610481e51faa090c15641e5800e09d42ec82bf10d6211caeb88ef1bc6544c85240e39fee001c8558001041209041228fd51bc6421c0f28e6704f26334568884305860a9c8b480d51d22038c85380e5215a465485180f11ef907960f286c30426407c13f82ce842700047fb8213215609047ea85d9210e09146f1820904de015a109c2411faa09146f190ab04123a440158473203d00ae137802a83cb000412290ab035a07241f341a397ae0d7c4cb415585224d3a072c601038d00aec818843330500860108e6101aa3a3a010c0e301ba37aa000c02121563fdc82881a303ca42a410b8155000200cc1098a670056399c15280e501ae3a4465483c1215a10b4291402ba0a242a410b8a67034642ac3698155000217340158285214e407c18b865f085a0d62109c0211fee068c0f290a902aa414485580010066099487c827703ce2c5c7334001a0a2085c85586d3000e3f5413a8a670552000415f842d10d659bc3fd82511d2105568288217000e17ec6f18213060a03ac10b8a67009242ac36985cd0bf600e41428155203e1f3c857865f31122b24bf39900860b4144855826521f209dc12cce67162e328a109d0ab20a21b4c12c41e580423fdc0d190512156084c1bc8de303ca29ec36a86c9214e0c1485641e586f2378c85590510432084c5338fd505520df4853845503c90df610c8317085a113c70290a486f3068c82890ab01ce429c003821904260d3c856837781b6550c748434f8d92102a18bd66f01be3a420d1c6c320a242ac0d190a90dfa1bd410b834f06ee00ac733827714ce0a94654831686ef414410b90ab000e3f5413a8a67054232a47488375a2ba09421a7c6c3034642a42fd9051042e09646f180eb20a242a410b90ab0b9a17ec37e86c3069e10b431393611192407c87c844c869f414406d834f1d210556c838c9d1dee421c83987f502aa0cac2a9837484b3378c85585cd20a23f5413a801f14ce213415480db11923a44313958b30f9068e82890ab000e068c12c8de306ee1b9485380df1d2242ac828821914ce0c3420083f90b3a0ef41524377a156414410c8a670d86001c37c90ad08aa629c74883c12cde00cc154425984321b0c2058257a15a1b94129c0e7214d0866132827704ea399c68e8fd48347084c828418580665a9a080d15d113502be3c38789088e1042049c265015d008612c80210432095c7338ff721560aac0808e170126378c019830d1a3645ec1f99087065a29b471c8c9d0685040612c80210eee086400382571cce3fdc8558d6b1faa09e4c668a67108621241539169110e0b441298d1b2146421c8ca832d215a0df41bb87490ce6054417682fd05f60bbc0808e91037a651c8578ef720e614b40d186b90d7a0d5c18940218432095c12c80211cce3fdc8558e1704ca09ec80f865f0126378c21f8033215217ec8c08e91009e021c2168523215a061485386d114f5024e13d901f01260994155804905a2346c8bd9087065a34448a881ee80433fdc10c82571cce42ac7ea827914ce0a9cc66884322d2212c45282590042378c12990a3210e465419690ad0e923a4465490a7066f308c55a402194ce3f542ec8ff70092094c8519087232a0cb4856859908c21d242fb90a91d22193c0e385e50041096612b82191cce0964186c00714dd09661628e168433095c7fb833704b263a48558e670432378c0198777000e0aac84384750436099413d90a9203e5904186809305da429c7be82d122f60cb4688885f110a0de40a893d307050cde12c82571cce3fdc85582191bc663a419b843f8bce) (ReplayFast.packedGroup 6 0x3f5410f90508167115404540498c1a463c74891bb055900ae37a86f9314a0dbc010c2ad1d2100167ea800300020014015860d00420b04163842f23850086855800300560f6473380010c1a08e46f18021238603640d4402b800208ec85490ab215a1964362802b00920b04059402b800208ec85490ab215a1b1411c8de30412000c0038021186211cc73382792ad210b41694021800e0b0c05a804b15a100160008003000a57cc8c783d9059500167ea90ab215a0014010802b21521b1453d82c514ce02ce05a804a8057000400190ab1ada35ac42e87e52c163a446f1802b01e216fc1ea81fc80570b140158a67009709e47334005800e00845374003a15635b46b5800100061b0c002804b20a21b4c854805d846e0172025c00500061b0c80f90ab1ada35ac0008233009642b430695f3231e378c02e82031d2242a4059831914ce0a440fe404b84661b0c6b68d6b0d8a0174854400580061b0c80f8007215600047ea826f000a414415086d50da61b2456890a7215242b4025823d07f2378c1288e91235a0f44c32404b843e299a002c0030d8642ac0008005047608e48548de30d8a1b4485690a700960b0405a8e6701aa3a44241987680973f5400080050472407c855826f000e2b4415381c916c1001680f90ab1faa09bc000802114ce0a9c00281c721590016001901f2156001400040219faa012c000400584de1b1436390a9214e0dbc12a8de2800700040108005000608cc11a8047a0a2378c20083f904a23a440dd80ea8007001410480212156407c32f800700023f5413785d90092414400190ad008e093c02983f907924f72023d01f041242ac137865f047a011a001c2bf10d6219c423885b0005015e11e86e504a6378a024c2090472011e1f48de2800b012480f905121f2001c02390a900ae0afc002886680af08bc82840478002015c0238d6d1ad60172023c04921f2414402b901f000e42ac00080e3054a011c15286f50df2181c1b78de322d6094474840e3a15644ec85288fb243902ce13282711cfe399a024c0012156407c0108057009229ec6b68d6b210e017485482311bc6359407291ba80bb179c078960a8093197c162913b29b2038c02490a52152378c73398510bae09c44504057a156407c0008fd504de015c82882a114ce08841118de31c3642a202bc021203e3f54855826f0002015c0258a7a80af0b14533804ba10e089411380568043001c0008021009608cc11b823520a243e46f18ad104a20a94748805d313e094a02ec6f502f1012e01090ab203e001c0008fd504de2b4415382a104720b0c0e48c308043407c00390ab000202cc010905121f22b44152804b008f463c748979f10b6219c15f80db01be378c02390a6809702cc010800721f22b441529087000e4144000804b154a08b41158057a15257f46f1404b8072414400086f50df20dbc0f98de2804302cc00080210c1a57cc8c7820304023a4402f805d210e378c0038d6d1ad6073c55280570095073e6f186e90113037485340218166407c003802116c5012e11890a88043421c85690ab0cbe00040e78e6704e2012c3bb80891bc6008485485cd0bf208c4a0d86248043217437880208097001c8438d6d1ad600040ee90a90de6012c6f1823114dd077685680070c0e217437885e70ca63a44853849308de2d720e7c291059102ce855901f000e00047ea826f15a20a9c05981c78c1a49c410140b3800e407c8558fd504de2b4415082a7210e0b4400390ab000249c4afd90a90de6089c05981c9154506ee02c81a52db106b61e4913e82df0694bbe4155846e1154019968e81b34bac0ca402180420362080ceb1294503c630395fb00be119a072c03300a61064c4b808681c708ccb2185bd2375012e02984190066012c04340578bce3f42025d1bb1aca050c22991c480930554651801106c500ae11d8e7f2bf50006000820921563fdc00380490056414402580571cce09dc07190a90da60dd4748859d0605038e8288e670412035c74881ef215641447338277000e3f5415498cd226a211485688690d920afa02bcff700ae4d8412440578136414485580570d861b2436a90ad214e18040e38e9120a2036ca9b8de2812b09941314057a0a208240f28e9126c23f54072859d1bc5012e0159051000e42ac0008209203e43e432f804b1cce57242db885b1faa03844338de3057e090c23f404b805643e482880071fee42ac0008209009642a436980e306ea378cac48e90809700ac02582a11fee414487c8049000e42ac00082090486378c1fc8251069e0f2c74890ad25ce094a025c02b21f241440038ff721560004104804b21521b4c0718375078e378a025c02b21f241447fb90ab0002012c36a90a70be6429402b81dd1d21015e87c901f04120944c818de31086090c0b7404b800e082415f81e510d63a44423870b012e378ccc1934f1fa900ae0248ff721560004160802b2152015c80f80b51cce025436286d1215a429c1f28e9100963f5411f80d51bc5012e02585fb0412556cc664095858202d473382c7015a2b6a02bcff70bf60b04163820900ae1b1436890ad214e421c05a8e6704e20fb4748986525ce0f6c1e990a3065a2b3a02bc2c1058e2b6c138921c8057012400082c11fee42ac1048241048a3f546f190870bb200ac80f80b51cce09e4c6680d51086))) (q (ReplayFast.packedGroup 6 0x11402a8023240e1dacb4f83cd037260e4a1785590aae593ca4e8d9d21926082022c055004601142c680d30986442cabc85290afa0fd41f881c70f5e426409d87eb0fda14343b587251566035c256848308f65bf42808f9b12b615b41d3838d1e51035e4b384c3097219c42b680f72ada363c8838d2f0e95034e02a802325022dd40e387af2132034c0dd8bc518d222744df404580aa05440228023250206540d680d72c9e06e45ba9423039228340bd8bc518d258bc62041c981ae008cb278b75008a07240bd92fb166907260118055250205441d389ee81af06b402a80450f5e008c84c8151032a035c0e441ad804601542998765328e06b4c4c41c980462dd40e48055008a1ebc84c8151032a4a040dd81cf12fd06ee50b89450376292a0e4c77700aa01143d78023213205440ca928101a62dd406bd5790a5215f4393866307ea0fc468a85bd0b8221c44ad824f04020e9c18440d38a32034c0ee899311462702069c777142e035c4a2404582a2034c0a880070089054602a8023241207245bd8023075201540e38023240e5a7c281815112fe593c5ba817b015a386459a41518d561ebc132858d02a207745ba910b0afa114439385a50dd21b84663833e83bb05ec9b692e9178d072602a81c90045035e0a884c90e9a035a0e7d2430e1e53f45bd41c9a502280a0e3c3a5004506ee4b28a26835b0fc49ff86e50f2506561da8ad283030fd47c5417fa7ba09320b7c4851b350426753997d1f19015602a802281e3165401b40858ed2050c1a440558b2a0e940144051810a014402a911681cf511c21940dd875e2b4a048d6e70121035e091810881a70ec45694091933a0d4c4d54089931e266a023c4c3030100863ad93b8803f15dcb85401d804600066f18001003a008400f86ef058e0b14853804714ce335caea80d3203e3f54136921c808f0084000801f0dda42a418c8de2803f008400e8de30002022406b901f008e463c42e80d3215a42a47ea8665059a099414b801f1cce210c0488ae881af0a048a096248113008400e8de300020b0411d823321523f5402395d5203e022485680b50cca399c04880ad1a9e007a044c001032a05bc0bf9836808f039c010c047003b378c0008ff7003a008437186ef058e1bb485690a7215203740d64021803a1b0c7fb8de3000e414410a8021215a102c13280e1243900866f1801d20a200043708252803b3fdc6f18001003a008406b90a901e242b404481ad9d22575480f81ad068a399a0d6c21d0002024464083951faa099489d83e081e3378c0739875214e087419b40d7804200746f18ff70002035caea901f01e242b433281ad1cce024412d41ad868a00020d3c293059903c600085e1236238840d38b1881cf378c0448e9081af3a440108de3011300041a281fc804300747fb8de3000e0004828821501ae42b4bd380e710a2216485388451192022485486cd081600842e585eb30fa57aa044d051042a0222010c265016a008400040d781e2378c828954304a501261328c8c8043370c06b8c5a803b3fdc6f180010412007402495d50582407c01090ad016a399c04880ad0729008600e804900020b04010986525ce120cc4297690fcd01266f190510092094a0d4c26528c5012600e8ff71bc6093482882090002012485697a710a22114044c001097e112485280e11cce0a3405a901f053a36b47ea40498cce120ca2b401d9bc63a4400e80888043429c6f180b50571007607882c1000200740248698803b03c4160802100020b0400e85ed0495008600085e10042178400e40f19d2209446f140d3846645ac2e185ed05261a6c11982932b2e11148b5860f0bda079c069803d001a44ec42e805901e23234377844b019a116c441814b2506553c29e856105b505fe333860d0d720f440ca416f8cce46a20aac5bd0b861a6a078d4d926ea2072075c66d050e17b478840e5ab8e3172071c32d12f1036661d817e817319b405c40d7850e03563368f1081731ea466340578c8e191404340539bf6397c2658e648093481401085550ace02e2015c7290a9d008634b866b240900162f49144800765e470840018002000c002914d20a2008411a8de300560f14075402b800a00040108003229a414411a8de30056100402983f8805700140008021046e42a48558003229a1bd482886d302f100860008003000a453401580212a8232b2010c001000a000c8a69051215642b4364802114f600040018005229a41440248e91314a099a024c0050006000402482851cce453406b90508093453482896e31d22035c12c4021a29a414437a86f9314a0554010402ba29a4144015860d231e07c41e28414805745348288007215642b43648b632156453482880070dea629410c8e9115a20a1406b8e66800b000c00080050056012406a860d00ae5a4c8e1405780ae0aa40d6951a81ab00ac1048fd52156001482890ad0d9209d42ec8007057e21a446d988c80a7036c0b78e90809300ac7ea90ab000a414413a8003000e000456882a90092183402b91c3076e0364029802080af414402b86fd075a3a44a9e82ac8093001400390ab20a242b43648b632156001482890ad0d9200ac1048fd504ea001c00086f5047a378c47b998280573f54855800520a209d400080d514ce0aa40159051009242b43648a7a80574144024802a81ab) (q (ReplayFast.packedGroup 6 0x2a7a071c3cb111207fc05a80ad1cba39a40718e3082bb01b41e5815d2a622dea0aec0e716f903b672e90091bbd03a67388e5d0ef239da073c06d01ce0f2c07640e783b601b411d82c52462233c31680e725da2dd446892910796096c2ba80e929d6502c0ad870f246e03fc0dd80d703ce0c6a074c2c501d248c2073c1db038e039c53981310b2a48c446892910a420d6c0ae80630001039e12d8b5303b616540e380e700d903a6468929114da2b3c0359345025203a20edc06d079608ec163825b03fe071c1628fc503b625e44a8835d210d076e4c5859503b607cc28a851d16ea261c39f878d0c8a26ca0f9c1c72aaa03bc84341db838e0b1416389a912aa000423a98e8803f233c910801e8293076c18d40e991b22064467882d015a0954157944b01d103b6163988081cf09443c6864506f1023ec8282c130d901b6047806d030e0c7c5a880e7130a061c18f8b51026214843d783d324120e5c91888d125220e0cc6e814900c6056407f81f281cf261491888d1252223b453d408f80da0f4c1cb839506ee039c51d808f058203b2047c4ab0aea023a076c0ed1311060ea0a91b281db2e641698b54811f023c95188d1252208c40c1408f811e26aa073c377072a01b41e98397038e03b40c384c50f5e32ac51d814904be0974c6e82e329ea039c0f9c4c504be071c65582e329ea075418d82cf0e8e3eec13e414d8e8e047418d40ed84a612acc1988d31202236440c8377072a099403683d3038e13140f981ff029a0aac13d98e908ee43b405d869f07ca03b436c86db21223f6c53e8ff90cfa185c1af8598829b12acc1988d1252215d40a6904f14e505360a682bb14f905360e381f3029a2d4a129c377072a01b412984ab3066075446888ab07a6071c51d898712f2147c3ad8187098a1ebc655814904be0974c6e82e306f9094e1d6857500da28ec12943ad930e0dde1bb806c87571c3c18d42d3a46214843ad955d0e1e0b4a1d2c13120050e560368383838e3f121bed4f50c2a1dec387831b01cf00c40734379811600021bbc3d3328d0b4e46888ab06be4dc430a82d2818715d4061406d8b2a01b21bac63708710ab613b82ac86df071c8c5436d838e4cfa010c35f00410396bac898e8113615c04440d981b203921b1c265087500a60e3802886b3105c40f434f8f660db218ac1c706290d160e385448673156c29f4337808a5aea11ac23508310cc695c8e0a865b1d8c220432b838e4982192c1c715dd0c860e38cea863f071ca72431d838e0c8218dc1c706490c660e3831e862f071c18e4309838e0ee2182c1c7319d0c0e022926a85a7071c19840678756019a108c2111a810b3e0e3911e85971e1c70342bf838e5562055c1c7015505a6018816882ef1ecc0bb42b98a1232e2156c41306710a9e3b39354853b1d9c2d14291838e5472146c1c726190a1e0e3970c850b071cb24427f876636ba133c507090d053e0a78d5284ab15ecbaf422d8e1e1d141254153a462234494888ad1156233c31688cd0a421614252861b256e054c11641839812413c54f408f93a656b44af406d80da023c0c1945116a248c446892910a42071c1e58255118e4dd4b318005030e107453d86370cd2172212ad23111a24a445c9958502b6516c12a8b6c835761ec2464183930a023e036897f011e48c4468929128a259745ba945b1691023e1e5923111a624040e38183011e4dd4b3183f90c2a19e415581aa83070f2c00381c72cba061c3d4839f16ea0e7408393f30e1e1f3c1469149001a060ca189869060d023e91888d1252214842ba945116a660240988a7d0292018c0ac80ff020e023c5ba4257925e2dd2016d5030059095607f882916e9094e4bc95ad12a101b6129825700da261491888d12522148412a826716a20f2c56d88c72cca29ea133c1c7079e2b6cb328b93201e29ea12ad23111a24a441288521038e469c5a8813115b6231c12a8a7a84b7052c2b5930a84b32e6489b8a7e84af0fac036897f04b215d40e383cb04b6095cb32822f159d095e91888d1252215d40e38267301229f412b940a84cf2d4c89b8a6c84b3094412c425b95c22d5cb329809150109661e59323282e02ec91888d91032071c25580ed04af018c00e425583aa0c949f181498796075416091b32df205220ffcd0703fe05260a4941680db01b4129c2ab0477071c47a406d84ca071c036823b16a208be8288f7d045e0b3211dc265111101b603682651112034c4c480ad16aa2e641af8d82845f0074843917b047203be1968ff680db08bc5bc83cb01a62624290923111b2206405684ab047603bc05d806d282e1444128919716dd0946387873f04974fcc5ba423b8aea02b4255951e8463602453f414d8b2634ac8248d07029a5b42117c265059a071c828422d8982041c2ef88c108620562115c143247d088ead08d691b6a3582110cd691b9e568210fc2c707fd08766f48e331b21086672082791f4d0856022810a804b48c487b80248427034c59541fd8ae61cb20f9c3d71a6901c603884a50c3e4aaa0f7c4c30a5a0b6a0f2c73f19f5077607f811b160225c45ba40d38af6034a0e7c57b1d5a5dea0e4c11d037714ac20641ad87ea3e320cac0191f150546134902681af14ac18d40d3a2da233c41692211ff9015672e904704ee4272022c02300aa482401183a9008a0e9c0114045838e) (ReplayFast.packedGroup 6 0x15d45ba85150b2a04c40de89b104c6233c31680ab105a13c4133827d038e234445589870e2e092c4c583cd07ee346c9cf897884fb48244c5952712f1099e5ba85151362258c131c8d12522233c41688cd225a05ec083812d27f263bcc97425b8262280a12cc53b07921da43e08143279218ecc5f82c10696181cafd86511d62214a12bc3c907fd094e28a81070b0e25d2128cb432cce2cba125c9b1119e18b428a966716aa4bb44bc401f8f32007a11dc2cf31b907fe0e382dd079207fa055c1c705ba0f2494a832b31e602aa0ffd29503fe0caa11ac2dd0ade02aa118c1c71e3108b60e38b750a2a15d416e83c9252a0cac4d888cf0c5a07fe055914d07f107ee1e4822a83df04c44fe41db821a067e09181bd1d4d038e0de80e282fb359c101415bb20e06140b64159837a09fa0a9c77b0c2a26820a4c131141d045e08b8148826f04347e14135a9be07eca494131800a008a076c70f2629031608d873f2d32207c18d40c381fe0b3cb44408f8a5e657a038d29b055101b6acf8f6080d32d0c5ce887316ad01960578d5680571b1482c4005a542001c0028231005648c4032852101d901962ca800527d100ae004800592fe019400298850a4248c44689291117200ac5aa806512fe48c400283d3328e14844689291117200acb568bfa80cb01b400287af00ca0f4ca7987ed0d66152cb3581fe80cb01b40029885178e01b45e1806512fe01b400287af246200ac0698b2f11a24a441e988ab030e51d4034822d011e0e92034c3a715cd0196036800507a6651c59f402d89fa1dac8d1402bb07200164bf923111a24a44290802b117204144558071000a01b40be802d0b022d4ca8a9436805b48c446892910a4222e45ba969116a500ae0368005079601c41d481870f520e74c05839f12fe164c0158153026e160405c87d2805725fc91888d1252222ac1e5818700e20ea43d4839f00da00ac032802d167e516c9b890d502b62dd430a870f01fe1604abb84e11b8a14ac2f582812b9a2eda016c3a92b6a00b2032c00500da2cba016c3a9309a0312015c97f2462236440c83cb030e01c41d487a9073e00140368593032e04d4015802d026248c446c881911a24a44290810728b605645ee8be515da01a403284ab015a643c061890280570f2c1d481870f520e74003984d00562dd4091923b05d6041c1838df330d104d60368005079601c41d481870f520e745a88ae30956643c05d90e505d63b9c2a740c584ae1f3a010c3a503da0082002c3cf00e20ea40c387a9073a0b9c1cf897f018a052c0369231119e20b409a825f000a013402d8b7502464fcc3878c0f03b20512002c3cf030e01c41d487a9073e03144bf80052462233c416810511a24a4480e813504be0e74173930b0296164c2ba819f16ea160402d82670ee6461c53e836b246e38da0cfd23111a24a44082901d119e18b42b88a7c826b0f3c1d481870f520e7c919897f0b261ea408280072a0635d47e18306818b0f3c038897f018a061c1d487a926160e7c050813502a739e4c7e870f0b02092a062c3cf00e20ea40c387a9073a0b9c1cf930b014202ec4bf8005029601b4062804d026a097c02d8b7517862d0c91888cf0c5a177c20193f30e1e2cfc86d85c90eae054c0ec85f50c862cca02dc58121b6016c2e4413592fe001403685932a0645241318d752aae1f3a062cb3d018a29aa002c14b079e1da4bfb834b16ea0ea49f9917f0e1e54bc3e7878d255e001429b8dba80b301648b595fb2025031ea498647058e5a242f881eb1d06002c103963a818b01ac15d8d4c80e304d45ce813512fe48c44689291119e20b403880c5020a3f0c80e8adf07960e9c162923111a24a4429088b9020a061c5aa8a7f0296076c0268b9903360dac0a281570c7e07644b940c580da2d02038c13500da25fc5a09231119e20b40828fc315be0e9c46892910a4222e4466857516aa2e5498580bb05ae2e0c06380c500e20964160917e80e325fc91888d12522148445c8b5502960f2c1d388ad119e18b403698cb0ed207bc172834b16ea048c00b93f30bbe1c3c2018c0f046a075cafd8a7f250a01c45b7413592fe48c44689291119e20b429081350476041445c96ad033e3f0c5ba8b9b17fe07bc58a423b826a01b45a1413592fe04d411896ad16f508c60368b3484030e9c1fc413592fe48c44689291119e20b42908135020a22e40cf8fc316ea2b4c0f78b48826b25fc91888d12522233c910806d026a076c100822d965e23b45354201b176524a0edc3cb0b26052c0ed930a826b04d41e5897f00da15d459e84ab01a62b341d381ef165e433cad98a6a83df0e9c29684c30796061c2c9814b0ed20d2c0cd81ef238a080209ac97f00da2dd40918b3d01a62b341d3813483b71da42dc834b16ea01640ed93f28403184c0a241ff84523f2c65541db8e1e076a0f9c54b0e11007e00f88dc83b7524cafd878c8377052c1e785930a5a1da47bf815d83de0d2a090c9bd093e26e2076c8d1252222e45a240ebada20804261829c81c7071c7be406d80da071c2ca8a5480db071c036896f01c5039e16f92cc81c70f2c071904d00d9038e073800701c62b7cb2e830731a1038e1e58889030e039c03681c702ba038c07683250f5208b4b2e836d073e1f3c170914901d60034090831a81db02b40dd80ed00d629fa0ddc37306be))))) (q (q (q (ReplayFast.packedGroup 6 0x564155822e834f167c2889206822f039c3d783cd0b22072429781c709860fdc08b8747034e01ec03a8165010255f4b7d8249062246141ce41a7822e1ebc2c881c9038e130c2cf851102821fbc8d9831107324bc43398cc682b301f40e481a6822f1ebc08d8f770636045c40f8853010255f40ac824c83bb071c03e81150e1e069c0ee851f2ef62344455939f15a613b453d41dd834e0b340f78a6709da2b1a0d3cb51034e5dec46792212f022b4a0d3c0d315f504e603e80e300c2072408d8fed02720eec0d3413980fa07242ca81c702360fe415582cd003a08bc11f83ab0271072608d852f0e7e031408a97430a22465a0a6c21318f104e62ba8b510272147cbbd88cd119e23449229221115653840698afe822b0c6c08a831c827305ec10991f115f5018607181dd00c20b04155807d0f5e0f34088811b0a5e071c047977b11a6240409c943f2d3e144434f817314f601dc9c88a708273023cbbd88d11156147c03e811b079a1ebc08881c703e25f6ca47939f16da1c3c42981c931b5023e03e848116f5018603e80e303ba039c3d783cd0902343408d852f038e130c2008061015204cc0ea98dd21c21d1c0b296fa80c3071c1e6807d01ce1ebc2408111023614bc0bd85752e0a079428f977b119a234489688ab01ae07c409c875b30e202ec0fd8a7b29b629d4030816500ee29c42cb808f0e1e4bc4096831a80c31ebc08d81110a5e071ca40817300c21444c6d87ef062a077c0a682e30d6907eebed948f0d7e01dc5b641f180fa039c5a440d78caa357c2de80d683cb071c03e80e70902079453e81ef879a1ebcb828b93057641220f2c07d09022d4a0eec07d01c6120408d81310aea3fb40d383bb2cca009c0ed8b9b16ae56b45cb41dba75e2d220d3c17b033f15d4afb8b9b2ef6233489693cd16ad038e2ca813101c5035e6af91af01ad063e30087ee82b308c40e38017230a0e741cf82e304c253d20a9c3731ab104de14f82a904be1a4a096c30f103e137a08ec6ff131504561879960821b0cac12f825d05ba0c2c08183170632047408a874722b1040e195825d0642077c0f090fb00cd01761e482dd06860c84261873f03ca017418c40e7823614bc9d38143098616443b883d11aba449407391c5040607c4b25831b0e8e040a079c17b0aea1e64bfc80f303fa248449484e9225a49ccc0c8198820716441e887712c5635749d391250c2249fc21540eda57e48c205ec35d211501f65ba85150aea166c46780bd00fa18b49948b3480fb01f45bd40bf838e0f2499c870306560c841fc85652a1e0a0405c40bd96ea14542ba859b119e096c00f98df0c5a07fc28a85751692549c5bf40a983aa0b0442992b480fb007c5ba80a9075202fc29d807d021a02f203ec0a9003e1654098807d166902fe2ca8131003e02a403e8b7503b602a400f8595026206f46dc807d31be2dd40988595033e041c129894080fb01f40ac40bd81da485a009c01310dd02a65ba80bd29ba02a400f8b75017a04341d48515026215d42cd9217119e1c3c41687cf017e04dc34489ee817f4d643c69101251902f6054825b003e637c5ba80bd01fe02fc05e80a903ba096a05ec0a904b6007cc6f8b750a2a04b412883c902061f02054c5950262096c0a9819f0b2a04c40de801f0752637c5ba873926ea598c96080bd093a03048808e2107f658941dd83a127c202a4a1889b92cfe5a2a0a9c01f0b2a04c40de8b7501fe02f4592412d8a76107439c937526760c6c99195dd02e66474b0141038ed2050c9e4834b04b25512054c17b0a2a04b40549392817f145490b870f19fa0942054c0a91aa902f639c93752cc60c6c9608241034d02ae778859a803f2dd400f810d0a2a02ac2ba859b04c64c9c90b871d0e1e26245cc8b750a2a482467e802e81572dd400f93270291007e59a801f16f9015e0988575141e00be5aa95271739007e05581c716ea14542ba80bd003e0f343d7931d2d2a5a4ca8d9705058a166c467882d005e13c4569402f855603bc0f7401f8aea2dd405e801f02f614542cd88cf105a13c411685150b362334017952724ae106c570402fa48a44b4567904d07760c8c5ab401f817a02ac5ba81310aea02fc00f8b750a2a04c40f7802f209a0eecaaa8a10805f2dd428a85750b36233c910882d038e04c42ca89e9015a09540008e670a9a39fc01787bd00ae4eaa077d08701de45ea05fc5150b36233c31682dd079207ec11a96cd2fb203fc9778a0c817b054c0558267263a48243d783cd017a2d445ba85150aea166c46788d1105a22ac5c984f11f9a1c5c9cf8adb01fe08ec53d40bd82a6099c904824b16ea145409c93f7017a02fc2559517119a44b40bd94db119e20b40c788d1115613042c28b7b1f9a1c5c3ad827d02061dec46087f70c2e107a125c0ab04ce4c745a441538262282c5ba85150aea04c413392090b36234445580ab263a07bc13f81530a2a28347e697db01fe0afc4eb415381a614542ba859b11a222ac098824b13ea3f3438b84cd0eb603fc201815284ff2dd428a8575026248242cd88d111562804506827d8eb64ac2133cb7f04b62dd42ba85150b36233c31681ff2a4e2d22125c5750b362344455813101a627d453397db13d9007e0988a11003e2832054c107107220ec4169291015102ae5ba851504b626c4131897716ea26c428a82631312) (q (ReplayFast.packedGroup 6 0x2d5c0478b5306e618747938ddf212e2dd4b70910a80ef01ac0db81b906b6377c045988f00ed037e92f802f00ce0b140db81b9056225fc06f8b5316a2481c3aa8cb513f9037e0db81b906b601ac6ef808b00ef5bbc8778e8d00e646dc5bc4067836e06e4b49805900ee019c03581531bbe022cc4796ef09663a3406f9090811f30241168a2c80ef06e40db805900d6019c03b82bb1726282c7d88b9680cf019c5a98373208d019e1ad904680b326241718978805f00bc04780670b260f3c0a581590ed20d2cc6580592615019e047925f05ce001413e800500ce01ac5a7835b1bbe3594077408f805e497c0de808f01d643f41e4822b006d03ae047802f171e02f690482d6811f00bc92f81bd0a7601f40478143079207fc0f840b187862e72047d25f005e06f403e84810a76023c1f9815d31d2359400e408f992603ac105402f805e023c055c0051719023e017925f201e019e00280618366260a017c061171a497c05583f3005e07bc162808f00c206f40a180371a1a0b74a808fed00ce04340818347260e03fc0b38b7506321d542bc870f277617bca63845d0c421874623408f805e497c05581bd1aba5f8caf9801c80c3497c0de802f00fa018405582c5011e28341e4811d1731023e1e4807d021a237446888ab0162023c52f8a652f46288a058c3c900fa04342ba811d173a1d5c5a0836920de2e52055d541005d023e11a8a0e80c314bc26181fa805f018492f802f07e6023c0fb82df05c202f2047c02f058a0184118808f13fa147c05583690161023e2ba95ad06ba02ac505402f80c208ec03083f9077608c492f81bd00fa14bc26188dd0a3e2344455802f011e2d5c4fe961516a900be28f807d0a5e130c69990472da20d747f78d2d2f32086c6e890612c8200bc51340d782722832058c02f165d02ae28f802f045d023e1ae93731ab6085cb688ff480ef0aec5a84061a4be06f406b8061011e2e32030d25f01625a7c34f92070ede1d5415580d7079a1ebcb8297e9037a01841ae8b510c3a2d3c2ba851f015501860888077051a018450540779fea2e2c30e90970caa2dcc03b91aa80c301841468b948163035c1e687af2e0a5fa492f81bd0162007c13e8b8d025a0d745a7412dafd20f343d7970502223f9c5c5861d207e357c32a81e100ee3eac1078dde81af0f343d7970501ae481c3b5861904f663a206bc3cd0f5e5c14bf4925f037a02c400f8b8d003e0afc10040b18a5e130c1e697e90f5e1644058812d02361d1c06b86bf1702077c78f831104be0e748c292d7224102c6bf483cd056214bc058803a861748fca9d9294860f03fc14242e787965a6a172cfdd212e08946f342e393164ebc49f42e197220f0c50442df980e28a424c8c0485af2d3c504817b25162e420adc53b02b61e343c7964128ed0b4e0228400857f0da4b7a411798ea31f408b8be482bb057409680b085630e9c1e687af0021082e82880011fee082c10b8fd52c8242a214ec131006d0a3628f861d26f65ffa0f4c1df001a0114294857d03d108b65a88757196902ae25580aa84032dd410092df045a1d6c5d1427f891e124421391c284fb0aec5c542678d220a043a782e70731098e0828a6a84ab0e9c9438ef90f9d094e2118427097109465ba81232985092e0bd879925162cbc9848b52847f4ebc52b423b94120ac45c8402f8aea045c0174235a61e27ea118ca0d02722e62117c8dd11a222ac2ba851f005e08bc3ab8068845f147c3bf87190a3e09420d3c131158104be5ba874d024601f463994c117ad02c629781a7025d0046008800d2d5100ee0f480b1007508b63c08b3a840318745c541e9aee23e92058d2f128aa3b9c12e800f016201c42f48136834f459cc8396a709b6003c77392f0807714bc978803b09be046486496af00e100ee0d3840f007604da0d3c0b100e217ac09b412f8a5e459c20384df25e204640f490c8823b0e9c03e811d01ce16540a180fd034e0fec0ff82010a5e16542ab84d502e601dc04f812e8403084c0af41ff83de050c0ac87690e76157c1a58c570289069e03e80e7074e04742ca820103fe14bc1fd822d074e0fec03e852f028607c407e85950426155c2978595181e137c0b9951300ee027c25f81a7216d08b693c821382ce00020ffd16704f6515420341fb828616443b882db1ab907c60f781590ed215442ae855f0f220d2c1cf88711911026604c83dc83df0b9cb6641e5874e07761e695b2805b1dbc3b5802d0ab2051208ec11d074e0f342ca81313185069e5db8a8f17ba187c5dc411d82f604742ca8131037a0e9c6d9415d84f63c7a08ec15d01da04720aec0e702f60944290898d2516267a0acc76902b904560bd898b01da2d0a073c17b00fa071c07180e7022e07240cf8115058e5a4c09c81cf15a5045608b80e701c601f408d852f022a1d1c0ac83cd1a29056603e80e30a5e046c08b81150e1e067c0e4817b026204e428f977b119a234489688ab02b24f349cf8026833f046c29782dd0e064e9c18b8b59051a58020acc17b02b2073c57f4159aef6233c91097f8822f01f407180e7022e0b1424081c72d2605ec0ac83bb033d056682680e682732d4c9d78b9a825b044408d852f038e248c18d831d0aae077c096885331b5045e1e4810c81cf038c03e811b0a5e071c2ca8061039204e407381dd022e069c11f831b0e1e) (ReplayFast.packedGroup 6 0xed403e872f0b0205ec3d498ab00be0eec03188cd225a4f345a44063a2da2374632405f87f20a0430c4059b1be0082028c09f00a1015e2968f7e80a3116462e40418eee1954045817112ba4d8c6ed403b9d0e00be0b780db01c237b2016cff51b9608947cb4021805e0b04010802d038e00ec020805700be035caa590010e1e2dd44c48ee1141d0106020803b005e00b40ea82c100ae14cc04c4041805e0b0402f803b005e00b40ea82c11c56031400f8021171d00ee01782c1019600ec02c802f005a07540e382c100825a4c05b805100f214a42be8069001644c48d9403b8076016602c802f0582037a02cc02f005a038c08883c905ba0cac94a83152d4100b60108b4100ae00bc16080eb0042283c01782c100ae011401683f90776032c16981b90b1a00844c4985516ea130c2be910b00c6117c323805909623e8c0544063805a015c01782c105a606e402283f907760084065978b131261545ba832d0afa130c08294cd107621fc94883750a66163403881d903ae2d542e4910d11720d4412f813b2656055c15281ed00c6458412692cf06b25862016c02f0582032c01782c100ae03ac0229693004200b4058808d133a2e9c5f18a212dce0f0c54e80e6811b008402b8045005e0b04b4980eb005a02c45cc8a0f012226240828527011a2d52058cc0d18fa2f9c4ea8a6506a6149c05897aa805b00bc160805701d60114b498021037200b419b8b41173a2e545aa8a0f17320d4c7b4839b0d9a3d22075c045036e0ff2073cb750a5215f47a14057805e0b04065802f0582015c06fc3a7011e06f4200405781be00840718b8f005e008403e80e7065e015a073c64b29be020486b878d0a22135ca3d40e380422e3c01080df00ae147c5cc40df83ca00ba06bc045036e4672010c0df004101a6885857d03aa011416092d108d61bacaa8405f83720b4a010c021005e0b0402f82d30a6606e403481d50133030c1a680718a66030cb44864b008a01c404c40c38c6e606a05ec6bd216212e45a181d321790266b448641026d020e175807f8ec61e3a02fc021008a00bc16096930b1a017c03481d500825a6c05b805100f2130c2be910b096201c47d1829e80f3026414240518c92020a020c02f03aa0b0403f80410a5215f40f495510566180c3038051048d010601781d5058202f4b118079008250541438b12817b07541678099ab7a060a03fc02f03aa0b04298807f03d215f4022858d08d602647d2407f805e075402282c100fe075416786432b7e431c09b407fac4601fcb4485bd1ace332414240a98dea0a94c99927102fd020e9688531096615f4ab286fd15ee10a4333947908ad01c6c99927480d30084022802f05825a4c078405f804200ee022802f058206e4200402d805e0b0402281b9066e14d40338069005a07640eb8243230a05b40ba813d002e049412e803b297a3b9c887403b80be1a72016c02f0b1a01141609693037214d419b802d2542019c03491b30076020409e80f51a020974b5f82a080d3075408892e32366020400b825d05425afcb5e968880cf01d4947405f866a591201dc1b9066e14d4022858d058241acc7b8175006205a4302971700e100b628885030eea63dc2e096fa8043037c01782c1011e00b405e8020805b008401681db04b500b69048b7e804300bc160808f005e0b04065803b005a071c01782c100be06f41fb83bb01c6020c16f8b91093200844a3405f807600bc016805f00ce020c017802d0076017c0758067077607540e3857b058202a405b8069023604cc18b870f07220a8433c87b918c501a61838068815300bc01681d51a1a0b0406184c30a5e046c09980a90e8e438403a816522125bec1f140c3805e00b40ea82c101ae01a42de80c280cf0eec03e80e7023602a40338b5314c6616451f40eb805a00bc0e396ec81af0a1407f80690107300c11f8c7480d32dd49098b9080cf5024526405f805a5994017403b805a00bc0e381dc805b037c016803b006d0086a3f893311564a4443f8020807700b4098803b00be2ea41258a1280bf04c402f89fa807700ec5a9930f17fd00ee098803a80bf4ebc0348116807721cc06b402d80ce017c3d7802f05820e9cc3783cd056200ec0de95732ac66414c0581f304be51d407580ef03b2075c041802d0fde1adc0819123097e511c48641038a56108421a40ef8492091cb289537055103ae5ba812f04a22f345d1899703464da201dc02f05820e9c1e6986f0562017c01d8b751676595c5c6405f805e0b0403e8131074e61bc03383cd056206f401dc52f09861ebc2c8803b03b2075c07580ef02060624c6d80750282093402f810d0a2503ae29784c3023a03ac31c8102823b16440c498db084a04363b592d704be1862081c39f04be164496b87ef02061834305816b0499040e1cf839d028a444c17498db02825b52077c5912df61934288818e81d70e7c12f839d0b22172496b82e9084a636a01dc52f0075037e01782c10195023e1d388f4805f00bc53940778f1a1afc0c28b8080cf0e9cbf440598a6638341969470805f0e9c0178059079247042ca8067005e01642ca925f037247041e481ef006e0b74086929502063fb4ade817d0631019e29987690f260c2c01b4059a4be00bc0db81b900ce482402c98eb1691019e92f802f036e06e403382c501be0164035807716a2))) (q (ReplayFast.packedGroup 6 0xbf417f82f31e423a9c7b080f91f7d012e59f81cf01a605ec50e401bb07200440cf801b0a5e050c01087b5002216541e48f7900964d4cb46835503d6179c0f1808128d1012e00d859500e2020457c804b07ea0072025c01b00e202040a187b507923de4008804b0042093c321874b011e2c4438c8acc80e30044025802114ce01c416680111e3a059c588977b119e234491088ab01160c04573408b95ce238cb9c8b2680e300441668256803700843da804b0286004400d83c91ef214bc2ca968d06aa07ac2f39521097e424485b82d5217d006e008804b079203f42ca80210f6a01c4297808b00360fd400e807b00ea059c00b815f011a0984a2a408d8b2a057c2aa94552a4212fc8c9827f1df602f200dc52f009600842ca80710022022c0a183c9009a03f4046808f0122363c127864d2e2e028c05a9521097e42f47ed90911cde379485d905b0d920bf400d8659021d024629785951b1a137ca9084bf15da44accc0408f9fca428457382fb196e233c46e8adc811b165487081672a4212fc77d8ae681170f2419394ad04ae0fec790824504723e1c1a18f330ba60e1c1088f4480e314bc0a184c3002219540f18a6714d23f7484b8d8105ca083469d8ffa80c7059c26f404b8a5e00440cf804b00c65d140408af90f6a00442ca801d07ea1a6405a822326a6432c2f3946880d332dc46788dd029a5fe415b892880c7165400880b5013e12fc0568e6e8087010c2a68799039e0532025c0210f6a0f240a18f790022067c025968d2aea0b34030c0b500b9017e963834a80971ed4297801103961a6405a805b00ba0fd4855804b1fa9017611183f880b73c847c582791c3901661bd80b50439010e0fe80d3189500961889575067d008601281bb0ed200948e6870f200200440108043005a27accb4893c80870f243b491cd200200442968f7f29e238340a187690696299c0ac916b15aa31fa010c769004a473438790013072010402181150042253a021c6a10f325fe44949273246207340fe404187921da48e69001002214b47bf94f11c1a050c403834b02b2080c6b68d051cfe0e1c6904025800a0174008804300b600b40128040805b05ec56680ed12c5009602e90fd00b605ec02185730cfe0094076802d301e270a016c17b0ae616144908929225a49ccc1d983309d2138c27384970332048405d802d1385010e87e801100b6017c56d83c90ed2010c38787e301fe016458040438ed206d402188cf105a13c202fc3c900be1c3c3f180ff06c1017e069801101e62b8202dca0b0022034c4f4405982f6050c415882d225a4914467983b3066010c27484e70a3a0664a1d8c3f08de5a8c6294043828660ecc19851d189a5a8cc11404182f601744de80ed178500b692287992876223434f8516804b43f45e4802513250086cb48a22802300b401080430f820f2412a8735076a1ea400882c1017e1da4c268259024601642bf853327fa3bac3c980b30d120a04149829700810166016802100861f041e482550e6a0b040f782c50ed21ea4904925f076a018cab9814b26160e7c1a5829b04be0a0442e95e30b92184477587930aaa06aa021c0210f5200b4c26925f076a2dd4021858d2b4e15fc2999937036e048c77592870e1e1ca402f83f300b224fc0838cd913f61fe407d82a721b50166770897e808700b4010984d00fa2dda020c2d90732010cb64402d96f600841da8059008215fcad3858d25ea0c9c1e49443017e3bac3e082550cf20a0414996d705560b043878267073207bc294910b21b6118c24b8253222e04a419d805b005a098c540875725fa0dac8cf402d86e646ac016405b8e1e26144a8861d0dba23fc455973912ed010603480ab00c20164034808b079e0084c5f814b24be06cc97a83b50f52061ca28819b073e097c0208c7117aa1d5c1b58feb16ea016c038804d02e241fa020c0210f52016403483cf076a061c1cf825f03365144030808b02964bd4020804d00b62dd45c887571fd62cea020c0210f52016403483cf076a061c1cf825f03365144030808b317e497c0d9895d008201c40938b7480e3052c2c9807080c301a4045806124bd022e002806880e3130c68c805a80d30164031d25f037a2ddc1e48021076a1ea40a1807d0986160429780cb05821f4cb6b828106960e7c2af82da80b30164038806324be06dc4fe406380e2018c0028b4e80c7018c0344079939200144a5407180e20164031925f00f206dc506802124be06dc2bf98fd0116282c0db8a1106be542c500973b0d7a2464502408b8226497a03cc06324be06f4055925f00c606f403c8021076a0d7c045808d24be06f45c591b71aa2023a046c2c50d1e62fc82387cf034a1c3c74680db281d022e92f8063000a06f203cd25f00c606f4002898280e30164031925f004262141cb83f300e20c0c387893f141a0d7ca07904701c2036c72e8e8d24e25b62038d25f0042621403181bc80b32d2402c806324be00841da98df0f5201c42c6857f31564a1c387897f17364b4c948924316ea14a4397965b02762cfc02f8351020a0fcc82385431cb901660318059004201c42bf92870e1e25fc86a890f284a2dfa038c19700d306f492f406380c60084ad38b7680c7497c0d9802100d201f495c807d0b0263f450689fb250e018c38788d1115634dc4fe4069804201f42c092b931fa) (q (ReplayFast.packedGroup 6 0x4456980ad0022011490e40f583d60bac01993a681e70044cb88ad281ab00441d480d50be2328c73380f1802202b456940ed802203542f881e7001a03b42bf91491dd503be6cd8e6b1c6207d473840ed8752004406a85f12c02000206ac0d5002244ec77285ed03ce00f4270800d2b6e0ea45698b75229203b206ac01122763b942f681e7007a13841d487a916ea03542e883f32b8103560088ee50bda0352076cebd2096014c1348ec109964062075cfe12ffa09bc10c40e79b2608346ca40e38022316c56940dfa192363201bc2ed006d02fe6088c13184a126c61840b5a192332a036c1c100da3dba058cfb7208e0bbc81b406d838201b2038c1c7053901be6fa8071017d0186953806100de0bfc17e90c9016a02c4755402980fa00a206dcfe504da39da06bc3f50022017c56940d39ce23f74136902280e30bfc17c8070817f39246fb40b5a1920bac75f8ec5001e0bf4b558ea8816309a46f84091828e3f5200cc091017e02d40088ad307fe0e0400c40a385f23db2048c0bf016a02c4048801115a60fbc069914d07520e1c9b083430146035c1a880ad1c1d035e04880d3038e4d841d4801131c60c1405f80b526a6011456981d12c7e02b402884bf1c29034e05a801115a6006405f40cb8196034c17882ad1d75034e7238e3481970e14135827105e2390a062c341018a0bc405d40b38166032c83682f92135032e05982ff05e241ea062d0311ca209a480540bf816a52447c540b581620244a4881c7002202d46b0909d017e3c149e5886d218a1704179907d21924bac0018036817f071c0088ad305fe0bc4862907d1afe0e1c0a88e72816b0ea40088045007e0fd41f880b115a6000c05180cb016a031405f40cb80222b4c13882770386401a062ce4d1cd209ac1948e41070e395205fce5d04ee411a05ec2f11ca102ee1c28ec281673c0c76e82f31dd102c6a4881c7167a00440e38ad30752162c0c082b520cd02ae7a0903104e63942054c0110169028e5a8867f17f9027e013800314f1026626a85828123004405a94910095023e6768cff04d633ba046cf411d720bc46e340719c9e40b2037ccbf1d69018e0318c5309423172031c4a309563142030c14f1c963ed202fcf451e4209b470e405d9e423d8417b8f8c80b7164c2b640598022370c569404b80222b4c02583f500b5012e008822315a5011e29d91a51fa50106c3f8f2080370aac00d801e806b0a24a94402d86960dfc1a4402b897a35e2010c02120aa4174363905e8043008436886cb20c500860159056803f42cc36786d52181006e36686d72171005e650960e800b34146c48ca680070f2400181c7002222242ca98c30022000c0cf807c8007001400885950262006c0de80031b722b7a001c1310b2a006c0de801700fa130c1e48011003e0ea43d485810fa602d4673951b2b2e02e4001401f8262165400d81bd002e001400f82c71ede2d0453f83671311007e0988595003d006e00b807d098604c41e480050022050c2978f7900362b7c1d487a90b021f4c9c2877306ae0d2c0678cbd2389006e03783c9002e006ca8d801b000a0f240a1807d0a5e005c261801103c636cc020802102be05cc2a880b5015a34ec7178e5d1c62083453f40218b2a084a00dc0050792050c7bc807d0a5e005c008801b005a0b1c01093532d1a0d5426f80ad2d5603fc6c2952517a50086163801b079200845a0402d80fa001400d852f0792004431a806907ea008405a80ad15220abc7264021802202d4056821d00ba38bc72e8387068a0bbc7a64017879200840988595002e630a010c011000a0ea456f81310b2a005c0de807d079200847b782cd168200b427e84ff0a5a44f47bc837b04660654790957505fa3e32016c3a90792004401698e326ee017a016cce71ede0ea40088f212b560bbc17e89671ec206b48dc838909aa011c02d40218262165400b801f837a095a00bc07d003e16041d481430a5e005c01080350b2a059c00e402180220ea41e482cd07f1005e03e801f0b0200443d483a9079203f4297814309860fdca5696830042019c11c91850696005c1cf8509198900861e4802d07ed007e008800515be05245ca817b0aea20f200dc3c902861da41a5801100360fd49e48d7d00b1006e297814309864bcca568119279233f4673823d015d00163da801f000a0fac0028011033e012a002c021307200140088b1516224c3c5734005800a165400d81bd0119006e00d8071058e0f2401087b50022050c2978f79011a01849a9968d09be02d40b396df219618fc37e86f525ce00ea030c08d079201c400d82c70042004403081431ef214bc3da9575016a0874336869b307e17ac031803a811b0f24038821f0035022e138900680e300442ca80b500e206f48df4071802202d4034807107ea10f2038c0110a5e078c1e480b50f6a0fe402e821d070e19b41a191410d3501a6008819c8037001400d405fa6a6010c2ab855900be137c4b38fbf219a03e46a2405fad6e0c44b958b1b0745010e9a98e3c805b0044166401bb072006c010804b0086004401689f5046a27e2025c59523ed010e0108595003606f400883c91efa010c29580711ede0ffc02580691e424d4c119830531c6557c02f40718b2a06f400881e31e423dbc03480d3151901a617e82fb00d1010e2ca81bd1efa00440218f6f0096) (ReplayFast.packedGroup 6 0x3c41c88055014a02840de8e4d194e32941c987c7063a059c017409f818a01a4054801101c61b8c16386ed07e643b40568e711cd238bc72e8227013d038e05480e2818b02a49d980e30022041cc6f80490152575406280ad00c7470c90280631cdd043e7e78fe50ef23f72081cc5b01eb00841c38cca80d301a400840e58636303c59a4063892e018c2498050819717b401e8112818b041c335849d0bd2242a048c0911c8101563368054817b14ec70640b7821a02da05dc1650045022608781aa80af0cfc0814055812a0042026d10d08d21722023c5ed18b5009609b81c702d600cc012802b008e247402b8055009a05546d4405581a23b42026c02b038e011c48e935d004a01540c48021026e013202bc137038e0094015804726ba2474010805505e2015c0448189009b0344070804c81130344818405780ae011e01580fd003200fc0e3813702aa14b4012805502d600cc006818902d20084323824d1efe04b402380c480af00ac012816b00664d740aa8dd4808f08dc0a280470dea064c5a88351130900ae01281c70312008409b87c900ae00ac0a880c480570ea401f87370f9200940b58033038e06240b48021026e0e1c01580bb046e011c003896880af00fc3e587c50f92009402a81c7031205a409b8057025a0e24015876908fa08dc3c940578042031402b838d0ada34fc1788cd280af34f41788cd0807f00940e3818902d604dc01f83112d6e057c0068021012a0312026c0bd1bfd00fe0128055038e06240108045026e1c3c3e4803f018a03d407283a9000e022461981e7146a06b40bd95af185500fe3e587c50f9200940b5800d02d2071c02281370be21c1c096838906fe449c0bf976f09fe44f423e804d046e172423281e101b25f5a012c05502d6071c0c481690042011409b85f10cf2079406580250e0e04b41c4838b046e07e42e4803f01fa052c3e59127098605fcbb78056829700fc2f8867900aa04dc01081c7031207940658707004a05a409681f90b9208dc0b5838b067a0e240198159008a03f43e594330f2613dc02bc4f908fa373423286f5096a006c0bc403f83ca17c433c8055026e00840e38189019604b40b480450752000c188982500ae00fa07ac16b001a0e1c0e383812d7202540bf955681cb05ac006838700aa05a4010813706a6039411b814503261bd45a892eb01f503961c38055070200841b28353038e01141a183a901ca077c0d68a252eb62faa012c67900aa071c0c48021026e17c40658707025a0dfc89e802b004a05fc893402b838e04dc38385f102d6003c1bf812d227a03d40b48033049a1e1c323864b005a1414287814b0056074600c80fc8057071c1d4817f005607420f3c131186507961c38055038e062409b802103ce09dc0f241e7827600820f2ce5505e2380a0f1ce4104d639ca02ac1c70312055402a41e18dfa0ce437a415583c205ac019800b02aa05a20f0c7c9020d05563e481c702be059406881552c76604c02b820683bf04c45f6412b808a04aa00fc38d003d060e812818283bb001c55489dd152a4ebc55541dbb20e06140b941d99dce0c4cc8441cfa21a073c1d141d799ba33841778cde83a3008403ec00712d23a9a015c045037e050c289858f00fa00aa0c9c19303a2410481882f11da107460e881d705e23b4c3628ece83af40fc362904283a340cc362902e8327064c36486d31dfe41dc17890948327424c0c982f11dfa1b347804193a0ea1b3483c404b8a76071ca4c8e0d009506466c680208047004401141839c460bcc716412b82ce0712080cccb004102fe556802080fb011400380be809704041034021808a00840e38b3a8043071c0958b31026200840bd857500fa060c1e692090022071ccb580192d3e481c68a84fd0a1a012c0af86e10bd61e1426f80ff032220b446788611665012e27e8019038e34540088045009605640e885e7058e2adc1ff8cc30379060e0c18131004205ec2ba8011038e02b40c9882b225a434c5a141838006071c597415d82ae1e32095c3df038e04aa010c1c713f5007e0bb8182803b00740ae90508037008400d86d3003d075672a8e0305f239da0e9ced7206e0be483440fb82f203ec0988a4702f203ec0018b5118ce05ec2ba8011284a20acbaf40f584ca03d2030c26500c1034613280d083a309940f141cf96122b4a021c265008502de05b8ad2839309940e4401180222b4a0aac26502a9031e13280c6839b099499a41cb84ca450205cc2650171070e1328370807f099401f41bb84ca40120dac265219506b6132833083570d3c56941a384ca45220cfc2651e9d06761328e7e8337099477a419984ca56920c7c2651b0906261328d7e83070994663418184ca3a0a0bfc2651d0105f61328df282e3099447c416f84ca4a920b5c2652e5505a61328e0882cb09941b7415f84ca0d120aec2652c850566132935282af0994c71415384ca53c20a8c2652a05053e13293ac829b0994b55414984ca5b7a0a3c26522690516132913282770994ad1413984ca565a09bc265279504ce13291b8825f099489f412d84ca4552094c2652199049e1498ad2824309940f5411d851e2b4a08dc29915a5045e14a8ad2822b0a0c569411384ca079a088c2650591043e3438ad2821b0b0c569410784ca1a62082c2650d35040e1518ad281fb099418440fb9716)))) (q (q (ReplayFast.packedGroup 6 0x561d48021038e05ccb208e63070e0bac06e801500c6044403080a0803714ec010801b003a1e3499181730486363200ec02b003a00bc01181c701fa06043e4996b044100be00e801b0a7600840e3947b274e04f40118ee7004a2ab200ec02b00360114017801d19e251ea00ec01b0056007429d8021008a020401b83050eca03ec10a84ab097e3bea017d797080900ae00c801d803614ec01081c7293e525c3238f7f0ec600ac00883a907ea009400e98130336015c694811f02fa0bc41758ede8057006ca4b87630a12140c29d8f7f026a191ca4f8069008a070401786fb005600ec05b928c8077011404484b6805701a409a94970a06142400d8045293e0704017853b1efe191c07e802b00960922017c647021a03f40c387cb23e61f243e2856d0cde1194017401b8036011c01d804d058e03f4086404d8032011c01d805a808f006c01081c719fa4d643c68763048202d201dc1c7008a1cdc758803b01ee0e24092803d0062177402394970032014425f804c80a300ec39b81c701ee3ac4092803d0062011ca4b85dd008a0142026c1870121011e03487690f0e584a01dc7370e1e03fc02285dd0076191c00c810b16ea01449ef403b8bba006c3e587370a761f1404687350f9201a40e391f3008a1e4c2818509057215b433a8465005e12d406c80dd036a011a017c04508d9006e034802f007601340338787049e00f43ca801a80cf071c3c6864b00d200ec320938b29a63674a49804d008a431c25f80511af5013601d802f0ec6071c3b490c900d20084040807b0166006e3b285090a06071c02287870e6e1f2c8f987c9024a03dc33786f5097e006a01dc02f0ec6071c3b490c90a12140c034803b02ce01ec03a918501721e1cb44891d0be21354026806681730084059c78d0486332a01dc02f0ec6071c3b490c900d2008402294770166524c3c681d10c820044665811b0382061c0e781a5007502ce0178787049e04dc011405b81fa008a017c02f292e0744011402fa9be14ec3c79617038e56a46ce90c70a761e3c3e287c900d2071c8f987cb29be585cad49497008a02cc03d802f097e5b1409280570032014407b80f90cea016c04840b3838e537c29d878f2c2e56a475880b302c203743e4802b00ae0dec8d940b3838e3ac49e28023005646ca033c0b30a5e019a051c0a301723a941788f5e81730bcc17f8e9c81473d540518e9e814b02544b381ad1b39005e0108c9f070e005a04ec18b013a15b405280ea8167046498040ab838e03e41bf966b0fd500e601c85e7024101ae03580cc815333546e481328143362c6944073823a046c0e396410042075405080731b4e038476540738042046c0ea811d038e590403980a905e603846d240a981c236aa050c0210236075408e81c72c82028403982ff05e203846eb40a18042046c0ea811d038e59040508dab01c24112050c11d038e590401082f9205a03846e9409f8166075413b81d280f301e46fe4097800e30aa048c021008a0704691408d838e067c08b406f855635a404681e300de399a046c27721560aac01290c5004209a4813838720fa0bcc84e4079811a09cc13a8e5905de02aa039c07305fe0bc481a40739daa0bcc764406f804a00841c38e771cba0bcc72a404798b201bc13c804680df38a4736826f1c7501ae050809700ad006e00d80fa803f0e041c3801e80d314ec06140638a2213f40e6813302e501662fc84a1094e06343544053838204c455140499fc640a41368e74808f3e841388e28806f09143c9402fac821e4a00ec0bd00220724063400b8272049a000c0f1005e02a40088053003a00043718667020a0ea46e1400181523974023801100a6002c0e38121001e01a40008025075203441f89591183a008401780a900920bac0018036809301bc6fb82f11ca5002e00080a9005e0162000c011015200bc023801d00d20fd41f982c700a60354082811300160034024866b01a21bb419986ef019604e4000831101d219a40c381a11f9201cc6f640018522442c00040499e3e548a00ec04700a601a400881070032012448581a901aa4e2c03181c300d60aac199824128664dd427d81210016003400e81b72cbe032424a40638022006401780690152018c1f98dc280c700440838053008e01249c580d5003202a4031806b066608cc0e180ee80d70044054802f0032370a031c0110092011c5b9801907f1011e01780690152004402380a9005e015610e801080a717b401780a90022087400885ed005e01a4054804787ea0242017c06901520044336802f032e06dc0d980f100aa014c08381050bda17840318047058e548c07481a70346072c03c806b311e039c6cb406380420e1c0c190251c49011e023801080a70ea401783cb07f201a41d48055093a0304c6f80f1005e0f2c0d981b70b2602a400895d5036214140318053013d018eaea804900c5027e00882c701da068cadf80e480ab00bc1e585930cda00442f481050f8e0154aea8fdf0171015614588f5005d014e2c080b8805f0044056802f00a615fc008858d0152329405c4053805e011433680a9002204142f485eb2c8a2dd4029802f0cda004408285e90bd6591403481b92b7e068a017c66d00d202a4008802f07520a2c1fa81050bda040a017c09f018a19b400885ed020a03b4034951b00aa0034c2782c70152) (q (ReplayFast.packedGroup 5 0x3c840098f812b5203f4204401b808a003c0df81c71f7e00f407c8f610036053c011401b804222bc7c64015808a003c0df805b0a5a003c01081c70e6e1604ad4956f22ce0172004c045001e06fc01094e9001e0022009c4d709a655bc02e400f8a76006c00787692792050c00e8023002600b407e860707ea384a009c013038e003c00e853b003600540a181db27921da4011802d070e03f40008057033a57ea00ec015001e007400980450e6e0ea41bf81c10ba9003e00a801b038e004c773800f2d4e04f41c38313004e004492c817d07ea0152013c015038e004c00e80450382076200ec1c732520a72009c027002600bc0144013838e005400d80270022054c009853b00563834395873b0b924434000803102da0fd400e40318986004408c84d500620fd41f781750a1605048c28176806300840188261003e04cc64f403180ae3b7c694819905de023a00ec1c7002a006c013801102a60084cb5801c804f005400d80450a76004c67b9907005e01c4010804500d9004e0e3801500360614017853b0056383401080132376021405f8167006e4a841f78031004e3c52018c1c7002a006c0c2853b005638348dd80bf02ce355c0e380150036061405f80312d8a059c0b1802103ae02ba01bc1c7002a006c0c2853b005638348dd80bf00625b140b3816300420c340eb8064803b000403c4013838e005400d81850042004c1d480dd06c637f40b3801c8027006c0e38015030a0084556853b0056383400d91bb010a071c00a8185005e01140b1816700625b140098645249262c403b8509059612bc04c8f83006e4a849f580bb00d500de07981dc8027071c01896c502ce058c29d802b1c1a006c8dd8085002a061401780133126021c092804f0e7613549f5910d006e02bc03b81dd002204cc00f8c36806f075c010402f8056005400d853b038e0084022876524ba522cc7387ab31aa1acc90494450382033c0ad8041005e3252015c0190056005400d853b0042011467b9907006e1d94a22806c806f005400d80450a7600ac67b9907004201b4a3982d10042011407d8f1d01620af4029402b805603740158011038e005400d81850042011405f802f053a01b2017c03102c6005400d81c70b221d947e985e3116a02ba015c01b004200640888171027500760108dfd01fa1f240544015838e0054008801b0f1a05bc9ac876319fa008406f81c700221e340b78100802b007400a8100803b071c67e853b003a00540c8401d80fe432200ac015038e33f400d853b0f1a619c0078082802b005407e81c700361e342d88072802b006c67e853b038e00849ac878d26461d8c00a85b10169) (ReplayFast.packedGroup 4 0x3c1c7838d0702005c0e3801d0f96005423e800501360f54aab81af012500161c0800f003a00543e58151071e0e341c381c7000a35d4aab80951b3a008466d80130139007607e800f8032071c1d48387002e0fd41638169003e0254012800f0e9a130c1c7801c804b00840e389670081007e0e383a90b7e22d46ee8017058e05a41fa838f070e007601081d70082135400f40178052005c0b28029004a00741104029802e006a00ec0170056006a00bc001003a00940168029001e071c01083a9070e0e041c6801700f2048c0e884c3065a1354296873b1c1a081200ec01d005100b6014801d005700941c3809b005500a6014803f044200a40e383a92d6e00d2015c02102662ab2014c0f50007071c00d8011003a0ea41c383810042011401483ff03a24d8404f818f03761bd40a3802b300204bc00180ad01d22e32015c0451f7e43940de402980360e1c01083f50146071c00d80110376009e1638018803b006c00881c701ea057400d80f5003a00441c380210f1a063c04f401d8022071c01c878c8037071c07a8115003604a405280fc803703d408a80ad01ea0e1c010936103a90056ca38008802700846a18d0305ea3362004c1c7053a003c01081c7008a06fc004812300f9002629684c9008a003c0df8021038e002400a82090036))) (q (ReplayFast.packedGroup 3 0x397401081c71c5e0bec1778e031caa03e46c78e1c801b008c00680a70006087406b800d0006029c07580bb014e0034001821d01d6005437180490dde1b0c00980d3008a548c007826d01b619940878fdb0b9e01645c64015801a000c05380eb0042006405d800f1b1a09b40958f208027003405380030046087407582450dda0064088400f80063e9c010902b05fa405a006c305014e00260198023038e0534002c00300de419c0458e4c8007008c001800502ca006a002c001000700841c380050006332a002c00f071e0e341c081c702a200140b585f1001a051404a90ed0b8e00243a5874f0f9611f4021400582a2) (q (ReplayFast.packedGroup 2 0xa74005804503821ebc0e2813f0012000c1149445015613f40b9400b801a000c005805f0045002e0068e1d001236fc0708f53023a00340058003038e03f4cb7819502b2055c3e481490f1a138408491dd012d002e00181c7002265bc0ca805f004e002a006d96b00450026011996b001a0c14004400d801a) (ReplayFast.packedGroup 1 0x716b60044056996b1cce0034005800300220fd400080048007071c00580450382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37862 : (runProg 6 (evenMask 217) (s37862,get4 s37862 0) p37862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h38 h64 h72 h78 h87 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4389 u23 23) u38 38) u87 87) u102 102)
  have u81 := (R (R (R (R Z4390 u23 23) u38 38) u87 87) u102 102)
  have u33 := (R (R (R (R Z4391 u23 23) u38 38) u87 87) u102 102)
  have u97 := (R (R (R (R Z4392 u23 23) u38 38) u87 87) u102 102)
  have u14 := (R (R (R (R (R Z5107 u23 23) u38 38) u78 78) u87 87) u102 102)
  have good : Claims4 f s37862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z7569 u30 30),(R u1 Z3 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5226 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5691,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),Z6915,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z187,Z3578,(R (R Z7733 u30 30) u92 92),Z187⟩,⟨Z1125,(R (R Z5339 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2029,Z5962,Z2029,Z2029⟩,⟨(R Z2757 u38 38),(R Z7056 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u14 Z460 14),Z3829,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1327,(R (R Z5473 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z6338,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2911 49),Z7287,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4972 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1494 93),(R (R Z5569 u23 23) u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3076,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z7619,(R u1 Z39 1)⟩,⟨Z1001,Z5245,Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R (R Z5765 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z6934,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z232 65)⟩,⟨Z1143,Z5362,Z1143,Z1143⟩,⟨(R u8 Z2058 8),Z6052,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2789,(R (R Z7179 u16 16) u30 30),Z2789,Z2789⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1356 u92 92),Z5502,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2965,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z752,Z4992,Z752,Z752⟩,⟨(R u93 Z1517 93),(R (R Z5590 u38 38) u102 102),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2476,(R (R Z6747 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u45 Z3119 45),Z7417,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z7648 u92 92),(R u65 Z71 65)⟩,⟨Z1028,Z5283,Z1028,Z1028⟩,⟨Z1867,(R (R Z5793 u38 38) u102 102),Z1867,Z1867⟩,⟨Z2669,(R (R Z6970 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z309 8),Z3716,Z7843,(R u8 Z309 8)⟩,⟨Z1238,Z5409,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6178,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),(R Z7218 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4924,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R (R Z5519 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2300 45),Z6526,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R Z7328 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5034 u38 38) u102 102),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1582,(R (R Z5627 u38 38) u102 102),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R Z6783 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3183 u30 30),(R (R Z7443 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z139,Z3522,(R (R Z7681 u64 64) u128 128),Z139⟩,⟨(R u93 Z1088 93),Z5310,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1889,(R (R Z5830 u38 38) u102 102),Z1889,Z1889⟩,⟨(R u49 Z2692 49),(R Z7003 u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3771,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1286 93),(R (R Z5430 u23 23) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2206,(R (R Z6256 u16 16) u92 92),Z2206,Z2206⟩,⟨Z2869,(R (R Z7247 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z592,Z4951,Z592,Z592⟩,⟨Z1424,(R (R Z5546 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R Z6578 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z927,(R (R Z5200 u38 38) u102 102),Z927,Z927⟩,⟨Z1630,Z5649,Z1630,Z1630⟩,⟨(R u113 Z2549 113),(R Z6850 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3236 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3351,(R Z7578 u92 92),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z989,(R (R Z5230 u23 23) u87 87),Z989,Z989⟩,⟨(R (R Z1756 u33 33) u38 38),Z5705,(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,⟨(R u113 Z2612 113),(R Z6919 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z191,Z3608,(R Z7746 u92 92),Z191⟩,⟨Z1129,Z5345,Z1129,Z1129⟩,⟨Z2038,Z5984,Z2038,Z2038⟩,⟨Z2769,(R (R Z7128 u30 30) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z475,Z3842,Z475,Z475⟩,⟨Z1338,Z5479,Z1338,Z1338⟩,⟨(R u107 Z2236 107),Z6358,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),(R Z7293 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4977 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5576 u23 23) u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3092,(R Z7393 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R (R Z7631 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1005,Z5253,Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z5771,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z6940,Z2652,Z2652⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3644,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1147,Z5380,Z1147,Z1147⟩,⟨(R u8 Z2068 8),Z6102,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),Z7189,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1361,Z5506,Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z6456 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R (R Z7310 u16 16) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z772,Z4999,Z772,Z772⟩,⟨(R u93 Z1549 93),Z5597,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2484 u128 128),Z6760,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7423,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R Z7652 u30 30),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),(R (R Z5289 u38 38) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,Z5810,Z1875,Z1875⟩,⟨Z2673,Z6978,Z2673,Z2673⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3737,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5413,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2155,(R Z6198 u30 30),Z2155,Z2155⟩,⟨Z2844,Z7227,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z556 107),Z4933,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),(R (R (R (R Z5524 u23 23) u38 38) u87 87) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,(R (R Z7333 u16 16) u92 92),Z2993,Z2993⟩⟩,⟨⟨Z894,Z5048,Z894,Z894⟩,⟨(R u93 Z1599 93),(R (R Z5631 u38 38) u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6801,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3202,(R Z7448 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3546,(R (R Z7687 u64 64) u128 128),(R u8 Z152 8)⟩,⟨Z1098,Z5324,Z1098,Z1098⟩,⟨(R u109 Z1936 109),(R (R Z5835 u38 38) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3794,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1299 93),Z5438,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2214 43),Z6294,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R Z7253 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z606,(R (R Z4958 u38 38) u102 102),Z606,Z606⟩,⟨Z1428,(R (R Z5550 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u109 Z2326 109),(R Z6590 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3035 107),(R (R Z7357 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5208 u23 23) u87 87),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5664 u38 38) u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3258 u128 128),(R Z7503 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R Z7591 u92 92),(R u65 Z24 65)⟩,⟨Z993,(R (R Z5234 u23 23) u87 87),Z993,Z993⟩,⟨(R (R Z1778 u97 97) u102 102),Z5754,(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u1 Z195 1)⟩,⟨Z1133,Z5350,Z1133,Z1133⟩,⟨Z2046,(R Z5994 u30 30),Z2046,Z2046⟩,⟨Z2778,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨Z1342,(R (R Z5485 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u107 Z2240 107),(R Z6368 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R (R Z7297 u16 16) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4982,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u93 Z1503 93),(R (R Z5580 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3102 u92 92),(R Z7401 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z7639,(R u65 Z63 65)⟩,⟨Z1009,(R (R Z5269 u38 38) u102 102),Z1009,Z1009⟩,⟨Z1841,Z5779,Z1841,Z1841⟩,⟨Z2660,(R (R Z6958 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3680,(R (R Z7832 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1215 8),Z5389,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2083,(R Z6134 u30 30),Z2083,Z2083⟩,⟨Z2819,(R Z7193 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z3882,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1384,(R (R Z5511 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2273 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2979,(R Z7318 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z776,Z5018,Z776,Z776⟩,⟨Z1556,Z5613,Z1556,Z1556⟩,⟨(R u49 Z2491 49),(R Z6765 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7429,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1042,Z5300,Z1042,Z1042⟩,⟨Z1880,(R (R Z5818 u38 38) u102 102),Z1880,Z1880⟩,⟨Z2677,Z6988,Z2677,Z2677⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3760,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5421 u23 23) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨Z2852,Z7234,Z2852,Z2852⟩⟩,⟨⟨Z565,(R (R Z4938 u23 23) u87 87),Z565,Z565⟩,⟨Z1416,(R (R Z5528 u23 23) u87 87),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6554 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R Z7341 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z907 u17 17),Z5053,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1605,Z5641,Z1605,Z1605⟩,⟨(R u49 Z2525 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u128 128),(R Z7457 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3557,(R (R (R Z7696 u64 64) u92 92) u128 128),Z161⟩,⟨Z1105,(R (R Z5331 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2017,Z5865,Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,Z5442,Z1310,Z1310⟩,⟨(R u43 Z2223 43),Z6306,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R Z7261 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z614 u92 92),Z4963,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1432,(R (R Z5558 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 Z2330 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3044 107),(R (R Z7362 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5217,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1654,Z5670,Z1654,Z1654⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R Z7525 u92 92),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3399,(R Z7598 u30 30),Z35⟩,⟨Z997,Z5241,Z997,Z997⟩,⟨(R (R Z1782 u97 97) u102 102),Z5760,(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,⟨Z2639,(R Z6928 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R Z7763 u92 92),(R u65 Z225 65)⟩,⟨Z1138,(R (R Z5355 u38 38) u102 102),Z1138,Z1138⟩,⟨Z2054,Z6014,Z2054,Z2054⟩,⟨(R Z2784 u102 102),(R Z7175 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R u43 Z2245 43),Z6394,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2959,(R Z7301 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R Z746 u16 16),Z4987,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1513 93),(R (R Z5584 u23 23) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2457 u16 16),(R Z6722 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3108 45),Z7411,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R Z7643 u30 30) u92 92),(R u65 Z67 65)⟩,⟨Z1021,Z5276,Z1021,Z1021⟩,⟨Z1858,Z5787,Z1858,Z1858⟩,⟨Z2664,(R Z6962 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3708,Z7837,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1219,(R (R Z5395 u38 38) u102 102),Z1219,Z1219⟩,⟨(R (R Z2098 u72 72) u102 102),Z6158,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2835 u87 87),(R (R Z7201 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z3886,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,(R (R Z5515 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u107 Z2277 107),Z6502,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2985,(R (R Z7322 u16 16) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z822,(R (R Z5029 u38 38) u102 102),Z822,Z822⟩,⟨(R Z1571 u78 78),Z5622,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2499 49),(R Z6774 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3179 u64 64),(R Z7434 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z7675,(R u65 Z126 65)⟩,⟨(R (R Z1067 u17 17) u29 29),Z5305,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z1885,(R (R Z5824 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z6997 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3764,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1278 u17 17),(R (R Z5426 u23 23) u87 87),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2202,(R (R Z6230 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R Z7238 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4944 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1420,(R (R Z5542 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3007 43),(R Z7345 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z922,Z5195,Z922,Z922⟩,⟨(R u93 Z1614 93),Z5645,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2529 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z177,Z3569,Z7727,Z177⟩,⟨Z1114,(R (R Z5335 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2022,Z5870,Z2022,Z2022⟩,⟨Z2734,(R Z7043 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,Z5450,Z1317,Z1317⟩,⟨(R u107 Z2227 107),Z6330,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2890 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4967 u23 23) u87 87),Z618,Z618⟩,⟨Z1436,(R (R (R (R Z5562 u23 23) u38 38) u87 87) u102 102),Z1436,Z1436⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3067,(R (R Z7366 u16 16) u30 30),Z3067,Z3067⟩⟩,⟨⟨Z971,Z5221,Z971,Z971⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5682 u38 38) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),(R Z6907 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R (R Z7556 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z7574,(R u1 Z4 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R (R (R Z5227 u23 23) u38 38) u87 87) u102 102),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1731,Z5699,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3581,(R (R Z7735 u30 30) u92 92),(R Z188 u72 72)⟩,⟨Z1126,Z5340,Z1126,Z1126⟩,⟨Z2032,(R Z5966 u16 16),Z2032,Z2032⟩,⟨(R Z2760 u38 38),(R Z7062 u16 16),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u14 Z466 14),Z3830,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1328 u30 30),Z5476,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2233 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2916,Z7288,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4974 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1495 93),(R (R Z5570 u23 23) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6690,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3077 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R (R Z7626 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1002,Z5246,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z5767 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,Z6935,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1144,Z5377,Z1144,Z1144⟩,⟨(R u8 Z2059 8),Z6088,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2792,(R Z7184 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1357 u92 92),Z5503,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2250 43),Z6450,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2968,(R Z7307 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z755,Z4993,Z755,Z755⟩,⟨(R u93 Z1518 93),Z5593,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2479,(R Z6748 u16 16),Z2479,Z2479⟩,⟨(R u109 Z3134 109),Z7419,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z87,Z3488,(R Z7649 u92 92),Z87⟩,⟨Z1031,Z5284,Z1031,Z1031⟩,⟨Z1869,(R (R Z5794 u38 38) u102 102),Z1869,Z1869⟩,⟨Z2670,Z6971,Z2670,Z2670⟩⟩,⟨⟨(R Z326 u23 23),Z3719,(R (R Z7848 u64 64) u128 128),(R Z326 u23 23)⟩,⟨Z1240,Z5410,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6186,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,Z7223,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z548 107),Z4925,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),(R (R Z5520 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,(R Z7330 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z5035 u38 38) u102 102),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1591,(R (R Z5628 u38 38) u102 102),Z1591,Z1591⟩,⟨(R u113 Z2511 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7444 u30 30) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z7682,Z141⟩,⟨(R (R Z1091 u81 81) u87 87),Z5311,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1890,(R (R Z5831 u38 38) u102 102),Z1890,Z1890⟩,⟨(R u49 Z2693 49),(R Z7005 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3773,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1287 93),Z5431,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2210 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2870,(R (R Z7248 u30 30) u92 92),Z2870,Z2870⟩⟩,⟨⟨Z593,(R (R Z4952 u23 23) u87 87),Z593,Z593⟩,⟨Z1425,(R (R Z5547 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R Z6582 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z930 u81 81),Z5203,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5650,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2550 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,(R (R Z7487 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7584,(R u65 Z19 65)⟩,⟨Z990,(R (R Z5231 u23 23) u87 87),Z990,Z990⟩,⟨Z1771,Z5706,Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z6920 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3609,(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z192 u72 72)⟩,⟨Z1130,Z5347,Z1130,Z1130⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨Z2771,(R Z7131 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z477 14),Z3847,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1339,Z5480,Z1339,Z1339⟩,⟨(R u107 Z2237 107),(R Z6362 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),(R Z7294 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4978 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5577 u23 23) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6702,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z7632 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1006,Z5255,Z1006,Z1006⟩,⟨(R Z1833 u97 97),Z5776,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2653,Z6942,Z2653,Z2653⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3651,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1201,Z5381,Z1201,Z1201⟩,⟨(R u8 Z2069 8),Z6110,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2815,Z7190,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z516 43),Z3879,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1362,Z5507,Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R Z6458 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R (R Z7311 u16 16) u30 30),Z2975,Z2975⟩⟩,⟨⟨Z773,Z5000,Z773,Z773⟩,⟨(R u93 Z1550 93),(R (R Z5609 u38 38) u102 102),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2485 u128 128),Z6762,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3143 109),(R Z7424 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7653 u30 30),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),(R (R Z5290 u38 38) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1876,Z5811,Z1876,Z1876⟩,⟨Z2674,Z6980,Z2674,Z2674⟩⟩,⟨⟨(R Z348 u72 72),Z3756,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1249 u87 87),Z5414,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2175,Z6202,Z2175,Z2175⟩,⟨Z2846,(R Z7228 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z557 107),Z4934,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),(R (R Z5525 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6542 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,(R (R Z7334 u16 16) u30 30),Z2994,Z2994⟩⟩,⟨⟨(R Z904 u17 17),Z5049,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1601 93),Z5637,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2522,(R (R Z6805 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3203,(R Z7449 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3547,(R Z7691 u92 92),(R u8 Z158 8)⟩,⟨Z1099,(R (R Z5327 u23 23) u87 87),Z1099,Z1099⟩,⟨(R (R Z1939 u97 97) u102 102),(R (R Z5837 u38 38) u102 102),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3795,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1304 u81 81),Z5439,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u43 Z2217 43),Z6296,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R Z7255 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z609,Z4960,Z609,Z609⟩,⟨Z1429,(R (R (R (R Z5551 u23 23) u38 38) u87 87) u102 102),Z1429,Z1429⟩,⟨(R u109 Z2327 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),(R (R Z7358 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z934 u81 81),Z5209,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5666,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6892 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3260 u128 128),Z7506,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R Z7593 u92 92),(R u65 Z25 65)⟩,⟨Z994,Z5235,Z994,Z994⟩,⟨(R (R Z1779 u97 97) u102 102),Z5756,(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,⟨Z2626,(R Z6925 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R Z7759 u92 92),(R u1 Z200 1)⟩,⟨Z1134,Z5351,Z1134,Z1134⟩,⟨Z2047,(R Z5996 u30 30),Z2047,Z2047⟩,⟨(R Z2781 u102 102),(R (R Z7151 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z489,Z3860,Z489,Z489⟩,⟨Z1343,(R (R Z5486 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u107 Z2241 107),Z6370,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R (R Z7298 u16 16) u30 30),Z2949,Z2949⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4983 u38 38) u102 102),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u93 Z1506 93),(R (R Z5581 u23 23) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6716,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7405,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z7640,(R u65 Z64 65)⟩,⟨Z1016,Z5271,Z1016,Z1016⟩,⟨Z1850,Z5780,Z1850,Z1850⟩,⟨Z2661,Z6959,Z2661,Z2661⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3684,Z7833,(R (R Z296 u72 72) u102 102)⟩,⟨Z1216,(R (R Z5391 u38 38) u102 102),Z1216,Z1216⟩,⟨Z2092,Z6138,Z2092,Z2092⟩,⟨Z2821,Z7196,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z525 43),Z3883,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1385,(R (R Z5512 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u107 Z2274 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2982,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z809,(R (R Z5021 u38 38) u102 102),Z809,Z809⟩,⟨Z1558,Z5614,Z1558,Z1558⟩,⟨(R u49 Z2492 49),(R Z6766 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7430,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R (R Z7666 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R (R (R Z1063 u17 17) u23 23) u29 29),Z5301,(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,⟨Z1881,(R (R Z5819 u38 38) u102 102),Z1881,Z1881⟩,⟨Z2678,Z6990,Z2678,Z2678⟩⟩,⟨⟨(R Z352 u87 87),Z3761,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1254,(R (R (R (R Z5423 u23 23) u38 38) u87 87) u102 102),Z1254,Z1254⟩,⟨Z2199,Z6220,Z2199,Z2199⟩,⟨Z2853,Z7235,Z2853,Z2853⟩⟩,⟨⟨Z573,Z4939,Z573,Z573⟩,⟨Z1417,(R (R Z5529 u23 23) u87 87),Z1417,Z1417⟩,⟨(R u109 Z2314 109),(R Z6556 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z908 u17 17),Z5054,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1608,Z5642,Z1608,Z1608⟩,⟨(R u49 Z2526 49),(R Z6829 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u128 128),(R Z7459 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3559,(R (R (R Z7704 u30 30) u64 64) u128 128),Z165⟩,⟨Z1107,(R (R (R (R Z5332 u23 23) u38 38) u87 87) u102 102),Z1107,Z1107⟩,⟨Z2018,Z5866,Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3811,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1311,Z5445,Z1311,Z1311⟩,⟨(R u43 Z2224 43),(R Z6310 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),(R Z7262 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4964,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1433,(R (R (R (R Z5559 u23 23) u38 38) u87 87) u102 102),Z1433,Z1433⟩,⟨(R u45 Z2332 45),Z6634,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3045 107),(R (R Z7363 u16 16) u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5218,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1659,Z5673,Z1659,Z1659⟩,⟨(R u113 Z2558 113),Z6904,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,(R Z7526 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7601 u30 30),(R u1 Z36 1)⟩,⟨Z998,Z5242,Z998,Z998⟩,⟨(R u43 Z1789 43),(R (R Z5761 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R Z6930 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R Z7764 u92 92),(R u65 Z226 65)⟩,⟨Z1139,Z5358,Z1139,Z1139⟩,⟨Z2055,Z6018,Z2055,Z2055⟩,⟨(R Z2785 u102 102),(R Z7176 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨Z1353,Z5499,Z1353,Z1353⟩,⟨(R u43 Z2246 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2960,(R Z7302 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z747 u16 16),Z4988,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1514 93),(R (R Z5585 u23 23) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3111 45),Z7412,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R Z7645 u92 92),(R u65 Z68 65)⟩,⟨Z1022,(R (R Z5277 u38 38) u102 102),Z1022,Z1022⟩,⟨Z1862,(R (R Z5789 u38 38) u102 102),Z1862,Z1862⟩,⟨Z2665,Z6965,Z2665,Z2665⟩⟩,⟨⟨Z300,Z3710,(R (R Z7839 u64 64) u128 128),Z300⟩,⟨(R u8 Z1220 8),(R (R Z5396 u38 38) u102 102),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z6166 u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2836 u87 87),Z7215,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z532 43),Z4921,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1400,(R (R Z5516 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u107 Z2278 107),Z6506,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2986,(R (R Z7323 u16 16) u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5030 u38 38) u102 102),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1572,Z5623,Z1572,Z1572⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6775 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7438,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R (R Z7677 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),Z5306,(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z1886,(R (R Z5825 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2686 49),(R Z6999 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3765,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z5427 u23 23) u87 87),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2203,(R (R Z6232 u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2865 u64 64),Z7242,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4946,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,(R (R (R (R Z5543 u23 23) u38 38) u87 87) u102 102),Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3009 43),(R Z7347 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z923,Z5196,Z923,Z923⟩,⟨Z1617,Z5646,Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6843 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3232 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z181,Z3570,Z7728,Z181⟩,⟨Z1122,(R (R Z5336 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2025,Z5871,Z2025,Z2025⟩,⟨Z2736,(R Z7053 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5451,Z1321,Z1321⟩,⟨(R u107 Z2228 107),Z6332,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2891 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4969 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1437,(R (R (R (R Z5563 u23 23) u38 38) u87 87) u102 102),Z1437,Z1437⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6674,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7368 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z972,(R (R Z5222 u23 23) u87 87),Z972,Z972⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5684 u38 38) u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6908 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3322,(R (R Z7560 u64 64) u128 128),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7576,(R u1 Z8 1)⟩,⟨(R Z986 u81 81),(R (R Z5228 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1754 u33 33) u38 38),Z5700,(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,⟨(R u113 Z2604 113),(R Z6917 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3583,(R (R Z7739 u30 30) u92 92),(R Z189 u72 72)⟩,⟨Z1127,Z5343,Z1127,Z1127⟩,⟨Z2034,Z5972,Z2034,Z2034⟩,⟨Z2762,(R Z7108 u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z471 14),Z3832,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1330 u30 30),Z5477,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4975 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1496 93),(R (R Z5571 u23 23) u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6694,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3078 u64 64),(R Z7388 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z7628,(R u1 Z41 1)⟩,⟨Z1003,Z5248,Z1003,Z1003⟩,⟨(R u107 Z1819 107),Z5769,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,(R Z6936 u92 92),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1145,Z5378,Z1145,Z1145⟩,⟨Z2066,(R (R Z6098 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2795,(R Z7186 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1359 u92 92),Z5504,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2251 43),Z6452,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2970,(R Z7308 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z758,(R (R Z4994 u38 38) u102 102),Z758,Z758⟩,⟨(R u93 Z1546 93),Z5595,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2482 u128 128),Z6753,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3137 109),Z7421,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z7650 u92 92),Z88⟩,⟨Z1034,(R (R Z5285 u38 38) u102 102),Z1034,Z1034⟩,⟨Z1870,(R (R Z5795 u38 38) u102 102),Z1870,Z1870⟩,⟨Z2671,(R Z6972 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z341,Z3733,(R (R Z7851 u64 64) u128 128),Z341⟩,⟨Z1242,Z5411,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6190,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,Z7225,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4929 u38 38) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),(R (R Z5522 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5045,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5629 u38 38) u102 102),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3191,(R Z7445 u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3525,Z7683,(R u8 Z146 8)⟩,⟨Z1095,Z5312,Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R (R Z5832 u38 38) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7007 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3774,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1292 93),Z5434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2212 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7249 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z596,Z4953,Z596,Z596⟩,⟨Z1426,(R (R Z5548 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u109 Z2324 109),(R Z6584 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3031 107),(R (R Z7354 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z931 u81 81),Z5206,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5651,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3250,(R (R Z7488 u64 64) u128 128),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7586,(R u65 Z20 65)⟩,⟨Z991,(R (R Z5232 u23 23) u87 87),Z991,Z991⟩,⟨Z1772,Z5707,Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R Z6921 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z193 u72 72)⟩,⟨Z1131,Z5348,Z1131,Z1131⟩,⟨Z2043,(R Z5990 u92 92),Z2043,Z2043⟩,⟨Z2773,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z478 14),Z3854,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1340,(R (R Z5482 u38 38) u102 102),Z1340,Z1340⟩,⟨(R u107 Z2238 107),(R Z6364 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7295 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4979,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u93 Z1500 93),(R (R Z5578 u23 23) u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6706 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R Z7633 u92 92),(R u1 Z45 1)⟩,⟨Z1007,Z5256,Z1007,Z1007⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨Z2654,Z6944,Z2654,Z2654⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3654,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1212,(R (R Z5382 u38 38) u102 102),Z1212,Z1212⟩,⟨Z2080,Z6112,Z2080,Z2080⟩,⟨Z2816,Z7191,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z519 43),Z3880,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1365,Z5508,Z1365,Z1365⟩,⟨(R u107 Z2271 107),(R Z6460 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2976,(R Z7315 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z774,Z5001,Z774,Z774⟩,⟨(R u93 Z1552 93),Z5611,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2486 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3145 109),(R Z7425 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7656 u30 30),(R u1 Z104 1)⟩,⟨(R Z1040 u92 92),(R (R Z5291 u38 38) u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1877,Z5813,Z1877,Z1877⟩,⟨Z2675,(R (R Z6981 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3758,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5418 u23 23) u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2176,Z6206,Z2176,Z2176⟩,⟨Z2847,(R Z7229 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z558 107),Z4935,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R (R Z5526 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u45 Z2311 45),(R Z6550 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2995,(R Z7337 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R Z905 u17 17),Z5050,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1602 93),Z5638,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2523 49),(R Z6819 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3205 u128 128),(R Z7451 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3553,(R Z7693 u92 92),(R u8 Z159 8)⟩,⟨Z1101,(R (R Z5328 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1996,Z5849,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7023,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3799,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨(R u43 Z2221 43),Z6300,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z612 u92 92),Z4961,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1430,(R (R Z5555 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2328 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3041 107),(R (R Z7360 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,Z5210,Z936,Z936⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5667,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),Z7507,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R Z7595 u92 92),(R u65 Z28 65)⟩,⟨Z995,Z5237,Z995,Z995⟩,⟨(R (R Z1780 u97 97) u102 102),Z5757,(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,⟨Z2628,(R Z6926 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R Z7760 u92 92),(R u1 Z206 1)⟩,⟨Z1135,Z5353,Z1135,Z1135⟩,⟨Z2048,Z6002,Z2048,Z2048⟩,⟨Z2782,(R Z7173 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1350,(R (R Z5487 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u43 Z2243 43),Z6374,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z7299 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4985,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u93 Z1507 93),(R (R Z5582 u23 23) u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2435,Z6717,Z2435,Z2435⟩,⟨(R (R Z3104 u92 92) u128 128),Z7406,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7641,(R u65 Z65 65)⟩,⟨Z1018,Z5274,Z1018,Z1018⟩,⟨Z1853,Z5783,Z1853,Z1853⟩,⟨Z2662,Z6960,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3688,Z7834,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1217 8),(R (R Z5392 u38 38) u102 102),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2096 u102 102),Z6152,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2827,Z7198,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z528 43),Z3884,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1386,(R (R (R (R Z5513 u23 23) u38 38) u87 87) u102 102),Z1386,Z1386⟩,⟨(R u107 Z2275 107),(R Z6494 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,(R Z7320 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z810,Z5024,Z810,Z810⟩,⟨Z1560,Z5615,Z1560,Z1560⟩,⟨(R u49 Z2495 49),(R Z6767 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z7673,(R u65 Z118 65)⟩,⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z5303,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,⟨Z1882,(R (R Z5821 u38 38) u102 102),Z1882,Z1882⟩,⟨Z2679,(R (R Z6991 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z354 8),Z3762,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1275 u17 17) u29 29),(R (R Z5424 u23 23) u87 87),(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2200,Z6222,Z2200,Z2200⟩,⟨Z2856,Z7236,Z2856,Z2856⟩⟩,⟨⟨Z579,Z4940,Z579,Z579⟩,⟨Z1418,(R (R Z5530 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R Z6558 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R Z7343 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨(R u93 Z1610 93),Z5643,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2527 49),Z6835,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3209,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z175,Z3560,Z7723,Z175⟩,⟨Z1108,(R (R Z5333 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2020,Z5867,Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5446 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R Z6312 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),(R Z7263 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4965,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1434,(R (R (R (R Z5560 u23 23) u38 38) u87 87) u102 102),Z1434,Z1434⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6638,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3047,(R (R Z7364 u16 16) u30 30),Z3047,Z3047⟩⟩,⟨⟨(R Z960 u17 17),Z5219,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1665,Z5675,Z1665,Z1665⟩,⟨Z2574,Z6905,Z2574,Z2574⟩,⟨Z3318,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3417,(R Z7603 u30 30),(R u1 Z37 1)⟩,⟨Z999,Z5243,Z999,Z999⟩,⟨(R u43 Z1793 43),(R (R Z5762 u38 38) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2646,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z227 65)⟩,⟨Z1140,Z5360,Z1140,Z1140⟩,⟨(R u8 Z2056 8),Z6022,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2786 u102 102),(R Z7177 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨(R Z1354 u92 92),Z5500,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2247 43),Z6436,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2962,(R Z7303 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z748 u16 16),Z4989,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1515 93),(R (R Z5586 u23 23) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3113 45),(R Z7413 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R Z7646 u92 92),(R u65 Z69 65)⟩,⟨Z1025,Z5280,Z1025,Z1025⟩,⟨Z1863,(R (R Z5791 u38 38) u102 102),Z1863,Z1863⟩,⟨Z2666,Z6967,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z302 8),Z3713,(R (R Z7841 u64 64) u128 128),(R u8 Z302 8)⟩,⟨(R u8 Z1221 8),Z5402,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),(R (R Z6168 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2837 u87 87),Z7216,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4922,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1401,(R (R Z5517 u23 23) u87 87),Z1401,Z1401⟩,⟨Z2294,Z6518,Z2294,Z2294⟩,⟨Z2987,(R Z7325 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5032 u38 38) u102 102),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1578,Z5624,Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z6777 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7440,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,Z7678,(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5308,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1887,(R (R Z5828 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u49 Z2687 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3767,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1281 93),(R (R Z5428 u23 23) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2204,(R Z6236 u16 16),Z2204,Z2204⟩,⟨(R Z2866 u64 64),Z7244,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4947,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1422,(R (R Z5544 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u109 Z2320 109),(R Z6570 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3011 43),(R Z7349 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z924,Z5198,Z924,Z924⟩,⟨(R Z1623 u87 87),Z5647,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2531 49),(R Z6846 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3234 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z182,Z3572,(R (R Z7729 u64 64) u128 128),Z182⟩,⟨Z1123,(R (R Z5337 u23 23) u87 87),Z1123,Z1123⟩,⟨Z2026,Z5872,Z2026,Z2026⟩,⟨Z2745,(R Z7054 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z455,Z3825,Z455,Z455⟩,⟨Z1322,Z5452,Z1322,Z1322⟩,⟨(R u107 Z2229 107),Z6334,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u128 128),Z7283,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4970 u23 23) u87 87),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1438,(R (R (R (R Z5564 u23 23) u38 38) u87 87) u102 102),Z1438,Z1438⟩,⟨(R u109 Z2356 109),Z6682,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z982,(R (R Z5223 u23 23) u87 87),Z982,Z982⟩,⟨(R Z1675 u128 128),(R (R Z5685 u38 38) u102 102),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2588 49),Z6910,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3324,Z7567,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R (R Z7577 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5229 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1755 u33 33),Z5701,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2605 113),(R Z6918 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3585,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z190 u72 72)⟩,⟨Z1128,(R (R Z5344 u38 38) u102 102),Z1128,Z1128⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨Z2764,(R (R Z7117 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z472 14),Z3833,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1332 u30 30),Z5478,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2235 107),Z6356,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4976 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5572 u23 23) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3080,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R (R Z7629 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5250 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z5770,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R Z6937 u30 30),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3641,(R (R (R Z7786 u30 30) u64 64) u128 128),Z247⟩,⟨Z1146,Z5379,Z1146,Z1146⟩,⟨(R u8 Z2067 8),(R (R Z6100 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2804,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z511 u78 78),Z3876,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z5505,Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R Z6454 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2972,(R Z7309 u16 16),Z2972,Z2972⟩⟩,⟨⟨Z767,Z4997,Z767,Z767⟩,⟨(R u93 Z1547 93),Z5596,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2483,(R Z6754 u92 92),Z2483,Z2483⟩,⟨(R u109 Z3139 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u1 Z89 1)⟩,⟨(R Z1036 u92 92),(R (R Z5288 u38 38) u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1873,Z5807,Z1873,Z1873⟩,⟨Z2672,(R Z6973 u30 30),Z2672,Z2672⟩⟩,⟨⟨Z344,Z3735,Z344,Z344⟩,⟨Z1245,Z5412,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R (R Z7226 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z554 107),Z4932,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R (R Z5523 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2307 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2992,(R Z7332 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z883,Z5047,Z883,Z883⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z5630 u38 38) u102 102),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u113 Z2515 113),(R Z6796 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3201,(R Z7447 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z149,Z3545,(R (R Z7684 u64 64) u128 128),Z149⟩,⟨Z1096,(R (R Z5313 u23 23) u87 87),Z1096,Z1096⟩,⟨(R u109 Z1931 109),(R (R Z5834 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3793,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1293 93),(R (R Z5435 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2213 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z7251 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z602,Z4954,Z602,Z602⟩,⟨Z1427,(R (R Z5549 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z6586 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R (R Z7356 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z932 u81 81),Z5207,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5652,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3255,(R Z7502 u92 92),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R Z7587 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z992,(R (R Z5233 u23 23) u87 87),Z992,Z992⟩,⟨Z1777,(R (R Z5753 u38 38) u102 102),Z1777,Z1777⟩,⟨(R u113 Z2616 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3614,(R Z7757 u92 92),Z194⟩,⟨Z1132,Z5349,Z1132,Z1132⟩,⟨Z2044,(R Z5992 u92 92),Z2044,Z2044⟩,⟨Z2775,(R Z7139 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨Z1341,(R (R Z5483 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R Z6366 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z7296 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4981,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u93 Z1501 93),(R (R Z5579 u23 23) u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7399,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7638,(R u65 Z62 65)⟩,⟨Z1008,Z5257,Z1008,Z1008⟩,⟨Z1840,Z5778,Z1840,Z1840⟩,⟨Z2659,(R (R Z6945 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3656,(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u8 Z1213 8),Z5385,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2081,(R Z6132 u92 92),Z2081,Z2081⟩,⟨Z2818,(R Z7192 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z521 43),Z3881,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1383,(R (R Z5509 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2272 107),Z6476,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2978,(R Z7316 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z775,Z5015,Z775,Z775⟩,⟨(R u93 Z1554 93),Z5612,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2490 49),(R Z6764 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7428,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7658 u30 30),(R u65 Z115 65)⟩,⟨(R Z1041 u92 92),Z5296,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1879,Z5816,Z1879,Z1879⟩,⟨Z2676,(R Z6982 u92 92),Z2676,Z2676⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3759,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5419 u23 23) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2177,Z6214,Z2177,Z2177⟩,⟨Z2850,Z7233,Z2850,Z2850⟩⟩,⟨⟨Z559,Z4936,Z559,Z559⟩,⟨Z1414,(R (R Z5527 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z6552 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2996,(R Z7339 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R Z906 u17 17),Z5052,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1604,Z5640,Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3555,(R Z7695 u92 92),(R u8 Z160 8)⟩,⟨Z1102,(R (R Z5330 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2006,Z5864,Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3800,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1309,Z5441,Z1309,Z1309⟩,⟨(R u43 Z2222 43),Z6304,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R Z7259 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z613,Z4962,Z613,Z613⟩,⟨Z1431,(R (R Z5557 u23 23) u87 87),Z1431,Z1431⟩,⟨Z2329,Z6622,Z2329,Z2329⟩,⟨(R u107 Z3042 107),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5214 u38 38) u102 102),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1653,Z5669,Z1653,Z1653⟩,⟨(R u113 Z2556 113),(R Z6901 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3262 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3395,(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z996,(R (R Z5239 u38 38) u102 102),Z996,Z996⟩,⟨(R Z1781 u97 97),Z5758,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2633,(R Z6927 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z221 65)⟩,⟨Z1137,Z5354,Z1137,Z1137⟩,⟨Z2049,Z6010,Z2049,Z2049⟩,⟨(R Z2783 u102 102),(R Z7174 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1351,Z5492,Z1351,Z1351⟩,⟨(R u43 Z2244 43),Z6386,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R Z7300 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z724,Z4986,Z724,Z724⟩,⟨(R u93 Z1509 93),(R (R Z5583 u23 23) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2456 u64 64),(R Z6721 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3105,(R (R Z7410 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7642 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1019,Z5275,Z1019,Z1019⟩,⟨Z1856,Z5786,Z1856,Z1856⟩,⟨Z2663,(R Z6961 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3707,(R (R Z7836 u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨(R u8 Z1218 8),(R (R Z5393 u38 38) u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6154,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2830,Z7200,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),Z3885,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1398,(R (R Z5514 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u107 Z2276 107),(R Z6498 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,(R Z7321 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z813,Z5028,Z813,Z813⟩,⟨Z1563,Z5621,Z1563,Z1563⟩,⟨(R u49 Z2496 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3163,(R (R Z7433 u64 64) u128 128),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,Z7674,(R u65 Z125 65)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5304,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1884,(R (R Z5822 u38 38) u102 102),Z1884,Z1884⟩,⟨Z2680,(R (R Z6992 u30 30) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1276 u17 17) u29 29),(R (R Z5425 u23 23) u87 87),(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨Z2201,Z6226,Z2201,Z2201⟩,⟨Z2859,(R (R Z7237 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z586 u16 16),Z4943,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,(R (R Z5531 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2316 109),(R Z6562 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),(R (R Z7344 u16 16) u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z921,(R (R Z5194 u23 23) u87 87),Z921,Z921⟩,⟨(R u93 Z1611 93),Z5644,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2528 49),Z6837,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3210 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z176,Z3564,Z7724,Z176⟩,⟨Z1111,(R (R Z5334 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨Z2731,(R (R Z7036 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),Z3817,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,Z5449,Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R Z6314 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4966 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1435,(R (R (R (R Z5561 u23 23) u38 38) u87 87) u102 102),Z1435,Z1435⟩,⟨(R u45 Z2335 45),Z6646,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R Z7365 u16 16) u30 30),Z3052,Z3052⟩⟩,⟨⟨Z970,Z5220,Z970,Z970⟩,⟨(R Z1672 u92 92),Z5679,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2575,Z6906,Z2575,Z2575⟩,⟨Z3319,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3418,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1000,Z5244,Z1000,Z1000⟩,⟨(R Z1807 u33 33),(R (R Z5764 u38 38) u102 102),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨Z2647,Z6933,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z231 65),Z3633,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z231 65)⟩,⟨Z1142,Z5361,Z1142,Z1142⟩,⟨Z2057,Z6044,Z2057,Z2057⟩,⟨Z2787,(R (R Z7178 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1355 u92 92),Z5501,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R Z7305 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z749 u16 16),Z4990,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1516 93),Z5588,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6739 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),(R Z7414 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7647 u92 92),(R u65 Z70 65)⟩,⟨Z1027,Z5282,Z1027,Z1027⟩,⟨Z1866,(R (R Z5792 u38 38) u102 102),Z1866,Z1866⟩,⟨Z2667,Z6969,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z305 8),Z3715,(R (R Z7842 u64 64) u128 128),(R u8 Z305 8)⟩,⟨(R Z1223 u23 23),Z5405,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R (R Z2101 u72 72) u102 102),Z6174,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2838 u87 87),(R Z7217 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4923 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R (R Z5518 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6520,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,(R Z7327 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z5033 u38 38) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1579,(R (R Z5625 u38 38) u102 102),Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7442,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7679,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5309,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1888,(R (R Z5829 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7002 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3769,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1284,(R (R Z5429 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2205,(R Z6252 u16 16),Z2205,Z2205⟩,⟨Z2867,Z7246,Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),Z4950,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1423,(R (R Z5545 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u109 Z2321 109),(R Z6574 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3016 43),(R Z7351 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z926,Z5199,Z926,Z926⟩,⟨Z1625,Z5648,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3235 u64 64),Z7484,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z183,Z3575,(R (R Z7732 u64 64) u128 128),Z183⟩,⟨Z1124,(R (R Z5338 u23 23) u87 87),Z1124,Z1124⟩,⟨Z2028,Z5960,Z2028,Z2028⟩,⟨Z2749,(R Z7055 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨Z1323,Z5453,Z1323,Z1323⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),Z7284,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (R (R Z4971 u23 23) u38 38) u87 87) u102 102),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5565 u23 23) u38 38) u87 87) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3075 u64 64),(R Z7379 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5225 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5686 u38 38) u102 102),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2591 49),Z6913,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,(R Z7568 u92 92),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37862 ok37862)
