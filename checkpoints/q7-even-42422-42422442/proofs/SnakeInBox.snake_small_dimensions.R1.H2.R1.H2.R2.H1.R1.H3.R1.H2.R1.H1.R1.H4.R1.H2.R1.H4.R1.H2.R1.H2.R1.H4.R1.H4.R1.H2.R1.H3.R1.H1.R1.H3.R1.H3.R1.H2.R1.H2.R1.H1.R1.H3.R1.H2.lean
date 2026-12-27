import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 140753058922600) (lf 57349)) (node (lf 10551960982613777399830) (lf 131954483085424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 131953878990960) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 127558315409512) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899086345) (lf 3441009) (lf 8781713142954398154832) (lf 4899086345)) (node (lf 7046897673) (lf 819749699845537808) (lf 7046897673) (lf 7046897673)) (node (lf 61028197556239) (lf 131953475846240) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 1004410481391730744) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 102264782217240) (lf 10671480971) (lf 10671480971)) (node (lf 102816619602099) (lf 918828892184739864) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 927851487286640712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 8560081958509419560968) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136316053) (lf 100067638272054) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532897432) (lf 918833290633904158) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956932425629850) (lf 1099000913752653832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249059008) (lf 1044923084413141012) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8707691955289546227748) (lf 1204363)) (node (lf 105563922088080) (lf 131954483134576) (lf 105563922088080) (lf 105563922088080)) (node (lf 128107668971721) (lf 1144026467081896012) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161865) (lf 1071979317867429924) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 1080962876280012816) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523155985) (lf 1080969475899916342) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 1062957271447396420) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398541) (lf 107213927727134) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025331) (lf 837769596450029592) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777863) (lf 1144030866470584404) (lf 1777863) (lf 1777863)) (node (lf 1040503) (lf 8707908112678497615880) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 116561320247380) (lf 10671562903) (lf 10671562903)) (node (lf 141300197695649) (lf 900822190659272734) (lf 141300197695649) (lf 141300197695649)) (node (lf 942181) (lf 116009215311886) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 1044925284241702948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 828759092620623920) (lf 9463472261)) (node (lf 125906229436549) (lf 116559172075604) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772262603) (lf 100067638509622) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 140752454991910) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957189) (lf 98965710462992) (lf 1140957189) (lf 1140957189)) (node (lf 16040468651) (lf 900825488254631952) (lf 16040468651) (lf 16040468651)) (node (lf 62128917192721) (lf 1080963973644025910) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 6493884492663606050824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114909770817677) (lf 918841536971112478) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 927847086555775000) (lf 31339772796967) (lf 31339772796967)) (node (lf 729173) (lf 954875277631717452) (lf 729173) (lf 729173)) (node (lf 1693418338057388088) (lf 140748226920460) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560971784) (lf 105565330628662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 927828391100006430) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 950356288330924052) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 936842191719497770) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 8781713125362212110384) (lf 10134560903)) (node (lf 7046750245) (lf 7526956208386795044880) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 131954281709680) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1004403883784994864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 107212048171024) (lf 1171471) (lf 1171471)) (node (lf 167133284016144) (lf 9371900831738748370960) (lf 167133284016144) (lf 167133284016144)) (node (lf 1080978823225868432) (lf 927853685907243084) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419347121) (lf 140748226887688) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013707411) (lf 12483657795) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277846) (lf 1080947480969609240) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1007643) (lf 122606285029384) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 1153055654421626892) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161560200) (lf 12886425763) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302198343) (lf 139650057732222) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 140751649538068) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 1062950677867495480) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 140753461575790) (lf 90119)) (node (lf 88521357582479) (lf 109964048269347) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135164195684672269221896) (lf 113262583971918) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 3359091) (lf 8781713156148537688168) (lf 110510650499207)) (node (lf 163834346430498) (lf 954857688666898448) (lf 163834346430498) (lf 163834346430498)) (node (lf 100949364644900102929465358) (lf 900822192269885494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 1044957721445335096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892706439) (lf 105563317100568) (lf 13892706439) (lf 13892706439)) (node (lf 133603213615283) (lf 1080958478770372632) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002017000365523092) (lf 1144024269400817736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679253) (lf 8560117987306438590472) (lf 7852679253) (lf 7852679253))) (node (node (lf 954862087250813074) (lf 12483723331) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816283967642) (lf 1080962877219536926) (lf 102816283967642) (lf 102816283967642)) (node (lf 778319) (lf 122606285062156) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 8560081965106489327636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1153049058962374692) (lf 1597587)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 8560262142083443769540) (lf 1144027566593523790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033582820) (lf 950352991003951142) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 7822239221555506102288) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 9371846809433940754486) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062977069569114216) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750796) (lf 107214464598046) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 8855256894083166552088) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023635) (lf 7600977402648716738632) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 720654015100207116) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 131953475846179) (lf 12282159251) (lf 12282159251)) (node (lf 140750441873568) (lf 102265185370142) (lf 140750441873568) (lf 140750441873568)) (node (lf 106994141370981130044981282) (lf 950352989393338382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 140748495519780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 9002839867066505691184) (lf 10000375941)) (node (lf 1026919682161262724) (lf 1080980471888609364) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 109963646500936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1004403883382341674) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 819734300642795536) (lf 95117487743115) (lf 95117487743115)) (node (lf 11476983951) (lf 105562780729360) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595529) (lf 112163072458828) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 7674485120582419595272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114910844690577) (lf 107212987695134) (lf 114910844690577) (lf 114910844690577)) (node (lf 93696104730989123407855638) (lf 1144019868669952024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 954876377143345230) (lf 6510288921) (lf 6510288921)) (node (lf 1007731) (lf 9002776796880513089548) (lf 1007731) (lf 1007731))) (node (node (lf 101715631349909) (lf 927848737836482614) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111747322053) (lf 1080950779504492574) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1004403881905946644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 882802294725836848) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 8560226100085774745656) (lf 11208351879)) (node (lf 3825524745) (lf 8855121781696298680336) (lf 3825524745) (lf 3825524745)) (node (lf 130305886822541) (lf 1080973873812209736) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 950373882396278832) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789811215) (lf 711652308504789016) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 810734804546076696) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 1144026468021420108) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014928) (lf 7674584199774221926408) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 12886310979) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 819749700785061918) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1004393985495842824) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 828750301896310798) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579283) (lf 112162668904483) (lf 10671579283) (lf 10671579283)) (node (lf 13893181639) (lf 918834391085056054) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 122606687879206) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 17181179966) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 8560036937906308562980) (lf 1138821)) (node (lf 999887088878010510) (lf 112163273834572) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595147973) (lf 139650863038590) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1004403882979688484) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 3375481) (lf 1153055660864077932) (lf 110511187435657)) (node (lf 11611234443) (lf 819754097892048912) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 102266795982902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 1071979319209607224) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 918841536568459288) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213598867) (lf 105565197107224) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 1080976073640771660) (lf 680007) (lf 680007)) (node (lf 134705544077493) (lf 936823494652968968) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1677910035) (lf 12886376515) (lf 1677910035) (lf 1677910035)) (node (lf 1126002723126591642) (lf 7379517371482252951582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 1004396184787566604) (lf 2089183) (lf 2089183)) (node (lf 3260675) (lf 1153051256911921172) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769480) (lf 131952938975328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957033566408) (lf 122606687076390) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10403045515) (lf 107214597963811) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 105565599694864) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 9371864823832450269238) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1099005867393450088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417992845) (lf 878301993499017246) (lf 88520417992845) (lf 88520417992845)) (node (lf 828761849185206420) (lf 918836588766134296) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826967) (lf 8855365006862502707272) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 747685508469276684) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 139650057658494) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1597507) (lf 918839887703670814) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 140752454795278) (lf 1876163) (lf 1876163)) (node (lf 3424531) (lf 936839992696242214) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 8560226095687728234544) (lf 13221666949)) (node (lf 12282290311) (lf 131954482479200) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 12483723360) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 1062965521945559082) (lf 7315742797) (lf 7315742797))) (node (node (lf 112709673787525) (lf 102265521307664) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768433111182) (lf 7600959357463881646096) (lf 96768433111182) (lf 96768433111182)) (node (lf 114912724066449) (lf 131954281758832) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074417) (lf 747685508200841224) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252850316) (lf 1144021518340046878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 918817893310365720) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1144027563506270286) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 8560090967907697573900) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715631349897) (lf 954870335600754742) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111478853765) (lf 12483723436) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 950373880517230612) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1071953479075741744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 9003056044246666379320) (lf 7305658333200028598407)) (node (lf 3288637449) (lf 6715326490739862650896) (lf 3288637449) (lf 3288637449)) (node (lf 8707800064226900869260) (lf 1144026467618766924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1071972721602969648) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 107213927677976) (lf 9731956875) (lf 9731956875)) (node (lf 132504104607917) (lf 7822131139562495524888) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1144027567533047886) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 6789149491433807593480) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5704458261) (lf 113262785298510) (lf 5704458261) (lf 5704458261)) (node (lf 466969) (lf 927836091842150430) (lf 466969) (lf 466969)) (node (lf 2056415) (lf 1004403881100640264) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 9002839848374808018958) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12550627467) (lf 116560715481123) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 1080963977670688822) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 122607358967856) (lf 15369543845) (lf 15369543845)) (node (lf 3260715) (lf 1044949473497514064) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 9002803831672416895012) (lf 1138823)) (node (lf 106113677910161) (lf 116561320345684) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035269) (lf 1080973873275338824) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161893) (lf 1004417077119418404) (lf 7584161893) (lf 7584161893))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550758539) (lf 918833289694380048) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 918839889314283574) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 122608700391486) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361898505) (lf 107212585041944) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061900174174208146) (lf 954862087250280472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 1080977173152399438) (lf 974871) (lf 974871)) (node (lf 1103514964915290292) (lf 8707800026287440527368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080563219) (lf 113261778591822) (lf 2080563219) (lf 2080563219)) (node (lf 174830805049398) (lf 819742000042917918) (lf 174830805049398) (lf 174830805049398)) (node (lf 193520556818520) (lf 1062972117002059788) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 792723705108496420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 1153049059096592422) (lf 4630618117)) (node (lf 1315106069256880132) (lf 954876383787122766) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7181279307) (lf 105565331554358) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 1062972118746890278) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 711647908310794256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 954865385248292880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 9371873831031705026614) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695729) (lf 140753462091886) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97317584773263) (lf 107214867251230) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098977826827436180) (lf 1080966175351767064) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002143725928598) (lf 1080973869248675912) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693418338862825560) (lf 936836692819181580) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330428896601853558792) (lf 102266795745334) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 1144019869072605214) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1004392886789505044) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 1098969579281874982) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 8707908134668730171440) (lf 1006706695)) (node (lf 1035927981061849222) (lf 810731505474273296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386380) (lf 112163072409676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13429734148749317144652) (lf 140752455024682) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 918813498284261508) (lf 105562780491792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130853696225422) (lf 8855355968876922372112) (lf 130853696225422) (lf 130853696225422)) (node (lf 941365585509941392) (lf 954873084648259656) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419347177) (lf 1044923083607834632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422724115) (lf 100067101294627) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 8855364980474223640600) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 1004379691844468744) (lf 778315) (lf 778315)) (node (lf 1007733) (lf 1153029266142167052) (lf 1007733) (lf 1007733))) (node (node (lf 7969714099905612644488) (lf 1144014369366392867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 113261778665550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1062972117538930708) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 140749435043890) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1677795333) (lf 3244399) (lf 8707908152260916215888) (lf 1677795333)) (node (lf 7046733833) (lf 7822131135164449013776) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 1144027567130394702) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 950360688390766642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113809185431687) (lf 107214464548888) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 819749700382408728) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 131953878499424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395719213236274) (lf 6789167505832317108232) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117108257235091) (lf 131952938975299) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 819754098831573022) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1044957718224109576) (lf 1728667) (lf 1728667)) (node (lf 1153061708850118878) (lf 747685509006147604) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 172045) (lf 12483584096) (lf 172045) (lf 172045)) (node (lf 57729259987013) (lf 112162669690956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 14966587454) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 140751448309840) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 1071986464424575084) (lf 90117)) (node (lf 10551960982613777399822) (lf 139650460008483) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120437257) (lf 139650460385406) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 134154579869812) (lf 15638257863) (lf 15638257863))) (node (node (lf 4899151881) (lf 3457393) (lf 9003074071839315427408) (lf 4899151881)) (node (lf 10920940896786848202760) (lf 102266125287440) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 61028197523471) (lf 139650057355360) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 936849883133509688) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892706443) (lf 102265521373208) (lf 13892706443) (lf 13892706443)) (node (lf 100617462112403) (lf 927836091439497240) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117540287063797563540) (lf 954873085050912840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1153018270757289992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 107214598996022) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881048) (lf 927840489888661534) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832804045) (lf 140752454746120) (lf 14832804045) (lf 14832804045)) (node (lf 141304291786944) (lf 1098966279941685268) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1335435) (lf 3162439) (lf 9002839860469435924516) (lf 1335435)) (node (lf 864779649745617040) (lf 139650862964862) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 119311039013001) (lf 954876382243618894) (lf 119311039013001) (lf 119311039013001)) (node (lf 860233) (lf 1099000915631702052) (lf 860233) (lf 860233))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577771) (lf 1144013271063314448) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 1144019870683217974) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1062965524495695952) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 98966649987102) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 864791194214252568) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 131954281152608) (lf 2023641) (lf 2023641)) (node (lf 974951) (lf 8781695088973470040072) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 12080930912) (lf 10268893319) (lf 10268893319)) (node (lf 141300197630113) (lf 918836589168787486) (lf 141300197630113) (lf 141300197630113)) (node (lf 876647) (lf 122606285078542) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 1062939682751217700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 7674674293757002055728) (lf 10000343173)) (node (lf 810742502000967812) (lf 116561319559252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980235) (lf 1080963978207559734) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 950356289807319082) (lf 16846282987) (lf 16846282987))) (node (node (lf 5167521805) (lf 98966986424336) (lf 5167521805) (lf 5167521805)) (node (lf 11879637135) (lf 918839886764146704) (lf 11879637135) (lf 11879637135)) (node (lf 114912858317001) (lf 1144014369366736950) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 7674476113383164837896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97317584773257) (lf 954852741804097566) (lf 97317584773257) (lf 97317584773257)) (node (lf 34638441930791) (lf 954868684320047128) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 8855392030659290234956) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 8560027917512914272268) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715631349911) (lf 107215270101046) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681079912863791333380) (lf 954849988864278558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1004399483859370004) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 140748898172970) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 1153052358302613552) (lf 11208302727)) (node (lf 3825606695) (lf 7600743184681767469072) (lf 3825606695) (lf 3825606695)) (node (lf 130305886871693) (lf 139650863104126) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 122607358165040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204107) (lf 1080971122617221136) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460909) (lf 1143993478645809168) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 954875283671515212) (lf 696403) (lf 696403)) (node (lf 141303419314385) (lf 6125057697579801018376) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 13087752364) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1143997876692320280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844098957338) (lf 950349690455752712) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 69827243728959) (lf 738678309348737038) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1269787) (lf 12886425667) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 102266796605494) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 116009483894820) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 1071957877122252856) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 140753864228980) (lf 155655)) (node (lf 8191075032088930599054) (lf 109964049014856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527523827993837576) (lf 116561118855252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 950352990869733412) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 3391859) (lf 1153051262549065832) (lf 110511187370119)) (node (lf 1342130965958639626) (lf 94567664451600) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 918836590779400246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 1062965522885083192) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 105564056256536) (lf 13892837519) (lf 13892837519)) (node (lf 102816619585683) (lf 1144008873553674264) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 927853686309896268) (lf 729159) (lf 729159)) (node (lf 958565) (lf 8707691939896383438856) (lf 958565) (lf 958565))) (node (node (lf 954862087049461892) (lf 13087752372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137451504287914) (lf 1144013272002838558) (lf 137451504287914) (lf 137451504287914)) (node (lf 1040479) (lf 1004392886252634124) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 1153018271562596372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 1153055656032239652) (lf 7158066364012550996100)) (node (lf 352291) (lf 109964249792584) (lf 352291) (lf 352291)) (node (lf 7969930299079227113608) (lf 116559776055380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 1004399485067329574) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 819734303461523472) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 7822338321638029361206) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1062977070374420584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605750792) (lf 819741997224189982) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 9371765728147973521432) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728663) (lf 918844281589432392) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 6493920523659648335884) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 131953475846211) (lf 10671546503) (lf 10671546503)) (node (lf 140750441808032) (lf 1080966175754420254) (lf 140750441808032) (lf 140750441808032)) (node (lf 1892581) (lf 1004399483456716814) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 792724804620124198) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 1153022671488221232) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1144030862041055267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 112162669756492) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 950367284923760682) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 819734301515366416) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040419495) (lf 1080969473349779472) (lf 16040419495) (lf 16040419495)) (node (lf 114912858284177) (lf 113262584086606) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 720657313366704136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6493974569610265067656) (lf 1080950779503992862) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104703966975552176150) (lf 900803494800850968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729161) (lf 8855392031758801862734) (lf 729161) (lf 729161)) (node (lf 1007723) (lf 6789194529629104635916) (lf 1007723) (lf 1007723))) (node (node (lf 119307817394325) (lf 954863182198259747) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840344261) (lf 1144001175227203614) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 116008409350164) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 936845490254381104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 8707800052675719594040) (lf 13355835527)) (node (lf 7046897703) (lf 9371630615761105649680) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629901) (lf 1144024268595511368) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152620) (lf 1004417077924724784) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43432789794827) (lf 878288798956634136) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174817457) (lf 6715326495137909162008) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 954876383183142990) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014896) (lf 8560027915313891016712) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1677893651) (lf 13087801516) (lf 1677893651) (lf 1677893651)) (node (lf 3825655833) (lf 102266125402142) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 950352988990685192) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 936836692953399310) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579275) (lf 112162668904515) (lf 10671579275) (lf 10671579275)) (node (lf 15503794375) (lf 927841590339813430) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 116009886548010) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 936856485370658884) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3326271) (lf 1153012775078117412) (lf 1204357)) (node (lf 999886538786652302) (lf 113262785462350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035271) (lf 927851485944463432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161895) (lf 122606552858660) (lf 7584161895) (lf 7584161895))) (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 102266662158352) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 1080966177365033014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 1099000916973879352) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854093) (lf 927848735823216664) (lf 26939175854093) (lf 26939175854093)) (node (lf 6863008549520194945170) (lf 900818891721736216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778311) (lf 1144026468424073292) (lf 778311) (lf 778311)) (node (lf 134706416615636) (lf 7674728314962298044424) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080579607) (lf 13087801524) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 7527091324072197799966) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826975) (lf 1004399483322499084) (lf 1826975) (lf 1826975)) (node (lf 3285391) (lf 1153055654958497812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 1153018272770555942) (lf 4630585349)) (node (lf 1400995) (lf 112163273048140) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443753096) (lf 139649520484448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 950373881725190182) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 13087752227) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 900822189719748624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388905489) (lf 7822347328837284118582) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 140753058463827) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059469) (lf 102265184870430) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098979476296319140) (lf 927843788020891672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023623) (lf 9371873840927309676616) (lf 2023623) (lf 2023623)) (node (lf 1144050111280365750) (lf 792721504743063564) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1253401) (lf 139651064430718) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 954868684722700318) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 116009215361044) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1044926383753330726) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8707800048277673082928) (lf 13221798021)) (node (lf 15503646887) (lf 139651063988320) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 131953879056496) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 1071972721200316458) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 102264245608464) (lf 112711552868493) (lf 112711552868493)) (node (lf 130853696258214) (lf 900799096754339856) (lf 130853696258214) (lf 130853696258214)) (node (lf 132505178579089) (lf 139650863153278) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 792721504474628104) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7674638256168252850312) (lf 12081004579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669491) (lf 8855355973274968883224) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368537) (lf 1080980466318442580) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428072601) (lf 107214598307894) (lf 119309428072601) (lf 119309428072601)) (node (lf 125908377247941) (lf 12886376620) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1044951121959649300) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1098975076840013872) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3260781) (lf 1153049060304551992) (lf 1122313)) (node (lf 7046832165) (lf 837756401773428752) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132620) (lf 954876382780489806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994217999302828) (lf 1099000916437008432) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113809185431691) (lf 98966247333912) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833297) (lf 8855148807692109463576) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327135043605) (lf 116560715579476) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 7674593206973476683784) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5704425477) (lf 11544060000) (lf 5704425477) (lf 5704425477)) (node (lf 106115288719541) (lf 954857689606422558) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 122604673810440) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 9002947934765865107470) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 837756402512576650) (lf 116560716128340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486430125394151096454) (lf 1144014372453990454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 101165807853624) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309867) (lf 1062963872007028816) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1153018272636338212) (lf 1204359)) (node (lf 106113677861009) (lf 12886237280) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455598217) (lf 1144024268058640456) (lf 114912455598217) (lf 114912455598217)) (node (lf 860261) (lf 1044951123033391140) (lf 860261) (lf 860261))) (node (node (lf 900803498022609030) (lf 3506553) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772115115) (lf 927840488949137424) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 927847088569040950) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 127558314950718) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398543) (lf 1080953530968047640) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 98966247833624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 1144027567935701070) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134705476960436) (lf 8781587002582412951560) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 2080563207) (lf 113262785364046) (lf 2080563207) (lf 2080563207)) (node (lf 174830805049374) (lf 8855256897381701435422) (lf 174830805049374) (lf 174830805049374)) (node (lf 193520556818512) (lf 1099000914021089292) (lf 193520556818512) (lf 193520556818512)) (node (lf 3514795) (lf 828752502127525924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 6789194546121779052586) (lf 2483200005)) (node (lf 99517413499013) (lf 113262784675918) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167996939) (lf 900819993112412214) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 1071972720931880998) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 711647910458277904) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 102264245846032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192777) (lf 954863183003811894) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 140753864745076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520417976457) (lf 105564056305694) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296204436) (lf 1144016570135068696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 927853679867445324) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 1044923083876270092) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573011789929414664) (lf 107214867447862) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630403) (lf 7822320294045380313118) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 950350790772703252) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 140748629737510) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 8781695110963702595632) (lf 4764803079)) (node (lf 3288653861) (lf 6715299469142098378768) (lf 3288653861) (lf 3288653861)) (node (lf 12249124496039062568972) (lf 113262584037454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873101) (lf 950357389721616432) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891648401546) (lf 107215269789712) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130853293572238) (lf 8855364976076177129488) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855378520966094717072) (lf 109963645812808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 1062937482117349384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82814444134824463330082835) (lf 100067101401142) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 954846690329395224) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 1004380791356112904) (lf 680011) (lf 680011)) (node (lf 1007725) (lf 9002947933666353479692) (lf 1007725) (lf 1007725))) (node (node (lf 7969822190145161576596) (lf 1144014369366499382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670170696942895236) (lf 116560313548884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1071972719723921428) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 882806692772347960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 8781695128555888640080) (lf 40133852209157)) (node (lf 3825606665) (lf 8855148803294062952464) (lf 3825606665) (lf 3825606665)) (node (lf 61028331806791) (lf 116560312926292) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574823) (lf 1062965522482430002) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671497359) (lf 819738698689306648) (lf 10671497359) (lf 10671497359)) (node (lf 1378131176212152338) (lf 102266125352984) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 119311307415701) (lf 139650460008544) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 7674611221371986198536) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 131954482970736) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897460) (lf 102266662273054) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 1062965519663857672) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678942) (lf 792721505279934484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 156132396138508) (lf 13087752288) (lf 156132396138508) (lf 156132396138508)) (node (lf 40136939708425) (lf 113262181318734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 107762877620292) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 1062977066146562152) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 1099008062188847212) (lf 155653)) (node (lf 10551960982613777367054) (lf 139650460008515) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 109964049088584) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 17181179987) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 1153051260938453072) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 105564660170768) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 1144046258828066928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 1004417078461595704) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480967) (lf 102264782479384) (lf 10671480967) (lf 10671480967)) (node (lf 133602945179827) (lf 954857689203769368) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406036) (lf 109964048465992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 7674647250169005228040) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 12483723299) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816351084699) (lf 954862087652933662) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832795852) (lf 1004380791624548364) (lf 14832795852) (lf 14832795852)) (node (lf 141304291786944) (lf 140748226986004) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1153022670682914852) (lf 1597579)) (node (lf 105563922038928) (lf 139651064529022) (lf 105563922038928) (lf 105563922038928)) (node (lf 128107132035209) (lf 113261241172046) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 140751649669156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 837769595913158672) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 7822320307239519846454) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 1071972723750453328) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035244958226898321416) (lf 98966986539038) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 7822239225953552613400) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 139650862661728) (lf 1777815) (lf 1777815)) (node (lf 974903) (lf 9003056017858387312648) (lf 974903) (lf 974903))) (node (node (lf 12282175639) (lf 12080382019) (lf 12282175639) (lf 12282175639)) (node (lf 106115221553312) (lf 927843788423544862) (lf 106115221553312) (lf 106115221553312)) (node (lf 942183) (lf 1004392886386851854) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 1071946882005975076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 8560118009296671146032) (lf 11074084997)) (node (lf 1026919682631049378) (lf 1080980466318344227) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772278987) (lf 1144014372990861366) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1004399485335765034) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489029) (lf 98965710725136) (lf 5167489029) (lf 5167489029)) (node (lf 16040468647) (lf 927847086018904080) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595533) (lf 9372026953419035902006) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 8559919828922833928200) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 114909770817673) (lf 954870333990141982) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638441930775) (lf 105563317600280) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288969) (lf 9371900864724097204300) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 6494001588452941152268) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 900827140072210486) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 8855392005370522796062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 950357387842568212) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 801737501433020464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1153055656837546032) (lf 13355786375)) (node (lf 3288653833) (lf 7822104113566684741648) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323533) (lf 954873084245606472) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 950367285326413872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43431850270731) (lf 1144021517400522768) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879686289) (lf 9372026932528314974224) (lf 11879686289) (lf 11879686289)) (node (lf 942163) (lf 112162669068364) (lf 942163) (lf 942163)) (node (lf 141303419314353) (lf 6493992579054663139336) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013756563) (lf 12886310947) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 9372026936926361485336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827037) (lf 1004392885984198664) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 747685508603494414) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253979) (lf 13087801530) (lf 253979) (lf 253979)) (node (lf 6912860231) (lf 105565331488822) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 122606553661476) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 1098979474886524984) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 999887088878043286) (lf 109964048269379) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 99135754527527676485877768) (lf 12886311008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1004399484933111844) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 3424627) (lf 1153052362060709992) (lf 84122371432581)) (node (lf 1342130965958639626) (lf 1080958478233501712) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717199) (lf 927843790034157622) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735783) (lf 1062972119954849848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600770206283894702214) (lf 105563317362712) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 819754098428919832) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 954875284074168396) (lf 974937) (lf 974937)) (node (lf 958549) (lf 9002839845076273135624) (lf 958549) (lf 958549))) (node (node (lf 954862087250813060) (lf 12886376483) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 137451504287898) (lf 837769596852682782) (lf 137451504287898) (lf 137451504287898)) (node (lf 778271) (lf 1004393985764278284) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 1153029266679037972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3424585) (lf 9002776811174164250662) (lf 1089541)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 8560226109437932765320) (lf 1080980470345105492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 950357389050527782) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 8855256889685120040976) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434513) (lf 918834385984782390) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 1071984269629177960) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605734408) (lf 819744752982736926) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025301) (lf 105565599760408) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827015) (lf 8855355999663247949896) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 1153002877862707212) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 131954483036272) (lf 12282224791) (lf 12282224791)) (node (lf 1153027619828400288) (lf 1144016570537721886) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925349) (lf 1004403881503293454) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 828753601639153702) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 1044931877553029168) (lf 13221601413)) (node (lf 1368103) (lf 1144030862041055299) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 113262181384270) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 950373881993625642) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 878301992559493136) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040419471) (lf 1144019868133081104) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595473) (lf 116561118969940) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 7674512142180183867400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7674566190327676371080) (lf 1080950779504255006) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 8855337958876459368472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 9371900865823608832078) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 8560081960708442816524) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715094446217) (lf 954863187500105782) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 9372026940224896368670) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 122605479116820) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1044931881311469616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 1153035866164822072) (lf 11208417415)) (node (lf 7046750217) (lf 774706006990241808) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 954875283268862028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 1044957720908464176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794823) (lf 94568200822808) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174686353) (lf 837756402310299672) (lf 16174686353) (lf 16174686353)) (node (lf 1990867) (lf 113262180696142) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 1153011673687425032) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704425491) (lf 109964250415176) (lf 5704425491) (lf 5704425491)) (node (lf 466999) (lf 105564660285470) (lf 466999) (lf 466999)) (node (lf 1810587) (lf 1004399483054063624) (lf 1810587) (lf 1810587)) (node (lf 141304358985975) (lf 1044923084010487822) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12550660251) (lf 112163273785420) (lf 12550660251) (lf 12550660251)) (node (lf 13490512007) (lf 954863188104085558) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 122606956314666) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 1044942876427747396) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6789194542823244169252) (lf 1335429)) (node (lf 88521357598865) (lf 116561118134307) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455614601) (lf 954873083708735560) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 1004410480049553444) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 105565197041680) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 1144016572148334646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 140749837066296) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898509) (lf 954852741401444376) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273753084066) (lf 918833290231250968) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974919) (lf 954876383585796174) (lf 974919) (lf 974919)) (node (lf 134706416615604) (lf 9002893888271801679880) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910023) (lf 112162266251299) (lf 1677910023) (lf 1677910023)) (node (lf 69823216672799) (lf 7600878300367170224158) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 1004403881369075724) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 747687708834709540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 8560118003799113007142) (lf 1409392645)) (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1144046258291196016) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1044957720237375526) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 139651063988259) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 918836588229263376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 927841585239539766) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 140753059438696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520417992841) (lf 102265521422366) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476296319124) (lf 954865385785163800) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1630359) (lf 954873078608461896) (lf 1630359) (lf 1630359)) (node (lf 7986913337) (lf 828750301762093068) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301641) (lf 102266795638819) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 105563720253470) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 122606285127700) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1062940782262845478) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 8781587024572645507120) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 5829855753602429288464) (lf 15503515783) (lf 15503515783)) (node (lf 12249124497688531386436) (lf 139650460450942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1098994318964588586) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 107214867136528) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071953479747289230) (lf 8855337954478412857360) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178546321) (lf 918844287629230152) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 828750301493657608) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7674638256168252833928) (lf 12081004611) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 7822347312344609701912) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 1144030862041153620) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 9002839847275296391180) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007049) (lf 1080963977066709046) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747289221) (lf 109963243782216) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1044957719029415956) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 140749300826160) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795335) (lf 3342701) (lf 1153055657374416952) (lf 1677795335)) (node (lf 3825508361) (lf 864777999537651728) (lf 3825508361) (lf 3825508361)) (node (lf 8707854107422429315212) (lf 113261778042958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 140749300195376) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 98966986489880) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607889) (lf 9371657641756916432920) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623812) (lf 1080980471284629588) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1990771) (lf 8560036922513145774088) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 13087637600) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 94568603975710) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 950373879711924232) (lf 1728715) (lf 1728715)) (node (lf 1153061709118619870) (lf 1153035863346249742) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1812111373) (lf 116560715481155) (lf 1812111373) (lf 1812111373)) (node (lf 1646665) (lf 12886425772) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 116010826072120) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1071971071261786192) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 7674674287159932289060) (lf 1335431)) (node (lf 88521290481808) (lf 12885688387) (lf 88521290481808) (lf 88521290481808)) (node (lf 128107668906181) (lf 954875282731991116) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 1044957720103157796) (lf 7584161865) (lf 7584161865))) (node (node (lf 900803498022609028) (lf 3187075) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633913990596238000266) (lf 954862086713409552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 954868686333313078) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 134155384815678) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 1080971123154092056) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 1080962876816883736) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 116561118232660) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 116560312827939) (lf 3691241495) (lf 3691241495)) (node (lf 106115288670369) (lf 9371765731446508404766) (lf 106115288670369) (lf 106115288670369)) (node (lf 843877) (lf 950340894765252622) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 882795697656070180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 9002839863767970807850) (lf 4630683653)) (node (lf 125906229502117) (lf 1080977173353726030) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214667) (lf 927841590876684342) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 1071979318001647654) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957195) (lf 878288798419763216) (lf 1140957195) (lf 1140957195)) (node (lf 11879669927) (lf 1080966174814896144) (lf 11879669927) (lf 11879669927)) (node (lf 53331750363153) (lf 8855392018564662329398) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129454063665) (lf 720652915320127496) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697043081) (lf 107215269904414) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 900825488791502872) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 8855365009061525962828) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 1062937482385784844) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 105565330522147) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 792727003643379754) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 9003056039848619868208) (lf 2617368583)) (node (lf 3825524773) (lf 837753103238496272) (lf 3825524773) (lf 3825524773)) (node (lf 12249124497688531337228) (lf 116561118920788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057873069) (lf 1004400585250062384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 900827137522073616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 954842292282884112) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 1080973874214862920) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856689) (lf 1071944681372106760) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 107214598930486) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 8855392002071987912728) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1007691) (lf 950340894362599432) (lf 1007691) (lf 1007691)) (node (lf 958573) (lf 1153035863212032012) (lf 958573) (lf 958573))) (node (node (lf 7969822186296669536392) (lf 1144021519950659638) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 12081004640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1098994317488193556) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 936849888300892216) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3342703) (lf 9003056057440805912656) (lf 1677860873)) (node (lf 7046897713) (lf 9371657637358869921808) (lf 7046897713) (lf 7046897713)) (node (lf 61028331806735) (lf 1080980470881976404) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856897103) (lf 1071972721737187378) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124972175) (lf 819738699561877528) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378164161762451490) (lf 105564660236312) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 121510330671253) (lf 1144046259230720112) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 6789194527430081380360) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 100067638165539) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 105565197156382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 1062972116733624328) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 828750302298963988) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1302559) (lf 131953878499363) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 116560716202068) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 127554087092307) (lf 7449927719) (lf 7449927719)) (node (lf 3309873) (lf 1071984265401319528) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3326259) (lf 140753327358060) (lf 548869)) (node (lf 88521357615247) (lf 139651064479870) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 112163072344140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 17181696160) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432583) (lf 3506545) (lf 1153052360450097232) (lf 84122371432583)) (node (lf 163830118498314) (lf 900814493138354192) (lf 163830118498314) (lf 163830118498314)) (node (lf 100948774286038799349235726) (lf 105565600006198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 1044936275599712312) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124955783) (lf 107214867202072) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816485367955) (lf 94568201322520) (lf 102816485367955) (lf 102816485367955)) (node (lf 9002984002601856041108) (lf 1080973874617516104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958579) (lf 7674674271766769500168) (lf 958579) (lf 958579))) (node (node (lf 954846693886673028) (lf 12483723427) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001260109995) (lf 98966650486814) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 116009215295500) (lf 794719) (lf 794719)) (node (lf 17248944320) (lf 7674584206371291693076) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8560226089090658467876) (lf 1335443)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 1080977171810222158) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 140752454975524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 864791193677381648) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 8855337975369133785142) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 140751447679056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389073414974177288) (lf 98966650249246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 819738701508034584) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 1144046259633373296) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 1153049057083326472) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 13087703136) (lf 10671546515) (lf 10671546515)) (node (lf 140750441873584) (lf 954865386187816990) (lf 140750441873584) (lf 140750441873584)) (node (lf 942187) (lf 1004393985898496014) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 1098968479770247204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8707691961886615994416) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1080980466318344259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 12886425780) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 950360687853895722) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797105876965343236) (lf 107214464483344) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468623) (lf 954868683783176208) (lf 16040468623) (lf 16040468623)) (node (lf 114912858316945) (lf 109964049203272) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 720654014831771656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114910844559497) (lf 86867861594142) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307680295) (lf 1080969473886650392) (lf 34638307680295) (lf 34638307680295)) (node (lf 794713) (lf 1080976068271931468) (lf 794713) (lf 794713)) (node (lf 1040507) (lf 8560036924712169029644) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 918841538581725238) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 950360686377500692) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 828759099197292592) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 8560172056890246201400) (lf 10134610055)) (node (lf 7046832167) (lf 684626314640162832) (lf 7046832167) (lf 7046832167)) (node (lf 130306960629957) (lf 109963243159624) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1004410480854859824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17043571204103) (lf 711652306357305368) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174686381) (lf 774706007527112728) (lf 16174686381) (lf 16174686381)) (node (lf 679955) (lf 1080976073238118476) (lf 679955) (lf 679955)) (node (lf 132506789224625) (lf 6789140484234552836104) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 12886311075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 98967590518814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 950350789967396872) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 792721504877281294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 221195) (lf 109964250529864) (lf 221195) (lf 221195)) (node (lf 98531217785703672605851654) (lf 900819992575541302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 116009618112550) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 140749837697080) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 6789149506826970382372) (lf 1106053)) (node (lf 999887088878043278) (lf 109964250579016) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 99135754527527676485861384) (lf 131954281644144) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 1004400584444756004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370117) (lf 3252619) (lf 1153055660595642472) (lf 110511187370117)) (node (lf 12550774955) (lf 1144008873016803344) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 954865387798429750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 1071972722139840568) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 107215269855256) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 102266662223896) (lf 133602945163411) (lf 133602945163411)) (node (lf 729111) (lf 112163071721548) (lf 729111) (lf 729111)) (node (lf 134706483601589) (lf 1153022668803866632) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 12886376611) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 864791194616905758) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827023) (lf 950352989259120652) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 1153035863748902932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3457353) (lf 6789194543922755797030) (lf 872488965)) (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 8560262138234951729288) (lf 1144030865128407124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033582792) (lf 1004403883113906214) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 9371765723749927010320) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 8855355989767643299894) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1099005866588143720) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724190736521) (lf 819741998096760862) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 900822190256619544) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 927851480844189768) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 738678309214519308) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 139650057355299) (lf 12282159239) (lf 12282159239)) (node (lf 1153027619828400288) (lf 900825489194156062) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990885) (lf 1071979316391034894) (lf 1990885) (lf 1990885)) (node (lf 3391763) (lf 882796797167697958) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 1153029268558086192) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 1144030866671910996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 116560716267604) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194667) (lf 1044951123436044330) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743109) (lf 102264245346320) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040386703) (lf 7527172381168909221904) (lf 16040386703) (lf 16040386703)) (node (lf 132505178579145) (lf 12886425696) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 738678308946083848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638247921714299016) (lf 1080971123556745246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107957927) (lf 7822338305145354944536) (lf 101717107957927) (lf 101717107957927)) (node (lf 729113) (lf 1080977167783559246) (lf 729113) (lf 729113)) (node (lf 17114816747) (lf 1153018271025725452) (lf 17114816747) (lf 17114816747))) (node (node (lf 119309428007061) (lf 954863182198366262) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377215173) (lf 100067639132214) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 950367283447365652) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1062946279820984368) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 3825606693) (lf 810734804009205776) (lf 3825606693) (lf 3825606693)) (node (lf 8117504253868195217548) (lf 112162266415180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218401956012) (lf 1062972119417978928) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 87420906365067) (lf 94568201084952) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 864778000074522648) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1080977172749746254) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 6494001586253917896712) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677893637) (lf 112163273670732) (lf 1677893637) (lf 1677893637)) (node (lf 3825655833) (lf 900814494077878302) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 950360685572194312) (lf 1827019) (lf 1827019)) (node (lf 141304358985967) (lf 140748226936846) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12550627475) (lf 113262785413198) (lf 12550627475) (lf 12550627475)) (node (lf 15503843527) (lf 100067101638710) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 116010289201200) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 140750643003460) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8560081973902582349860) (lf 1597573)) (node (lf 106113677910169) (lf 116561118781524) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595147913) (lf 109962706288712) (lf 128106595147913) (lf 128106595147913)) (node (lf 860263) (lf 936838888017231908) (lf 860263) (lf 860263))) (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 900818891184865296) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 900825490804768822) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 140752455139384) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 954870333587488792) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 927840489486008344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 113262583349326) (lf 581655) (lf 581655)) (node (lf 134706416484532) (lf 8560226073697495678984) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 3691192343) (lf 112162266964044) (lf 3691192343) (lf 3691192343)) (node (lf 174826577117214) (lf 7822239229252087496734) (lf 174826577117214) (lf 174826577117214)) (node (lf 1585320401457315920) (lf 1044957718492545036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 765702107344224292) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 102266796671030) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 1062965521677123622) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 927843787484020752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 8855364996966898057270) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 140753327874156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 102265185132574) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002839869819446395028) (lf 102264782716952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023575) (lf 9371900862525073948744) (lf 2023575) (lf 2023575)) (node (lf 7852597305) (lf 882793497290637324) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 102266796531766) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1080969474289303582) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 950349691261059092) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 1071947981517602854) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1153035865627951152) (lf 1105927)) (node (lf 127005875298439) (lf 774702708455309328) (lf 127005875298439) (lf 127005875298439)) (node (lf 12248998395249496195084) (lf 109964049154120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 140751649718314) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 105562780229648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130853696258190) (lf 7600977371862391160848) (lf 130853696258190) (lf 130853696258190)) (node (lf 1080978823360118984) (lf 927851486883987528) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507191877809) (lf 936836692550746120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 13087703212) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 927825092565123096) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311240331416) (lf 9372026969911710318676) (lf 119311240331416) (lf 119311240331416)) (node (lf 8255348845) (lf 7674728317161321299980) (lf 8255348845) (lf 8255348845))) (node (node (lf 6789122479188201341064) (lf 1080971125167358006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7822338331541218279556) (lf 112162267037772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1062965520469164052) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1098976176351641650) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852209159) (lf 3162479) (lf 140753863868478) (lf 40133852209159)) (node (lf 7046897701) (lf 7600770206279531741200) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898083468) (lf 1080977172347093070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574827) (lf 140752455073840) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731956871) (lf 98966247596056) (lf 9731956871) (lf 9731956871)) (node (lf 1080969475564863632) (lf 98967590469656) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544182333624451366932) (lf 1144030866067931220) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852679219) (lf 1153012773199069192) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 131952938975267) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 1144008873956327454) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 1004417075240370184) (lf 2056403) (lf 2056403)) (node (lf 1153061709118554334) (lf 738678309751390228) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 221205) (lf 116561320296532) (lf 221205) (lf 221205)) (node (lf 44535120453701) (lf 109963646435400) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 122607895838776) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 1098992669026058320) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 8560118002699601379364) (lf 1597575)) (node (lf 105563922088088) (lf 13087801440) (lf 105563922088088) (lf 105563922088088)) (node (lf 128106595131529) (lf 112161729544268) (lf 128106595131529) (lf 128106595131529)) (node (lf 925801) (lf 1062972118612672548) (lf 925801) (lf 925801))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 98965710962704) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 105565330866230) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 17181696062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 1144013271600185368) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827033) (lf 1080980471687282772) (lf 1827033) (lf 1827033)) (node (lf 974963) (lf 1153035862943596552) (lf 974963) (lf 974963))) (node (node (lf 10268893331) (lf 116560312827971) (lf 10268893331) (lf 10268893331)) (node (lf 141300197695665) (lf 105565599809566) (lf 141300197695665) (lf 141300197695665)) (node (lf 876645) (lf 1004384090293698574) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 936838893184614436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 1153055656434892842) (lf 4630814725)) (node (lf 125905692565637) (lf 1144027568137027662) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893214411) (lf 954863188640956470) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 1099000915765919782) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489035) (lf 107213927612432) (lf 5167489035) (lf 5167489035)) (node (lf 11879669903) (lf 1144016569598197776) (lf 11879669903) (lf 11879669903)) (node (lf 62127843385361) (lf 9371900852629469298742) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 6124949611188743929864) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97317584773261) (lf 900827138461597726) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638441930803) (lf 918839887301017624) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 9371873843126332932172) (lf 5973385289) (lf 5973385289)) (node (lf 13872483031964266987576) (lf 1098966279404814348) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10330573028832560988168) (lf 105565331415094) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 7822338308443889827870) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 950352989795991572) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 828755800662409258) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1153049059767681072) (lf 9597689991)) (node (lf 2617548809) (lf 7379382255796850196496) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 12886376544) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 828759094029910064) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401540) (lf 918841536031588368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703057) (lf 8855391997673941401616) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360086160) (lf 1144024268998164552) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347153) (lf 1098966279136378888) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 12483657763) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685277862) (lf 9371900836136794882072) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 614427) (lf 1004384089891045384) (lf 614427) (lf 614427)) (node (lf 208915397509228) (lf 1153051256375050252) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7969822190145161576584) (lf 12886425635) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 131953476337776) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1099000914557960212) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 1044936279357980728) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1153049061915164752) (lf 40133852274697)) (node (lf 7046832137) (lf 98967590404112) (lf 7046832137) (lf 7046832137)) (node (lf 61028197556295) (lf 1144030865665278036) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 122607895035960) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892722831) (lf 878301993096364056) (lf 13892722831) (lf 13892722831)) (node (lf 1378164161560985618) (lf 900814493675225112) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 134704470204565) (lf 918844288031883336) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 7674638242969750470664) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 100067639058486) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717040857240) (lf 900818892124389406) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056347) (lf 1071979315988381704) (lf 2056347) (lf 2056347)) (node (lf 17249059056) (lf 936836693356052500) (lf 17249059056) (lf 17249059056))) (node (node (lf 10551960965571011592206) (lf 131953878499395) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 12483657824) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 127557510103144) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 1099005863165591656) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p38926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43728a3d143063e3b341908f1d0b7a16bc8a3514987da00aa8a3c75d1e3219ac0fc82af1d85450e11a87891dd2089c6ba8d771dfe096c1398ef31e2e0d3c3028259003601b48a1831306360c7c19085af0dfe3b3478e803b0bb608e43ed862d10a60fd4733881f1e2645161d984f30789450e77f87891dd2096c779834f046a09cc78b860504b201a4764806d00de007c00d8d751aee450c18b831f06423b3478e803b0bb6451477d829b0b92177c86e5145844e029414387ef111e1f5c11c51438b5e1bfc184853906fe155431651418bbe449a20ec0a5083944fe8738f1ea27b18e484a478f8f121074774464582c2062a1eec5e70f123ba4016803f007600dc7898ecd1d860ee427f83dc883b089c143441181461e247748227050e1f4c3c48ee9006e3c441138d751aee1fbc3c788030c8a3bcc11c85a10b96175c2ed85d30bba096c12e8f191e3a3c5c7898eff1e0e1b743178629082210742db85bb0c0214e489e8f05068e0bf289ec32106a2058c18b513b8bc60dec1c1835106a6073c73385390c0618b2899c5510a7119163e987891dd200dc8998f170c8a44dc78251398bbe18a289bc60504621e2477482270472172c2eb85db0bba3c6478e8f130dfa0ee489ac5c90cba18a2322d1331e2e181411887d30f123ba401b8227047216842e585d70bb6177417e82ff1e323c74789833d02b20964766800f0c8a199431451338fa61e2477480372263089c2e98238a25f01bc12c512d83e207bc015512b80120a2a3d1c89f0f4544a631c8f1aa23f07bc1c6510984520d0417e478b8f160032877c1131525439e1d08ed6a1c31b6478f446787720f7623483dc88bf119c22f85808f13439c3c44875913a1ffa3dfc1bf0f3b1e743df4789a23e21d476690e11e0e1e2478e822f0bd6091c12482a7063a3bec782822b0dee056417f91091006223c3f750e98b5221b444e886290eb438478387891e3a08bc1948875049131a63118c68a1c3439c3c48f1d223e17ac11790e904920a9c77d822b21de0c8c78286f722121fbc3c7880321c20bf2893c6050c5143be87790ea80d701ac29c512587720f72891c06f0a71447e3c490dea1df1e2478e804b21d20ac486e50e5a1ca21ba874c7891e3a08bc12388758bd643723c4c78910ea0a9c1528ec321d20a3c7618f1922423c4c23884531895439644f87f890eb17bc1178874a1c30cfc78847898bde08bc3c48875848a091c19790e48f133bec11585ef21c23bfc11788751e32447c31a82b90096442412487eb0fde0cbc19583250f121e3c7668f071e0a1fdc436880302b20b8487982ff021e0cf41a085a104fa3bcc32c8f170896181406c801904b121d61588ec310ea43a619790e890eb0ac476185ef045e43bc12447998f3221d2890c22f00a617c4124511f9e323bfc35486b921363c5c88ec5ff0c511f8e3c787e2a237444c31a91198fea445e2d4879910d544560e48ed6a22718d414451118cd2443e31e863f0b01095e2e4802b04ae17240158731035e0d92886c22f0bde1bf41258013062d442e37e8714a213441c1448ec30c6a0ac478c510781460a1a881c7e121eb227c3f650f382b20bea3c9c7931009438e1179102a1c343cc8708f1d0bde43d48718ecca20b08bc12351038096091a880c6e11e3d43fe1dc80530be20f6287bc3b900a617c41ed50e1a1e6438478390f721e643d476685e521c708bc8718246a1fb22743f550fb8c8219aa87cc7e1113e200287ac04f21e64384783822f21ea0cbc78e82470bca43de39b8f16a1eb013c8798243845e090a23bc13f1dad11c623b856908e11e9e42987a6a1e70aac76182ad1e3243cc0fc875d1d9a0cbc78e481b911e206a879c2ab1d860ab478c90ef045e09242f790f18eba3c72877c04f21d143b637e8318a1c3439c87050eb9d8643a60fc8ecca1cf013c872cecd21c7012c0fc8ec2a1c308bc1218247065617ac86fcf1d21bb1d7478c50db845e014c2f88246a1b321c456dc88f0fad219e2eb803b047119ce3c788670b5119be33785ad0ce52b6645387c695af1bf4192871895a32b4456c8ad70962126c56d4ad1a1b22b5c56a849f15a1436686c8d2d094234c286cc4b9095a34a278ac36d06e22c8a56cc4bf0966129c69e4ad795ae2b642528ace88030ecc01f83c707863c5420084f31d993c5678e84011e29435e05b8580a1ab1bf4869c5e10e252ef6311861f17794346442882e8c631b8c317c6310b5618ba867c26704b63baa866c58f2165399e20e84110a7139967338e650a71432e86586bd0d7641ba865d0450d6e411a3aac7550ea61722864d0a7042610ce0f5802a885b10cc290842c8c8b0ee427f85ed07b9190e32286430b01431e2aa81dca18b15540ef50c390ae43064518842a17f07ec2cb90bd8f86228c42b50bb886e115a85cc447092d20fe2c885390eda16023cdc79b107d42de2c783e9087e130c24850b5851e0e3a859c3e9092942c63a88776a15f10fc23650ad8b221cbc3a8877b059a0e3a855c7510e020c621c5ceef1dfa09ac78041e18f9e217c45641d783c214940eb4389871615fc1c450a98bee18e434350a7834e07a410950a583da0832851c54f06de1cf2850c5870a7a166284fc19d0401427625b8456a1373c6c78c86af1dfd42662c384c1212f15242ca40af815602bc2c0509584560a22849c161062d) (ReplayFast.packedGroup 6 0x1f943f8805d1d920b1c78d86390bfa117a02ec0a500ba399c146400780123c140008f1d0dee1e247748f11044e0afc15e82c11d923bcc78d834700ba17f417e90f9049d00063c48ee908c600042e585d70ba63c6478b86dd000e0a8c87d400788c6000478880091e0a1e247748efb05b63b241618ef306a20d1c3f7888f0b42089c00342db88ee1e2477484630002174c78b85d71e32038409f82da88ef118c000859d1e22002478287891dd2089c16082c5058e3bec7798ec9068e0174052824f22060a32231cf1100123c143c48ee9044e168c1ee8ef3068e118c78d82c1058e3bec764805d049e1f8444f87ed06a1118e3c48ee9044e0f7477985a300123c1478883470c723bec15f8ec900ba093c3f0889f1002169c17e43dd857a0b148948efa80033c440048f050f123ba411380010bea0f7419e8347067e3bcc78382bd058a0b0c77d8f1b1d9217dc0528f17051a17843f7813f0c52223c78c82eb0fae10421eec5f507ba3c6c1628ef30bf63c5c2f086d10c510f762d280091e0a1e2477482270bfa3bcc15e82c31df63b24052828d0fde223c003c80305f9000678880091e0a1e24774822707ba3c64000886b102a1f9c3fa80071df60afc15e8ec91de601741a3824e80030f7478c87891dd2000444f87d50fda20040038efb00123c1478882bd1de60d1c3c48ee908c3089c17d8353800a08e2003c2272225000678f87e1000e3c5c37285e11e22002478287891dd2089c31486051de60d1c127800106a5001e3c48ee9044e11847838353000e00fc01d85a91e263b3437a85ed065a13fc38c44618f1209dc77443dd87ba0d4e0048f050f123ba4788822704721f4c44e87df0fd60a241a98efb1de60afc1a3914d1d91117e895824e88231e24774822706f60cb44338ecc81bf190405682a90539015e77f878904de3ba2004c0091e0e1e24774805704de3bfa06dc0db0022037a1a9c2bd06a23bea02bc41100ae0024783835306da2f921a9c35300ae0c045e9435386a6104676b83a31e3d0d4e02b8bf4827f1b748a0405780123c1c09f80571df50bde2f68714827f0024783813f05ee3bca09fc0091e0e1e24774822704ee3c5c1618ec9014a0a1c3f787eb111e22743eb8411027e3b0c01f803b055e3c4c7668f190bc61d7478e86fd064e1c52145c63905150bde3c4825d1dd10a2e052828a827f002478387891dd2089c11c85d304ba3c5c89b8ef280af1e2477482bd04ba3bca004d14321d604fc1a78ef30dc20c34180833d2286015c0048efb0f123ba411382f70fa622743ef82c1229d0bde3c48ee91d9a00ec11382f680131e247748ecd0076089c004889d0fa60bde11c91530bb63c5c2308f1c80af04fc1a78ef3067a450c3c48ee9044e015c17b82a3055e3bec7618009113a104217bcd771aea450c370805705ee3c4c1a98efb027e0d3c7798301067a1e247748227001222743e9845f22a644ec78b445f8f123ba401b8ec308d2118a1a9c5e9070a0e1c320845f0ce10bde09f834f1de60cf43c48ee9044e177401f82f71df60d4c3e9889d00131f7c3f5800886a71e242358ee886a31e247748227103d0bde09f80570dc20c048a182bf22020bdc23b91510299015e09f834f1de61b84185835306a20c0419e82350f123ba41138f1921ba1f4c44e87df0fd61b2c0048ec31df6445402b8f1308e2114c6034057867a0ee4878829900ad43c678c84ff21e144563c48ee9044e04fc19e8f1921ba1f4c44e87eb069e3bcc3ef80091df60a3c3704e678b46093a02bc7891dd2089c028802b00ae399c12785e30bf63c5a86ec7891dd204fc370830b0602437401b86cb1d8543763c48ee90bae11aa365c049222a0612231c04908c511862f0871486231604057846101b904fe1888f19027e19b48784401a1fa1f4a188c7891dd204fc3368f1d0bb61b848a1822708020c440f883851df61b2c11c87d3113a1fac40fd13d228e0a1a365c7891dd200b401f80371e263b0c23482af01b919b611a83210dfa0c5a200c13f0dc2450c11a87891dd2089c31e8701070e0c5c77d831f06423b3478e803b0bb608e43e987db113a214c3f5881f227a3c6c3658401055e3b0c8aa828688031e247748f1d0bb619ac33785e90bbe112c78984011e2d0c466ba8d770cda112c22f83111e263b0c3c48ee9007e17741d9813f044e437411c84f10fb60f1c8abc853103d455605180a11df60afc76450dd83f23b3476b831f03920622336c6e1228619b4151838e8cdb455432091430f123ba415e8ef3220219b42ef90dca2ab0e3c37051538f1244c4774446b844e08e2231c47701bd0c46231846b0b0104fe0b08ecd002600848a18311027e3c623ecc5e70e2904fe0fc8ed71d8604fc15780d6862343c40b08ecd0dc20c4418381570fb206cc1bf47d98f123ba411388670fb221ec3d9803b02ea13c438b5147814a3c6c1638ec88dc31b848a38c46a2a307241c15147a28643ae1cf8f1e9ccf1e247748d751aee0f6c73390dd84c23c5a370c7891dd20c8478e85db063e3b3401d9143046a089c11c87d3113a1f7c3f586e121d6437418d833d069e3bcc0048efb015a451c323914f857e3c6c76485fd229b0174127400985120a1c2d18009049d437601080131dae04fc06b82af21b943ae18f90eaa29718042e4514785420a72370d14306423c7478f91470dc2)) (q (ReplayFast.packedGroup 6 0x214c3ca51d783ca42462c69090a3ab177c2e451d3832606f28e8c25b1f8d473e86d842ca3970bb48e551cd8122472e26a8152a3931c741b051c780fa06fa84fc58d072a427a8e2c59100ad470e271816909f145e61b4836d17a645e45f24247809e091a77fc3e91dfd47062aa809102aa054c05480dd009a012421591bf8a6a076240bc1f91e991eb640b87ac9077229c41d41c180fa020457f41b98382143c0dc51bd8956161c21b91bb0f521eac45388851076216c243850b0b2d207e274881ea377030c2508128a37313a414451b78c46152c04083e1094e1032441c885110546d60cb8f1ea367187c3a051b18602462a8d7c1ad214946b62dc802aa14b07b42c990a521ba084a8a7c543229d46ae022833a871740c4140838aa35301cc21850cd899243328d3c197069609b40df518b86ea1182895c4e9225522868c588a0a34b07b4856d0ad233546362a7918ca347153c27181710e1a13e48d0d1710e79464e0c09192a2f7138c0b8917aa33f467419a870f0e2217228cec18302f600aa8cdc593035a07b410951998a6a14cc1b05197818607ea8c8c72f0b2246428cac43f0b01464602b8751225e1dea19bd191066d464e27483750aa60cec8c8d0db0a0d463e19d834f067144de2c38747226d46360de83530e79462e4518892a3130e241afc2bd06bb0d7429b835ea30f05c40c985a2a30b1df41d450fba1f61ce28c1c1a52303154c0ed517f8ad615b41c6517d89c645ee38684f88d97164c3655179860211828bbc6950ef51f3e2b685650f9d45d604890c4a2e71aac3af5171a182224a8b7c08d010e00aa8b6c2f5075d20264538808a2d7224c39e51698d36457a8b3c0a90055459638c8890a2c70f848b0c8a7108e146a8afc7290e5a1722372c5610dc9457644b88590b31456e455883d910a20f28acc655018611628aac0c3096e454e3ae845ca2a301fc0df514f82e206f20f0c58d072a078279ec0c31e7945361bc81d6a28f151c2cc5143832e44fe1b7913b82e21c342d151378ece1e3c2cc512f8d2a1e1a895c1810a0944a62a591158c3a1d02370c7550dc1444e18083348b2b151425d85948dc30e341c7830d0dc1440e25e807f000144062668494a1f7145420650f98e8e1b92878c2e9074d43ae1e08feaa1cf179412241e18e8e078484f50e18a8a12f42cb50df81fe42da86ec0fb0449426e33a82d6a123182c0c9886104021f4640b87d09017225c4054f1f8a92182c0de8f1b90b23c6644b87b89e27195484841e183c21b92788c59321493c1e25e8ff887bb164c1ee4eff8d26123a3ebc7d70f8d3bee3a7874d0b913bce024818500420372766c4ed0e9a1c0a764c5df0c55399e2c887510ef535de07e84909aeb13a42c1850490e713a4282481f87921402400c43508e91ffe27485008fdb217c42e409d8b221a543bc409b8136003c04e47eb8d361a842e447e785960e223f2c30107111f86180838c8fbf1a2434685c88faf229c42a47d58b261f3e0d6820c8f8707ac077820a8b47150c27185a28f831d1c85086e50f1f215438cc8a711491bd618083608dcb162c39383950ecd1b8614d85c88d9706b4852467184a60d9a305c5490b3117ee45188a08ba7030c03f8ebc8b4f138c29e84f9218642822d1c4f9037a210c45187b68b3f06940ed459d90be1f3a27fc8a30f8511de39e846390ba217c44d4461834a1076397836088231f1c45387c087bb068485242db83d60832144c5830792140a02ec60d0c1614e202bc7510e5e1dd2002c2310c1a44ba001c04901b900060008eff0f123ba400182731e2d000e3c48ee9044e0f7400185cb0bc608e401f8f1280070f7402b8f07083a3b3400180091e0a1e24774822700ba0bfc00282390bba176c7898f1d065a104202ec0091e0a1bd437b8f1d065a1c52001c0011dfe01741ee82df05b63bcc08787891dd2089c402887b10e61fc4144859f047200b400180370f1e3b0c77d80ad01ae0b2c1548f1b0c663c62144c2db1de6017408780011dfe1e24774822705123bec1648ec902263b0c02480ad01ae0364154844b1e32175c32c441d87ba0b6c77986050f123ba411388671e32438431443dd85b63bcc302823100ba043c0048f050f123ba411387d3113a1fac3ff841d07ba3b340ac81f921e60bfc761833d0dea169c12c8289001e006400f8efb01ae117e14985c887bb3c7c20e82db1de6015c78386051aee18a436c8f190eba3c7419690e707b910762ef85e121bd0d4e44d835190be1ef216dc0011dfe1e2412d8ee880bb000477f87891dd2089c02e8ec904b63bcc16782c91e363bec31c82890fda227c3fc82e104e61aa41a8405d80023bfc3c48ee900ba096c779405d80ba015c7838f1f06a6223c16d44118bda13fc38d43dd8bc20dec314871506ae1b3437d877b0f010d4e0008eff0f123ba43f787fb083a0b8477d82730d520b2c1a8cf172282426a16dc0011dfe002478287891dd2089c3eb880304e63c5c30282db00123c143c48ee90bc218a436c8f190bae104419e846080af000402b42db9e3a176c37b82da80bb000477f87891dd209bc89f8f06800f1784314400180123c140008f1d0dee1e2477485db044e001c77d805d1de60b0c1ee8ec9014a0a343f7888f0fae200c16dc35305fd01760038efb00123c140008f1d0dee1e247748f11044e0d1c17e880510f6) (q (ReplayFast.packedGroup 6 0x8bc122425984620962284c4e90a11140e27485028a0f13a42834449877a11221ebc3b907ad0f661dc83d88923163c24843f387760fca14ec2330539124e2c78492891f163c24744958b1e125224bc58f092d1dee2c8877a8ee716443b947778b221dda605c7891dd100260048f04863308d418c431b846a0c6a18bc235062d0c4e11a8312862b08d418a4c09846a424a108c5930421082e2c9820a841b164c106420f8b26083a3bac5910ee91de62c88778980f1ca476640df8466037a602c593214d2fd60cf81d897a712cc8f842138b26084a57ec3eb0a7125ae0ff855f090d25a61f484cb0861259e32a900692cb065c452c5490b0e06fc78d90968f7f1efc430486b8082024a42ec5e10e26210e2db86289073065c1a641398c4604e2417c58f07d214e2402c3df0976188420647c383b6077c0bc916e8f7b164c3e147b9835a0d823abc58706d646d2305c2df0d8516660f281e08a0b217c41c45018cea1afa11cc5910ea21dd202bc59915fa015c11c8c0b0aa2303460282898b0e182c42e885910be225c44d87b9104908e68ae88431146215c60681f58b0e182a09cc4e90106153c1b888050a3214540df87bb0f7a221442f882f1136102c3a183bf0e0a140202bc59915fa153c09c8591181a161c305885d10be226c02b8787181e187c8aa40578b32303402b8225043e2fd42cc8afd0b0e182c42e885f1136216444b87b9104a301426a88571146210c8ae8c0b09d220cc42a88a7109e153c1b881390b2225944b3896912d645dc0f686170c36229439e87050e0e2f4c60385050a0e15a41df90db1aee30241448587086e127422b8455018a1d5c32885a910d620543ee82391c2e3e1c0fa8562980f161c0b4817b03063c7c0c7821316db03bc07a802a914b229409c4a858d2a399a02bc05717e90a261448c0680af166457e85870c16215c451884322ba302c42e885f1136216444b87b9104a30142a78371027245dc5b68f1f037e05a402b807d09aa2a1202bc4e915fa20946028289180e153c1b880570e7a1c145e98eff0a092db60c781931e222db277fcafd06e216442b48eff181212747ee838117cb0c048bf40578c221d442a783710b221c7428c8725037e2f94039827f04f2015c216877b21b61b547cc51778ea2161c30588571146210c8ae8c0b09d2217442f889b10b2225c3dc8825180a153c1b8859112ce25ac3a091f50e861c7428c8be50e0a3c7c5e981690ef60c0428386890d1a3b341e785c8a2bb153c8bd48258a9e0dc404186232409166609c88250a7615546068c050c46161c5fa859910ba217c44d91f517ca46c45e94825827216446068547104a1e1c607861f108e217442f889b22ab47d45f2805717e9211e2c38598904b04e45fa91790ea2151c2c3859910ba217c44d8857114620cc4128c0b09d2211c3828bd3030246c46ba850717ca301c1df91f50c22188c602915d22aa2a128aec59109aa0244218853322ed211e3a885470b0e166442e885f11361644423873c9823135404881d90a6a10c2452c7510b22211e38e9176904b151c2c3870d0b32217442f889b17a62fd48d88be5066f0db4392873c827330442c58721066e2bf41b8854f2346302c09c8551181a30148ff860a900b13a42a783710c461f1c3a085171132226c442885f105e1ef420581b9077e05a428147c78a9e0dc404186230de306fc1a9874082732fd460887470b161c8419b8afd181a182c42a88a7114a1d9433a854f06e2217442f889b0e82215c45188330f02187c60786f10c46301430887c7044a087c26a81430272164c0f684310a6a084a3e3c33715fa153c1b88c110e42162c606860b10ba217c44d87410c2e188c39e87070e8e215445388a50eca216444b87b9109e211c3e3878117a625944b48e051fce0e0419e83010d963f645b682fd03ca064c4028563037e07fc28d887b00ea120441283e6866f3044390858b066e14ec2a98555181a302c602870d0c46457439c4337866e30328c9d0db06610cde60887210a8e0cdc607861f23d247d439c8be50e0a1c348c98bd2866f1e04608833717e9464e8c98c0aa4270dd40c09182866f151c39087470b1616645e9885510ae217445388a310be2294419889b0eca19d4909836906da2f940d2830106c20d7429483370e721bc415e8388866f1c143868c0b03020cda909c7470b161c843b286750e821cf437887050e1a302c27481810a0a15942b5856d071e464c5f290f916da068415f8212a423128c8ee50e7845e439a907c16910e548360b481daa417131c236482d912e20b2904cf1b0371481e0418a86a40b477c0df52038342085404881d8a1671a5c859520189aa03ec0a951ff8c4647ea8fec5910d2a1dda401c88f100547ee2318740a3f313bc29c51f7842a06842c982ed01f6054c1058087011a07a421948018d7e121432688009aef164c1f484cb1aed47d61b691f38e4a1d028f8c62301020f0420751ef817611628f6c12904f6049a859c593216547ae068802aa167042c85944f789c613da8f4c58b22bb457444a51e7834208548f146f18c22188c37886eb180a1264267864d09aa13246038a8518124796061843708b1478e2c980fb042147860b885a2a3bf14643a04817902e3e2260cc61f0c4630628eec3e10819476e1178332848f0ccc1238334a3b30bb40a84795801a) (ReplayFast.packedGroup 6 0x944015428386e2187c16f807d05054b8e29285230de94b8638692d2901b2034405859d11521b9296fc7210e791ebe3d7800ca5bb2164427861f23e54b6e31d85c8a5b301f41b888a4a3130c048c483a6a5af212c8ab83c2a5ab0c043a8838ca5a71d1c390875f0e721aac3b252d186e2187c3a1528581d24a1424452cf8abe1162966c0e9024d4b2e07481fea5933bec3ba504b84e2412a963d2c7160a152461552c78a8614f4583504f86d2187c38687429f172a245828bed1856259603e89648d3f413c2798f8a8d331a7c34c85c8a13f079484f52c583ca0802961c3f30a71141628288aca58313d48b8d1710e714afe39c8827904e226a95ec51b11514aee56c883b25734a3c0ff51bba3761abc22c52b78b6e1c5285ed0bd108d1bee37d8714a56b0f4c28152b387d2123a858c5831aea140c38283bf21614ac62ae8458a55f213c41690b0a55b10dc2b152ab8a4614dc0ec52a98a6e076a953c3e12155481629e84af07824812952c0f90055485e90b84f8a547084c950c101020a00aa94fc62323e9487e262843f243d42be26290aea53b020487dc62321f54a6e34b886ea5331f5c2cb5297861a1c0a917c82d109e48ba94ac43f092d4a4e0c781fe8be317c489250d58662435419d5291907a216a947c517090d4a3624e90aaa5170efc217528989a210ac0a783cd019600aa943c67f0916122428b92858abe07fa941c3e909b94a0638c883b24ff1d1c33f87650a2a122a93ec3bf0e0a1ffa93dcf1b212549e62998496824b01cc0925277832e0dbc8a75275a34213e2870c07f21c149ce33a8764a4e301341ec526f8e023022936c697091d48fe29b820c881320b4204441d835a1072207c54d0e0a14241df840f247e1022935c64d0dd549a6397877aa4cf1d1c92ec72124b9498e32a9262a4cb006c0c2526381863d7a8e1c705238549863a38764a4bf146439e525d8cfe1d9292dc0e1024d46ae02191aaa4b31cac1828702a4af15743b2525585320e3a929cad90e321b96372909ea4a320f4244524f8e8e49363908764a4970fe439c482389c610c421683df077e208c86084f4a49348e41a991f2a48f07b4109524580420612921c5b70e2547a60d491e8a48348e41a98f04a47f145c39b81bea1c31874207840d077e145c28a81bb0e7205a4870520f8e0a483a246c643091a11228f9c36f23e548f61e0921ca477110c2375239832e48de1b781bea46b1c8489b523387c2121a918c04707ad48be386922d8c3a43ea915c5150e7145e656c9178912b06bc44a52298c22489e32686eca44b03fc249522381fe054a910c19303ca07fa90fc6970925487638690a12187430c27a521b908e079490cc85515b207fa208c41103fd485e860921590ae211a902c4f72182480e42b85968f37121435f879b110d47fe0d3802a8ecf1c843a38766a3e315f424b46c18caa1b028f4c30302cd477e2f683d8a2d745c427a471b887e123a38bc71b0b5e1c5a2d1c5430e1a13e42d190c10a3245aa8dac3e1234f10dc243517b8abe121a8bcc0e103fd45de3868597218613e28aac1a702cd451e28490ff0675446e3ca884aa21b1cbc3ba510787fe4582880cf19109e153c8ef914ea1e7466421550b1a1621ce2876c6550d7d43863828508a19f1e1c8e250c98c8e0a7285fc70d1e0942e602985f1049542ce2318596a163145420350ab886e1212853c30106b9428e1df8611080d304660880c69e3f03ec8cd4c118f1a1e925e9c3e9085125961b5896492d71c143af48a78086011c28148a3835e01960328538913f1c140b48506913b013c28348978e0a19343af4895835200aa400c5891001223e1b591a6911b16244b547c38aa61f0a445c22b223522262c38f1e910b164c864487d8b0e42fa43dc555182121de29f8bd290df163c88048698b0e4382433c587228d219613290ce845b08b4879485f8456441a113c22710cd080e2c6820285fb08b417e42ff845a0bfa17dc22d05f5093e114824e850f08ac143428d84560a321e1c3b307850f161d983c4878f0ecc1e344878b12121a27cc4e309f113d627184f48b37161c2cd47678b161d9a0ffc58d03fd08162c682048ed3162c3b447658b161d92245c589091512162c4848489131624244482790be209a3c6c88f0f191e7e447879e9093227c424478b913e1e2a431c89f10dd20de44288368f5722143d546f9912e1be228dc8970a35056e44b815a8fd3225c3f4484f912e2252426c8a3109920a645188288f2f228c3cb4833914620ca40ac8a7109d158e45385628f5f20543d74853902a21f2410c81510411ec642987b08f6721ec3d945a9913a16a21f3c89d07cd214644e88768df3223437c484f91121be2426c88b0df116a643185a8909721a42d4484990ca16a22b1c84f0ac520a642885628a37212c28d4827909a146a411c8490a350f9e41183e68f63209c1f347af90520f9a0adc7b102b51e5e3d7815a801b1e5c00647918f2200323c6c78d001916562c38594a12f0674100c58d0401424e2a485978b0e165a40fc5510b06207a7c3c1a104191dae2c5876a9e0b1c948514eff8aaa480a774c4c921650b6e2c982da851708ac1454ad78bde2b5a766c23521d9385e192910c9aef16448584c0f8b1e42e2606c2352155092e117824a849308bc12443db87720f6a381c4ed0e05059e2778166848b)))) (q (q (ReplayFast.packedGroup 6 0x129451d53cb8f5a21829e4c21704194f1e30f8c42a78b030c09653c386da4ef2122c5ef04894f0694c81fea16742cc3a053bf84da40329dec5470c3e47ee8fd884681af02bc99f80d6a7771ffc0c553b98bd609129dbc04903154ed6300873294c3298425b84c116a5298653484b514c14ece0b49384a76312d42cb53af809a4eb605480d8a75702b406c53a98a9212f403f85971e3648e2006c00d07894e9e0278508a74b1c945bc53a3809e014c28153a198a6445462452ff8a8e483e97f88469e9f415c0a08f4ea373213c78c920ea22b151c25d90b3222943d62a8881f23721c140b490f4a73f4ce442b539d846a08cc1c48986a7371a946bb53998a9e06f2907c54f241e3c129cbc55d0909483e90781bc8a0b10dc33f84590a0a1d9287ac72521e94e5633482baa71f1ffc9c78872a72707b410e45ed8e2a17b4281539190e61ffc0b0938f80a206129c6c56b0ada0e3a9c5c28f05694e263a391658e7a45943b244b3818612cc093538789be13749c2c55123714e0e31f8448a7031544218533f809201342814b6da6d62db2937c38f24de0e225b6cb6d08674dac108820f035610ca99bd15f0ef149ee07880f7005545a60259336a29f49ec8a7484b9df61ec63ba91690eed10e625e933e80b7156c21b843922c2212c02d87b0a5bb116422e843925ba0f129bfc75d08b10c562d783148f2b12bc2a48587114a06f401883ff00ee10148b0855b09ce115c22a86510f2a212a9bec77d0ee9478e10c91e2a6f708641d552039066480a9bcc4a123c94dde0f6820ea6eb149429a842ea6e71344216537190b2424a9b7cf0508c607d23d7c193264103e61f880f9092117e65c0849d17050fe61fc85f90f5d4db616682128faf1f5c849536b83d2069c106536989aa05528aac1e922a94d9e14782b8a6cb0da44445363832e22229b0c04101b14d7e24e843709114d76382918ca6b70a3c1c453598d4a2c5a9abc57b0eed4d560f78316a6a7065c0c98b788e031c0418b51ff835647fa9a8c0fb041d209e4138740a2c716248b151a18e1a46829a7c6950dd54d3630e9000a697065c8f045018c9a14029a4c10b041d4d1e39091a2a343468427a53458e9e1dea9a1c70d18f5092e02785ef04954cee2a3933aa6830144892533f80fe229299ec78f0b2d4cee2a0854f16b5180e30186010a714ce64198458a66f17ac158824a9d771c843928aae9d6f3adc3ae8ebaa66b1c843928cbea66742cc39e53318e421c94595532f8e421c94661532d8a9e213c78c87410a3206f2994c0a5050d4c8e14782b2a4eb15043869274a1eb065c8c647f9a1ea1fe2983c72523451e5605f8794a58f3ca4763811d1ecd397e260859a91db151c43e45a380ae23b42d18e5ea34b07846174e5f985a397c5b98219234a2a2461592c7160a2fb4981c197108e4c0c42c4e5f960a4b1c0fe821d1cbe4ca45f6930717b64c8c5fe532b872a475a994c1e503c230bc9798bfc9cbf0bd40c981e51856161c1d0877d108e30bc2cc885510b21c843a38bed15b21c644278bfd17b607fc3b2830101c219d48cc886f184611f42408371114a158c3a0827f1cbd4c9e349871a831b0dc403e81b8831306340098188a40f01f49035325896e030c43e532182e2222298fc10b216d4c36948848a8b474c3496388ed00ae4c842d18b0716122bdc98f8af906e64c8c57d531fa1422164427872725d60da4985c70d0e79168e98f817126164c242d18bdd06d22ffc991d143043a0bd41d35321a61a4b1c9908b0716161c34850885915f6213c8e2833715f14c86986930b261230cc8e28bfea63b0bd410e531986d20e9a986c05707464b1c27188ed263a4c642c5930d160e2c24850874710aa215c42c8719218217ec4278af70e42487438687650ebe1ce427c867515f619340fb861122861bb42b1821d09a611345805319a6424c645845321a63e1df49848c32a63f4c24618531da58e4c2c5838af921422164427931b8e1a0cda98cc77d16154c5e0b885a2a60f0dcc5ed518986e64622410c2e904390036410800ca09f02cc0154f8b8bb2446a476d2c700ae413c4768b731f1646965ed914317f9456608584969f1730ac10c8a8909823e2a476c05711da456458393070e1a224c9685159a142215442b88590e32213c2fd930715ce1c349698b0b234a2bea8a1c373233623be180835d05920e22476c8ed160e450c5f748eda142216442788570bf6430441988550e32138c98488ed11de2b9c57c82190e1a4874969872514ae13e4585873909822bec0b987510c3a186430981ed071a0be498b855d0e921d2c2d4881922b14c5e3af88150caa193c96b531590320f0a8acd15907854c4632a8458a5bb16a440c504fa58e015c8278b0517fa30ac0fa8bdb25ba2fb40c98859109e4c440b4931386e22222988c30106e60cd438292d0a09f4c34583870d21422bdc57d885510ae216438c85fb109e4b4c8278b0b0ea20cdc57c83010e5e0d741c482cb0ef54c3e0fc8458a61b05c41b885a2a61705c49848bef06de168a984c1f510ae4c1e860915ca60b1cbc04e53039e32471a980c3090b91471e1b891c6a5ff494c42a52fd898a124a97dc3bd0b014be614c802aa5ef17bc38952f58efa4bce34a8d76a5e342fc23190a0a5df020409552ed90c21eb409552eb85d60e9a974c693091d4b9e29b8212a5cb) (ReplayFast.packedGroup 6 0xc941d38dd91b6a094c1d2822f0b2239ac2e4865d0efd39ae2c785910b2600942df83b91cd618a4353944b05ae04d40864e6b8a5a147c36f86d90d92512c21482d7026a025a732c5910efe38c42e489f7140e27ec390853d21421c3442c8e93109e09f439c4e318ae215bc709c68b0c9537661528dcd854e36666ec8d9903f2366a6ccc75d03f236626dacdc31ce636260fc8d93056251626b9cd730b22518a6b9ce6b1cc6362473585710a5e36d4118944906ea0744a2b8d730c0a09c412c8e13003e01a411e831d065618a438185c905261a2c16b4db59b1239ac71882651ae60744a244d89a89239ac6c48db51cca373473f826304f651b26e6c52f0a623a0411a83031cfe0d94137827b04a2384c6b99441064a0c8c74283db14323a746e684f31d313a0629785310a3e0d8c11882511d3607740bb8e809d3714c4297836304a208c42b981c723d23a064f28e849ccb39ac7314db59b6a398a71ace351c5e099c7444e3584c609f471a4db59cfe09f474d4d898ae615c41479417072208d41839435286e51046c4947528965154a2494811d0250526c4c5710ae60a3c1c89437064650d4a0b8e65057251ec6da81f91b1151ee29885930a3e512411081dd026a51eaa40c5910b26270c5128a19143e1f0449e4e65a86e0ac42b88573051e0e4419194350a62164c28f8e652892088409d81dc9ccb15c42b9828f072250dc1919441047a50d41848235282e15bc298851f03b63994a4094830b92192c3458628a90750d4302945ba8b637c2a40c5911386289450c87c1143d50dea1a9436a8ff35841388de484ab16e412a802aa8fb38346b682791cd946b602080630126096406491aca8f71b1ca1d82d528f3181412c54778a5a147c30286db085618b2a3ac5910f0239daa39c25905a950ee031805f05a950de2b88573051e0e441848235282e504c15a8e090bbe181412c801f226950d62b98571051e0e44a0b8591063a0e043c08e771c0e389c0e882711b0539ae2b98571216a39aa972c29125c939aea1a85910b2650ec4f089e5286a14bc298851f06ca0d8412883031d0a37c46fb826f1bca510419181db1cd53a162b9856f0a62164c28f821f04423a040ee817d00560a4407880c901713a062b9856f027650da732c593176639945774e6b999a2cb4732c1711b69386670c8e6504de39ac2288d929ccb36542288e849c33362c2288e189c2b14b429785310a3e3854732826f1d0151c60748da2a86b16442c98c87286a334aa37cadb044d38267048e611c1a09747154e09a8de38241378e2ea8df098c12d8e10a8db38c46b9946b8c0a51a60318258a8cf37241318dbca8cb3ab413e8e90a8c71e0470346f183261bc2a30c27f1ac9517e6f883a11ced51760bb91e8a8b737a41318df6a84314bc29894209c7f3a4c1318e3ea8b31d7473754559c0209f46fb544ba8aa512c6bc54579ae609fc74d545584fe09ec7445453a8a238ac6b6825f1c195146a28825b04ca3592a28cd6904e2382274fce9f074637e2a27c6330cb1513623e90a8a89709f413f8d70a893164c10f47e18ae615c43f04eb19c721d7471f4eab9d561d7475847f98ff20b82a23d447289238241398e34a893099c12d8e1ca88f383473682611c5551166ca82631b19510e74d87371d3951062b2851f06460c94439543f8cfe3ae2a1ec5451a0548d62a39234a8770dd43c0821f1c0d50e600f85c8a86f04d48b78291017150d61ca8b9ea867164c1728220814b029414654318b221e12a16c58f0b2602a4a16542f8c720a32a16c12f1b2150ae2c7859119e20e5464646c78bfe163c2c8863b0d8e1a9aa14c37503bd509e32f85c8a84b02a408654238b221dfa342c5f70d0950861b98364a83f07940fd541d8ae615c485a541b82521eac42d859aa82f15cc2b89416a83314f42cb541786020e42a0ac5930441377e746875d1d25364602f810c853f0a7c72282ab1b210a7e14f82a51b2537666ef875d1bb1504ea098e891cc209cc7085413a82639b413b8e0ca82709bc13e8e1ca047408c83882732091406613e82772031504613982791df93c8e1b68bf09e433c0479186af1e41503e86c8658a81b106c87f540b87c2128c243535184324d42a04c10b2335501e174940584360e92a01c6fd062d34f6020812f275934b6a018d2d094634f2694c4b51a5134ae24f84a51a5534a625484bb1a51500e24e84af1a61500631d8668a7ff123c24b813709c14ff62c1843f098a19849fdc3d308d90f6e20f85e3008e0f6a966c4a125994fe6892842aa7ef151425185968163057c058802aa7eb15142cb53f3835a086410853f18a96187495753ef895219fc9f687650a1a14542cb929109094fb645588ad107a1fb4242850b0b2d4fae2a9808d02fe0762884c6f722114fa602385e3083e0f62821d06b20861ae483453e7a0063f4435c8ffca7cb0a9402580dca7c704ec0a2846ea2cb1c848b253e193ae24741b78a4913ae4d2c48e53df9106216a9dfc3f50c4d3bbe2998523085e10a40a284dc9dc73bbc139826704fe3b8a777d3bf04f2098477753bfa77e3b929eeced91f66097c7d053db808602629ecc00f0036061a00ec72d04b21a6c00e53d78d8e44e29eaca8301862fe29e9c1c70125007600e801f22bd4f462f59104a79f4f349e78a2d096a289a9e7c4bb095e28d29e6ca511456)) (q (ReplayFast.packedGroup 6 0x36ba6d8c5730ae20a141c78dc905d20bac6e681571baa0e8c2c78591150630046018bfb01d219fc6d882c71d7137562b98571050a0e3c6e482e91b9a055c2c785911506300c5fd80e9072a368c5f182c3284137360ab859316d537260ab80569b870c8c1c64dbd846a08cc1c84db98c9617226dac0630125365e1388d609b1b37646f84d8b8ae615c41c64d899c8239dc12d826504ce36067138d830d8e3ad26bec04b27a135e62f290e29ae71bdc17f4d6da5fe247a6acc5e10c591b1e2f2829f808a44120abc157053e381a0abc15705c60b9ca18429f82ae0b8ca1941579ae60a7c0ab8d5906561b1ca3f83a11b0609c47134d5982ae0a7c6ac8e731ada0ca46c48dc29adb35b4706947d04be38ac7328d991ced35660ab8d73053e0de42c98d7d1ab20acc15d94511af20b246cc86050bbe18a41d586db029e08726acc5731afa0a7c1948531063a059c29785710e0608f411d822f046e055c6b9837906e6164c6ac8d5f057236043028db904aa03c46cb821d1b69360612c801f00d2172431d82d69abf0a4c14882551b1535666c682651ab207e46af4d7d82ae0a7c6de8d81045e08f418e82a51afa09fc6e482651d61372629785710e0635cc14f83731d6e3aaca1186051c62362ea1c82589b030ad46c582711afb36043ae8d7c9b7b055c6b9829f06e615c429785650a3e0ac4a2882311af218142ef82590c52003c00f94770cba19942e491250e060c7c4394d799b7a35e41388e1c9b7b09cca304db584fe35826ccc6051ad1055e0ab86c79ae6517c14f4353852200aa0abc3531ae60a7c1b9815728d6366475b86c71b2536666b9829f06e6055ca358353284636d436c86cd06520b4c1528d989b7308c42b9856f0a6208ec18e82b102ce02e412a41579b920d4c6b9829f06e6055ca168d8b05a20b5c0318da58c1209626c5c2a50552388c3ae8e1e82af0d4c6e48d9704ce35cc14f83731b7a08cc1488dcd288e362c03182c9059609646d28e210b72044c35982e10ff6200c0ab831f03f236e20abce230672383c02186f70056055c17f4dcd86a60a7c1948dcc9b7b35cc14f837906e615cc29882b3045e08ec18e832902ce37546c6cdbd03f236326eac06304b2024c304825501e20b5a6cbc29f1c3a0ca47558dd50562365a6e4cd73053e0dcc11b8dd90742364a1a9cdc9053e0cac6b983731b260d4a6eccde504b609cc6f4946b1c0136e66dc825b04e636f4a358dd49b930a7c19685310ae60c840b3832b1ae60de41b985650a3e508c6da94470462018c8d68259056616ac2db85b905221c4c453802a9b6b51ac36c86cd057650b416c4d939c4e096c1398e4128d63ad21a9c29f065a14c42b9832102ce0cac3828d7306f20dcc1b48571216a39746e18e6300e616442c98d930c2251ac7158347164232545c687210a9e064c0df83530e7d364ea238231235a07e46c94d9783f2365a363c2a70d8e0b4a6cac4370e8e4fba14fcd730ade14bc2988565053e504c70482310c0a3594031825906c20e9c1d283031ad20ad415d8291008204ec0158097077210946b8c46d01b135a636c91389acb35a46b28e0d04ea35b26b2c27b04de35926b4ce611c2209c46b8429f9ae608ec6da829f054e0ac46b48dd91c9236540518e131c6a512c744806304b21824a3286390d660a3487e87f705c2043c0498df7038e07e46e44e2f884a025a6eccd69053e0ac41538d7304fa37647174e139c260e9a717c3a71c26365c0fc8dd49c271b1c36c914105a537666b4829f1b6a15c42b98d73216a0dc41b683a7074a2c84a0381c7154a512c16f86d9192535a614f82b1054e39847228d93014635a4191832f1cba39cc37b82870fde200c1b682fc9ad30a7c1588d9303f2370a14fcdd9064a0cbc6b48e611cde39746e18e1303f20a7a709c1590c6a42543f7880306da0bea6b4cdd9064a14c42b9832f02ce36d411e823b045e35a47098e2f057238e47188e3f0c0a0954304944b0dda0334a064e3f87720cbc6da823d047608bc29885930a3e09642e480630e1e077489280d3043a38fa71cc3b90b2238e400c82590c0a1dfc74b827d1d6938e612a802b0c52018ca254e2f9c260ee46b48dd9064a14c42b9832f02ce08f411d822f1ae6164414982910596095401583a70b921c3c735877e9c2708f46da8dd9065e35a428f85650a06384c031924304b1384e11e8d690a3e14b4a2586050c5218b421586e31d2e09ec6c14d699bb20cbc11e94671c2635a471a82a5285a0b542ff86290d9a39b2709c1f9288935a66b4826304ca35c26b4ce2f04f635a26ecc23d045e35cc2b8852f0aca147c6ec94410ffe1c0c1dc85710ade16441d3877f1c7217241498e129bb335cc11d823d1b6a3762736ce9704c6390271fcdf728b609ec0318d609bb316441d383a50efe38e46ec8e651c7e018c73586cd289538fe71f8eb10eba098c7464e6b8ade14b42b2851f00c601a4a2582d70dc618b4152842b08e6449271cce651cd61d74746827d04c63aac3028e389cd73a4c71f827d0c0a3aaa732d4591ce5376612c8dd91c6a3984715826b1cd937662c7856f0a5a164c2b2851f0d9a1b8c31682d305b20a44152810d08e604d49fc4db5847a08bc2b885731ae642d4297853128420d841d38253060a510419183251b6a37647328d73047608f4a1082510a5e14c41b083050646) (q (ReplayFast.packedGroup 6 0x1c3462e4e97877613ac29c4e938192033c0154bf58aa605e45fa4e598a823962748c2c50ef539be07b82511cdd3a361838e89833e059a742c52325513a0612a82589cff068c0384e77846a08c41b14e738a4246fa737c3ed00e125ee048897b1b0939b6218842b0bc64492735c05f0082025a732c239225e399a731c4e3105139860d294288e771cec28687429cbb1a5c9594e59a2d61d0a724c33b06621bf418d4c0f8206303a496c92d126200aa722c1a301160762720c72f0e520c5a3cdc6550c3a12c421b83e10f3538fe1e091a09c7b06b41084e3981fe1a9424a4e35835605740154e318b7608c411985c10d4e0b4a715c7252785389e86590429c471c849c44e218a9e471a70fc54f248138762a2923c9c33153c9684e158a9e492212ac23104a934b66948d2c803b1cbc00e4d2b895234aa709c04327a5384613b94109c1f14f490e4e0d8a9e47ca704c54f2471056e273815a8f2f139c3cb481589ca205237cc4e50df12136272884c87cf0ed41f34df98bfe4f5a6f6c1a12791377e05693e49bb301141214dd586e64b8a6d7c1a11b5d092e197824a9b9b0c246034dc98b2a12ec42d88830d8936c63be83a69b5f085c7884dad8e5a1ca477d87df0eed12362749132890b128c1f08484816b160405a848c95c72b8c19d4837896e117441b94189b5710dca054d9787720eec2dc85b10aa2365a6d3c2e90749368e38689a092f716e42d8862d14da18a24b7c96f0caa25ea6cfc3790749141624f85049b3703a47b94d978c5210a26b2c4d11ac9364e834905104c640da6c6c3b90b8616c42a985030ffe060438a4d89a0f24144357907a94db13546b248659dc629b4432901104e23bd26c2c3b9077615542174d83a6ea43126c0c2e3074d28c628c82008f831cbc3e04a27944e12742578a28944f28c42518a269aff127421b939f283120de41b885a9acb0ee41dd80910aaa10aa6adc4cd16e30ef41dd92e894db3b8c780901704be40c23e0c1a50a711dce0d683648d8303cc22384908ae75004334863d0ee515be25c86c08acb0a3c15a8325071114c6147823d056514be2a39176868715bc6e4834302ae14b429785910a62147c2b283a5074e2dc410d8d650ae61f841b09421064a0c8c86d81dd008a1b1c031809708521dfc26780db27aa366c3868bfc8ae735946e483430aca0e945b8821b14da15bc0ab858f0ae615c42c885310a3e1f041c68325064607743638d5b033a35fc6198c29185e2a3c85081e501d248626adc56f0a3e14c45b885650ae215cc0ab8a6d1b920d0c1d28d6504361f041c6832303ba01140398307071e08bc2c78bef17d625745f68a81214212ac07488610f5a049c14c80bb0056017c6ad4d7f872a510c73f47c18b22300c5ff8bfd0f822f8a6b2c56514da15bc0ab85730ae214bc2c8853128820e341b081e51ab3300c0f08be296e30d0c6e48565074a29b42b781570ae615c429785910a62168ca20838d06c2300c57d8bff1ab2475a2b2ca6d0ade37240ab85730ae216442b2851f06e60de418e832906560e3443985a31bf235646014a6d8ade37241a181570b26159428f8b7514da0e941b9837906520cac5b48ae710e61d5c0b88b7294db055c2c98b7114da15bc6e4821b0b4651042c985710ae60e345b54b7182ae164c2c78b7116ea12ac0878dc90686359410e8ae7074a0dcc4b28b689acb055c2c98d6516d21f845b54d6582ae37241bc85930ade15cc2b885310a3e2dac1c683250646077402291050bd60db46ef4d5b9b56361408e81f91ab6071c6cf4d618a9e1c940cb91f306de2244404834a9ab30e545f14d518676179c571c3310dfa1c4a2b7cdc9068615bc704945306e62b8c1d08d8c95c7055c1a18d890adf2b8c1a1856f1b9235941d08d5095c70d0c2b78ae29aa337946cb8df095c7389c6c182711ced15be6e4856f06e60d0c6c683a11b2639da2b7c0631b920d0c0ab852f0a62504ca3586050fc20d841d283a7060a35446cc856f27d2385457184251c322fe2571cd590676071c9ed456f8ade159423a847315c6011c0a280969aa3159428f80410276025c9e9841f0676140c8694467809a17a42334bcd8d221a2c2e44bc19a4234745d992ff19392b8e2b78565084a107c237434382ae015c74f815700ae36c40ab82e917820d0c6b0942115c60e54a158aa51aa20e741d18d8095c73584a1082eb02ae163c2c98bcd0582368c5ca8b9b15c619fc1cf8e3d1afe3a42571c58f0b262e54a1f8b9a86872f045718db10686358615e8bcd9bda0e8c72c434385d60ba42c88343179a2afc6a8839d074635826a8d471057e37b25e6c58f0b2233c21a1d4210b22164c5e68a7d173a0d0c6a8837915ea187c2a3807d249135860ab8d8086870e7c1a14bc18ae615c41c782bd02ae2f046c083a31bee37a4134825d04d635846f286c71c0135fe134825d04d635fc71086c71d5936067208e9704d209741358d809b472f046a88343874637dc1a18de89aa33a5c1a18e4097830e7c1ce8e0695c70bac174858f0ae615c42c98dcd0fc20e3c16082bf057a2b8c6a88bc917822e6433f8e3d06863a441cf8eb89aa3163c1ca8cc1196a2aac33f80e91b5d2b8e2c785910b262f2c5718d51198603a46d383431b5a0e746d14dcd8b2233ec2c98ba905d60ba42c78395157633e46768c910cfe03a4a1082c50586) (ReplayFast.packedGroup 6 0xa2459f8e1d16851ebe59e87af1a050a861b4854707060a840b48e9f167e2cf40f284af10fa02ec76495258f0e2832764c547108e2164416884f10aa2b6425783692a5528263908c62854313c41b482a10f0e2824506c62f0c464002504cb3d19fe28345048d07032622240fa816f0caa12d442b9007106617eca1c8ec9200207e4309861925624b74383875e8543548c150838106d2151c1809525095e165c42a885915b2213c416952b2a4e1c14311873a8fbf1f7c733552b83ca188c3a085190a2a07fc206807301c254aa150c3690a8e2cf40f2819303ea215442c8ad9109e3c640ff81bf01c201cca95838100ae0da418095270e0a0cac39d838904fe09e41508f98aa57052ca94c2f300ad549e19c8389054a015aa91d523198d54961448b3eaa470a2459655218e4a06748b0551f8b6a19aaa8ed51d0976128c677551d99ae12a466e551ba78e1cea6c9cc191b2522a6454884f0e714fbe1ba81a503ae3a149f75519895e340aa8bc675249d545626883c908dd49663879258aa270dcc1d2530b8a824c2aa88c4d508554a7e2a5929eaa1f150498d550d81863cd2a85c6d905693a360f78e8ca4ab495401555098afe44baa83c0871d260542a82ce651d0a457c190829b0711540e7428e64aa0316c401554ff897a04b2897c72f225d1b5636a877aa9fb1d6c41443d38e220f4c28454fb8e1e1c0aa7cc75129ad53de21f84c708e553d689c94849cb30efc72c459f86ea167aa79c5dd08d553c632a870d29df401c9e1900aa9db4cfc06c54eb87a2229c99f93a300a94a9e24d92a6a9d31fac93454e782d2512a9b9c3c901224dcaa72c3c90aa2538e8a480890855530e26985830cca034c239847108820f4ca6154e18a9618741f084e3104d0ff61fe8826a9bf034c0aa54db8eba3fea204c40910b1192e2e4865b08820a6c32546fb8e2e15ec2b586fb07a6536aa6ec57b0ad6207c1e486fb29b7179c23653338a8e4ccaa6cd1c529821e1aa6bc69524d1497e287925e85ef140c17b887282cb0e241c7872902ca0c5a634c61f18d153567ea8ee104e23ea2a69c0e105ad4a2e1ef928aa4fb18742a5884f24fa145489454d18a6e3992a67c28f27194016386900b0f0e530480254cd8e424ef28d3c49d234d40163868e0f1fee402c2278781200a1cbc3648e66a9971a4ca5f54c986da325aa63c4372969531630f8ffe95fb1cc457e54c3a2be3992a60c7810da652fe3978e66a97b4aac73254bb881601cc0eb536985e64da2736c3e9099639b2960c541258147be15a82b30c9a47ba324c649089152e625090baa96f0efc20354b58942121aa59c61d1c1952c611e82b4a95f0434168514987764522a56d26718b546a60df8611235152ae2f485df085152a6149864aa4fb213c416874324fa101a607c3e9181d529e1df8454a94b1d1c66954a38e0a3862a50c30126b544be3ba912f0ef5527e21b883b0ac61444855549d8b66526e2e28714a933020c0df549780964f4295bc5ab256d52562d885c30e29524e02e8258a92316c42dc8628a87316aca1c548f8b72170c3998e96a0df16c42dc8626a0cf41bc7a9845320cd52362d985bb0c51522e1b68c40a913125c3698490a90f0d941ae872b06314da60489368a90b187c80045f180a617c2a41c3c1166952060418f26a8ff5164648547d865251ee0278248901b20341ca8348a8ef187ca3ac07d0de151c6212862ea447132c911546d82c20c62a33c60322715196209862e8dff1bfc39943ed87da1232a31c22f04660aca12bc2350616095aa30ccfb072a3242a2fc61d20fd516e291852506c550d61b89434a8b301f430f8e14a8af0bbc1d2545582c20c7c18b545182c20e32a25c54122f951261b88af6a88f17ac12454458d4a399aa21c6410cd151062f092b70c5150fe2ef8627287316d433454378eba422aa1ac36d164950ce291852506c150c60c98721231950b655f8395154950ae02f8092998b1c9466250e38bde0aac871542986e22c6aa11c25106c94f0ea0893c2a843064c96554178e5e1de228fc51f0b01505637e9140a827179c2f48508a82316bc2de8668a7f30b8c1d253ef9cee45ba9f2c3710e794f6e24e8596a7af43048be52a5833a07d41b78f1b273103ce07992a4a7a70a541c753d18bde09229e4c35123a54f0e2f38712a7130a3c16b5225899a1a5c91253458efa0eaa982c28f05a54ba634b8494a5cb02cc16c4c0f981e1254971c10900554b4697a8b5e88ef1c8423b52a98efa402a941c77d2389496e17883a6a49308ec15d52418cba172291ec37324730bac1d2521d85b24b9416b521980e6496a8f9c77d2609471e17583aa9cbb132472e51bf893a3462662c721198946b64ea89d7005545de21792830859410e38b9043201545ae1f486c0a28f03fc16c4e6380c6025a226c5fb2182150438684f5089a398a861c4af0782430c2cb51418bde1c52899c389069e0b4a875c6a50ef615ec86bc493092e0fa427050d38bce41eea0093450cd1190e2c0864320f5432e2c8875121ae0e3a83dc6a50891410e3868c7c9dc7094c77d4eb79d6e21ca226c44d0ebd3ae61b791d29d6f15448a34eb5845e0cc2758c4af21d53ab630884309d572c741b78c429d3f474c78d81f49853229c0ec46f18a9e1bc2547cb77185203a45474e9d8e722286450875e9d371c943908ca29d33))))) (q (q (q (ReplayFast.packedGroup 6 0x38748508b3d10b22cb426a884f299a464419b8b2290f70b5c360c06904b115ce94f91f51a0a184443d42a185421e1c3608573188e317c1fe8547108e21644278b110e8638ac61c4743834a47143a1836922ea283462b47438c3e4af22b9c6c105421e1c2b98d0f0caa401c30f94392a4d15ce1fe82a10d821d0c3c385470ae60da4a56818103ae024450694c8a95b1e1c487890b167e54ac32a9007165a19bc3a88e650f62533c291898f8bd2179c3ff457387fa0a8436087430ae63a6c9de45738f0e38ac64c86550c3e4ef480390010e3a177c2b947438f0e484c59f8655200e19bca508b2c8d830a846918547108e21644278cd118c2348c2a383fd168e484c0c08ca1253e483c6838d27012252f2150c743295a1d0c62f82a106d21d0c1fe8547108e21644168b110aa606948ba81df18ae01cc62c8993131e12bc3e1862323ba103462d83df0d810a863a182a1295b317c949c3fd0a8e211c42a885915b2213c58881e506f652b4048917525261f7aa56cc57253e30e2150c74318be1d0c2a3884710b2213c1508a850f024af4308862318ae13540488ee1085a09e48908fa8a57b28243a04a858e5e2a1462342a1a57a0a848c88a0b8f023f9a3a1c3fd0b1a1d0c1b48a0b2a52151c42394ad2a0621643c08e9b1c0a54ac2a981811d1a076c0eb9523031e14d4a64851b07c20db44df89c3193645bc360c4cd0d8154ae591920f169154a61b68c9eaa070ff43a18a0b06d252b4a9481812a0554a63a183fd14163c52a56c36d190d282e90986d516591d0e0f28a0b0f023f9ca5692130e86327c0f08d248e87060490985530a8e211c3a188592a46483c427929f1a1152b61fe82a11689282ea5683fd2322282c5a28a1f1436060474682ed1cca1a5439692ab010e45bc12c829905a5282e1fe94ad232207942a3884710aa216456c884f0e86067439281ff0e820384a948623141554a63ef808905da399434a872d296f096416c4a0b967a283c505818105da399434a8e8d25560b5c14c916e8e87151c4238859105a213c1fe8b231932154c0c09523192e12bc31187430e821c1428a94b70a0d548e42a8ad903ca02443ef81d92527038494954ada57a484c66781e50a8e211c42a885915b2213c643819d0e4a07fc3a080e10c460bb48e68cc6a57b0ff4596484190821f440ff513f81c2124274ec2e5029511ee2f4866a87ff1d1c3908e9c87fb11ec1ff854f0326163469187871c0a44fc1fe84c709a2345c68283e10c3a333ca558c9f238a349439092bd24cd52ae2a7836f0e4a209a1fed13f07fe11ec3c381931ff252ac1fe8d1d06e244ea1fece051a46064c2c683fd193e4714692952300ad0ff62a7836f0e4a43d4682861d07fa3852a55c3ff199d44fe1ff847b0f0e348c0c98d0f0caa401c33794ab199e548c69294d9295a327c89f8d1caa4707940f08c5f2942327aa56c3ff08f6348c3c38d0f0caa401c3378ccf2956286c50f94d90ea2327c1b78c5f1fce1ec4a67935b063e504aa55c7871a46343c32a90071ff2127c2588d171a0a0fa4a5694ab0bce1544805870d1a3952b6a008669088a123a6f9cd2103c2327223dd4ad07fe064c64f872508f613543e38d0488f70ffca568c9f199e07940f08d2507fe327c392836f0a9e064c0d9858d070237cc7ee8e650d2a14cc7f18e391a2e11ec23e851b0f9607faa7ad385065a207aa60c6d518b952b61ff91d9999e317c36ac30126b6015a1ffc3ff0daa1e1c342819306e23d040fc88888dab07940fa86850326215456c81ff01c2134c8ec468581a6015a1ffc1e5032607d442a8ad903fe038442c8f19109e153c0d9858d05421a1436a8c9906de1c947068e091fce37cc8b083ff00e61e1c3ef8cfe8dab06cc36a543f83fe3b2607091d88d0b0a84a1f8547108e215456c88591e320dc435481e5032607fc070810f1fce06fc3c080730ec2015c1798fc702a60b8436f86e30da61fdc7f08fdf1fc6214432886848dab3b24150943f03ca151c423885515b2064c0ff80e110b23c641b88fe7037e1e04a6080730ea21cbc36a81529d93548c1508ec9287f1e1c1b88fe69d93151c423885515b2216478c83711d91433e32a861d200e50fc80042a185420da42a3858d03ca211c42b8859109e52b4a7a8b3f16861c34226873d165a1d1c39295291692433c59154f5908e216478c885515b207942c681932642343476487871a3e381432a84b5200e3fe49e184cb201634543ac92aca95b151c42388571066215438c81e505421634a7a94ad1216243c59f8b112a521e1c5a38e050caa12d48038ff90cde132c5a0843724ce11642b18b4901761d143d882e50a6154a60f2858d09aa53348c88380a99b151c42388550e321e045a48e051ff21c843a38765093a158c33a8b41086a4acaa56d4f50a8e211c42c8f1910aa2b640f282a106d2064c0df81ff00e60384a5687df0f0e34441c08369238a533468954ad8a8e0da442388591e32064c0df885515b222242a887191d921e1ca94837d18c2471425a8c631ff2132ca5655298a8e211c42c884f07020da4a94870506561cec13c8fa8aa530c040b4917f10e553d65968cc906d20a842a3884710b23c6442a8ad91d921e1c6688655200e50e4a7a8cd0aa4f44e48004ec983ca064c0ff80e1037e01cc3efc4d52a52054a3d7c72f0fbd0a861b482a10f5e) (ReplayFast.packedGroup 6 0x46fe25a91bea3b344b492a51c98c3e47d227cc17109f102be05780dca2fb07e422e45a18b420bf28b8c51b10b143e643985090aa243fa6d6cdad0ee9433e1ea8508a00b17a48924fdd893a3fe2764cfa904b63eea746c04f031539ce06992709cc319d47304e6f8a06477c4394e6187c24fd442a883b2519396633a93889c73013c1214d11a9062cc2603cee11f52097c7dd4b3d82ee3a32542c16910f92836172828f05a128262aa817f29d520be17293229047057c0b0882e890f052c0aa80e10932121a3efd3df0d851ebe35a8fdc8deb08ec159469987d238e2342c089035e39ba2b9c6990ef514b611a823307110ff626894de87ef03fc94d42a18b1a0a8429684e30e1a15041fe85730f0e1a1469186f5193e067439283f7098e134468b8d0507c2187495f43f78a821c3427187af1a0a187439c92c1112245841fb8ff88f5f150438680910aaa1f7a37ac68518be0a841fe85730d0a348c296870d0dea341430e85410f5e224c39c87211a4a46c466746f5812215547308c5e8d0b0a842b987870a5a15045064573854214b42a084e309a61bd434285731046327c3928a0911224a7a504c19d0b1a1c648b090f907be0f845428d2490470a84296857318be0a8429685730dea1a141fe85410e1a1ebc4498823236234943908e0290470a842968573199d1ebe50f8541218245f4667816923623a343c093ef01961d0a2b9c4d30ae51bd615084d307fa14b42a0870d0b1a02442aa86f50f5e327c0ce87250fbf208c30887391a22224c0b493d68f5f13c43ef90a08deb0ff42aa809105423594269852d0a821c3427881a51cc245d40ec871706d205a493a917d0e42430444988570e76184421683cb079a062c0138161214234946678c070f5d1a1615083fd0a5a15045048d05108e215c62b8cc7218246c4342917d0f021d0a1fec3fd0dea14b42a082a1168a1e1c506c84710ae4304342917d0e8707e47a046f58a5a0a841fe84d3168a15ce70783bf0d0a39ca296c2a10b1a2cf42968d1d0a8e0794423885510b22b6438c884f0d0a15cc3c38d1f1c0a1bd468184bb1ff2131c68a83e124ce34843a1952119391d0e8e28ccc8deb34742a384d1012215547fc814d0952038468a81ff12d2063c28c861122ea0da43a0457385422cf42968d1d0a8e211c3428859109e15cc6819005167a14b462e8b3d034a14b41508d1d0a8e211c34285731a06134c42a871906ea33348d883010dea1e0469091c90a663fe43a38765094619d438d8d148deb0dd40d286f48ae74da402b452d854214b42b98787141a18bca428d068a5b134429645738ae61d0c62f4a85a64e345a3a1c5730e864a4a2b9c2a10e86134c2968a090a96160c6c68553030221cc2818711077e2a1450d8c9f0ae6224438c90f91a4a54146674a858e0a152c42388590c4620b4427854b0e761ce41b48515297528260f284d3192e34140ce8547108e215456c81ff0d0a3b22296d38502fe06042964743a426317c15085532426134c0d293eb0a5a1d0c2a58e59108e21644278a850c46282439c4a85a4262a1272cc5830e0a1ffc890868500ae0bce33282f3057514b640f93730a5a1784a4d452d8aa6160c274938507920244a6e8179085614b48a480af0886545259ec3fd16860ff472c8b3d2a4a0ff40f28b450542396459e854b108e1a1442a8ad909a6433c591819d287d433e15083fd168a396459e854b108e216442790cf165a152c31183fd0e721c848c88b48a19f242c487875d165a015c33294c30f02401a739c4710cca015a72cc2a10b060ff4485890f09a24e141e485510d0a54542218b1102f6060ca71919c9c7f45c48be4d119ce6075c21583691cb120be3978e6706ce0b2c1c94743a426315a150c2a10e86343c68e870d105e1e1c691865529dd20be15087431a3a150438684e307fa2d142c691d9193e0674392882f09aa02442aa88230c221ce49608891077e45841ef842a905f1c9468e85411a1e34141b68e3e8e870a841fe8547105e4af43a18d111a1a1c344238c5910aa215c42c8cc90e3217ec42792d31a2646c47158c988e870ff4150882f257a1e1c2a3858d03ca211c42c884f0e86433c80593c3200e195419b8ca0a19f1c3468f90439c5632723a1c547108e216442790cf012215547308c470e86410a867c547108e215ca6491c5219e1c34861844d0e8e3422867cd1f219e340a95ec787167e2d1ca788b42905f151c150858d257a20bca568c991a1a067439284e30e1a383c423885510b21f7c8b0884f249633faa56c547108e52b43efc8572182215456c81e50a8e02442aa87df2a4603840b481ff22fa067464e54ad8a8e211c42c884f295a1c348618337192d52b62a3884710b2213c6819005a53e3272417d2bd0a8e0a840d2882f1a1a1c344238c5910b233241ba884f060245d48e48cff1c07188c39c482f834a151ca5687171d32211c8058e0310ae1e04860872f200a135404885551fee0764417849d02d245f468a5005a0161e04a6494d9200a54647fb54ad8a8e211c42c884f0a8e06941ba9175295a52f4a6491b106021e048e4900b0e7209dc13e82811f523f5477085ef008a0bcc88254c9999a387466354bd86ea3f9c39d87810c4646c466354ad8e1a340c2578623199a46c43c08ff920021d7436d9006a57b151c15083fd0b1a2cfc5a181e50e1a)) (q (ReplayFast.packedGroup 6 0xde4048855503b210440c5801b04b20fac177816906d2151c20981e5217a211c05d885526d2052c0aa8ad901c212640ff883f033a4f1a209c865224210b424c84d5107e187c5c443eb843645d41bc8377012215540ec81330b5e16b42d582ef07fa1044736816912f625fc2f286250316006c01082590892514c1f584130bf120feaaa90b28bf3055405d8b6d0bf2151c5fa45f996da268a1f5c55503b2057c27783770a724ed42778585107e0eaa099c21b22ea0de4048855503b2104417783fd2682092409983eb085e18142fc94530c0517e6277818a8267086c8ba837901220bbc1fe855503b210449a0818b02be265c05d83771cda05a41b4813309aa10b4308936b0a8e42f42fc955c97eb42f42fc41338176086c04882ef07fa15540ec8411268205a48ba83790c5210b424c81330416268eaac955a932f092410d809105de0ff49b482bb288654a24bfc4110436024417783fd0aaa16cc2dd8015004e44944bf8379124a062c0ec49258122155429a892526e925fe0488555218a360c29a8925aa2218a2208c2ef043602445fa922326d2473405d80e112fe43140eb9537031e05a40c08411124925fe4d182ef0436488c8e680e101222fd41fe837906ee5524492897f132e06749e092ff093a26c434c899893470bbc10d922301222fd4a20837913455106118822f10ca08cca8583aea4472fd404882ef045e08c42dd85b30c5221925fac97b043602445fa944101763a4c2ac81690302488caaf955918a2086c0488bf528823a4c0d180cf05de49ec147941d239a0b5c1d583ed0ee21dfa859c5472165557e048821b05de2fd4a2080cf093249ec0a9441183ca1044a0f52238122086c1778bf528823a4c2ac8181019e068c05d83fd244555762a3859710b2213c9d28740a447086c04891e3244649ec0a991cd09322e1caadcb812ab610dc5c1555b8a8e165c42b883308b219545c45559a83e13fc42b859aa883086c0488bf505de4da40a5955906f249ec048855507a24fac0bf850728824dd29e0c1e50a8e4f02aacc09104360bbc0a58bf503ae05fc93d55578a8e486aa33d45328ce21928a6c21b012245329cfc437093a19549cf859aaa774ab49e58128aa7354e4a9d536d83da08e46bb853726d9555639087251889554e2a3861d0b2a077e23187388163077c0ed805f008602c2a80c22f2a020922aa8c0452a9f1794124554daa9a417c3589056aa9b1ad4359907eaa97068410b82109853154c0bf8c28aa9306848f15547a2b6122aa3dc32f28f555160e88092816b02d4973473f8e1a1cfa972d2e50539550e706827f1c1106d62a68517036a1032895c553225553ae2a894ea9a6312ac698448990761c6424445ed8aa6160c2f68d74aa830cac9e8553f8142031aa9ed015203e099c807553b9f323e6c13e8fa0aa7354e4139826f1fbd54e67e682771f8d3e9e7d38f7709e63e72961c05d258554de0d0821721894af641d8ad925792f4e2618bd2a55b12dc2cd4887910e1fb42cd52578b124ab2288c15f030911fe288847f1051122624584890a2a495aa9ac535041554ce34b881caa5f0ddc8ba51bb8efa54ba420c4ab27ee549a3d5c437094203a406181e503fe21043e487cd10661eac8dd52f7a5ee0cd279ec0db1e7954c677d94e8a99b334c33f8cd0a7ef20ec56c93f6a5331f3494c883d0a16122a94bc1ef299939ae39592969c8b04bc73545598aaa391202dc55900b542c62a590b09abf08c46af51b986de46e206bc4e901ad4a762a5929ca45f14fc91750f586de43d2957c54b255d4b2639792c89a63130425e8d3088f711ec237552fa3fa1a54175809d0e9e1bbc330915eaa5b49e43bc412b85be1884095840d01c249ce1ef851524e6125a420c0e910821222942c0e90956166c42a877b15b220ec33a9284946305a490b4205895608123b5c6610de51da625580e90a8a21a41f08855253220ec446456195b21c643b4876b0ac228c2a95c675103954a615c94470565549e42a859aaa4b3c6c0dd5523aa460e741d0901aaa4740941d19014aa431934a8cc28f05ca0ae2a82c3bd077211d212bc30d04ad540e352881ca9e342dc1639322a46f01f491b51fd8efa47f28bdc5491d3d081641d8ad901d20814101851722f51a662658698a9df03ac341911aa2d7132c8b554e38aaa4dd40ee54df84a2043297dc4eb25f54bf634992fca9bb2ae40748ceaa5ef4bdc1984d01958212ac68054d9897a128c56254cd86163a22a64c251214d530e416884f0aa642c275ac2351d6952f604590c6903b03fc263843f09251ece3d9881ca97713042558cb6a6cf0bac9b352fd887e4bf28cac58f23294ae625580e910762b642b0855d25710f561ea8502a95b10fc72e549b85e236c294ac67507be4a52943c0e9250d4d769c2881f02d24d72971c10325c54fbe64492ff19bd4a169f79284a9071a94659528589564a129fbc0e927ed50fe1b893bca5bb195422e83b325b948b603f922ca7ef4a149f7c51709154f7e3398810a2e745cc39c53d78e1a1ce29c5c6a526454dce11e82baa64f02042065323887e130c95952c18956165c42a8ad910764afe21b92bd81d24ae294dc4cf08614a4e1ef871b898a1c6a81bc3ef10dd409e1f483f68813128c20493f69e2f3c5c813825f206d42f685e941e9cff094473f525585ca4e2a8efc6030c51) (q (ReplayFast.packedGroup 6 0x215441d80c3086e52e4a5a8dab024e0efc1ef8ca72adf01cc2a8842aaadb1c147378b29081f207c2c1840ea973030ca5c5563aac6324a207cca700fe06e62078169037206ec39b81b4aad720946535563955a39bc5948cc12ac6491c0c792d8aad332bc40f8ca6aacf06849235563aac612f465352bf89424afaaafc2e9075939be6508e6f2abe1dfc1d382e317e155961719388aac712dca5d90b7195d556e1c4955b071d558602281d6aab707bca014e6f9cde32846d78c92aa870a3ca8f54c38e1a32f2737ce6f198144fe35287769cdf2e6c7378ca118860de464994070ea2399caa18aac9cdf2e6caad8cbd1942558455685470a6614dc29181e513aa275cab18c4306f20774433807310b221843d68bf119261d4459e8ab9194e12f4a618caf1cde138496084b30ad244fc65b54c38c46530aab0d5612ac7060462155619942086c742955f86f2310aaadc5470e3a1c34433921710b205a4427930b06d23a14aad8aad04363282aadc5470e1a485c0b4871d10ce2164427930b1886324c3a8882d2ab6329caaec4bd2539556e291853706d2077459e89d513ae2ae45f854ff80fe53faaa3c0fb26ed550e94286a5196d539617483aa82bf0f342be856d09a24e14a8a85f902be144406594e523390f362be856d09a20f34068846ea6cb07b464952158a92485427984ff26ca2e6ca0f80bb03260bbc2a48847243621640708f19037601cc0a784990a5d4d96177821919263c441d2818f26c94c6698c91d2a21717bc1c483252215477e2f291dea8f717bca3d5537846a08c41ae551f83da1d441c755118bbe19a2a3ac583079211b2967c10b0ef615ec2bf84970a6a084a43ec0c3259e21f2a33c2b300ad510e9b592a0a413482442353f38602429ca218388a7a70ccc86d87fe8c17187c30553c7822206ea9c9c4dd103e137a055c0ab01b14d0679981111da515ce77d85728f8316443e051fb8b56547a606c77105b12b863868a6495bf08c411982d48edf1c345c246438b221dbc3214add8c3e0dc4a3a4ac781fa4fca55cc08b011e2aa6015912d27a51dd63978461181a1dd20e9c21507b9070e0e981c30a7121fe33f954724cd15be33f84ad0e8e15bc43f8a9d90761c6485585150ec92a26390955286bf0e7c1af4a798caa30b2532ca9d158e47ec53283ab05c62a22532cadd15722b1c8fd93c7157229e49c98aa915c21c84532854f03ea215442c8809109e3c64706888f05f24d6c5444aa994f229942a78ab923f61d448e28239071a2aa438e82f910ce215442c8809109e3c644478e0c94f32ae456391fb06f22b7453c8ae1238a2aa471592eb15bd29e656391fb15722b746d78a7925fe4f1a8fdcadd158e2ae4a338daf14f24d0455485472a6e47ec9078ae10efa5442a9bd34106da2aa28fdc54726822aa439291faa8cf519c56e55118c3e2b7aa33d46726822aa43ab8a64a8cf2b7455c8a65153a05a49a08aa90a9e1c949b781f50e0a215442c8809109e3c647068a8928ce153c9a08aa91c1a2b1c54e81690e4a38ac447954315be0be417883350742542e0fc8f32a8cf223c17c8339054a0e22a29c2bf07494d069a08a9ca8870af41d25341a6822ae2a20c21d07514f1e8c48aa8a76b0dbc8945375835a085c6f683a5042202c4161852306c94da631184a321654d06a508a88a5cf122442a50c58346022c86252d7832e0dbc0de5281a5ce1dea330c6610b9110262a283e1081139be4538e6ea47708f433382b724570334911c0d5005547060d690dca2a312742cb925710a9437610690dd042544961d992d69b73504c284887308d21544938463589d613b42ba85771b71029631a80a4a1b319942384f77800a096403685389e5f43642354e6d883e20326c1c2a70d8d2fd65fa8f7b1eee096c7bc4bf597ea07e47974bf583f23ccc12d8f30972b04547994b93803200440494175807a05d24d1c6ad289d1086210862e932f0044148910492ff06b493489258afe084a41fc2f5043604cc8e0480d8bc618b23d9c54d22a11bce2aa91490056022c215464590762b640f292be8bf302442aa858307924e142688a09085605e48a480cb24750f1e393880c82eb05d43d983c68ab3097c1389032890f0c9c60443eb80220faa208c41126b6121a208c487280e25ec1bb837912fe104410d80910aaa15642fc81d9033e0c5c2d785b7124a448441745f9843610444bf940706f225ec2ac848702c2062c027882e8ab3033c32280910aaa15640ec819f1d25121ea038379026631421fed28110a904ce10d809105de0ff4208897f12f604cc0d1819f1d2605542659369034a06840c782ef0bf2055424c85470b2e2164427885510761bcc8e4861f172a2e5c2438b928de72f1498d8b9a8bf30bbc0a580e12aad121e21b870d2456121a099c21b01220bbc2aa81d90266033c02782bb0122086c09982ef019e4da41fe84130122155410d81d9026601448ba8377001e112402782ef10c9112600282590c0a10ba209d43922710fae05995288267024410d841122ea15540ec837902660fac0c591e305de0ff473685ab06ee006c12c816906d2104c22485f910ca44842168499134602ec0a580e10de62e2430f955c8de7555c28c819d277a310a2fcc4d50efa1bca224c5ab06ee0de42aa81d90316006c12c84ef288e198ca334413826616ac10d917506ee) (ReplayFast.packedGroup 6 0x4932973c10b243d4b36166848ea593097482252c385860d9295ac1ad2a124372959c1ed29a24372883c1970e4a38348838e08a4ff0efca5c52518e560c341b0523f8302141a8c9c3770aa60c045f281812326140a455c377280d1f9ea5f830106e61f9c85347a989421ea2418c83108b115be0d080fb0415141693384370cfe14142b788ab0226494291bc37327e50d7e1b9830107120d7c1d2521583261eaa8dcd123258546b60878f3c890f1bf424351a99dfa3bc412d8ee6a29316dc398831906c1451617a821907591daea0b868d25911896312876aa13b007c01481b11d2d424e81a8273205d3fde7ca82731f653d6e1388f949e7f152478ec197246d20fe26a883e9d8747f404e857f247d07ce012802903e64bea71ec4c92565070606181c11d79370e25b89649b5708643ea4d73a6da547a660c10b248d0c460268310997b14e41ab9492810b06cc0424cb78aa61ffa01ec03d228932be03081c5012505660ac8d72994f402c80087371fcd221695088849943436c28348af832e46e23e8c7d1115e1f3441e80e924fd324e7d58f9904be3b4a029c053274d310e3ea857f24d12fc607d8e3c97a70894ab3822097370ddc253c72f06c9122e1f084a709152ca69739418955b0a3ca8c813105ad13de0b884f693af087c15049d58432551a083c1071941121602c81950375041e7378b2901de32f40b885431982211c42b90c109ee1214083921517e112160778cbd1cde2ca40b88543242e3302220c70d242d103e07d8b6d267e229c0a540ef81de103c5f840f585de08641d240ef998211047378b2918861524423816910b23c6408389d513ae121444491d3031e2e6c9b2821301de03d2242ce6f06e22ca2220ce6f165233042208caf1926152442388591e32213c24288730a061c145568499095e12746538cb707d20dc439d925f23512ab61df87051cde2ca46608549108e216478c884f10ae20cc5f88caf1cde2ca42a48107104a0dc4653873b24be18440df807312d232dc21b90bb08aa02eca9044859cde2ca46608549108e216478c884f0aa255aa220cc43155a10fc65b8441088615f42bd84351cde2ca4660854913aa275c423885510ae20ec27f8bd31b562e6c6e193850efe329c24286750ef6148c95a915e9b8715f42bd810702d2507c64980bb1b8620bc5f84dab820e27544eb80f51cde2ca46608549108e215441d8107270a1e1c6538219281603841074bd39b562f4c5cd40f5830646748ff80f5042536ae7378b290326152442388591e32213c7378b29104a0dc465393b311112f4e0838ca117e20bbc9bd4aad9982041c5f880d32a2a329c7378289165113e678c884f104904563c688110731041e6608e6f1652153c0838499022a2ab425e84b7297607d46538caf087e4c8c42b90c109f232f42a883c928ea37e45e94cc5a6ae54b23d4c0c30c8a1ea49664107820e324c5f881ed198a1ece3a890b4820f041c6578e6f1652330484988610f5a216478c885515b215245568b9b043a064c0f292cb03fe32dc07090b7194e01fc3d981bb06d207e46d5812c820f39bc5948cc12126216478c8aad020e1f260c98e20820f324c5cd81ed1d861f242c98107022a39bc5948cc10a92424c42b90c109f232f44ea89d718861c445f88cc50ea2547c1c68295052e47fc8af848d060e4522662ccc11cde2ca408a8cc506e24cca761c7c9173604547378b29198215248498857218213e465e800f0022324c0f68ec329d615ac85a8bf09d8727544eb919d18851f265cd844b1cde2ca45568ca709c201fc3e48ec300820002761ce6f16522ab4653807f08961384061809b1d851f26556844b09c239bc5948cc1212621843d68ca700fe12cc3e480e113aa275c8ff924719251f265568e6f1652329c03f8019002202540004107955a030c2258cc1022a39bc59487c91736041c65384e100fe3d6c78e8041012a38d600c80d8820f04547378b290a92424c42b90c109f232f42a88aad0186112c41984ff13aa275c64981ed020e157c84e8459077e2fc432685070ffe15ac6218ca103064e346e182951c6a03647888f6107460aea083c0c3192607b42a889d513ae465c0b48c4317e221cc283856b077e0f441c7838d21760a541838cb723fe46b408392468f932ab4061844b022a39bc5948cc10a92424c42b90c109f232f427f81fd283e08740b48f3f1fee036c270855110e6103ea678c92822b39bc5948aad0e0a103c5cd819303ca04543e4807f194e3304849885510ae2b6427f8833259607fc65b80e1022242dca5a81fb195e32f40b485510a0e454e1df91528f932ab43e48caf022a103c5cd8e6f1652064c660821d2126229443083690f5a4f146d5c2dd074a32823e4caad081e2e6c08a8dab197a39bc5948705103e329c2a687c92ada330441693708f93045473787c9165136ae7378b29032605c42a181bb0f933c6442c9093198104562078b9b03ca39bc59481930e0a2ab43e48dab197a05c42a181bb0f6a1edc56c84ff03fe0454a5a4dab955a1c146d547c983ca39bc5948193023e04640ff87c909fe52d465e8dab9b563302a5ac17103f5103e20794c2a72720441cb440faac60384085840e9b5712f425b9568881f39bc5948cc10a921c145568cb729764e4c8498859105a3c646d5840f195d36ae7378b29212621843d688571066)))) (q (q (ReplayFast.packedGroup 6 0x22f48a188b7127e07d442c8f191222299493b88cc9223450c386896513a122de49f8547122622dca8484ab0e0a207c488843727b6030c42b875d267124fe45e83b9127e15444a88971228623c4a6787ff26b6533c243850292e307b451886cb26ee4d442a889711bf70ee40148dfb0a060c9c1969453071137ee9c6917f057e19b41d24a318aa207b42a3859312260ee400b80250432450c4b88a31270a140c06c917f108e0c9442b88591066213c78288cd138e12ac21b80c3273e11644ae81070c9a0bc415d4a3182d20c9c1c68751291e063c98949718aa2151c1dc8017004a207c28387ff01b245fc423831f10b2213c78288cd138e030c1b88f5492a30ee400b8029030a5254283493f917a24fc4a48941228626824a4c547125125069b789d0927f22f4496c9170a8e428442c88f9109e450c19b88fe917b151c48388bd125a24a44fb492d8a8e15440fa936f10b226ec42793f30e3a4f92494c171242d22f648988bd0689248633f8a00917b1c1448385470772154440f87ff13da15b40fa8437093a215c42c8833109e3c6444f89bb0faa086446a90ab26fd070e0d881c313c90d7e7048e0d220e10146fd43458e1a27da0e1c593117a070c1a281a10aa6523c36a8992868b243c0f68547077207d442c884f1e32470486e89c30a4a227a0e1c9210e42170c2d88713117a1e042a385931226162427583bb0b722864271870d132641dc02b94a10e66270c9b7890f03420f740e1948f20ea1554423834506be283a490c8bd144923ae0fc8f60913f3c1444f92d6917b25c402b41b1836224e445e89510ea247f449e48bd92262524475893f0052005c00f8025125a24f449089412186251438689290e4a0de4a0388bd09560db4999492191d624f44948379124124fe49e893903624a0c4a8894911d60ddc49f85471242250486189450e1a24a41808a31066924863a3894911d606c449c8913004a007c24e93ed0cea501c490810d2afd24fe2e185b10e261c545f28d8c91d706c44a489391226005c0148025003e23ac49f92a7125924fe2a3893f0b2e21644278f050e0a065c1b7888902d245c2953d2a7125145c62a3893f0b2e215c860915d128a0ee428494cf124142fe180837325ed24fe1dc84ab093a22f44a090d912410d7e1f0917083635604475835f122625244a784a90b7e151c49c83b9002e00a401285b1003e165c42a88590e32213c93389510b2247144968725217e383478293b5128a1844382893f0362207c334957d1dde401aac0c35f122625244a784a90a8e24e4ac08951267a499aac0c94f0c3e151c00b8029004a007c8e2892d0e4a165c42c884f2b010d7e4898949129e12a42a389390b2e215c42c90c1109e3c643bf87870b220d7c475915d12522514ac287710fce06c6475801700520eec012801f125a06c4392848d276a24faac2c3b9002e00a41dd8025003e52fc733892d0a461c747068e09276a1844039842f127d0d7e49c877f122625244a784a90a8e165c42c884f06be399c38e861f2b03151c1dc89290e721c14386923f12890d7e4898949129e12a42a3859710b6220c42c884f127219d41af860b11790d7e3c3877f043656041af897b147e5254837876f2b0754847ff5581929e25242a380170052009400f91c912594a9ea508920a157030c4f6450d893a143428a8597252242aa772c27d04ee3b92509c545254e20ec509557f85ce4e229f6c43727da2a743b288550a1a165aabec655128155ee33f87270ec9477631091dcaaf30b5c147895caaef1d442c883bd09d6533c2c0557586f2501a4b8c751299e25c2ab9c371274d55c610b81ad1736310e62182cf042155b63868a42aad712b430543af8772005c1de8029077616e49c2881f0aa251d40c2832d085235a41d7556986e60e9aab1c37927f13b0e3be8ec2aa5b0de46c055218c46187c51648dd81d2101446e55098e1a245aa68c70d149d29263868a48a98731a47ff52fb86e636c28b6c4ab0952238a472c0e911c9436626980d321b1430e2c18d8c947f13ac1dd85530f8128f6267866528e928ee1678212947314f48614a2989462372509c85527b527be4d981e11251272610d916c93371c8498549139226284a4b8c59303da4bea489c9ef0b8616c45148369122628e438994d113360cd4180836d1391244e4b88a3b122525c64f78d8d271a0a3c4b84a3b86e228a651d88591e32213c1dc94c3147228f4382899b247e244c51f8551104a28a251fc3b9247e244c4f785070ffe05a45f29399032e272251dc867147528f651d854713de1cf439d87250e42272451f92830c3e28f2a61ca3b0a8e27bc2e184f129a2530c0b8899b12260de497b884710b2213c180930b0e4a2722a68ca3b0883151c0b48440a98728eca5dc547088148fe2a9923ea83308645f853f38b2606b474b4d85a92236122b8c5770ae214e2908c54524214f5e3c68810a483198c92053b390a61fd29d3d3bd0a3222227c6cf8d03f23d629cbc18127094dee29f861d27ad4dc605d82b8a3b7044c75e518183024602123d1db048d4d9611485fd222d0c5618a8248a1930cf414ec2190b2603ecaa3935123c60ba4864857903d6149429b8f770b6a182414e82d6a193086407d954726a20ba416882d903d643229abc2e9046608c407d82d0965312a433f8b28a49b0f84252867f272e) (q (ReplayFast.packedGroup 6 0x13962df86a90772005c01485b90b621dfc35384e5292a06144a885090aa2160c83784d7279e19a483f90850d56421a272c5bf0d5216e4353877f0266139417480170b7216c400f83a706e618a412c930505b2441409a886489cb1aa41d7c77f29c90e1e074887f0fa2145c965435f8e1a1cea1a2c713066507ce94793c083c746c44c941c3886e47ba099c13303861dfc0d881f3122607f44fd8345120e078c10e434593ca27ec2a381b1108e215442c882d03e6244c0fe85c3004a16c400f821b021a235407484ab0c8a27b486191b713ee1c4c4f3870d099e3dca0f9c1b113ca070c0f989bb068a0baca89898a868b070c3bf813283e7281c97f89fa8387244c0d8813313ca1df40e181f3120e27ec0c98a010952151c2cb88591e32213c42b90c110aa2b642c481e522ba4b2c4c589f711aa0ba41a2951313750d161dc889f06be15444f341f39316558c4b141c393f61df450084a90a8e165c42c884f10ae17ec42a8ad903ca070c10d88d51082191495c92cb13da1464861834522e5070e4fd81e507460e843be8a010952151c2cb8857218216440fe83b90b7e16e42d88907043a064c8ae93c1131627dc07680eb03861d140f9858313da19a49cf80bb0c520dc430f90668387280425485470b2e215c860915d13ee17ec42a8591116616241dc83b10b7e16c44b181c303e6160c4f6866922a219549cf949f09ca139c750875f018a19f433c8f8a83870ee42df85b10ad60a244f38d970aa213440a08a31272904ce4f281b103fa244c012801f026627ec0e1810d11aa03a4255854703ca4b042cb89ed10b220b47ba84cf236e279a0e1c9fb026606c448981c30436241c0f1c1e30512279a0f1c1930a8e13541b881e3093a27b474f913b02d24e144fb41e387720eec8a788a52ade27da0e1c13313f606c448981c313ce29b426a89070326078c7ee89ec83c729b4483837109aa0bd41d7913b13ed070e09989fb0a8e06c448984a30b12165c7028ff910aa134c4f6843703ca158c3a291fd0e8e281a099ca010266279c30e8913094a152c837838702d206c44fd907f09be211c0e188590436052478c9319120d04ce0d881e5070e05a448989fb0a8e211c42a885915b23c64099890703264c6496582e911a904ce4fd83870f3a078c09989628f3b071c6c24387940206c40fe891313f6151c25481e5108e215456c883b070e1e7442288bd1aca23544209287259619d4503819d282e26ea45ed38513ee241c10e817109a23e3a422c38713f6280448984a913ce41bc30e907f09be086c45e479d93da28042df85b10cd219549cf81f91f210e1e4fd8a01122612a47fc81e3038613441c341c3838628021c3ca010b7e16c44f6866912cd078e0d881fd1226009400f810d11aa03a47b741c393ce41bc9a641b183c6070c1c38919036223b4521915d108a1e7450f9277117e274a476c1c3143e24840e18387123223b44e9836f036207b41dc8017004a3c444ea820f0a4a23844a88dfb0a0e1ffc2c1917f1466036418f950c9243070c4ba81c3143e0b8c0e181b1070e23b450f821903da25b2476c1b11e3e06c436581c3070e089445fd143134d22de38681711f251cce3868e228ba7005c00f8095004a03644878a1111b6174c5074387838606c40f18daf143d078e4fd81c38362164c48983b9077a170c2dc854703860e1c6d781a1042e22dc4f385551d2e37b42b681e3117e281c399837712f608440ed88d501c205a4255932511da165c4f680bb10aa11bc24484cf124122fe1c38daf042e22fc45b89e70aaa37b42b681a1122636344fb870d125a280425493330a5e0da4906492d842e3b0a45fcdaf0e4a1c844dd9571140d22de1c38daf0a8e244caa488d5108e216441691b6870f22dc1c389e7117b0a244834387870e450c83b4387916e22f410c83871e2e22fc00b801f012a16e42d8892d1b460e9c12c862d127e4d6c18e8864870f22f448988b7043228a445f907722860e1c4964a29895628a21c3c3a1002e00a40c38705066a0e8c2ab85470b26165c42a871915c61d143a8948f29a20e1c104909b8e42426c3b24ae3802e0e84014818703da16c485a910515c542ae00f8258925b22fc4968949128141de45f8da3125a25244d048bf83da0ee400b8029117e450ca4a81850a1215ac7aad0b512ad22fe45e8219116e22fc1d18f17922616e42d882eb0c5a548426f916d20fd22fe45e821903da22dc4b688be94631ffc197850292db0ee400b85bf004a16e400f828f2aee4e341c4896d12ca0ad415980d90cca1a9c12c930492db0ee400b85c30052525418b8185072615ac28448bf91e225b44ae93a9117d259619183250a1124fe00b801f012a16e42d8862d220a2192488c1850a1122f61dc86cb1e224ddc29288bd12a237ec28387ff22fe4e3418f9452917b4ddc4ea86cb116e007c00b8095122616e42d888bd05d60b0c171862d2a42137c8b691051e2d22f600b801f012a16e42d888bd074a09643168865063a4d6c88248bd8a8e368c4d0892911f122de45e81ed26a222da46fc3b9077610a409b842e916f24fc45b8da30aa2254245bc8b7127e1c1445e854712260ee48a189110aa2207c283816911be165c42b88591066213c78c8965113e271c4b8c43701864dfa4b2c54725ae233246fc4ab093a237a488c93f122624442558ae09223) (ReplayFast.packedGroup 6 0x41923f6c26f1f590e2e3f687fd071609f413d8ef48ffb1fb4778902f04fe40d23f6c7ed0ffa09941338f088ffb1fb477e826d20891fb6131826b04d23c023d5c7ed0f5654f4131826b202d1fb63f6909304de09dc81847eda01e403413e90108f57096c13092c88f3b3fcc2298fea8f2b4f9c3ca86af0d663fea3cacfcf0d563f323b6c555011e076236ac7fd05c119f60d694868cf340247fc86ad200d18563868bc289cb1c345d944d78b5e210a1d8c6a5259d078e352810b198a4b3c3b6928083631a940d0810b259e084c29991f08267034c33284d321b21bb41ed814e80ef02840768c10806303040b981fa803b06c400e8031033a01dc4e14031806206c44898133003a07f40f2886710aa2b6496584d70442555c07083b110b21c6442b854703c6270c97f8a250ea2139434a8e2b144113962dc801f0eee1e1c17694b683c716242dc85b103c61e0451287210e8e499c9278a2108fe29b428d8a0f0c5a188c75944d78542236a1d8c1fd043e0a84487942111b501de00e89930daa04ca018ca1f003b06c400e803100ee0ec40f281fd13de22ac4c143b180ee00c409981b103fa244c012801f021a269c4d988c7108219d433f89ad05d60b5c147895680ef00c40d881e5122601dc0ce84d707624bfc472955689af00741bc8031028f086c077c3a507520bd43bf40778266007403d837900ee03bc10d82f5074903be4e981b1026607f44898025003e0434466884105d6135a03dc379002e170c2d88be50602363438983332942441203bc01d026600c40d881e512261dfcaba918913a6233473789dd22da0e1a018c01d00f655d400e807b043601dc3be803110ce2164427885515b2151c09981b103ca170c014949501de0c5c4c19097028e368c8bf8d8c828f1c947eb833f0e7903bea4a8a3f12f6368c837958280f701dc3be803110ce215456c81330ea200740d881e5122601ec463928525961cbc0ce898280f7219c42c884f10ae17ec42a8ad90a8e1d440f291b100f62104960928525964ae438e819d1cde271c8b990c30e1a274203dc8e31c56233203bc031036204cc48991c51aee19d44208077119a4bcc71588e280ef04cc8e2801d0b8600a42dc801f04363fa4aaf8379062e09647ec8fbb068e260a018c01d006201dc10d955f06f2269a03bc1b1026600c48e289d3033a35dc33a81e51226238496587cd11064bccab58a50806300740d8813303fa244c2e180250b62007c3be8a510062043447080e9134e0de48d889d3033a1eac51990c30e2655b41b68f70806355d44d3401d836204cc00e803103ca01dc03d814701de274c1d8c1e114a503be0c9854f07720ec4433885510ae2164419884f1e3203bc45a89dd0e4a4dbc1b78e0d113e3ae4382870b0e0e15440b48a2f0a1218542c18795146d03be43388550e32555c070920f01de0bac92784d78cea55e20a3c9191ada23fa03dc07b11f25284478407b80620ee400b802900f652540c285090ad615b47aa407b877237545f2850302d21ffc382807b14a61e74a18407b83264c4a03bc01d026601dc94187e7135901de0998751122606c400e8031077201dc2a78193028e1df4528810710ce01ec1b788590e0a22244278f1902d2227c28485230aa2160c3bd8a2d144e398451a41478ea201dc2a78031077208e42918951028e219c03d88590e0a213c78c85070ffe227c8bf80ef063e4baa0a3d1fd14a101ee9b791fd01dd01de8fe891c806301ec03b93e10062246447f92ff25ea247a03bc0170052061c2e190bf00ed00c699d803080f7005c01481870b86368c524956d217e1c344e892ff25ea293a00ec1b10266005c2e18029003a061c03b90bf00f655b43868e2b13a101ee2e180170052061c03b90bf267616c438980310b6216e435486291232187c715908f1ffe23fc1d09112806300c4494867d230d01de99d8da311f2268449489a680632504521401d8d52007401894910aa20ee400b83bb003e024c2174031836207f410e801f004a043435489130772005c04a906f09be00c476b8ff11ed623747f540318d52244c25493cc803b1aa409980170b7216c400f84e5006208e46bb801d0c520ba41d580770c3e026482f903904ca3c9a03bc3b91b2e134477740318d52524426b84e50b221aa40d881fd07720eec2dc801f006215446cb88df085e05140a3951304b2303484e4031922606c409984d70c3e13943b085890cf21f9c018891914561e744e9854f03260f8439288271bfa0e8474340318952219c42c882d10aa151c0f2803121660db441d8ad90b120ec44e288ff11620f84206819321224584446807b00ee0e6427380eb27ad00c643388591e32215456c85470762146439287352aae4b141cc88ff116222948e980ed01d6204401887d182d61e3233cc2e909ca135c33c89130c3e3ffc82e83a120e21e74254907d028a09ec7924679922606c4099861f05d21c1400b85b9003e1f443ce867906e60e84195825901324f723e8c7050a8e12a4433885910b6213c44187390e3a1c9473386750d7e19342b287e712b91e761b889188cfb0dbc4e946798b121cec743889b0fda219c48c8a2b07c2064ca5589752942274a26bc13309ca1d4435483b9002e00a42d89495030a254428485230aa215b42c1823920f641bc26b93cf05d242d44b78ff3210641e41d087371c4d))) (q (ReplayFast.packedGroup 6 0x2ec2b383bf0aea11d42749105009e09ec6e38a251d15021611789c70292092c2ec80390766028c2f2822b09da13ac27484ef03f20a346b78dc71d1e047402783230c7250bc8828e790fde1bdc401879f0ce60bfc2fa800b248218ac1fa8085030d0a3612581f9045e179427684eb04f6098c6ae8d67009e181489a9104849707e411782ab138e1b1c15685d907660524051822b058e11441258e711b8239a431c8323084a396c51486f70bea4464146424b8682092c191832f1ba1092e0a480a30a5214ac125942f0fde1fd431c822b07221bdc73c82631c590e4633993650bea38cc2128a28868308bc4e38ea5065f1b6ca3842c7845e0aac4e386c7055a01142ec8039077e052405180bb0aea159c1978323058e11bc2128a290c0a0d043d287a1100643f4a178e8f1cfa442471d4341818e043c04d8097038e017c6f781131b410cbe01c80a31bb6370431c828d0fde1fcc40d87a70786031c1fa810f0226025c02f8d9c858f15e42bb8323072213a43868ce2855707e43ae80bb0ace0efc2ba84750af215dc27485290a56375c745832307220aac73d83631c6e0d046478c8b0782114464484251d450aae294852b04970d84a354223808a55120a4c1491c160aac111824b065e0b1a125c1491c160aac20183251caa088c0a4824b1c15100e20182ab09da13a497b440384460aac0a48e0b06560b1e72a824b856225ea111c1491c16088c02284e909de264c16342239ad6092c723822304f6390a125cd8f0292382c155832904950e7609a942a85570e741558d6b0292382c02582231c86553c13f8e4e873b13bc0a48e0b09d23a34163c24b1b1d0aae0a48e0b22d2012caa882ab1c8e052470593d112dd0aae72881491c16192420142238292382c11182ad1ca2100c0a48e0b04460aac6c7947b049707e46df42238292382c111824b1b7e438c4d642239caa088c0a48e0b009e39543fe91051c8e17942f742238292382c6df82231c9e35e44d642239b7e052470590db1c9613cc1118d6b09d2149c28e8611080a10bc60a4223858e391c0a48e0b073a51ec72a82230d8e17be39b8e4e84470524705839d28f6088a1cec1491c1636fc1ce82ab1359100e3ae8e54873b0b1c72381491c160a7c36385ef12dd0b1e0a48e0b008a550472a82c7053e17ac4bd42c78292382c022954104473954156897a829337ac16386dd0292050c4b68e4703a20e742bc852b04450b1e201814913a625b4723823700be1e646f581d1058e26ec15942c792da391c4e985770a520e7416382e70ef628ca3ccc96d1c8e052402f8047123e1b762018e4f04e6390a26dc0472009100e26d84031b7d136e0a4804312cd100e36e814912da391c2018e4d084a275404d44038dba100c0a484e907b6392c4e9823709da136c72182b30f3236a408d8a6509e61c4c72a47998292010436e896d1c8e2754a1544db8932274c0a484e907b6392c01f85dd08d61f743cc87db22ae1b7426d8983135b07e46c749838aea159c02082af015235c226dc4991c9615d42938567092207e46c782af1ca211b422783c313460fd472986d109b51b7636e8deb046e274c0a4814305651b764d681488c6b0fd404d44038bbe17844c141498aea149c2b3851d1ad628bc0a48e4d13de36a408c8a370c6a177c2f18e5108da392c215844f08062b3a31aca2f1ad6097c7148605046228b472189d30c6a0b8c51a46358dba1b4431a4a3793a628b41728e4293df35ac51689ef1c8505265168e431ad605244f7c2c304be38a20a4ca2d1c8625b472389ef0af214ac0a48deb042608820a4ca2d0292390a51acd6b04be38a45168e430aee14a47488a338f0a395a517ca2f1c9d088e1098222945f09e46b54a2d84e235aa515c5df0db6449a514c5df0db618aa4e3c5ff138d289e2f1842a944b13cc2298c1c923f247c6f549ef873a37aa4e9c9d312da391c72b839f00ad27560e88dea93a7390c4e982731c9d274e4e9825b1c51274e4b68e470af215dc1388d6b28d60e3c02b837317a125b64b6826f1c85271e27684eb0bbe4b6a4e2c2b30b4505260a48dea92db27144b68dea938b097471485790aee0e3c29582c3042636a42938575058a125c72985291d22332c5cf94cd01d20bb455849bb8082149c28e8099012604f4214496f92de393a4d6c13b1bd5264e0c381c71bd5260e72a897b8eba39424b7c7371ca9259e4b38dea92db0e8c72b44db89b62b44726496789d213bc0e381868a3f147428f496386d207724aec72b229525062a3933d249d1e3e3c7924e8eeb1d443d8451386ee1dd223fc51308fd24fe10c8b6c9227244c8dd43eb81520faa39fc5410e7d24a62a792d6924306945cd44f78a8613da48fc1432a8900f62ec803c8c930114aa042b1856235f205bc0b70c91244e5b8801c91e3356c00e48ed8d0253ba02dc3b700b523962a5922c91c72b7c90e482382ba208a470c4ad250d237e2a08e3e91bb1624a4f48cd8a8246821e3c19d078d22fe0f890ca85e7034c17948bd8a92474a338c7310ce122d62c1951489171d948ad848a91633f9c7ea827b114a51ac77048a59faa3f9c1318fba913f12dca9d488d84a23a4a43fc25306c921160d093eb16d9210e0b88b1e904f1d4c7354819903243f414647fd809e0ca412147ed99261ff43f68f948ffb099413191a887ab160c1ea469f8d3e) (q (ReplayFast.packedGroup 6 0x46e20c3c697003a2f32013c015004e061c75a496d819e09224b3c96704ce099476249679d7e09fc7a3491f9d823d141368f4c916f09c482f47038b8a1cac015830f0e0522b67648fd490bf133424843ad86ee0eb2425d2a108651ff600e8b6c8f4b08bcaa5810b003a1e94950452b89620f0422e45298a5614a41b047f38b56490a3f8c7252aa51f8e314911d0fc51a8635087e38e5a399a3eec1db033e39223e9c4c125da42623d3c72f035a310c1b247a5809e5582380c3890e020e3a3d0c5af04911e7e10d808d03ad1e760d194bc8f271e4c13a827b202d1e4e8228271203d1e46392936f06de38340b58e0900b21e443c9879982b209b41a5414d86f20cd2068c7511b59011e2be856d01a2131c07e846f008e053238ac36f1d2a441a37bc43f24151b7625a90ec8daf13cc3af459da49e064c0f288ad0b3a07fa368c16912511b1e35686b51f9d02d629480b48d4f06b49514631a33a4e12315c32527a1183e355944e8247175401c83c28233046408d81231d8d046676981191ecd17be7e58ed7023a3ce22d2c6d10dae10c22bac2ad21b5159e2f286288a3b1e7479c4513803a212c35344f58e2221ca201c667080513b63a6874f0fd64cda23dca270c5d11b6118823305a5106e0079264865f0044922420d8ea2311c10687510afe15ec3a2856b18a61df41978b0f1bda2dec628858d03ca219c42b88590bf620b420d8717189e1c34707844d0ebe402c1df8c4b0c9a086c857846d1526313426791b71891106e3a8857f1bda2dec2b58c5103ca219c42c884f10ae13fc2a3877d0e9a15ec163816902f242f42898bd1017630dc23d929f18910cbe3a8820d18a60cbc6278c5103ea21643be856b23e6027461b8523115d0cbe0d98751041a314c3be84f1083508363a88c470ea215fc2bd87450ad631442c38547041a37b45bd81e5108e215442b8859218217ec427882d17a20cbc627870d09ea11343af83bf1896193423684750932034c54984ed189a130c94e8c4889db2b649fb92cb0a3245ca197c7510afe37b45bd81e50a8e211c42b8bd109fe1d342bd856b058e05a4a3690bd01760cbc624847b858e05a42088a93232e312c40f83c90e2a179c23a432f8a8e1d442bf8ded16f6211c2a988590ad6187425d927d06d2118461b8725033a554caab875d280e43bc6e4420d8ea231442a3857f0ad62c3c0fa885710b24304427882d1e324574627847b16f60cbc2928551041a312410c84bb21c22a4a197c7510e9a15fc2b582f7115e51b41978c3688f71d446288b0f03ea215c860915d189e216478c874d0ad611ec17b816909d70dc445e447b83ea216478c884f0ea215444128c4888e73884549441b961e062438b88b7189d100e069847487231df49a7432f835a1f54397832f06c20e84a0b4367931e1bac1a0c5e30bc21ffa197c1ad14760d9a17fc21b034a54ba0ecd16f03b10b1e2a982f6851b013caa7428588f619ba127c5d71e5e1962125c5d7281e089a0a4c37503b9021620d9230806b168c1d2400b85fe002c0a485270a5200d41278265010a0a3414282a70c1e1b1c125428d80160524042824f058e096c1328d6309d20f6c32080bb0aea159c146832f08dd0a36a8886d91c490216127825b051a093c1318391049e099c17f831d0656021405d8341080607e46eb4419884a18c2201c22903f2376c6e78dc51bba17f431983b30baa0d4c37b90e8849f00d412743538d5e18cc2298658868315d427485670be243dc20c8472850b08cc27684eb0c8217ac2e440859d5e1d74754403583f2002c0a4823309d613bc01a80850b5618146e9827f1aba01140318353220902160058149006a08cc27684eb010a357413d827f1b8e374c19585e51bba17243208284810b08cc05d857509d613bc2b3804500c600ac14c8291132e436c2f5808508ea2fe201ac23309da13ac27480351b6e09cc1388dd31aba0b2430283db1b3a373c05081130bba11ac3ed87a7018e021432091d485ff002c0a482ff03f236dc12d82cb1b750b1e12d82c685ff002c0a482330c8e0d04165824f03f20bfa1c8c1f91b8d0d0627684eb0bfe17942e442ff84ce374a146c1f91b6d093e0fc8dba810b375c2298dce806f0b2c1b2400b806e002c11a808503f2093c1928ddd051a271c39b8dd2851b3774142c75d1bad093e01b826f1b6d00de005803703f236dc18e8dc6806f002c01b81f91b8e0c846ee85db08d61f4c111d0fd10bd00d601b80351b6d07462e686588017002c0fc8dc4810b021414282dd05a502160fc8085050a15e42bb838e810b002c6e2828509da13a4277831b069e371c137827d1b6e374c1928ddd051a02141ed8dce801713b427482f925ee02ec14281f905ba13b427584e9001636ec1188db303a2182412783790b46088c159424f89da13ac02b9467044708f496d82b883a307e40e88d9d0226028c0058dbb050e43f43fb824f1bb507460fc80a3001636ec1438db321fa1fdc03482cf1bb60a1416e80bb09d2093c087811d1aba088c0e889c4849f0b8435986af1ba6375c6cc8de0801707e405182870fde200c3f1800b068e372a005c2fb05fa002c2d2824e858f099c70d42ab82b21e4c3f88286851b09ec125c1f91ab9021612583bf017617942ba84e90ace0b740428475051a35ec2299371220a307402784f31ab90a3605d82dd0572) (ReplayFast.packedGroup 6 0x19d45f680e506d70b8c0cac77f074d039614782eb0cca4c1416b805926ce01a40668e8081a31a8c34e80bd8b92199ca58405981aa1bd2017c02f199a00bc1b580d1235e087c0fa88591e322ecc0c982a11c422992017c36b01a2289402c89f313ee1e2c01781ad03ea216478c80bd19ee1cbc1b280e514ca47cc67a81919c421464a1f40e58e5e06b42c9893f158e36ac1e685790aad02f60fa88550e3207f419e8761249e48d433a83972832204453280bd17fa0b8c1d380e50efd02f6a0c8a6513ea27c4070810b19d612ac05e40e583ea216478c81ad13ea27c44fb89f3180a084c90f82d903d633ac128802b0956388405e802d03220654072878c890312a4244402f81a201643c5836b0a920cf45128ba7032607d48eb921b10b23c642408cf70732204440787a30fa2064c4fa89f10a9228940879503005e33aa240c1f5174e21540c98549243607942c384810fa308743e844818e32493c33a8747103a33ac933848108fa0dc467a856309a63a0a410c65f05260ae23e8d3f917f91e2e1b98c4e80b30dac0688059228600de36581ad0f1631fc39794bf238a0e8401b951e8f171b2c10c8a65233603840fe9409067a267c4ce8c73246a12ac1cb8811017b07d443087ad10b23c642a4807d1c420dc40938195241202f423b405981a20164063d2372942168a02cc36b144a03440fa88591e32215456c8549067a267c4ce8b850326475c910805918fe0e643a8872f297e204440786a50f4631cc942802f81da03ac23b90bd037600bc063447782de1f4202cc1f510aa2b645c2922110b23c6438c8761249e016423b877f075220841d344778cea0384175938917b50166390876101c2064c4ce899f0a920da438a847723a606fc63e87070e1605bc0b58059243e23b4639471586d24ef21b5c0d1166a2c64a508b0481a3289438a891501a23334512836b19390f2e069951886d70f2c0f690dd06d61e2a065c0cb23d51e2e9598d2086d7069c0d585350a4a07d442c8f1910aa1c6439387470eca19d450c8a17032e15241b58f3f037e2994039808301f620746818d15251219fc1768d1e8797087c5228bb303ea216478c884f032e152490d8a17143234843c58d1f1cca1e1c3928e0d1c124ed429185330eea18440398d03079610ba3c5c0e125fa3454150878a948b4cac5d940d1922a034464781f510b23c645228ba7032e27dc4f9854906d63cfc0df8a65010608649a880fb19b20f342194a45832e152490d932b19ee2914424c0e113e6244c97e84d329b91e2e0748a6481a32454068878b03da212465f8751216a2fb2424c78b03da4d4453281fd1091273e147924713970b5c16881ab1b4921263b08549108e216478c884f10aa1c644e589cf249e48d499a8e21286a209433a839724be1d046529323101e1c1c38585f719661a04424478b8a92211c42c8f19109e2e5c8eb8a4d197e0e6497a880f020e064c2a4921b01c2272c4e79435104a4e9c0df8ca502de05ac03a90b70f1603ac6594a4d972e064c2a4921b01c2211c42a87190e8e2fb4171828f2135291e0698531284e546251dc4970a6a491a068c91501a218960fa88591e3228ea068c9150c4a0344517862501a2292c522ce2b032e152490d81f510b23c64427885510122914523836f27323cfc0b7879114ca03aca818d4a949738ac6ab40d183ea216478c884f10aa20240cb854925ea03445268a4b243603841b79399243e05bc3c880eb1a99189651981f526de1c1442c8f1926563824039884f1c1a18441b78197273205a439388551012152479f87c7111e29945dd82f909a64d6c8e783388b4b05bc3c840d18a5a3c644278945178e1df411c80d11aee209470485230a663cfc5dd807314ca13442d28624922b2cd45a18b25122a2b3e7158b5c949f1c9c3a387652af619d45828a4f16a9245648b891514da2bc499d884710aa1c6497a8b5f249e19d458282eb03da4d6c3329367260a0c1c06a80cd1d0201b49514a6d964a166496847159632289461f8c5d0e2a294e7158c7c94a307d442a87190e4e4cac3a3957b24c22e14639867517b6293e08595648e2b07d442c8f19189e213c42a85490b0e292463f877d06fe08e438a8e0d1c12148c2998c650c2201cc94d4a4983ea216478c8c4f26562e1451dc1ed26a23cfc5324a379c5633d251ad435277928ce9958a2f9c562f12512ca2519c528a61bb9374944b34346a08547145e299442388591e3228a45128bbf1b5e3c445a7818f1c4128be5148a2f1a1a28966a08a251a8a4bfc6558a29246e31b2517d547177d28a65148c6d29423072514ccab14523432516c24d05a128a65128d451a82151c97f8bbf1b5e08645a7930314c9289e78d8f3e944b35046868ce318da1f9c65592f51c56350a1c8c2eb072102d63a881ed0b2608e405a8d7693df531c4f7850b240527bea63928b217515362a6808323b91a3e347903693ab012caa749d382a601040a8486f81fa1334249886f0afa54d24e3c4e9267e02ba4e2cda505a10376007801901b906de7958ec1036e3d2a42fc3bd10bd02e62b4856d017126ee0c382d2935b26b4812901b04f63bb24d6c9ad1e1e09bc78149ad84ea412a4c9c3bb077a123c00e4983860e447a4bdc3bb077a0074266926c92df3444597485f8776217c00e447788ee31fc8c38b1e88ef11dc42345578aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d499d8bfd19ea185c3bf876110b21fa41b9872f0eb22e9c0d68365049a21bc1418a6490df0bbc10c95128eb311ec5128b3503ea215c32a84b510b23c64427883323ae064c70c833d166a11ec512839910220dc4144881b037a00f48be465b8d2621ba30bccf32676313c32d847b144a294c30b8b35191e065c1b781f71111185e2c389f1166a323c0fa819726de1c9442a885710b21c2c383884f1e3238347048bfd05e20a2430b827f00b639d43ac882894a72ff417895688cb711ec5128c4f0cb62cd467a81f5096a195442d88832ad20b7430f86c4948346e41b246f19a6e166465244ad8af615f485a4387895a0e1a23dc44b005e33cc23d86f1122b36bc5e181e5122a31ea51bccbb0b32355248acb3d06f236bc5e18a4314824bd46aa81e11976069418087e529922452378c44b005e11ec378882198f60de49fc8c2a8de3112c0178c7b08f6112c0178cf31b5e2f0c3788d550b3228da378c44b005e33cc23d91b119760de410d8a651aa61a8437883a310420a3c30f836d05be41143f191390bca0ad2410c44b005e30aa378cd81185511ee225802f19e611ec378882118f607b4107936b0cc230aa410cc7b178620846aa8599246e32ea410c77d10411bc6225802f19e611ec3788d5316b64cec788818f0d9632ec8e4889b06a23884aa38a648de3112c0178c7b089600bc6798a5316b62f0c23d933b0efe354c3f38cbb06de1c94378947714c91bc6392836f03260ba430f87c723921bc469a889100e6134456c815301c24882529c44b005e11ec410c3ab05c630aa23dc44b005e33cc529847b074631ec225802f1482290c8a1882088f7294c225802f19e611ec63d918914862904175882094a7112c0178cf308f62f0c0f288490efa355463d81e1146f32ec4e5d4a1185521265e192f503ca35540f08cbb231231ea410cc2b03da0a3c9ad8059060e4a844e592a288f7112c0178cf308f6354c5ad8c7b04322994615861f00fa3854a508cba88f711ec10e844b005e354c6aa877f089600bc5e1933b0e420ba41d383690c3e1d04448925319760dcc63d447b889600bc679875108f607b485a8c2a88f7112c0178cf3148629045e1821d18f611ec1d18c2b01a61a849ad853110424c0223dcb5b0326354c5218a41238a08e46bb8cbb0a4614cc38e87290c3e1f1c70a8d3500e613443f5847b08611e961bc81a11bda21240f4817d0f4a392250bcb97253e2eea4e6c37327f1244e1b493f890934dac9508210901b083489746eb841a47f2353c721287d03062a4837100fa482496f81690e0a0302072c2e903290306a9b833b066a08ec18192a111c500be0178a2501ca0304666865b19ea27dc4f986a719ee248412882530c3e22ac53284c105be219c42d88830c161b1433a8bfd0c9a49a4171857f041a3beca2e823d24760aec14892228d4f196c3b0867186ee1dfc6c08bfc8cb728dc64740c181ca00bc512865b191e03048f98ccc818300bc0728a250cb633dc64789f713e633341bb80c126ea2e9a060c2eb10ce215438c924f0cea22ac53280c1097a12ac66c932319d5030643381e517fa199442a8719249e19d443087ad10b220b44278ad90e42151c4fa89f10ce2336426793230dda33ac30880e925961a0c34092bd21661ce48f68199033610f438587070182446a338d1b70102188c67592930819196e666865b19ee47f42bf8ded174e06744f98913109212649e0465ba5fe2e9c1fe8ccc88eb134c8fb43fd842e04ce627956317f9039601780e50266285c5d984752812074c53289cd233603848c883fd1a2911d65128bb3281200748cd81ed034a53e462e8b3d06ea0c0485387812a6e1ee4a198671059e0b2416186a70e56196c37786eb072605f4267880d0ad615ec0ee804108e9285e01780e50266285c52283dd03a62f4c53280e10216273468a83fd149b550c02b4a45945e2e5a4e6c4c10956352a1fecd1f1a420ff42cd466185ce042c00e89cd0a5a4a8232dc65b0cc1285e5128a1714322ecc62e81ed03420f740e98b3d25462f4c53280e1021634542558a4528360b744e68056948b02ec02b82e70cca49224e6c6650d470354924413381ca53040728a25193a06744e6955701c21a8c68a80e914ca291434a82ed0266015a522ce2b1a3d273664e92ff1a4126868d28bec8deb436489082f281cb00bc5128daf01ca06941bb95370dea25144d08301167a1f94a6483610ce20a6414d872b0b9200ac0be8241066126866d78b848deb0ddca9b81a50dea0c0459e87e5299201ec48ac36105321cac015817d217d1bd637a88ab14ca0ddc433885b11061f443bf8d8117b51f463a8872f297e4a1433a86a51a96130430546f586ee4a0c175953718fe2f6c43388550e320a3c332838905720c2c06a80cd134200ac92782510cea4c121e6c497003903966d780e5079a2e5c5e392f5145d0f361e689d1139a32fc3a886f514ca2fb414782e3216a0e240f7878b1c820de402c83a723b21dc4982806905ad1e2e3a892852906399a37ad575187d0f360ce83cd06f2501c53286f52aae03840748a4b0d4638ac6a546f5a5ea555c07080e9243e35321e6c3cd14a51a8e21f86a524f2399a2abc62124210f3697a8c7e81cb36bc1e68b97170a2cf4517886710aa1c649278675170a03945b943cd8ec24bfc43388550e3230fc9278379167a) (ReplayFast.packedGroup 6 0xdc0998daf08f628941d78a65255a21540de8b850f16078c61f925318fd078e099803706ee11ec51283af14ca030c6d781bd170a078c3c5c133037a11ec1d7878b17b61d4485a82e3051e07bc1c4831728220ad415c804b01551e2e23d8a2507fa04cc1d78a65255a216c44187d0837b0ebc53281bd08f6289401b83790186078e3bf847b03c506f63cf8133006e0ff46d78a4507fa04cc23d8a25075e299425b80c32ab205a495688550c8a1e7c01b8b3d06f2215c3c5819d278203844108833144a299406181bc90431a84296828f05c64d6c16b83090d4a1a6c00e85c90f6708f43d2cd51056906f65128c2314f21a940de478b944a12dc061955902d24ab442a86450a5a1d444e88cb30f161a9429185370a662fb40ee84ad15724ffa3cfc133006e1c568d88758875f1c5423d80370266086c1d787512aea2f6c14790b5071207bc18b85af282254644b692548e2b22ac01b43fd87fa00dc48a81328de355d401b42afa00e0abc7a044b9a7560ad21fec3fd097200dc0998daf146e2f0a25cc3fd026600dc23d8a25104236bc10d8d531786299432a84b90876352461586a10d4a0a3c171887b05a50ff61fe847b144a00dc1bb86f114ca4fe43378a7923590ff61fe803706ee11ec512821b0efe299406181e39b02078a1fec133006e46c463d4133806e0ff4099467182fa1e7a141c217247104ce1418ba719e604cc23d8a25006e19c467b81e1191e2ff41bb81a50a8e219c42a885710b2218438c8833109e20b43d6925b249e501c33a8a65018612dc960932519d605a42598cd9219a486486344b38186188c94e80810eba1034259845907be038421a94888ce304cc01b877d17fa54b4627413399ea11ec5128133006e33cc25a89f713e6085c0d0821101c2478c53280c328360b746279513042e1e92099c133006e2e9c3b085990ce2323a378c3771b4d04ce23d813314ca28940618cf319ea33dc25a939f0caa397c67588570d4a20cc22c843521ae038416f889e826700dc10d813288c30ddc23045058e4212e432a87470a091b963788bba8c4b003c71a443b818610dc32288308697166461f428383ca2e9a0f1ca250cde036c53c8f5e817f030c44f4079843a0e9201bc1e3163211ec03c8585017e0a0c21d81e3006e31ec63f8a49187d0a0e0f1803700f202fc0f6935118f630fc63e8a510dca1ecc63f41e3806e01e405f847b0b0a2894141834b03c610ec5af89170a5a07b49a882eb14ca12dc9568857128220cc33a8b0526b60a3c18382d702164a843128b5483c72c9423d8a2516ba07b49a88a6501864ab49cf885516aa1c640f18a4f16bd1b96532847b144a19bc53c85a31e790d2e23d8283006e02fc1a580788c2f1b7c15d443b8efa02d21a5ca2503ea215c41981ed26a2299425b834b05d6185c9ad90b5060e15dc6e1828f0a5a274421d810b254232cc312c23b0385185e6e18bec869707b41a593350c4a28d4083434b8ea24bd485a884917d90a0e23d8079017e2d6c0f6935114ca00dc65d8a430a5a289499d828305d630ac9ad828f216a0c1c2bb834b106610ec08592a11a9208ec21b84a123dd10ee1478593248e0b5c16885250a6e1a447bb434b8f6e3c72141d4591aa500de05f807922862c6403c80bf228600dc14140bf80f2185c05f8af106962c945368ace869702fc03c80c7163102fe21d80bf0c2e01e438a81f510b23c64427885510121524175834b0dca2e5c5b9872726b6383444cc2f9111d1b960fa88550e322b642a4819324361b94070889917d90d2e0fa8855101215245e38cbf185e064c90d935b051e0dbc39280e105f228b41a5471588f6289430b807908761c544ce8a33172d26760fa88550e322b642a4819324361b940708bed020e0a3c17184b505ae19d44a047158c2e10ec05f8a4b197d10ee38a8079017e185c21d8c7f170a0bac0fa88550e3215240c9921b01c22f6c44cd51727111fa62bd857d07191d663bf91888e2b185c05f843b18fe1dfc5ed8c7d1b021c8438a443b818e01e205fc61703ea216478c884f10ae20cc42a880908f6289403c87e90eb22e149a9899f133a30fc952955702de4bd43c88c7d017e10ec25a93108eb301e497a807908f6185c3f48a250eb228bc0cb852d03ea2154404854924360384424935b051e0b8c17c830905ae0b44352824d003a1fac298823d01760ad485e93c302d20cec1b48725069521267158c2c8eb307d442d88830a922e5c0838193243603845f6828f05c60b5c33a87588fd307d442d888308f6289494194bf0cea1f9c63e87598c3e1b7230bc07908f62f0c0f28283197607846aa86170efa212230bcb5b03ca07846aa87252676064c5128d530caa187c8e48add112222645328ad911060ba430b81ff0d7e038472c8c2a8c2f12c424f8d350d323522141c079139631ea0dec459086a435a060c20d221901e6627861719e611ec5128b3503ea216478c82830efa33dc5fe82f100f2323c704932b00e62e9c6e1828914ca336410c920080f333cc59a81f50c2e0a0c3be8cf717fa0bc442a8719249e2164427933b06e60e9403c821914ca19d44fb80c080f32cd40fa88550e32493c39088591e32213c56c89f513e22e9c10e819324420dc41448741037e06f496f8cd90b9e01e403a816b0e0e409c4768cea850733cc67a82831c56323a141ccf3166a)) (q (ReplayFast.packedGroup 6 0x44c1a990e505c131ee03181c506ee0754a4946f1a7661bc2639c36f163513861fa84e080cb01840324c6d8c0a159a1e6c5c3077a14a41e643418b060d02632c5e522390d8e0228db480d722541b14067821a019c0354c4f8e1a00da033c067021910560318041027a10521e6c3bb07990f661fa83d8985b017c6164c2fa87630ba621c063185d30fe1ab8538882b32bc04b8415084632f2617c041027a38ba616c137012d30ae2f49270904319a4a888820872b34941ca8c9e8f3f1a543cf4c23808250aa60ecd2b1a5e12c469d4c159862195460f4c118b5e16f43354c0f8e1a3332606ca7501862ec2288c1850a2251424f8c98f13e12276132901290ff091444e82428e631cc443f4a4f8d12293a058c0b104212ff6749882e938b0a444e282d695a3154c5684bed86ee086ca2b4ad195a221ca5f2c07d01062b025edd4cd19952f4e21f94748f731cac18687b8979b154c0d282c710e61cac37e8360978f1f642a64bc5834e07a486e4bc3851e290a5dfc7050e1a44ac05a494f9c56253a5ddd27b11c52ece0bb830322a92e9e0f692a2973738ac6734b97a6b60c2414782e71376198c4ce4b858ada30a206bc0db0b06035a5b9c58322552dc61a0862896bf1d3c2b58a3f0aa606045284b5d9aea43fa5adc5512721120633f848096ab38ac5754b4f8306160c8674b25aa0e054a58ec675159f0b945674a4585f24d6a422c215108917f62fe868693971a4c8fb460f8efa45122e6c5cd0c1d1bc6358944c8c8b128432246938776272a338c7510de1114e1bc86708247114c091468d864a5052344c5531489152e34686890d2600742e441b98a9606e2476c0ed11d92ab61728aac963314b48ec48e5897e2392411c75110452c164c98c0e853b506414e476b8efa1daa578c23328852b8e9639341022e476a56fc02b05220ad2568c6fd058d192e3aa8bcd0c952b3e9ad828f060e274416b4ac785ce4c1255cc20d29ad05260d2814894f31a8451985c90a6e0a6c0ee8321071128be8ff8a2e881f03ec4f9840e94db060c1ea43b18e5e0ec2529c179252d294627a85c8949f133c379947483b308540d087bd0f86154c0c0912b03b20c848aa46f388864e141e484cf02f21bca523c437148d07660d082150f7a07624e5c5b10b86272a15bc663056d1ec61dd83bd079913b627687b094970074266899290630a3c4184a4984a64902523c49b246529160bf83d494870e249aa838e946f31042cc8c82946b49a4a9b8528946714a473342b7847a0ada517c1ed1b7a4a8a516c17902fe4a8250ac49d142a4d7a512c3d10a0d116e1df845a8adf08542b74a1789d2263c8884a15a522166a4fbc4910039227685c889c93eb0f3c28349f3846208cc16849f1a21e19aa4f7c01d24f50cc6198833293a303dc93d8e93047620ba1e5c6650795272e0c383bd22b200724d0cc8d1dd232224cfc6810d06445a4cec28f04760ad24b6c04f057525160b88b1c928706841b2c36106ca0c0c1288884924b17fc16a491782e22962198d1c3066124560fc812c913f07b485a487b8216559a424c03f049d20fe3339426906321ec98248218bd210b23fec0fd0ff91fae00e802a8ee71cbc3b947e18fa24dac00e884a8fa30ec4085853704211de63c387788f3f1de43bb853712491bc60f683928877128421d46e59f563f341368ed28b0b0ad44ea82b88a9b0ad4a4b82b88a531a9400e87ea894b540c8dc447baa3a33e4a8e8cdb2a3a129467643fd894a15321d7c0ed0f19083e1fe83af016a00dc5a18d1d1a4200bc433885510b220ec4278f1908f632747068e09199a184403981ed21ba1494294820f2a8e03840858a651a2a4ea425b80c313de340a294c03703da437468e886710aa1c64112820905da493c33a938900ad11ee01b81ad21ba07b466643fd806e0ebc9598132875f0ebc5328037168634745d9802f096e064c96c40b5816a00dc68f42958f0e505a05ac037052a34743c3802f0896161466683fd034202d46908d95198234521fec037005e151c9d888570bf6333442c884f10aa1c645d981e500ae0ff46908df325a6528474c43fd806e471482143af806e275c5d94295852a00dc5a18a151a3e32741b781970e4a347401781f526de12d4444911510ae1c2c38390b302de20cc30981f925b90d2e1728a46852b04cc0dec037298104ce6668037869600dc0998daf037a0ff423d8a250a8e0a545cb83af14ca030c25b8867170a21644308379109e1eb45b982f11b622f1c4a08675051e0b5c070941b024e12ce13f91f4875f00dc0998daf06960a541fe81bd08f6289441f8bbb095e4fd442c884f142d0a5601b81331b5e0d2c4a28943037a11ec1bb81a52506078c5c287e11baa1f9485383010f3e2dcc14b852906c205f4178829500ba1cac06c85c924824dca1a5c4b308f6289401b813307fa06f41d792f5069631fa259c47b144a00dc09983fd037a1bc453284b706f20ebc0f28daf255a215442b885910c21914419884f105a1eb497a87d103c225044d08547196619d492d84ad1c7a12cc37247d183ca32fc6a6819d234a0bac147869729a64f021d7c377034a0ebc53280c3096e55640b4879f255a215c43087ad10b220b44278833096e21543228c7317b6151c34b92eb095a38f42598c648f3f0c0485f878b8e560d821d7d28303c70ddc0a341bd87fa) (q (ReplayFast.packedGroup 6 0x304a3c4c84f119e234c1b884f925be2acc38587071dd2267c55b45cd82520bac3498b3b0a8e219c42b88591066213c41685cd16421e2452e8547066e4a7c3828d390eba2cbc4828ee916622ccc25b91e48f13185c69c83368b9b04a417587210e8e219c42a87190eca21843d68859109e215c2fd92350a8e07f419e9419035a0dcc1d3839714ba203c40988630f12240459a897f0ebe1ce413e8281038617324bfc86710c21eb442c882d10ae20cc382875d120a2cc425b80c308ba11648f683bf086a10dc0708b33042615b43ff852129112416973881f166646dc597490190ce216442788570bf6151c2c3870d29761d7c39c81f7089a17323c4c7211202241496f87410e161c1c2fb8623222e2cbc3408ee91665185e10c91e31a224d42207c84b01f6033c11d861713a50d8e2598e08853b2fec5fc932317ed070e25b93c4825304a40e1836303da4b54083829d2a861e245844363853a04a4207836306e6041c3c4ca2703e90d8e207829d025207d442c8f1916ca070c1b182e3081e07d442c8f19109e0a7409481ad2a6e1dcc20e8303060a0ec43988251003a221411d8825031a0dc498b8b5919ba05a4472803686c7103c0fa88591e32213c0e18549053a043c0948371262e388403e8f3f031a00dc0c7851924be041c0b487410e0a54dc3b9841d06060ec4308833b04a20d8c00e938721b622143c4842d169e34b2207c12916710a7609481c3081e550c14e8a8c881f04a40e1897f1672103c55e497f82520a7455e47e185960b244bf4129825229843f047a78e22352a094ca5f038604a41b987a682531f84260859b10b6220c43087ad14be070c09487a7aa862472094c7730f4e0b7c30f860b0d8a19d4326941712fe0e8c070812901760b2415c4a5f8fc2298457d91431aa51f860e18a5f15aa103caa181f510b2213c42b90c111aa50fcab984f91c322db48ae871d02d22acc38281ad06e602d45128364881f0b8c8f1935126ae086453180f50a4a063c2b687e10e0a0da400b91e1081e02d25acc5c91df649a4323863b05692b560e1829d16b22b525b6ce2b15492d6614e87e715052b567158a8094bf070c52f9543123a550ca0c8a5c94bf2b5414e8a5f0e4a296a56ad41914ad24767158b2083872b5448e81c303ea216478c877f16b20b8cab48b6496b307d442c8f1916b22d9679f810696b3450c6004ad5838624742a48d4915ca211c42a885710b22024860884f1e321dfc390915d016a0dc4412874115aa154454682e32ad2041c44788af157a0be48bf4b5384325392379c3bd0de50d9e175836690730dbc41c449b983a126a5a6c12f1845259e2348c2a8d27171c34947918f2224a203bc0e900ed250e1ba894286cb39dc1b247dd8b3e1f72471c7b111c51bce34486f28e07170c381491f92ce247a23ac69308e905360c0814c94c74d448f180f50ada14940c7836911124c840b48873006d06d60fa88591e3220b44278857218221542a485870976187489481b507f5247648e81c314c307d442c8f19032124766a4891d157e450c60d491d8d4e070a48dc10b003a4a82024c23b0676012415941c39a9a246c5b2891d1a921d1c5a681070e4e2db41718b39051e4d6c1838a610b36215442b871910661d9433a82d702164a845ac823b00b2070c5a94a6194d2298c5304b6d9a9a2c225a6d1431671298e25e84ab169a4c7c5ac49d38776274c5b64a5f853a296c30f836d216612a425d8a6114c64c7c52f4d4d8efe35348c48d4f1aa60a3c9ad82e3299e0e9c190831f063a0acc15a8db9006e119c16f869e9aa738ac57c4d4f9a9238ac52d4d4d8efe2bec1719569074e0da499893bc9a97060c19d4d4985d2086407c4d4782e255ca6a2ce2b1929306e7158aae83d7130425d8ab281f31dfc1d54047887e131c07c919503d607a4023802a9003155460d45278cea2002266c337190d0fee271817109ee45841fd81ba815f0bb42c7953307ee133491280ff0a4e15a42bd815113a602ba6a1c43f098e53dc07c80ca9a83153c1b89498816306840588f869a7716646484d398e1a2cd269bc4ab1a1534d66078a89198d34be0e98acc9a570dc48d94d298a7a50f268fc4f31f9119c611a82330ce22782688c56d0a4a103a686c4d51d0533de386904899eb13a42a98181144a46e2679c1810aa648fc6ba83bf29723322675c4d52701338e0c081b893af07f44eb4b738e0a1c345b9803699b3554c5594cc184fa098c7d94cbfa3fa0d9c2b58d8c969f1c143868b4f006d32f60c18a258aa228924fad4330ffd0d9e34a846d0efa1a548fe809d09da15ac1b348e58e220f4e2a889f48373160c1e9407f897e01fc427882d1e3206e44724589833a162260dc375034a05f404781dc8a57030c32a852a97b7306c2cc8be693e7067496549c593e627140154b2585ca49ec5924a9d99a633245ed8a9d19951cde7e987371f9932ee0f28b9e99673b4c7e682791f3127c627489f0995f05a49e445898b125382655c725020d212e9b5884a994b54ac3b24c938d4220c2219c0fb192627cc067843290731c9441c4c9381f63a72202ced31f9210147e6462d87ea18b2647c1930a92486a61fc355187d0d9e291836698ff128425b8d16893734b469c8d470936353a1cac395176930766948c1c93ef011412443bb87760ef44fb4c7d80260c4a1a9c5d50d5e) (ReplayFast.packedGroup 6 0x55ec5ec403d83da041c5e7828f0e023014070810b007917362358481017e00b40fe919b281203842eb85cd1909175e19e81f510b23c6442788550e3248d49278397102615240c8837118ee26ac4d4812925bd12060f680bf03ea215438c80a7005a2a8c550874714fe0a3c2408a910e0255ec602810b153512068cd940901c2120454d446b8bae11ac05f81f510b23c640168c55261200dc30b95550c3624a461b461b805a07d442b883302d230dc0cb93a906de4dbc62487050aa23ba49ae8507189a49fc6254617805a02fc19e81f510b2213c42a87190a9207f44c48985246a493c1b88289072e4b7c62488130e0e1c2c774899f1899175e0168c5508d602fc0fa88591e32175c2edcf3f0322041a2ebc0bf03ea216442788570bf6215438c8549005a07f419e8c531312261491a867b2725173603e82df0fa511ae053802d1525079e0fa88610f5a030c25b807d024d02fe01680bf041a079c0f690b515ed1126175919b020a06b444f828f158e15ac3a9838904a60c2c92088850a9a014c15a40bf83ce07b401688f311ee2c7c3a392350e42219c42a88590e32213c92780bf161a0cfc01b8af7113e0a3c2b5875324de0bdc2a8929f16250cfe4338859109e215c2fd85471c1e1c3498587390ebe240419f85f70ba218cc43886f90ce502fe0168b1f014e219c42a8719249e216442788570bf61c842a392350e8e296447b88f303ce07f419e919b01c20e5ca048811101e204c58b867b10c612ac094868126661ce43af827d0c3602fc32c4287877e4fc20f3c02d161d029e05381e72566029c14341e783ce029c016844918c603ec0fa88550e3200b461c8727188e498402b867505ca4e22224c0a71e3e0a1e0168c4683cf029c0168b10814f506410c802d05d20dfc1d2403d988a120461e402d8b9a185caa1878903ea216478c85490c2e173401e878b044a1b2c01690a50d262f1444f828f26ee0b9c2968525031e06ac42586610ea608ec5cb899d24820acc3028b4d275e11245f28ed9037e09f4769402d807a1e2c112878903ea215c2fd88550c2e17342c387831c0a2f1444f828f26ee14b43a28fc3123600b411d8fa908d60a1c0f380a70ac511ae3f78adb08d6175c2ed875e8f17185c0f685cd007a42948e080fb05ca0a3c0d58a0d1b4a0b5a3c4c03d0f12219c42c884f10aa1c6411286170b9a550c3658b230e4a151c487890d1212242c3c08b49249e0a3c42593771f8600b411d810b227a3ea45a087ef0fea2b6c09491310e711e2630b85cd2a8600f4487890b0c2e17345a487470e42219c42a8719163a1d9230bc03d0c2e2cb4643854903ea1c941b7936f10aa21649b187051012213c78c81691c1a22643a7c38106691cfe05d8a851b71185e19e803d03fa185c2a481f510aa215c42c87190bf6213c4ef89e3256a334c91a924f072e2044409867b19a20a241b88cc725be3ba40948cca8cf7493c969867b0cee1c2c38386728c2f00f459645cd807a015a207d357081d1176182878a881f1a4c1788219081e2d4a0dbd3cb29fd04a63858707133d00f601e914302524bd417581b7113e0a3ca67935b0e8a151c22e836906420c7c18e82b5056619346dc80370e1a1d7c2fd894911264cc439e445da6b60c1c44f87530e8a0a3c175852d25d60e6c16b88671236215c4ce80490bf6225a1cdc6c92962061a0dbc03d228604a497a81fd08ba07d442a88591012213c78c81b717e6065c1b7936f1c1a3824392892906c620441cd826d10710d8e4018798836f07d442b90c122ba00dc42c8f19109e215438c88090a8e07b49a8914305d607f43a38721226e1d940db83690e821cf42e7870709f20d8c231c4f91e322a04543888f0aa20be48bf88ae836f07d442a87190e421d1c3b28547226e216478c884f03fa0dc427c87410e7a173c38381b706c73cfc1cb895b12b22f9c4098ee9133e2faa0dbca81150e3824494836321ea01cc0b481f901b606da22ec03d02524bd40f693512286118c1b48af92662151c433885710b220cc427873d26161c1401b8a57253e1172231c129007a0bac8a181ed26a20e944338859109e215c4198af90a8e168c52b8337253e1c1422ecaff1dd2207c5818b01095625c21c8d0db12c9083e70480731c1a18441b1826d07161b940c6c3a120650566231930a807b04a41758693007a1df48fe92fb0d2a0d9c04e83a70f3e1d343a7846d041e4cec38e872d06d21b0416992e524820e4437786110932165c42c884f0e7d00f609482eb0d261734433885710b220cc860915d006e185c01e8abf1e32213c1b884f91c42063466f925f02d23ba42a893850e0a33c4283927f19d100f6175869310ce215c860915d006e185c01e886710b2213c2a4815908ba219c42a8719249e48d442c8f190e161c1c79f81fd136a26e41cb881309f2267c4d0415990ce215438c924f0e42216478c884f10121524552878926de3834494880702b2223a01ec2eb0d26219c42b90c122ba00dc30b837303fa0cf491a83971026219c42a8719249e216442785490f1200f422ec37125bd00f60fe833d246a0e5c408881b1026219c42a8719249e19d442c8f1910ae20cc382875d0e161c1c4bf890509f2063425b80c3007a11724bfd53713a605ec0c1897e93a754dc19d833504760c0c4bfc91b11c524164b0895f17f2267c27c92e7103e)))) (q (q (ReplayFast.packedGroup 6 0x8de0c085530342042c109856d0afa15fc89584f5092e1c1438783ef0ebe172432694a88417331c8db8cca83a7011c01e878103a6082c016887b003a559c070803d0a8e219c42c8861109e1eb411b8d15005e317425580c3237a0c4c09384b3193908de43388550e32493c33a8859109e215c2fd87210a8e1d1c38681d90ebe1ce496984990956193430886e91a31082e01e802d10f6559c070810f05b634a442388551076082c39081d88417345401791b51a05076642388610f5a216442794bb261607e48f641d3807a161c4f189df181e3334a5285a70a8e1c84433923509c6383c0fb885510ae21642b187190bf6213c927875f0e72240431b85f7067e175443688750b5203f6116884c808f00b40238553007a068407e956710f6074c070801d158a219c5168855152a20ec59e8ba714da2b0c5238ac100ae533ca7540fd807a00b44f28ab10ade15b40ec8c4681af4e5c06b4047807a00b418c803d005a011c07e81d311b2235c5328867246a1c843a38855152a1c64927833f11b60c4c55340fda3ce2ac2023c03d005a03f443d89e5008d03f601e802d01fa559c0e980e114ca2b1417b8b29152a2b2c59e866100ad03f601e802d181e2ac46668cc7068a08545f88475147208da023c03d005a06846078ab1199a331c10a80fd1472082c664856d0af2011a1a2cd3519a10c666978cd281af155426785830792207c379846f0df628f406b431390022ecc0d0894312362214299808b1cfd07a62a984e90342164c1ba872f03d21dca17bcac114ca387456142dba9b23402141c4d5139508de64c836d19fe326468582118e4a4da2023c57f008d07a61d891b883cf12e415d405b8b2a12ec31087de807b016c01e892d005902c624c843108f500f60168daf042e068401e898706f24604053403d805a00f46d780b1024b30dc7158c528163079c0168217034208440708ded03d215b401e8daf06f2460401b8237050602c42aa872506f20e9416e8bbf05b6219ca5d886102d207e43d6812503ad0b6e66c8abc8507170c18d94bb02d24bda11bc02d042e0de41d2803d1b5e0b8c5f141e7805a0a0c39282371b5e261c0f3423786f208da0f3c2170342084407e801d1b5e079c4228c4d18a600dc254852f0e1a05a4aa98eff18910a0e016803d1b5e26dc0f38c36846f085c0d09181014e079e10b81a10422114c3fe405b805a016c1b481e7007a219c42c884f1b5e085c0d0898b130e5554985803710962e146f6405b80b60a0c01641e780b600b410b83792471016e0f3802d00b60de401e8daf042e164c6f6936b0af20c4c63d8237073e3fa47ec8fbb068e30da11bc02d03ce0de402d821726d6068416d821100be0bdc2c98ded0af231ec3bf88ac80b700b40f382170342164c6f682110af2016c1cf82c31f76301c770826d068a400202dc02d042e06846f68211021638c400e936b05b60414015805b063215e42c98363021e08dc1a2804b009e1b9448f876d023a048426f8c0a86c71dfca6a43458c5e15548ef4319805a37b42bc821703420844087803d0b2601a408594792926155469884df1fe23f2c13f800085ef0114a8041e7805a085c3bf83a8817f1aac82a405b805a36bc05f805b15250646a3d9121009e4eea0c5c7431f0902fe016877f06f2085c1d440a7846a16cc11785c50689016eaa4802c807b00b41bb9537007a1a4c514403d805a085c0d082110f9e4dac1bb9537007a30a448d403d805a00f41bb821726d654dc02d818b002e28a202dc217034208446d7837726d619f403491490faa15fc16d81db03ae1554a1983191d9a16bc3818627008a0b0ca9c403d805a068410b837704224daca9b891b042e0684108951302fa0ddc74292c2805b00f40168b11014e2a540fa88591e32016c79f8c3880b700b401e80a7044a1b2c623403d805a00f410691fd017e07d40c888591e32176c016803d017e07d40c888591e32213c42b883310aa08340538a911e0a382457091fd00e63c143838e0d0b9e184439281971182152455094b30c262a5c87a8551153245dc32a84b500b6529a0c8c19103da42b401e4191805a00f410691fd005a02fc0538a9303ea216478c819118a507469358458807b00f423581d103ce02fc0fa88591e3200b42e68f3f03da2f3c44f828f0ad61d4c93782f70aa20a2461d41e783a20bac35480bf03ea216478c884f10aa1c6440480a7005a2a8c54887470e4e065c3b2837f06de24a47068e0926de0d8c3f787fb14fe44f4170828f2075074634980bf03ea215c8608855107600b48cd940901c212040e889b118f2457401b8be1113e0a3c2248753071219d4348830b26be490448d8c7101aa4d9a0e8d19b01c20cf434982eb0d5202fc0fa8859109e215c2fd88550e32152401681fd0e8e17342eb84ab091219d4340846d089225544a98721246a0e5c407881310c604a43af873903ce07422ebd4090d26493c5ec89990cea11222e6c1f510ae43048ae803689031a4c05f81f510ae430442a8719014e00b44618aa322ba493c01b8675089229fa01ec46b090202fc0fa8855005a173401e877f06fe36045f0802d06fe36040f680bf03ea215438c8859014e1d1c39387650cea175c0859349248e28ec2d185250ad222ba2ebc37f03ea216478c88550e324c2401b85d718ee12ac755892920da05a49c345d78e8e) (q (ReplayFast.packedGroup 6 0xb41f7c21d246d06d601380a7006e14f4016876107de29ec0da9237040208721f7c0a7004e00dc29e876107de428442b83fb0402483c42a81e51196216442788c9045908061bc820087f714f4907802d043a48dc6a38a5a87df00b41d783ef1c5629c21f7c3790602429c3f291990fd20b24165849714ee19fc2548940875f00b410e8a5502e207d442c92371e3224a45384027aaea029c1a3803721422164427853d004e0da40f4835fa636041a189c725261507a630f835e804f029c0f48347006e428442c884f004e543c083403586da4c2a013ce2b068e00dc18983af006e428442b90c122ba00dc8508859109e14f447f861f0e1a1ce438e85190472486c07082e9004e00d21d7cd471655009e0138acf141a4d6c3b88da5061228cc9ec823d1aa249521a3c373214e1f9415e83a7068b1f9c3bf4313aaea0394189803686634bc45794325805a4c2457543199c5600b46a38aea81cb0dcc3f380e4862714f442388591e320c4c93b803702e255cc0834313805a08465aa8af28403429c3f282bd032907a63b080a7006e1d1c3bf90a110ae17ec878837905d203e42d1935b063a4954326870d0ebd05660ac8846836b041c9078ae4821304240818e808143428442c8f1910ae430427f885515b2079429e89d913b62cac0b891d70326252491094b509ee12141cc870900720284408880303d21e320b9c235045e0cc2053c0a704221bac1088037014e05cc0da930914ba0de46d882f1150506d63be81b5006e08043a291fc8423029c01b821102e60bee8508859109e215c42a81e50a7a26144c48c55241e08b2108c0a7006e05cc0f290a110aa215c42c884f04222afc46988cf25fe08b639087190a7a138c2c3870d2976493c70787470e7205b42fb85d10ac6240431b886d10ea16a417d884c842308440a3c379028d08468508857218208043a3915d167508068508857218207942c38e0f089a45741df8b3121b20bf20b9c02d02e629ca0dac379139105ce01682f516f61c344a48aed06f25012053c1b5006e029c0b990a110b2213c5498c370e4a4c2c1b49406836b00dc053817318a61c5c54982ff04363124386861d0c5e3ffa0b9d309161d02c60168b7a814f0804aba8abd16da06d410080370162428442a8ad92aea2a0c1bc8859157a52ec0b4846102da05cc38680a7109e14f430f87390e761464aab92c505c60384181833d119e234c46a8761042220043ce802b013e238c3528399156e0ebc4084211957a187c3868ab303d618bc917879304f60c9482e40b1805a29cc10d8453005a24e449a8bab06f21c341088b8d0e4a554c5d08091229a1554862917502d205dc01585350a5e237c8b586110161084610d951305de2daa100c2f7006e428442b90c1036a0844100915d14b908468ae8b388403080401b90a110ae43048ae891c84030dcc01b90a110ae430417e82ef074a4574850885721820bf442c884f10aa2b6429e94bb1c1e07e41df81691a72241ca9b833d03ca1d8430f87390e76146410083991022074c401885d045a08440698141027610b44b742fda2ba2bea17bc037005a4c2457642db8c5e18a489c8801047a2b7a141c56721a908de30f836d20e5084640b8f5104de0c947a141d386760cd411e823b06060c1493d852911c506d601b81d3036a314c62a853d241e2a4c61b8d4711562c3a0dac037042233f455f81b51a8e2cec17f8d44836b33f401b90a110b2337c0da9575167506d630e8949036a1cd48804211806e074c85088591e3214f49078211157a041c1b9823719ba0bfc59c817109d508de29e87212142216478c8857218221542c38237280e2ce211bc19307f5084601b87210a7a428442c884f189e187c39c420b8d4e29720f4c2fd0f2d074e0168bad14e62dec0168bab2aea1c84016943f15d906c697188e2805b00f40d88047005a083444f8056836300b401e8c46805b00f40238a4d007a00b402381d30362332a0e9c03d041600b40e9804703d2219c42c882d109e215c4198547095633cc38282da83d3279433886a9034208dc5588cc703d208543de865b0f86321c66583690421082e023820b007a2932105c20b007a00b466981b1007a0a0c558886710b220b44278c470a8e303c0168ccb09560b6e26689e513c20c4c94e8cc683a700f402381d32a3e1e1c9b641d3808e00b40d8803d19a2011c1418ab11cbe311c42c884f0a8e2794338802d03a600f46658cd105062ac472f8859105a46dc6634283a3ce00b2023c20b007a288c023423793c233441418ab08417082c3b0852d008d082e3b0803d13c2082a0e9c3132392321a023c03d03a6318c16d803d03a6334c023810f0f0208da16dc03d03a6219c42c884f0a8e334c0168d2129761c34631816905b60cdc65142db83420dd4180845d25ed074e023803d0f02074c105802d2ace21ec00e8a2d01c207b42a9810f007a164c433885510ae20ec419823718b60b6c62b938518b252e402b83bf051e4e3428142db89d2291ca058c59086a160c2f687530b0108de016956710f6007451681010aa600f40d08b3d174e1a2416d8313046d0b6e16d84d91f1e07e402b8f5d299e53b211bc08f144a53ac0ee866d22fd082e0e98047007a00b44f294a50a8e219c42a885710b2311c38c88330bf6213c416924f0cea015c11b8ccb041633cc18987050999) (ReplayFast.packedGroup 6 0x11740f194bb0e1a05a497b8303050649040f487a521aa0a4414e87ab04a20b2c01586ed1002126494e8cde853b383c1d9833d0a7a211c42c884f10aa1c6442b85870e8e08b4927844d13d219d43d586a30592238a141ce0f076614f44238859109e215c42a8a07116608b20f4d241047a08ec0c385c911c60a4c4dd82b904a2459a0f1c53d108e2164427885710aa25844af822d180504b601b853d108e05c442c884f025a0d7c01b80270a7a211c42c884f10ae13fc0f2803110b6220c41684c10e1a383c16f91c90c3e4a744da81e2825b00dc01380a106f205c40f2853d108e215c86081730b0e0694398845d03d20b8c6c0877f08c224841818251025a2804a5d953102d208f43d28d5105220b2c01592690d461d142268ce6825b0694398853d108e21843d684c129761c340b4828305be187c40b905d017604b20f4c53d108e079442d888310b220b4427885515b2300438684c105be187c305929d0e721b1433a85190caa4b2c14e41e38e721b14391871f0caa194c327912483af0cec44b82b482e302841bc8037005a05c449b893316d60bc40eb8b8d0892526c5d641d7806e00b4a5d8933126e14f44238859109e215c42a833d25f6075c0fb822c82e300dc29e884710b2213c016870d02e20cdc5c64171806e009c01680a10a7a211ca5d8169175613043868b6b06f205c40eb88610f5a069423081f905c61cc414182df0c3e4174096c12d15ae1e4a0ebc02d175905c629e884710b2213c42b85fb10aa1c6401692e1175502860b880a1005a009c087821d006e14f485080a703c62bdc0eb837f27f1075e01b853d004e028485080a702e2078c42a885710b2213c0f2833d03ae2c7c3a894bf0e5e4a149ac41e3806e14f40168027021e0874850923710b2213c05381e306d20bdc3a8930b03d21c749be41e9806e4c2c0f48caa85ef4cc498541e3804e00b4087821d27f200dc29e802d004e043c10e90a1246e215456c80a715f2427c58592f50313354c58441718142009c01b853d2142029c58780a1006e009c85081710a7a029c42c884f005a043c10e818916421c94489930a8313009c016810f043a27320b8c85721820bf206ad20f1641029e42c8f1910ae13fc42a8ad903ca05c40c99221278e52d2050c2f7005a00dc0508037004e00b4087821d0312029c178934501a9029e29e8847014e215a0c4c037005a009c087821d246e00b419283190661035601b80270a7a211c42b802d021e0874860923722ba23a44738af508922baa063c21d27f1029e860915d005a2b9a013c037004e031c570853d10ce216442780a7066e2a42053c037014e009c0638ae103c6219c42c884f10ae52ec0b48855118e230446287170312079419e8377104e4a5c1168aa325061d44a5f872f12422a8453f8e91146a0a3c12886a516322a6c0fc823f273e0acc06a8a98831300b40c4821d122e3e0a0f1c02d14dd05662f3854c818f056417a8037018e428442c884f10aa009c053853d09c6161c0f1831304361c5c19f83af033a1c9490d916101c2473497a853d18d61c349258e0e875f311438692a8867f428442c884f10ae21540f2853d241e25f44c0822c8627428442c8f1906260cfc93b92f5163d0cfe9848b0c862714f4907831283c7056401b80c7004e029c19e928303c60c4c42194ba8627428442c884f10ae430442a81e522ba075e47b88f30459056601b94bb075e056401b90a110b2213c01381d706d20c4c386951a83af05a410d81d701220cfa1d7c0372976056401b90a110b2213c013853d02e225148e48b0c82b322ac0ac433f84361c5c386862f2985056601b94bb02b2009c0538717104e00dc0b88843128a383c1df8af703f252fc3a888f911ea53a435290b5095a2c5c2b6939f08062c520acc0372142216442787610efe43c41b4899a818f009c0538037005a031c3b7802d02b22de419f92f517150cfe0168923124e11220acc949005a2ba45f68b66818f009c063802d17124e940168b7906da187c88a90b316fe12a425a8b8321be2e02063c8ab004e00dc01680a18ede25245744027804e029c97a8037014e009c05080c70a7a0564850885710b24304427833f075e4c6c55743afa1422164427885710aa079429e920f1192232c116433f8a7a0de40b98b3d00f71f940d2845d217e01ec0be94c925f1056601b80a7004e0284063802d14fa0564538802d117622e4224415986f214f40d2845d108e215c86094e7217d031e1fd83af25ea428442b90c1085a428442c8f190a7a483c93b8a6a8143009c05392f52aea00dc0ac833f018e428442c884f0a7a1c3419b80a0867f00dc0ac90a110b2213c42b885503ca14f490780c72182457447d88fd0459056617a80370a7a0cfc3be8db104720da438e8158867f00dc29e802d2aea211c42b90c1067e457457a433f806e14f4aba884710ae430442a8719005a1c841e683250e8e48d4707924f22ba0ecc473833e889348d43a387210a7a211c19f878e879b55d40634027806e009c01ac725214221644278034836b16c41e64027814e00dc01381b508ea1a8429e844906f2428442b90c102e6114ca5d8169150211ae171935b051e11aa23dc7a5047a14a4418447588a6306c572446b90620c243d9852888a71c54224c3fb2142215c42c90c11e3210b493b8e2b14d110b68ae8a5a87f7))) (q (ReplayFast.packedGroup 6 0x29cc49b8933019a48d433d833d272504b62c881a512421cbc252411583760c9c03990f281a3086c344855319c60de40c091810fba067c5929104819b1d1c5d58b8d2af61c9c6528ba48143494c61b409f85760ae411e845e80b7209c0d283770e6220fa018c6970992431c0478b04804f027c09692f5006e14f44238859109e016c05080d10e2e009c386833f066e3112013c027006e14f4423885709fe079401882eb25ea2154087833d06ee0694a9b8827022a1cc4147938d1c1e0efc06683b3136626bc9209367056a012c0b98c790d2e42bc0b6938882e712ac0cc40cd9c1e0efc38694bb051e0cf429e884710b2213c42b85fb10aa1c64271802d0b0e1d1c2b183b7045a493c22681f90ebe08a411589950cea19348168f49215e0334a6f938882db040c06c40d1813e04b497a803700b600b44938923171603442248b7881a3027c09692f5005a016c5c58923124e00dc29e884710b2213c42b8855067a034208ac53d108e2164427885702e62152084cbcf241e2f8204fc027025a016c04f819b0ea204245ef828f216a0e240f78e411cce4a143528c7682131d4401b853d004e211c0f2885b110621644278109022a05b43528e670e3a1ca45e18bd726f64e2c5ea416d8a7a211c42d8883022a13043a8885515b207641478a430e5205b20eccbcf13e62f6208ac4c1022a52fa0cdc0370a7a016c423809f03ca216442780a10efe066c19f955517c24c2c1b48d80833700dc29e884710b2213c42b8855067a0ddc6c0817392a625541168be0813f04b401b853d004e016c423885b110600b45c484c116ce0a3c1c4809f17161d4485a81ef1c8205b673381158cea182a04fc0370a7a211c42c884f10ae17ec42a871900b600b43b792d280b704b402d92f500b6028409680370a7a211c42c884f00f6027c29e931a813f009c01b853d06f24bac423885709fe05cc0f2803110aa2b64175852d167a07645f989d913b60a3c9ad94bb061205a40b6839b0f4a2b1c16b823b00d20384740921b0406027c0cd811483b300dc29e802706f24bac423885703ca216442785fb05d614b43a38205051e4d6c184839b05ae038490d85190e1a1ce40ec875f0c22126491342058a7a211c42a858709c61d1c2b183b710b2213c42b8959045905ce01b853d108e2164427931b02e501ee2968b3d06f201ea0b9c53d108e2164427885710aa00b4497892b173a034611681f72975016e050812d004e00dc29e84e30b0e016c8d880d103ca211c42a885710b22b6427f884f006205cc083819d24364b2c07080e701c608044bc897729761c34707872502da1ce41fc916082e7009c01b81e50a7a0de4423885709fe00c442c884f10aa2b648d884e30b0e04240b9819d24364b2c073870d1c1e1c94102873922c2184c30c83e72629080635091b10ea216441bc8d81216a4fe414782e303ae15e416882d70396078e3b88f7682e713043b094bb1c1e05a41d981d712b22fa40b9819927162faa0ebc6a10a5a11aa0b9ce0f076613043b0895917ce06649bd8beb0e3a5112068c12d0142016c8d880370a7a211c42c884f06be04b4350852d014246c41bc803701a24d6c14782e3061252ec0b4847a81a314f40eb405b81420de417e805b06d630d202dc12d0142078c17e802d006e14f4013810f108e215c860820106f205cc0f284ff0062215456c84c100b60424068819d24364b2c07082f7216e0dac61042f781c22cf41bc801d151e34fc147935b05c60164168830905ae0bdc304883e81a32fcc4ed89d913ba32c4147935b05c6066418480d119710426260853d108e215c41982fa81a30344991405b825a02840f182fd006e14f4013884710ae08041bc883300b60dac5ed852b1841016e09681e3004e00dc29e884710ae02841bc90c102e6080417e81e5167a04240ce921b10aa2b64965805b01c20c4c147935b05c60b4418482d70c121a7485580bc862700dc29e884710b2213c5ed82058e4a4dea02dc0e1004e043c0168d33151e0a3c171805b05ad042601384c1006e079429e884710ae13fc018883310aa2fcc4ed89d919520a3c171852b196201640cc8cb90212016e33a805a83332b6410292bd259610f41cc819b03324f5a17dc0c30caa4ac417d405b85be016a17ec0370a7a009c050812d108e08040f1885510762b640f28379241e1d1c08388e105f60bf43bf8d81074e2fa4a788bea85fb028409681e3006e14f4013884710ae138c2c381e50e8e20a421a885515b220ec100920f020e2384260871910c21eb442c882d06f21dfc6c08bdb01022faa084c28f260a042416b42fb8a7a211c42b85fb0186195441b86d72649078e0508379005a078c1b58b7685ef0ad415c8323019a1e7401541e3825a028401680370a7a08041bc877f1b02075c4a5894d0892041a0ebc84710b2213c01691c916d104ae0be823b03ad0206040812a82e30b7c977412d825a00dc29e884710b2213c42a8ad902e2078c61b909f18aa08348fe91c918a5078e0b8812d004e078c106829d8e5e49a494282838d4a31320f1c12d02e20bec01b4171816204b60b880a106f200dc09682eb03c636c429e884703ca2164427870d066e383c1d9853d108e2164427885710aa26d41168c9483c700dc013853d108e05c40f2812d01420de41758857218205cc42c882d109e0cf40d291f30e62) (q (ReplayFast.packedGroup 6 0x61c387845d060a06bc0d48333048e467c74989970571081638c8205249e33c2102c83b093a4a3446e83b507ca1d1c3a4874b14064f7c1cc4199806633a44f589e9166216642a4819303ea1c84645921b10aa216438c884f249e06640968ab505120dc466a873d22f6409c385870702de05ac4768ce0833300cc6748599191605b61b9802d0efe05b4a204179896a221c36e40d18e0a01fa040c205016101fe41981690a0e0efc8be4033810201fc10691fd0102034403f8033041a07946298e5f10aa2b6414e8c37033a555c96580e1189a10fc35284970a661dea040c08101a201fc013858318aa081443382eb10aa215c5e881990e3213fc587924f0d120ddc0d28bcd0cea05a40bc941f11c6521c05d82c92a51020606881e500fe00cc62a8c530e8e13041c38e5f0a8e2504626885510b2218433a843f0e3220b43d6932301023122102cc550b3230da101c6a523710346058807f81a2009c0c093850b0644ac382803300fe430c101886710b208141b3882d109e55749f7420580660344013886710b220b4427858322561c14aae80d1004e06042a9814919c600cc087807f21860de475a876b10ce216442785470b0644ac38293850e1e1a245fb8cdf05e219943908739030e18443768e63185a0b62101c0270302160c2a98503077e4e148958705005a2e8443384bd10b2188c95740d1804e00cc03f80d1025a219c42c8f1903b21f240f5c90706cd076643388591e321f2403b412d805a043c10e923c81a300b4019810f043a009c576828917424e1440f832d27f22daa03fc033004e160c274807f0aa6338c895818121861c14387938501a204b44338859109e076466e929f020d07664338859004e13a42a98ce30302160c895870f270a04b428183bf0e0a13049f88e2b1911066e5f18bf70fe23002096c59106f23ad439787c112420524451860d0ae60fca068c77f06f236046018bf71512300203fc03303b201fc06681f50326216478c8e20819b247459c407f804e07640168033021e08742c18373019a15240fa819310b2486c07080e900fe42dc9fc8bfa80ff4fe45fb807f180103360168033021e08749fc8afa81432bb45d586a7175901de59d8599164100ce2a380d1108e216442788570bf6215438c802700ee430c01980a101aa2a9454985530b06338c5b98181270a140c55983bf019903569078367157d0336468854702921dac0398abf08121c843a3924f156e1ce43af8675098a0bac91440a18a8e211c42a802701aa0334050819a819b086c01385530b060ddc8c1817903220bcc5e840338a8e0344423885900ee009c0198abd1526154c2c18b7303024e142818ab303d60a1a019c027036613c406a80cd025a151c4238859105a215c27f88550896314c4c280a1131230dc6248c550e4a06740199503189904b601380cd0436154c274812d0c5e1dfc08acc692001035610d80270d12154c671837903021f7488282ef1b3d03460138077218600b453980d5175603445bd40d5805a009c49a85f91742154c2ca861d09762164427882d216206045bd40d189a60de40c08eb501a1033640f949d0bf101de0668077022a03520ddc0a11316066e1b38c5481ab03548eb8027033623541b3942c8337219c42a8ad924420384013885f06ce009c144819b192a43d466f419b83264bfc3908c8906e24d7208ac077019a03540138115033205d462a419990ce064c42c872106e213e49ae8c48822b033403b802d01aa0dcc08a821d247104561b9886710aa064c42c8f190a8e009c17a811525f60a242698ad92442064c38c85470b0e337c390924f2a66335c241847d22c20dc474140d590ce216478c8027005a29cc06a8b8d21ea38240418ba081ab00b45bd82f510ce21644278547004e4bec5d687210376207c38293e4819b00b403b8547004e241c5768a5d019a0d9c06a40cd819a2c3a0bac77d0181033617a84d3005a2bb40f28903120e219c42c882d10ae215438c8547004e4bec59d8747249e54cc33a8b3308fe032c59784a315f6199486c90a30dd9032e9c2868502f618c40658443116901de0138077019a314c10282891891033603b80cd02ea0a240794175804e43d49c28203020d03ce6448e2b19b903360ec8077005a0334079821d2a260b8c54140f386e6064c43388591e32151c0138289022a219c42c884f19ba55cc4f38cdd06e654dc0b48bf705de528c0e9407783b2033452e8b0f167203cc48e40338952555c2a3861d2aa60f848b192110e16101c2738175006601dca0f40f39672009c1b980f303362cba079c3731206241c433885b11062164416884f10ae13fc42a883b0a8e009c2c1861d097606640b4818302f6507c05d8afb05de03cc59983e1080e49ec1df852711c503ce21f84c71a8603cc2808492833318744818907033107660168aed005a2eac01381d9040b4e14101c1692ae5076601681bb85122e8208ac551270a0f2440f84d102d204520cdc551270a0f2440f84d10e220c9c8cc835d224e10a20ccd0b10372149422e81738e6254c2066c02d10ce215438c88570bf6216442780cd02e62afc1058abc82e7219c42c877f0a8e009c0b9816d01aa064c27c8371111205a49c28c89241e337a06ac0d5167505ce43388550e32314c62a87210e8e1d9492e8675103a31320b6c37321e103362a38bad1756) (ReplayFast.packedGroup 6 0x2e840949027174901d61b98029005a2dac0138075019a0daa03ac02d00522dac4e6821d005a00a443380a115da2eac1b98b6b10b2213c177802d12720662014c02700ea00a403b88670376215203bc033005201d403b886710c21eb442c884f10ae13fc2a38175034a0ddc013855303ca312c62a872111562a4c25b80c3232e01fc0b4875d03ba4b7c39c807304fa070a03bc075005201dc375808080ef219c01488591e3201d40ba8b0f03263154239886710aa2b640148b0f244203840c9807510b23c644278547004e1c841b8828922f606fc39e8741189205a4039827f0e0a09e41e98a2523960924a9140758052049401380750aa600a401984e910ce215441d8c4b00ee08343e0926907be19d49468282818b24843978591034a0bfc1014077806600a403a8c4b10ce216442788570bf613fc42a87190a8e009c2a981e50efe01dc62a87470e42493c6298a9322e612d432a80d1232d01de10d82ff0c5e045203ac0290066009c625886718a6215c25a8655161e01d461b872506de4dbc95280c5274101d601980291896314c4338b0f23ae26244c2802709e20cf403a8761041a0e6493488110d4a03b462640758d4e3152014c02700ea03cc01482eb197d00a607986a90052009c03a855303ca00cc2a3886700ee215442b885915b220ec38c84ff109e051c06a84b701864afc8cb807f0eb61d743288657066e32544dc89b50e42493c39c85f70d0e21e440180fd0ce5035655288d501a903ce01480750066049c43388570256216442784ff0a8e009c2a981e501e612dc061919700fe1d7432a8337020d01fe2fd8833256225ac03f412b86f2009c0c08553043645343ee90ff247e1c146cf82ef0335049e01480331736322a03bcc8b03c233a2014c02700ea033401980770256009c0669213043606042a98149034a0de475a82eb024e04b400f8029002e00740188096824f219c43087ad10b220b442788550e3201cc54193d5180612dc3d48127249e2fec0708675219a0b645fb8e63253a1c148d5412d834a0de422e873105d6484c10d81811d6a03ac9208711030e172414982b505720b5c11d93ac8257009c0669213043606940c083791d6a27b4674886717f21d1c42a885705e21c642fd845d0e62493c920867501d61c442e4829305720b5c09593ac81d70de40d2873103023ad422e82f1029a0cec18181e8819b484c10d83791242069422e81811d6a154c2c884e900ba2d7c93481490e5e228c51f81730d4a1c441e98cf5012d01de03b8075004e06042a9814900e6484c10d83790efe219c43087ad1b020e9c54182dd038501de03a8027030206941bc8eb5006627b45fc8d810e6211743bf953112421c4411e918e80eb01dc013807503d6064c013886710b23c64710836711e2235203ac075019a219c0198075025a01dc0c988591e3203ac71080f396da2af2075c85515b248840c988591e32213c404815b020e27f44ff892902de1e440758cef05121a64079415b90ae21644278655096a009c1448e192ae60314079412d90ce21644278b311916339c2a491c880eb01dc016837300ea36c498e918480eb04b403b8027005a219c42b885b0bf6220c03a8b3915f6195448383732a6e1cbc9fc82e3043a187c36e86750ef61d143af870503a6060c0bd8bba80eb219c09688571066215456c885900ee00cc03a9220818b1c142a8807e80eb03841b9872f005a01d410e90eb27f22fec5419215180101d619e876123ae0e644088f19109e0dcc01384f105d201d460080c517f61a641448bf6818b213c0624075867a1d848eb83991022064c2a4815b13fa27fc1b8828922f606fc66e816f02d601d434c878d01d633ba0add53701c206d40cc40c58caa12d440d8437273e115406282891c321c2c1e240ed9036200c32a84b510aa2b64910819310b220b442b883303ca10dc9cf83fd01d603b422a80c508ee1e341e285a102b504b61b9807700660764673812d1b620bd455a41d996620dcc01681d9043a4fe45fc41d990ce2164427837305d22fe44f68199aa6e3864ab9816d8e0a05a40e940778332219c42a885710b2213c78c816d00ee07648eb942d03ca35640f982ef15b2488407081930a8e20cc2c3820506d206fc039828927de135481391cb029e08a41d080bb093a10dc22c8ea729f9081656c922101c20bbc0f98719074e081416c820b045200141fb422999e21664646420b95b248840c9880901d6082c5028a03192a1694494420b893a07943a3859924ae0a241b88d0d1911081633a86970da61b249278c9519e20dbc782849d0eba41aa0f9c1f30b321a9c08341f39a8a33f20b6c19902da0dcca9b886710aa0794013802d05d60e9410e8205149607cc91283f701fe1a3c2b4857b088e111429083f124b2467452841f390ce215c42a883b15b208a4388820b15f62ccc11e849d086e07cc19987a701c20c0c471420b8e22292ca9b81e52442038416b82d904160a44128823d233a0cea114ca4b2a6e219c42b885510762b641168afb1666127421b81f301c20b5c16c82930522094c1288228845b292ca9b81e52442038416b82d904a609441058293052208a62e48305233d082e2c38bfb1806127421b874705120dc44148d0d17ed081619e86750d2e06bc2e582052122158459d41af8d2e0074345869106e60bac1d386c92a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x42d40f7828f07124e3429680ed27221494253825101af44b47498053105d02860dc80f300060de4013802925ea55d48c981811d6a154c05887050a8e219c42c884f066e2fcc43388610f5a216442785470e424b7c39c8343150209f4140862303862f6c06b80a0837303cc0018027024e00a2062cb3d0302154c895923f06760cd42b583b9047603143ce815a824f0bc41bc81811d6a154c975828f26b6533caba83092256140c1cd85650d1a0b5c33293af056503ce0018027005203cc093818d86f2060475a8553031a02c43878711146614a474283a31aed063635080cd06f2060475a855301ba02c43878711146614dc0ee829f28d21eaa093c0290006009c0c0875901e60de42a980b10e0a049c0c4c54710ce21644278336824f041c2a3886710aa215c42c87190bf6213c9698bf281630cec058833481e7000c0148075004d037631787e30b56037203ac37903023ad42a984e926b63604a67957505c60c248958d8d09ea1dfc2b2868d14f21a8445f883f26c203ca001c02900ea000c0938189031a000c014802705e206d6147935b299e0c8418f831d10e6142415a82b30aa2259a0c6c127000601d401481b903134bd40da412783b207d442a880910b206241b4812b0a92000c03a8029004e4bd4093884f06d201f475d84630e81049e01492f505d607d442c8f19109e0da40958073191e03842a48027104a049c5ed81d304fe09b48e58005031907660c480030052009c0168c8f01c214b4178828f26b6049416b8309043a0e6c8e34189831206ee03981ba831306e4001802d05d60e9410e802925ea01d401381bb06e207d442c884f0a92020c0e98127000a06220e9cbdb024e154426a8eac8373000c014802d028d0626308838a828f0bc429692eb27f212b4147935b043a4894184801d07362b3a001c02d0006087403a8029004e06e41b4804d028e009c0148003005a08740dc804d00ea06240138029000600b410e81b9009a0da403a81f5191e04ac8bd885510b203840b48809240e213c2a4802d043a00a401394f501b6062c1cf8ae315021c942318e0c809b12b4147935b299e0b8c190831f063a142407c887305660ad402687510a3e06fe23480aa837300b4001821d00ea4fe40dc8073031206ee1b8812a837300b4001821d27f201d40c493f906e23b5403e8a811c562a320dacaf90b322c2a0cdcedf0eba3b6a0cccff11f62099c7e5415b8a5a2aa206ec7e3000e0f4a001c00306d201d40148027024a03740a3c073031204ae2a481930f7e07d206ec0270052000c092852d00ea0374095818901da18bc17483690052009c2a4819303ea45ec42c8169109e3c640df814707421dd438881b91832423c3379436828f18bc60c80831f9a12cc5f3412b8c5e1dfc0c48c1929022f6a06ec0270052000c09280750256062429680ed0ea21644013812505d20da4647917b01c205a406e814b074223943ba40dda70a260c2a880dd138e2c648bf8321144904ae01385510052000c09282e906d201d43bf80f9031215240c981f522f621640b481f9109e3c649c281bf0142049c308827f0c3e3d3c24e8969184d049e8fa87410e422fca092d35b299e0c8418f831d022b1424439882f24aa17a42a88e7281fb0674aab40f385660aec14b866881ab15240c9952503e903161918b5d0a0d000e03a8029004e0ba429690f100060e92038c70f1b99000e3bf80ed018a1a843a880d505320a6c001917f0fd2467c07b80fd1cce53ec16586a50a521c44199856721b628c429085250aa201c40a293e301e503f6291915f0e224f4a076c01d01fe06d2001c77f018a0354076838506120a6c14c875113061a842e4871101fa1e9c19d802b24f60b64001881f0c5e1eaa001c1690efe13a4321866f09fa17cc317808900061c94083957315f103f618486a10536172438882990ea2260c1918567016209040dc83d30a42148c292802b24f6399c03886a5028a03ce6968d9281db0e1414d82990d421d442c884e9059609643608e67003e018c291871d22be1c44058833b000627c45b887ff079e0c440a78c1909321e4c8598f211e45000e2c184fd0cde000c2f9814f0c2212642cd8859109e151c85991f506e22be206ac77f0ea2260c35084e9271a0e241c788bf061215f41c880d505a20b4c07b80ff0a521e9c3f540d58efe1644274800504b21b04031806d05ae19d43b8869b0a523ddc24687110a7618bc19d884702d213ec42d90bd0be6220c05d864d050a306424c87930d7e3c8c78440c58d4220c49ad8309051e533c35086a50d3614a400e80bd0a621c4411e8eb70176050409d925502d255644108d2c81630c8c65040a197d216646104075805201d401683ef004e0dcc040c30106ba1f94296830129920a6414d825312f6467a03bc373068a0ea203ac347005100ce10680c524d100a601480b1005a00a42a380331746009c433885710b2213c5b58075171a01dc5d5808115da154c0c080a114e603443ae833681a3030c25b883300fe21f2050cb8d229a4a7c5d0408185e22e3443388591e32213c2a381971c1a38243088073051238841078ba114e6001467540778a8e472203ac029005a00cc5b58939004e01d40968373005a2dac17892fb175a0e94576821d246a219c42a8719249e1c8419e8859109e151c4998937072e204c1b882890e7a) (ReplayFast.packedGroup 6 0x36043be82e30b2208b410e820b0ea21a8485a88310af21dc435280c700ea019e0eb82010396019a063c2e3018e009c54f42979dfa0e8c7874287a33604140808693000206b439895370f724d6c1858285851e0b8c920802b26ce012c15a4283851e2b1c16886cd0d2e0fac6c8838a84db00041b5417380ea031a02cc7730fc20ec400e841d035a54dc397830506ca05cc11d805900921e9c9e182b484af40a483982751e4d091e000949a84830bc497d817484730b7c67c4171897e05c20a6c349069a0be413391f50e761504382814d006d08b600093f884530d043f1420f9f763ea412e8fe684171d4400741f384d63eaa0f8c7210e1a22a43b3409d98fa0c52000c1f30002027410580f903e1082e01481d106e608165d48d3b19f507ce04e81f103e6086417787d126ae4d448f1801d127e15fc29b84330476033c3bd804305660b2c5fa41f38002027401481f106e60de41b489fb19222ea459b8725033a153c8d187c7006e336ca7a83670d32339467c8ced093e195421b91c91126226c419835108b207e48e940f984320bbc20780f883a300a4628402380460054117823328c6036433282b4837303041bf409d85c600040dc81d1013907662be8a3c83a30dcc628409d800206e404e8c5100024cbc1bc836919f62cdc4fc89fb157632449a3854f00fa065c70f87c703b200dc78e85991c2a1c1466d87b50f6e2ea43088cbd103e3ba438c883310963394676924f0742030c25084370cea074204ec1f106f206e4000809d15760de40ecc1d9166d07c60dc800118a106e60008028813b1df48fe8695075602742bf874d08da087429b872d04261a4c27681050d82490411e81b910d60aea0f6cb3715760766a3f8cf883a732cc0ec8ecf04fe3e820dcc1d30372156444e41eb8a821cca0e9c1b91dda096c77b41b99e06156480d412580360c5a008cf5f0eba3d82000c369000200446d781ed03720a3c171889f26a24e341c48745024a466c8a19409226603846418675153e072658d8c750a9e1c84711848b0e0a4d0c5ad8c66824b00440dc8001051e0e246d7836906fe049401b81c916c64c1c66141c985c60a3c1b481ea837300b4008c001051e0b8c008838906d206e40e481d303d7049418e8037056a193406bc7210e8e035a0e9c38906fe44cc1a7867505a203845c3859d163507261b48bcb16c6064c641913b024a35520dcc001051e00441c482f906d20de41bb8c8301e72e1c1e38c40802300040138011024a0a3c1c482e306fe44cc1a7867505a20384079815b8f1e219a079cb8b191e2c7a008c125051e0e249c682e306ee004456882b5039251541d585b70efe1b2441840d78e1a228498540bd946e2e1a026c0430a21003e012800e8023154c008401984ce3b42008c0f301ad003e00c80110042056a000c751113e013401b852d0ea24bd414782e30d4242d41c481ef001e47143bb8239227e0eac0dc869b0e52390400e851328aa0de418e80bd0a62087415a81410276119c6fc88210936000434f827f20fd003e14783890ea242d40f781f10d420b8c02680370a5a0e84007837306120c8418f831d106214a415982b50d4a16c42338df9107e074c07b8a0d28d23e9c0ecccb304e609c476c41d38c4a3694a57400f8ea242d40f7828f07121a84171804d0a5a1c5c7208e670d4a007400781d3104e0d3ca9880f705a1074e0078751216a07bc14783891c82399c35292f5009a0da41bf8411006e009c620872519022e1c63a858918cd003e3a890b503de0a3c1c48e411cce1a9400e804d0e2e0e840f886a105c64bd429681d3104e0d3c168810d001e54a406c883f0b0a009c9a194c51901074e38b831709ae009c9a18fd31ffe09fc1338edf28d23ee2026c751113e14b43a8804d06e60ddc94191c5297e0e7c256828f0d4a42d49c68389003a07c40f7834f061a0b44a7480f7021a003c20d952928264e1c9fd80d881ef03dc93d81c39d2608fc41741b580fa04aa026c751009a0de497a828f05c6031c0dc938d0822035c65b82b312ce0ad2026d2f50099049617181b4809b049410e804d06fd0496092837e837f09947d941b9851e42d41c481ef0cd903ce890947b27a2140c009940322fd035e2a99121196e141c8bf817f0f423022063c553283a0a3c9c6838900a2121c37e94032282153428181ef056611a450b4051a71a154c65b88732242014493782b3037e0ad2055c52d283a0a3c9c68389061a2f1c1478bed0aa632dc43983b92242014415982b500b602ac50b404f8052031c17880a1004e00b429683a5043a013c256828f244a0e2400e80d70a9a1bf495b924081af0a3c1c4938d0a5a0454937841b02c2035a027c02d0052031c17883a5043a0284079804f292a4adca3d81c2809f0cbc01682f1074a0874013804f095a0a3c912882f24aa0e2400e80cf0cba198c12b404fa242013c0c28511061615ac4fa40f3805a00a406382f1074a0874050802701e606e4a4a92b7038714b4147925507120c3492041b9805a087408ac28f271a0452079c0c700520284079828f221503ce01682f1074a087437a8027299e43e2063c02d018e00a41b580a101e6009a0acd04920324172079c52d0ea20a3c85a80ed271a0e240f780f32806045420d8511009e2ff208ac50922420452079c28f071214b407686a105de0c34a9881590ea2)) (q (ReplayFast.packedGroup 6 0xf1493482d90b963b8a04dc00f00061f9c03f802305de03cca89407f8fce00a2036c4cb1b2d000e03680031922000c036809b0046065c39287c706e2153c89d803719f2336c8e4855121ea1a64449889b19ca33b41a88655093e24a40fc807e81e7086c59b409b80da000c0118001280e2cda036c003001e01b40798b9906de065c89d803717322f2430f8e1500e6026c1268a451ac103ce011852d01da07942a7800100460bbc296804926b61a8456783090ee214a41a5823d0a62495405d90d3067605a40fd87c51e320dc48e9409b8e4a008c177800101360e2c44d80dd06a21b42036c00f0046000417783a5043624645b08751130614b49ad86a113a22b3c506830928d219d4352869b0a520d2c5ab823d0a622d443cd9255028220845a54003801e000c03680f3129e24c2079c06d00460bbc014886710b21d444c1802709d214b4024815701e6154435089d1159e078c50640f3909e2ef470684f9172101b6014802305de14b402480270a8e055c0f28c8f01c24d6c35094cf01da2b3c506830904b21dc4352852900da0d2c1f68d2d047a14c4388873f24a9000e007800100460bbc1d2821b0006084202cd53701da213c1b88e190c3e05b4996400f80460bbc00083a7004600043bf80592a6e03b43bf805903a2083400780012a6e008c85a935b03de0c3451a80f7141a09440e1802a80b301640e840eb8046086c11640598efe083402c828f2ab5031e00080c680cf019c000836f018f013c5bc40678002013c57440598046000417783a50436031c6408b8716363104033854f2392016444d8caf0229031e011800105de0e9410d877f041a009c08a86a1083601340638d6904b20e2a063c511019e25b2055c0070ace0cea04dc54f1a5501d62618bd280cf0dc41b68b0c80b715040f84059806e4d0c6208b1b18e64d2a028c33b02c20cca024c001074d008e024805100020b8c1d3877f0d26008c01e822d042e01640d682870e62314422e9241013e016c1b89317006e2aec03e80671e161d7478687110b920a4c0c382d7056a081c0f4868d28f6059a033c09b17262d349b081d90425016e01e8b3680b30144024800105c60e9c3bf803d045a085c9978059166e0dc498b8037157601f42a78c91032e3c7470f87c70f6e1c143ae8cdb1066207c7748ce526f233b202cc049007a0144997800105c60e9c3bf8693004608b410b889f051e4d6c4e7856b0e8a1d4c070810b020a01641b89317006e019c03a805b00fa3be4055839b060e4c14950947904763c241398ee6815708ac6418c41039231d44d28e1f227a04a43fa405b913e15ac9ad8693007a016a03ac371007a0a5c03e805a80cf026c1ce8e1329d5016e082810115562a7c0cb8307233a1f1c95094eb15a501664e781050216227c3a9935b051e1a4c5338b2716ae0db458d839b060e4c14950866128f2267411d8b510dbe0acc250886b203a3844834405185c60124123803d045a085c00080512a8601640f6405185c60124123803d045a085c000820d1902014444f82df15750146640861f285208348228c5116362a7c0eb80dd00fa013414b404980020144171805b00ce314455d822d043a01240d2845d1b021dfca9b873119f62ea44fd858b0e421d1c0f29241013e01d42a9818101d604b40a483d50e22293c0c38e631c8a0b6203ac2e3000254dc0d2873113f61174920809f006e1c3403a8251015607a49158ce503ce1134400882b10ee336a055c17706064bda03ad53706ba0c0c0f487ab0c2243540b488de80cf01240008d8100b61dfc116821d05c60144a508283153e0944147938d26b60c2c18694a1000254dc0d287311b020b8c5c389a7050a49041f59367056a15349c4922b22421a5c3698c6f196e31d425093431b35016e116821d0092000402882e31242090402d8c51019a00dc0d2845d04a21184a9b87310e1a2aec1818761067a27ec67c82db2a620b7c30f823d20ba413480b83270bce0e647c4905928de204202dc92104a209043978461000254dc17191b10ea20a3c05594bf061a0c2c51990b50e2e4d0c35285b1225a08fc15a82b31bf2016c2338041276e056481184dd29c609f424d907c80a308b410e8049034a000401480270aa6294ca9b82e30e625284147935b01564e341868d8d15a249040c882b4809308b410e805105c6019c0248c9100022ea41b68c51265e0674a3081cb258a1f2c427880b02990126116821d00a20b8c03380010a5a0a3c9ad8d810efe01d45558b99146e2cf40938309073620c416b93050fe6012412a80a902064d9c65a864d0cca10ec6564075800236043bf935b05f20a3c296932f05c60db403a894717961d1c0798127061200dc30a839b01ae4c2c46688310baa22442fa87f3102a222c81e4075a6b60be40008d81051e14b417181e5033a0f1c6418127061200dc1cd930b05ae45e4448405185c600a4013828f26b605cc9c6812700a2121c5684067845a0874000807505c636043be8067005208e40e88029018e00a467c861f208a18bc0eb8181270a33942098655208d075e01b885d19ed019e0008d810efa0b8c03a822d043a1d4414786a110621dc43528173004e019ca4581d705be3202033c751216a15e410585910002019a0ebd3432ab641220b9c2e302e5072e0149041018f0db4648407580ea00a455d40758002) (q (ReplayFast.packedGroup 6 0x153c3e38add2392305c5458893113643d434c883306a2307c60a8c2523a610dc24f930e805301bc016800f00ce2b9c433885900ae00a442a8027109e383478c87251012151c03b889922fd01de4278e0d115e15443118b6e80df00b402c8b6900cf028402b400f80b2015c0078bef005a02845b4400f801e0134037805700ee25d40338367031901de0c0855300ae0de405887050311019e02b8daf00cd01be02b802917fd019e5ba85991865003e02b837909e21c340138bff1b5e2dd42cc8c3300ce1df4618806f074a086c545836d0c3e0b7c007406f80ae13c40138daf16ea1664619877d18621c941bc83a306da187c93a81690d4202ac7ef406780ae009c1bc8d770d2a30c41b6823720ea17843f1405980b2015c0018bfe80b3015c3f28373214e0c04165852d246e532414d829904a60b243d8919f00f6168a027d0f501b600b45f7804f17fe15ac5f7897312ea45fc9c6898300b20a64517405983060f4451287051c2e387c0398054809f43d460f80c306de1c940cb8551115e1f1441a804f02d221cc382807d1c3d013e8c681fb0e0a157c3ae845b0ffd013601b805680470b740118030809300b450d403daa9a418c84686bd210d00ce019905120b21ab482d403380661adc3589060806702fc82940319b121ad435d908880471acc35e90808023016416b4003804e00a4008802306e602040014023807a000c175801100520dcc000919300f100460148003007a000401890b910fe37641218e392772091487385090aa6154402585832892219c5eb88591e3200cc17a804900460e8400881f916ce22f457b40238002090c025887f0aa6439c12293b91bb242e40a5802303360b24372827f037d012600090670c462f52021cfc704fe3b52019c21d038229fa018c00305d6000400181750062010c1b4837710ce00cc000837706d2000c0ba886710b2213c4aa895316ce2f8457b854702b64b7c8bd816f02d6323c057870b0e0e23b45ec404381de000410d944910ce00ce42c884f16ce2f8457b85470e4204ac021874080630004018836906ee29fc5b381b515ed00c60008003074a08740d2925114a6154c2968a7f16ce219c2a381e510aa215c42c8ad9107613fc427882d0e6200cc5eb84b7232e034495f81690eba2f6494e803117a900ce4ab80330c962f549fe91b717b1008e1c4938d0616008a021c27f04f2548a019d0c3149e1f6440f4003807a000c02480e50051008e34680531221000e0018001008600cc1d081b9004500ce0008003009e00a40218003000200cc060852d297e19d41cf887f00ce01345eb806f1f9e3e8c139817917bd0136000887f041a1cbc2c884e90b0608a40e9804d1146229c9c28098808700040018043009f154457b828917a9010e02180292a6e000400194490092254443f80670066083406083a3009e2f5c0379021208e09c457b812b16cd01be32a8bde809f52fca9b84e90b0608a43d582cb07120e3c185835902be350c02740438002000ca2480430aa218bc60c8fde808700a4001803300920ba4000887f297e54e406e822910460614779804302960b3c3f640678cde160c4a88c1123f61f644c79391271e17243aa81ef0c820e4a027c72f0b222902024c003043a012403b8028809300040018a7f15ee29845ef40338002008e57b8bdf0d4e2f82001c4e90002154c001821b05fe484c3178c1900661dfc8004003800603341069269124200a401182cb14a6248427485530f8201bc51f8b19271a2822011d269124213a42a9872f0b22069410140038002000c8c980288007154c000887f06ee00a400080030efe154c0d28023032a1cc402481dd02d229fc5ef8b670a8e187c0f28257264a18a41a08bd68093294c045808f038e2f342b5938d16320b0415f87b080470ddca9b8a530aa60694274800103b643141d68e071fce3ea4107817f15fa09dc16182c5057a40043d88b710c520d0401580db0171000e3bf855306ee0004317887f183240a4839825704ba09bc81c905f1cc6229c15e938d17a10006000802300ce026c027940700fe2cdc3a38371268e00dc1b8872100460004024953710de000c17789fb1752064c3e38cdb09aa409c34280cb19da33940638705197a02f40bd919d00b23a4c14888e3056e06ba05ec049197a0004a9b800300460bbc19a83d3060602f2063c1e50a9e4b7c8b2889115b2495c910847d1d0502f60d7805911c5026e0118003009e0124033809b081e081203fc067013633ec027c07f009d019e024802300060004033860f01f1019e014804f8092000400180eb028d0126027807f00ce01246284067813602f2027c001004600a40249407005a009c02780c715d2019c9b793630e0a05a408a4049800254dc001802305de01241d284ad26b64894185830d003a03b40c386c901ee54644468a0c81db4d6c1868ac714922ab204dc247000501fe01182190459000e011800101ea000a02cc0ff13dd000e001826c801f075c82240038136003c00187e700fe2ea43f3807f00460bbca8981930a9e0004a9b833d0ec2008c177810f19f2187c1b88059262e1f2c41a8881006e4b14910839901c22044407881b0f4603b43178cdb1a82020c3e387bb1e121454868813b081610347a98039096254fa076c0ed07ea1a640658ced19ca195424f84370d7e115422c86750072) (ReplayFast.packedGroup 6 0x7c60168b4482230364003410b80020dea00ec0110039033e05f8acb1a3221045db4081845e08cc00f40098a5a1a8401282f9061207c429480cd03ee0164040810b022204ec0a0869b0d2a544435280011cca1dc4067905720fe09fc00441f780021d44096822083e31d4409680010a5a02841104189954e2ac40c48a75033a2b240e18115aaae038408a41c3952a070c56681890b3229d20f7cc7f1a1d07b6323863b003d07a602f802a83cf00b462f4037806e2d0a0f1c051002107661a7946883af0ce400841d185023b920e5c75d1fc9061e01b8c5c8023000400841738dce1b6c068416589b60342008c1650f0200420b2cc47041a1a54a7c81ca822b01340b940118022317c0168b7d03ca059462d80e9022a316496081870a1e4b2a08acc5f005a00440b28c5b0956043c110811518ae133c7fc411598be00b45be801102ca316c4208675021e1da40ce8c39022a311a0b2c011021e317c016822102ca316426294ad1e0e315a0b2c011021e317c0168221096e05942648ff882cb004462f84b718ae317c016801110d2216441685450d2e11e408782210d52311c0268fc3201244f431c87f510a61a1c85483e3264d056603791f900550046008815900020a845be9547188d00460008c5f0002311c000804d0022318c1068ab902ca3992008c00102b204ac62c804d10ce215c0168b7d03ca087c2c382ed273a4bfc61c8025271a0c2c3a3844d02b6317433a801115a105660008a94822b03640ac815704a2045408640b7816e4e0c00f41cb9cce1ca40268a4280670134019416d85da05b20e4c03f29e506461188190817308cc05c40678a5a019a0e3c2350dfa013a0e1caa7017a2ac20e0ccc7192e06fe05e8c568373000457741b78002346a0dac0d308e100cea9b942300660e220d8c3810fca0e0a08cc1f72895005e02f80168227044c08c8f2902423d9a08cc11b1729045e08c8fcb1ed6045c76b41af889e21220d6cfcb1f9e113c7e441979da23b4c12d8ece832b00046234191815201a401540b98bfe02e20c6c02d193d06260168ac8830f2b6442a87cd107a4f6c28591a681330fd404c418584de3c020bcc79302f209e480a417b89de00aa0bcc27f0f25044e7e58f3902263daa0b0d4bf02c105d635491bf0952342a067c0cf1042126a0b9c69501b20b5a0b6c697228d00ce185802a8063013416b40238066008c35c803082cf1e04377410786520c748aa404780022d1a007c00118c2349c05f8047176e151c668920f017a041a001c00f000502be0578002818b031400141619926000a055c0ab0005057e5cb800282b355fc0014157958e000a0a6ca0d000502860508002828f26740014095812a000a096c89f000504ae1e5800282530abc00141278b0a000a040c081000501e603c8002822b0fac0014111a4aa000a085c82f00050426a6780028207238c00141019abe000a07ed41d000503e632f800281ef0ab400140f58476000a079c2a5000503be154800281db0a9c00140eb8546000a072c29300050376148800281b7197400140d985ce000a069c6650005034615d8002819f199c00140cd847a000a065c2b3000503260648002818f033c00140c181a6000a04fc09f000502fe0008d22817b528400140b98c8e013a007c00f0361027e007809e8163003ca9840af801e07a2055c00f138901ae007806a8143003c567409b801e221204ac00f107d0206007834a80ff003c5d3407b801e257203cc00f248101de0078af080eb003c3ba406f801e2252036c00f2259019e00786e080af003c77d404f801e1722015c00f005501361478002805f1e1c6bb401182fe0042013cf611eb213cc7964025a6b6000a00fc2b5000500760008c60802f003c119904e801f003c00089e4801f000450f800f003a170c2e385b1002e152ca6587b101c200bc49e80fd1385005e000801d0f02013443d8001004e236c00b8025003e03641108f4101862842026c001004e003c00f801d077a089472e85d2805f1a4c007402792f6003e00f80010b7e16e42d88669004e003c3138a0f1422288430e86550f0e422a007c00f00da0072013c0010f0e236c00b8025003e03642d885bf0cd228449318a20803f003c8618001121e160c00e83b9002e0ef400f8a1f004e013c017846f0cca131c261878711b6089404a8f411dc20444026404f804e000450f800f2186243c23283bb01c201360168c8f1279009e000800f0b06430c00e83b9215e01d437b95050f0e089405d802705ba013a017c00f003a0ee41de85bf0b62160c026400f803a0ef40008067001e2864508870d1472283c72e800114321c340078a110b8616c438985bf0cd21e1c7898a20801f003c22580670002170c2d887130f0e2864016802f201652ec110805711d500be033870d005d019e50f80018002000a02cc2e50005015e0a081310775013e46d890f1442287c50781b721310136a82846f098a19aa014c2b90005009e00e8fd5200e236c5108a1f09821ae47fc9001098641ba007c01d098a1a5c4c940038006003c5ee4003801e00b45b380570006003c5e780570006151c013800f12ae04241b38e2b17bd003e02c802917de003c583836f0e4a468c0268067032e015c86487c71516013c60b406780b200a45f7800f160e2dd41b78725234601344ba85991866015c1b38c31032e)))) (q (q (ReplayFast.packedGroup 6 0x7061fa83d683730fd43174115886204520dbc429022906362158114830b0f4408a417f898604520b6c4c902290586268811482bf132c08a4157882e04520a6c427022904ae20f811481fb109408a40f988460452044c0890229022e0458114811f023c08a40af81b202ba00ac01502bd027e040809e819f061c136801d055a0a7c32a8d7e81430654136817f003900c6a6a86e303a5000e274800302fe028405f800f01f200c433a86970d22033c0958185142a284c07081150aa201341c4814d01fa08147bb412b82fe02fc007812b01f100c600180a102fe02fc0ab80cf01f2003c06c812b030a1274a9381e5086e127495d80e10061055e07c817f017e003c00183f7000a05b207cc221031205fc05080bf001e036400180f90cea058406784ab01d2166c9e08855033a191415380d3009a055c01482d700d250920b0c18901f219d42c7800f01b213a4026815705ae03840348c8f2aae063c0ce828f0aa6524a07cc00f1082033c34b824d2011033e0db8599053502fe07c80bf005e19d435280ce81f303640b040a182fe091406c8161047e05fc1228003049a056c11e867501b20b0402680250212055c05082d7060e088407c85530302062c99f8190830b0acc2cc82a682ff000c0bf8e2b023d05fe354800302fe0614715820d005e4e6c33a829b108207040c4418582fe219c42c884f10ae17ec42a87190a8e1aa400182471c560ad415c82b7057619ec0ad87ef0cea19dc0269095014208847e1417f800638ac12b414f83ea216478c884f10aa2024647819d0eae0bec0b7818901c61e42001c025061a0c2c026938d017a14b40a782e9049a151c433885510ae216438c85fb109e0614163817f04760b44162801d02b619ec93386750cee1fbc14f909500063f0c02c8220830b219c42c884f10ae17ec42a87190a8e087c7e1822b04760b4412a801d02b619ec64787ef0515053e05e823c823f063412140f98312090c18481b903ea4dbc3ab93a910ae1c141778169022a20cc40f855105e20aa428384b722a501ae0a7818880433b4c2f7811f1e65006e395804500360084187806b0c9227dca3e87030afe47a206dc19303660bec0c48371087102c62aa8114807b16d42e085bd003e01e401e863d03da08343bb403d830a02c406d80bf01f207b401e418581b616d489c801e81b7036c00f40f9803e036c05880cb027a05041b140b1819603e4312801f0b6a02c40f6832d030a51ca196c0cb01f2189400f80db0b6a02c412c913910c903e607c801e83a316d489c40b183da032c00f80b105ae061607c8d3c807b091c01e40b18b7a16d42d685c10162007c03c800f048e44e430f8f27116e40a20bcc17903a21e4c0c28eea864f3fcc7fa86af1f950c96217811482eb05d4152849f05310c4e0f881b885eb0b7c00e411382a2044c0c4414b82962b8c0c442a38d9a3192150c17706ea167c181945a808f011c32a829283cf135408a41c387d204520c4c1c306260a840c481e685430a840c482f51c560a8a0c4c18929f20c4a17ac0bf05e90c7e0c08148817f0c7c05f8244863f08d400e800f038300240e041e7841a4712000c00103cd0c660008cba819f0004067431780020e520f8c00103e10c560008bc08627000455841c38002070a0c4c00103110636000818c836300040d8431180023c52184c0011769059e0008166805f00040174175800205d217fc001199d0bf60008a0a85f700044eb42f780022a7217ac00115950bce0008c0e85e3000460642ef80021392176c00121490bae0008778852b000414a42e980024642173c00129990b96000912e85c7000473242db80023a6a168c00113210b16000898c8443000411042c380022872160c00112750afe0008a1a843f000410f42bd80020df215dc00119450ae600089c0856f00044de42b5800226fa159c0011a250abe0008d0a855b000462c42a980022ec2153c00119310a960008d0e8547000455342a180022b2214fc00118b50a760008b408537000464d42998002345a14bc0011a390a4e0008b3e852300045a2428f80022c8a144c00116910a1e00089e2850b00044ef42838002321a13cc001199109de0008b2c84e300044f0426d8002317a12bc001187109560008b10849b00043c0424780021e12122c001176d090e0008b8e848300045cf423f80022ee211ec00116f908ee0008c628473000469242378002334a11ac00119a108be0008c9e80270004a3e80130492550418e91e91d121d3a116c06f08b9012600080488123024408a422980020e0a112c001199507fe0f2929903fe143c28b930d0b2d082e000880c82c31a540b041c180020a820dfc4bf28bd0466860811908990456000822504162ebc0e081bf192e4bfc6848115198d06fe0008cc7000206fa0e0c001038200041128e2b1a0d04560ce8114844b0004682421d8002089210dc621097e4c9a10cc001235d085e0c984ab0fae4b2a109cfd31a3e3dea108c041008a0342105c0010415083e0008380824b0d3c092825883df00040f784b71a6d068e0d19122841b00043c3420b805a34120fbc0cb08ca007a0efc61f0a8e077c2cd41c78bc2071a03ac52d00e905e60bc81f6840f063c4b1925e840b181c37f41e9808202a40f442038de20a2a052c7f9014902fe01680be84033f4c0fdc75d1f9d07de7848e111dcd) (q (ReplayFast.packedGroup 6 0x7a405540db814e02a413e95390086099c7d68063008a024c04b80b104b206940ed947b039502a605395391fbe09ec1318ed91f66018c054825901b60b7c00e80e3817a003206dc04501b6037e165809b00520d6c1ac80c9006700cc00640db8f2a008c7fe80db001d02a602286090f2a008c7fe800f0152036e09b813d047a3db479d940d06a63fb2054c609004616dc2d580631bfe3804049809701f201740d2819f1d02040401480a905ad029e7f0827d1ff5008e01180a681871b6c31440a78dda003a04dc3890019025606881730bbe4efa042c357069e0d542b88085187e15e41c6800c810b362c00640838386057c0c640738d520b7c310821b03da4a5436140578e5e16440ac400d85fe015c0d9802d0482087c18c8c8f01c200340418073001e03640428225042e0252039c083001a0bfc02b802d0482323c07081b3043e1aa40538ff9013603a411281c3092a01cc12340a78106003417f8057005a090464780e1096a12a413c8225087e043a04dc00d05fe015c0168241191e03840d9821f00b202560dd81528107003402b82ff005a06cc10f80830d5212ec043c20d1ff1020e02b800d05fe06cc04182212205020e00780d900ae020c00682ff005a090464780e10366087c0a880c104f212bc7e582e10ff61fdc56d90fd26523f0406f8ddf1fe6089c7cf400d80ae0bfc016824101b60032041c2ff005a090402b808301a9003617f8057005a0904647800d001e079c0b680e90449003624c82ff00ae00b41208c8f01c207d442b88330a920a1404d8095014e01cc07480e701c608940e1817f092e09e421a8087018605ac0b7800c812b026c0b0815f04f20894354805705fe00b41208287050a06cc0a782830e5e025417586750a19026e11b809b09320bfc02b802d0482323c070819303ea215c41988550e3220ec56c88590a92161c14288e1014e039c071822502fe09e404380c302d605bc006855d086a156c93987210a35026e02b82ff005a09048eb82370d5212640fa885502c2057c17b8763012b0bfca1f8056811b055c29c408b8c9a090a02ad33f0306229c9d1818500a9015e17f805704ed01ce33a86a51082089202bc02d00ad01ae045809a80af01ac02b83750329015e02b821d00d606940ca9213026601cc058844103b5021e18c932480e704cc8508859105a213c02b84bd05e64a72035c195050600b4120819d00ae087497f88672aae08dc42c80e101d2213c11286a5198a083406c82d900d6001412b816d092901ae4338859109e543c099405780e60bfc02c808d010e01ac02b82830932166c42c884f253e38ac0f3800e80af06540398059011a021c17f806b0932166c42b805704f202542a9831e80af01cc1ba8059011a021c17f806b0932166c42a8719107609c4115823d02c2089400781b9249a0e2c0bc823704a6033402b82e4812b04cc17f8587012a03c411b82e50e8a0462078c76104990256225813306ea059404a816905e6169a04ac1491f1a0f04058408785fe151c03980bb0182021c11b802d012a09040b492ff050606540a48553048a02c2043c0c104f2031c05d808d00b203c4397820b01f6462c34a808681e301cc02c808d0176030406380c901e20bfc13c854705061c944238859109e03fc29185370a664aac0ee814106d21d043088623022903fe17f8547108e215c2c8858704e203ec34a82d90ef61d1408c81330aa603fc2bb81a281ff154c01584ef033e524a07dc2ff001e0bac9cf86a5044903c617f854702d2025601690bd0481023604680fb048203fc11280e100b20bfc03988672aae215428b819d1076469c14182790182055424c823d03fe19d414a82e6811b0bfc07d824101fe0894070805904e204c4433955710aa063c28b819d1076469c1418279032a0dd422e8731012a027a043c303020502160e192e880e70654048808d00e602140a18135028a04ec17f8545108e2164427882d010e09e425780f1036a0f642d585af0bd2027a0dad23f0e0a43ea078c4af0266070490283c103f23d5a043c545010e089421f921f092220140074087a422102431083bf036a003a042c09100e60bfc2a2884710b2213c41682570266021c09e8085047a08ac00785570449021613c8085240a0f040fc8f36810f024417f8545108e21644278257011a021c0784257a4264a7c14140f184ae04ca043c2ff04e2024404384bb0946003c11280ff243d021e043808d00b203040a88f3901e207e401581771efd095e13c81c11d610916099827905e628e2121c0c108e108d606c800e82cb17c40b289ac801b116422b85d507660032007c235001e090c1068d728487003c05f8234821f070c2484097821e025a11fc10f09c107b608781ec8127043c049410d821e0432110c10f0c69087608782208313043c10e415582aa06220a8c1510311054e0a9818882c305840c4415f82be06220f3c1e7031102260448188812302440c440c18182062202cc059031108f626981888457131c0c4414182820622098c1310311050e0a18188826f04dc0c44145828a062209ec13d031103fe07f818881f703ec0c4412f825e0622064c0c90311031e0638188827704ec0c44087810e062210ac21503110236046818881e303c40c44135826a0622053c543014d000e0168002840b1794a3e409787ea025a0f6c3f509bd) (ReplayFast.packedGroup 6 0xec736824f089e3eba009c00700263eac1378f948027098c12e8f988017001c00580170026379c6f782631be9005e005800501e655440228d83000e05340dc801b0dc6044c02f8017013205dc2a982a107b600ac1b68018805711c4153822f095e147200dc0071149004e0029551068601142f2801b0066004c0d2802a8027001407980452aa2002c2f28343003600cc0098017022651c437188b08067001404c80610055006e00580052aa20d0c07980451b0617941198007025603f4089805f002e004c049803302ba180c8ef86a9007a006c188403d9f8e3f847ed8f350246455c36a4033800a5544005804501e603f408980170026360c119803d035200ca01ec0052aa2004c1a185e5000e180c019801b8036027a019c31100333df40fc8f34802705dc0cf81da80170014aa8804501e617941028019001602a4019815701fa044c02f80170166041c1078013012215f4966810c8067011401981c500c20262019d55106861794015c6030c59002e6f7800b1b0d006602280052a82360c00c94710dc6008e803801d8eba402a00cc0052aa20dd402283431b0603cc2f28233000e044c02f801701660264277801b035205340ab80b923be015c0b34007800a181400e85e5000e51ac02280632aa200640408375013631b4316809301e60b240f381508033001400e80070046006404d4023aaa21814022946b046203cc6c180dd045a027a00cd5510c0a51ac2f28231060a0c0c0578628800f001c00e8019029603cc040809a800f007400c814b01e6026c00e801902960ac402580070c56066c13d81cb1fc100660068005003a1794302823105921b0404d87e5061a049c027807903a1001e002801d0c0a008c015814b00320ac47e780050eba3f547e986e3000d00ae002801d0bca1814118806905921b0404d800d271a019c186830100da0a34890914100a6084c0c34023803a0014a3580e32aa100760028231003a37c46f78f9900563f1c13a8ed328d6018c011801f019600f42ef804100f600c401980c9012e053404640318082069403780930191008e00e80051f3200ac7e382751da600c47e5946b05920b2c7e8811301de008c363800e806318146218030805702940028605003e177c04d81d9069e1b040618018803b0014302801d003e177c1188051010a006401e804f01960104031946b01360c3c182802b05ea0322042c005003a007c2ef80cb0c0a08c4360809b007a0d3c1ac804f08ba0c3c17a80c703210146002801d1456007a00ec0050c0a0b2400e814b022600c604a80fc803b00141648605003a0144a34803080a300741648023006300c400c402384a208c407282cb015a0b24020810300de008a00ec00f05be0072011c0050c0a08c402885e1038e01ec316802306c101460f1834f03ae073404c8023829a055c042401d818e0b2c02680ef000a0b24007801d0bc2008c081805118860c9c35d86b52005014600282c9003202740288194813b1084a328084804700143029469041a535200ed1270009006608b8152800b006400280a5003d00160028019013a3fdc0e98023014a032c00e82731bca3e5c6f184151f3e1af400780d31a7a3d8c1018fa50c12076404d401d8032074c0118005013a3fdc0658e011bfe10547f8823101360764304800d05ae3ff40f486b5060e007204ec26704b63e8200cc019013a03b404d409d80320274079809a813b0294014404383f23cc200cc00500460c7404080190c92011404e9447008502767dc82671ffd010e011831d000a010c01480a7069e013404e40a7a9b6099c3ae8fb48087008c18e8005009609242d58043018a0066053827f003103162d785ab0249029e7d982651db1010e002802303b20bd400e813d03321aec35e8ffa800b008c7e680050dca3eac1308f990c9201147e98043063a511c0fd404380463f3400286e51f5609847cc86491fa6010c0768023000a1b947e68fab04c23e64324820080873f147de81fb056217ac799947d01460aac7bd4005804600140218081869e0c74085405d8eba0cac7e94005800a3f3401181d301023dec7cc803b00c637bc6f894691b4a16dc7e88043014e0c6c0b1805d0153075410740a79f3201347de9131080244f2002c023000a074c0e6820f0102008a002c00501030d3c021c02500190016a3e85ab065244840029469057a10140e78324804754e405480431f9a3f1c1408ed3008a029c01182b1288e3ccc07681f9018a3dea021c0812a72010c13e827b1db20114a2382b11e7603b40fc8f81018b0c8c04d4043aa72020415880a91fbe3cd402180a701da031430f82e0818b3efc11187f6815302a46608fdf04ce3eb2054cfcd03e63f1a053d53900c601140498097014a029c04082df001e011406994470162026c3158323194e076c2cf86df0a6a067ca3481b70b6e136c062831a814f54e402280a51f8e026c3158736814b01340064023aa7202047e68fc705023b4c022826b1f56018c052879501023f347e382811da609ac7d580632a7201140528023001e188c0f340a581be3692040d539014e02a413e82670d72010c7d6808101b60b3c1658f69014a3efa06dc00f00463f8c09b813d047a3da479a940d06a63f6a040d539015209f4021804504ce3eb40318df51bee020404980970162036c2d585b700ba06940cf81010052))) (q (ReplayFast.packedGroup 6 0x6c0068b3d10f601fc14c817d011e00440ee822f009a0054004812d004a03d41b48337047209343a282f9064240ac46681eb01ae224440a903f0bba1a0c4454011834202c40a48bb3011e01aa000c00309e21c5c3868007001602c4008826d00020834a5d8e0f201605a41df81f9043a009c04880c10106033a005c00b000a000c386853f0026428442c800d109e380c00ac71d0e421c9417182bb017a08ea009c0030a7e09b400580070c460bfc15f870d167a002405e823900b60ffc18b864d0342051c03f400b800e03640058059001e08340dc8623037e40040f6821d10f60bfa005c0032142216c44188610f5a2164416802d0a7e036402c800f09820874005823f02e203840394007802e0c4c0018291214221540f8821f04aa001c00a8289041a004c006849900ea35dc9cd8675053a4fdc02680cd00b2032c0fb80bb0526011c6bf4015802e000c148853d06260954907800d017a0a3a003c01703e2087c0034003802e00541488037000609da00ac019052e005413682ff030200742a982bf00e200bc294810909e9007611c801d061209b42cc80e3045d0076136801b042a068411c800f057e0bfc43d8b3d053201fc28286890549006e1ee82fe802b006414b801b061209b400a82ff06ea23bcab340158342164c2a984e9057e0bfcab38b3d020a246ca4980148037036400281fd00320a5c00680a1001208e400d8599045d006e05e826c803300340168003016a1aa405f81bd0629005e0d98017005a087c00280d9001e298402c401786e2005c18481b305fe0bb402682190362000498b85250356069ca8f938d052e0bf409c80550312082402c80aa802f06cc0fe821f000a016416e80d9001e005c17f804d04da1f94a2c822e802f07d443087ad098201f448a80d48027001411a86a9290a005c009911d0cf1004ea4280170d520064a0095110c7e004a00cd485002e0014225864d0d5204fc00d80191fde447480480f701d604a47d48fc30072177431c80a310320f0a00dc6a9037100660958575180d004e33c86a9001605d4a1c848f0026070a00bc5df0bc2008a009c6a9001612fc25d84b1277e0a942ef85e30116401a005c00501b2021a003c0d9000b001400980170032002c003801b024e01747e7401b800e004c0028017003208147bd82b12a15001e0028013002e0064102800704ca3de400d8fb50562010a00dc007000a004c00b801900161934093832b0eba3ee200cc013000e0064132827b1f59006600980071f5609a47e340138016004c00f80190036003c002801d054651c419386c71fa21aec801401d8016004c00f80190036003c0028c6528e219e2009c01b000a06e400e801b001e004c16f80c9003201040038005011252340bd800f05be024409e85df1bf218a4014802b068608a2009c01d0562004c00c8041000a177c00d8df11bde3f1ca388fcb0042053431486010c0600ac03281c5012500ae0488089029a16ec3018031041d008600e80050bbe006400d800f0016001c25f93bf025e249200ec0050032006c00e81b900163ef479980a3000a032c09580fd1f923f2c2288021285e37e47e8402180721fbc40d83c30bb207e47e9947b1ef50076002801d1bf2001c00d800f05be0084014c02904c63edc35a8fb080531ebc7f140218032002c003813705a9007600280190016032caa8831d01350066003800500323b4c76882631daa0814765801d056207e475e401d9da6001c00d800f000a00642f28edb0d5e447476e401b800e0014010801b00323b4c768802b04c60ac44ea8ed51db60cac3ae8ede8037006c002800b0d9a001c169401b800e22b400e82b1000a006c102818a803b401c00d86490039008600580050d9e1b6c3718029185e3b82005c007000a002c00c80f30296008476980ed1db600ac1668edd0d5e003c3718ee080573af4769815502423b5a010c00b000a001c00c80f3029600847d58f31023a03b40aa8fb5059a3edc357800f0dc63eea010c26500160014003801901e600847ea86e30419008601081548033065c00bc01704be09947cc4017800e3d6c7d5400b800e00140058013002e14840a680191f5a07540dc8221115a001c00284190db21b347d880d11f6a3edc5a680c11eca12549f4847d1f5e113c1574019800a005c0a68521001600cc0ea81b9044200ac12d801908321b6436680d11f4602b45a680c1007a125405b402b800a06e400380451159005e0058005002e00ac019841900763e647e58045037204ac7e4803f0bba07243ed9157078606b422880ef1e6501160028f9908321aa436c86cd01a23f3c7e88633008a112c9f481ac808b0014127824b007e3dec7e481cd27d204ac11080c080770014015800b002e106412d8f9f0076003c36c86cd01a208447d18fa50c6601149f48f9d0baa113c4d1886d10a217f423c847d1ec607bc0974045815a030408d8f6300be025c0ab871b00ee043201ecfa51f3e4fa469e8f9d1ec6124c227847d055d00ee35a86bb1f4a37e47d14033802647447cd402b8016006600388ac802f002c00388ad000e001400b84191f61005e00280071f56005c36c8df9001e1ad47db4017800a002c00980071f5a3e546f48de71f5608cc06882111f6a02b435d800f0d9a3edc3198017041e01bc3018e6d035e3eba00bcde91bce07340e28f790c06) (q (ReplayFast.packedGroup 2 0x340b483bf109e001410e80910012020c10382db05760a6c8b0874708fe056a002c0030e1a001406c8059001e130400a81de8027004c001870d09e2001406c800f041a187c80590010fe60442009c003006a0044000830903ca078400680090471004600080030e1a1504003800b016201240d0802d0586) (ReplayFast.packedGroup 1 0x10026000a000c0e30001000e008800100061c342a08007001602c4271811f045e16340f290a12976383c42a885710b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38926 : (runProg 6 (evenMask 217) (s38926,get4 s38926 0) p38926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h30 h60 h62 h64 h78 h84 h87 h95 h112 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R (R Z7391 u16 16) u64 64),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z4540 u29 29),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1849,(R (R Z5460 u22 22) u29 29),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6276 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3828,Z7837,(R u20 Z160 20)⟩,⟨(R u20 Z1009 20),(R Z4801 u22 22),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2012,(R (R Z5643 u26 26) u112 112),Z2012,Z2012⟩,⟨Z2801,Z6544,Z2801,Z2801⟩⟩,⟨⟨(R u87 Z340 87),(R Z4077 u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1281,(R Z4958 u22 22),Z1281,Z1281⟩,⟨Z2202,(R Z5754 u32 32),Z2202,Z2202⟩,⟨(R u113 Z2937 113),Z6824,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z501,(R Z4423 u26 26),Z501,Z501⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5239 u26 26),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6024,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),(R Z7183 u16 16),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7449,(R u65 Z28 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4576 u32 32),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1880,(R Z5487 u22 22),Z1880,Z1880⟩,⟨(R u20 Z2647 20),Z6340,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,(R Z4834 u26 26),Z1124,Z1124⟩,⟨Z2053,(R Z5668 u32 32),Z2053,Z2053⟩,⟨(R u87 Z2831 87),Z6637,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z369,(R Z4196 u22 22),Z369,Z369⟩,⟨Z1337,(R Z4991 u29 29),Z1337,Z1337⟩,⟨(R u107 Z2228 107),(R Z5778 u32 32),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6874,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4448 u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1670,(R Z5259 u29 29),Z1670,Z1670⟩,⟨(R u49 Z2492 49),(R Z6106 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3372,(R Z7302 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R Z7644 u95 95),(R u65 Z62 65)⟩,⟨Z929,(R Z4674 u112 112),Z929,Z929⟩,⟨(R u109 Z1924 109),(R (R Z5593 u26 26) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z6400 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z258 14),(R Z3997 u26 26),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1178 87),(R Z4859 u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2069,(R Z5698 u112 112),Z2069,Z2069⟩,⟨(R Z2864 u64 64),Z6719,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z394,Z4224,Z394,Z394⟩,⟨Z1362,(R Z5014 u32 32),Z1362,Z1362⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5823 u112 112),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6931 u16 16) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4475 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R Z5293 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6186,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,(R Z7326 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7682,(R u65 Z116 65)⟩,⟨(R u20 Z993 20),Z4743,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1976,(R (R Z5613 u26 26) u32 32),Z1976,Z1976⟩,⟨Z2772,Z6456,Z2772,Z2772⟩⟩,⟨⟨Z300,(R Z4032 u112 112),Z300,Z300⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z4893,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R Z2101 u112 112),(R Z5725 u29 29),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2881,(R (R Z6778 u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4327 u22 22) u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u95 95),(R Z5047 u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2311 45),(R Z5968 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z617,(R (R Z4514 u29 29) u32 32),Z617,Z617⟩,⟨(R u43 Z1789 43),(R (R Z5442 u22 22) u26 26),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6230 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,(R Z7358 u16 16),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7396 u16 16) u64 64),(R u1 Z8 1)⟩,⟨Z755,(R Z4553 u32 32),Z755,Z755⟩,⟨Z1859,(R (R Z5466 u22 22) u32 32),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6296,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z174,Z3833,Z7843,Z174⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4807 u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2020,(R Z5654 u29 29),Z2020,Z2020⟩,⟨Z2815,Z6552,Z2815,Z2815⟩⟩,⟨⟨(R u87 Z345 87),(R Z4081 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1287,(R Z4962 u22 22),Z1287,Z1287⟩,⟨Z2206,(R Z5760 u32 32),Z2206,Z2206⟩,⟨(R u62 Z2952 62),Z6843,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4427 u26 26) u29 29),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5243 u26 26),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3318,Z7233,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1884,(R Z5493 u22 22),Z1884,Z1884⟩,⟨(R (R Z2676 u84 84) u124 124),Z6350,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z4843,Z1131,Z1131⟩,⟨Z2057,Z5679,Z2057,Z2057⟩,⟨Z2840,Z6674,Z2840,Z2840⟩⟩,⟨⟨(R Z377 u16 16),(R Z4204 u26 26),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1347,Z4998,Z1347,Z1347⟩,⟨(R u107 Z2233 107),Z5789,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R Z6885 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4453 u26 26),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z5263 u29 29) u112 112),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R (R Z7306 u16 16) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7650,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4680,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1939,(R (R Z5599 u26 26) u29 29),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6412,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,Z4001,Z276,Z276⟩,⟨(R u87 Z1186 87),(R (R Z4863 u32 32) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2081,(R (R Z5709 u29 29) u32 32),Z2081,Z2081⟩,⟨Z2868,Z6742,Z2868,Z2868⟩⟩,⟨⟨Z399,(R Z4236 u112 112),Z399,Z399⟩,⟨Z1383,(R Z5020 u32 32),Z1383,Z1383⟩,⟨(R u43 Z2249 43),(R Z5838 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z6969,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z603,Z4488,Z603,Z603⟩,⟨Z1768,(R Z5303 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6196,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z7336 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7754,(R u65 Z126 65)⟩,⟨(R u20 Z997 20),Z4747,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1988,(R Z5621 u26 26),Z1988,Z1988⟩,⟨(R Z2781 u126 126),Z6470,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z309,Z4055,Z309,Z309⟩,⟨(R u87 Z1235 87),(R Z4924 u26 26),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5731 u29 29),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2887,Z6787,Z2887,Z2887⟩⟩,⟨⟨Z459,(R (R Z4331 u22 22) u32 32),Z459,Z459⟩,⟨Z1413,(R Z5210 u22 22),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z5976,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z7058 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4521 u29 29),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1815 107),(R Z5446 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6240 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3510,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,Z7406,(R u65 Z20 65)⟩,⟨(R Z775 u95 95),(R Z4560 u32 32),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1866,(R (R Z5472 u22 22) u32 32),Z1866,Z1866⟩,⟨Z2628,Z6312,Z2628,Z2628⟩⟩,⟨⟨Z185,Z3858,(R Z7851 u64 64),Z185⟩,⟨(R u87 Z1071 87),(R Z4826 u26 26),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2044,(R (R Z5658 u29 29) u112 112),Z2044,Z2044⟩,⟨(R u87 Z2820 87),Z6560,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z354,Z4092,Z354,Z354⟩,⟨Z1299,(R (R Z4981 u26 26) u32 32),Z1299,Z1299⟩,⟨(R u43 Z2216 43),(R Z5764 u32 32),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2992,(R Z6857 u95 95),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4431 u26 26) u32 32),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1517 u94 94),Z5249,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6052,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3323,(R Z7289 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7507,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4624,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1888,(R (R Z5499 u22 22) u112 112),Z1888,Z1888⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6372 u95 95),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3926,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R (R Z4849 u29 29) u32 32),Z1140,Z1140⟩,⟨Z2061,Z5686,Z2061,Z2061⟩,⟨Z2846,Z6684,Z2846,Z2846⟩⟩,⟨⟨Z381,Z4208,Z381,Z381⟩,⟨(R Z1354 u94 94),(R Z5004 u29 29),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2237 107),Z5798,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),(R Z6918 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,(R Z4466 u26 26),Z559,Z559⟩,⟨Z1678,(R Z5269 u32 32),Z1678,Z1678⟩,⟨(R u113 Z2509 113),(R Z6168 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3405,(R Z7314 u16 16),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7673,(R u65 Z70 65)⟩,⟨(R u87 Z979 87),(R Z4696 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,(R (R (R Z5603 u26 26) u29 29) u112 112),Z1956,Z1956⟩,⟨(R u62 Z2742 62),Z6434,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z286,(R Z4006 u29 29),Z286,Z286⟩,⟨(R (R u87 Z1195 87) u95 95),Z4869,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2088,(R (R Z5713 u29 29) u32 32),Z2088,Z2088⟩,⟨Z2873,(R Z6765 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z403,Z4252,Z403,Z403⟩,⟨Z1389,(R Z5031 u112 112),Z1389,Z1389⟩,⟨(R u107 Z2270 107),(R Z5846 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z6987,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z608,Z4492,Z608,Z608⟩,⟨Z1772,(R (R (R Z5432 u22 22) u26 26) u29 29),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6210,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R Z7340 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z7761,Z139⟩,⟨(R u20 Z1001 20),Z4772,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1992,(R Z5631 u26 26),Z1992,Z1992⟩,⟨(R Z2785 u126 126),Z6482,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4064 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1242,Z4931,Z1242,Z1242⟩,⟨Z2155,(R Z5737 u29 29),Z2155,Z2155⟩,⟨Z2891,Z6796,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z472 14),(R Z4344 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5215 u22 22),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2320 109),Z5992,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z7135,Z3242,Z3242⟩⟩,⟨⟨(R u109 Z664 109),(R Z4529 u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1828 107),(R Z5450 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6248 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3522,(R Z7383 u16 16),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7432,(R u65 Z24 65)⟩,⟨Z811,(R Z4568 u32 32),Z811,Z811⟩,⟨Z1875,(R Z5477 u22 22),Z1875,Z1875⟩,⟨(R u60 Z2639 60),Z6328,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3862,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1082 87),(R Z4830 u26 26),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R Z5664 u32 32),Z2049,Z2049⟩,⟨Z2827,(R Z6604 u95 95),Z2827,Z2827⟩⟩,⟨⟨Z360,(R Z4104 u112 112),Z360,Z360⟩,⟨Z1305,(R Z4985 u26 26),Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R Z5770 u32 32),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2996 u124 124),Z6870,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4442 u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z5253 u112 112),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6088,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3328,(R Z7295 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R Z7560 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4652,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u45 Z1898 45),(R (R Z5588 u26 26) u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),Z6388,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,Z3981,Z244,Z244⟩,⟨(R Z1145 u94 94),(R Z4853 u29 29),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2065,Z5692,Z2065,Z2065⟩,⟨Z2853,(R Z6708 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z387,(R Z4212 u29 29),Z387,Z387⟩,⟨(R Z1358 u94 94),(R Z5008 u29 29),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2241 107),(R Z5807 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6926 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4471 u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5276 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6176,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R Z7318 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7678,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z4738 u26 26),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1967 u46 46),(R (R Z5609 u26 26) u32 32),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R Z2757 u22 22),(R Z6448 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4011 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1199 87) u95 95),Z4879,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R Z2097 u112 112),(R Z5719 u29 29),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2877,(R Z6774 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z414 1),(R Z4321 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5038,Z1400,Z1400⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R Z7021 u64 64),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z613,Z4509,Z613,Z613⟩,⟨Z1780,(R (R Z5436 u22 22) u26 26),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6220,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,(R (R Z7352 u16 16) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3821,Z7833,(R u20 Z155 20)⟩,⟨(R u20 Z1005 20),Z4778,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1996,(R Z5637 u26 26),Z1996,Z1996⟩,⟨Z2790,Z6494,Z2790,Z2790⟩⟩,⟨⟨Z333,(R Z4072 u26 26),Z333,Z333⟩,⟨Z1254,(R Z4954 u22 22),Z1254,Z1254⟩,⟨(R Z2178 u46 46),(R (R Z5743 u29 29) u112 112),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2916,Z6808,Z2916,Z2916⟩⟩,⟨⟨Z489,(R Z4355 u22 22),Z489,Z489⟩,⟨Z1451,(R Z5235 u26 26),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3262 u95 95),(R Z7174 u16 16),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z4534 u29 29) u112 112),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1840,(R (R Z5456 u22 22) u29 29),Z1840,Z1840⟩,⟨(R u49 Z2578 49),(R (R Z6264 u16 16) u95 95),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R (R Z7387 u16 16) u64 64),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R Z7392 u16 16),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),(R Z4549 u29 29),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1850,(R (R Z5463 u22 22) u29 29),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6286 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3829,Z7838,(R u20 Z161 20)⟩,⟨(R u20 Z1014 20),(R (R Z4802 u22 22) u29 29),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z2015,(R (R Z5646 u26 26) u112 112),Z2015,Z2015⟩,⟨Z2804,Z6545,Z2804,Z2804⟩⟩,⟨⟨(R u87 Z342 87),(R Z4078 u29 29),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1283,(R Z4959 u22 22),Z1283,Z1283⟩,⟨Z2203,(R Z5755 u32 32),Z2203,Z2203⟩,⟨Z2942,(R Z6828 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z505,(R Z4424 u26 26),Z505,Z505⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5240 u26 26),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),(R Z6028 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7186 u16 16),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7451,(R u65 Z29 65)⟩,⟨(R Z828 u112 112),(R Z4586 u32 32),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1881,(R Z5488 u22 22),Z1881,Z1881⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6344,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1125,(R Z4837 u26 26),Z1125,Z1125⟩,⟨Z2054,(R Z5671 u32 32),Z2054,Z2054⟩,⟨(R u87 Z2832 87),Z6658,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z372,(R Z4201 u26 26),Z372,Z372⟩,⟨Z1341,(R Z4992 u32 32),Z1341,Z1341⟩,⟨(R u107 Z2229 107),(R (R Z5779 u32 32) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6875,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4450 u26 26) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1671,(R Z5260 u29 29),Z1671,Z1671⟩,⟨(R u49 Z2495 49),(R Z6108 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z7303 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7646,(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R Z4676 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1925 109),(R Z5594 u26 26),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6402,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z3998 u26 26),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1180 87),(R Z4860 u32 32),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2076,(R Z5701 u112 112),Z2076,Z2076⟩,⟨(R Z2865 u64 64),Z6725,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z396,Z4230,Z396,Z396⟩,⟨Z1365,(R Z5015 u32 32),Z1365,Z1365⟩,⟨(R u43 Z2246 43),Z5824,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6941,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z597,(R Z4476 u32 32),Z597,Z597⟩,⟨Z1754,(R Z5298 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6188,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,(R (R Z7331 u16 16) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7686 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z994 20),Z4744,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1979,(R (R Z5616 u26 26) u32 32),Z1979,Z1979⟩,⟨Z2773,(R Z6464 u95 95),Z2773,Z2773⟩⟩,⟨⟨Z302,Z4036,Z302,Z302⟩,⟨(R u87 Z1229 87),(R Z4897 u112 112),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5726 u29 29),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2883,Z6779,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4328 u22 22) u29 29),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5050 u112 112),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u46 46),Z5970,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3224,(R Z7053 u16 16),Z3224,Z3224⟩⟩,⟨⟨Z618,(R (R Z4515 u29 29) u32 32),Z618,Z618⟩,⟨(R u43 Z1792 43),(R (R Z5443 u22 22) u29 29),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R Z6234 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,(R Z7359 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7397 u16 16) u64 64),(R u1 Z9 1)⟩,⟨Z772,(R Z4554 u32 32),Z772,Z772⟩,⟨Z1861,(R (R Z5467 u22 22) u32 32),Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6298,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z3835,(R Z7845 u64 64),Z176⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4808 u22 22) u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2021,(R Z5655 u29 29),Z2021,Z2021⟩,⟨(R u87 Z2817 87),Z6554,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4082 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1292,(R Z4965 u22 22),Z1292,Z1292⟩,⟨(R u43 Z2212 43),(R Z5761 u32 32),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6844,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4428 u26 26) u29 29),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5246 u26 26),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6044,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3319,(R Z7237 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R Z7488 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1885,(R (R Z5494 u22 22) u112 112),Z1885,Z1885⟩,⟨(R Z2677 u84 84),Z6356,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,(R Z4844 u112 112),Z1133,Z1133⟩,⟨Z2058,Z5681,Z2058,Z2058⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨(R Z378 u16 16),Z4205,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,Z5001,Z1348,Z1348⟩,⟨(R u107 Z2234 107),(R Z5791 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z6905,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4455 u26 26),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5264 u29 29),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7308 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R Z7651 u64 64),(R u65 Z67 65)⟩,⟨Z934,Z4689,Z934,Z934⟩,⟨Z1943,(R (R Z5600 u26 26) u29 29),Z1943,Z1943⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨Z277,Z4003,Z277,Z277⟩,⟨(R u87 Z1187 87),(R Z4864 u32 32),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2082,(R (R Z5710 u29 29) u32 32),Z2082,Z2082⟩,⟨Z2870,(R Z6748 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z400,Z4237,Z400,Z400⟩,⟨Z1384,(R Z5024 u112 112),Z1384,Z1384⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5839,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z6972,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z604,Z4489,Z604,Z604⟩,⟨Z1769,(R Z5306 u112 112),Z1769,Z1769⟩,⟨Z2522,(R Z6202 u95 95),Z2522,Z2522⟩,⟨Z3463,(R Z7337 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7755,(R u65 Z127 65)⟩,⟨(R u20 Z998 20),Z4750,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1989,(R Z5624 u26 26),Z1989,Z1989⟩,⟨(R Z2782 u126 126),Z6472,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,⟨(R u87 Z1236 87),Z4925,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5732 u29 29),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2888,Z6788,Z2888,Z2888⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4332 u22 22) u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u20 Z1421 20),(R (R Z5211 u22 22) u29 29),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R Z7062 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4523 u29 29),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1818 107),(R Z5447 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6242 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,(R Z7377 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3612,(R Z7410 u64 64),(R u65 Z21 65)⟩,⟨(R Z776 u95 95),(R Z4564 u32 32),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1869,(R Z5474 u22 22),Z1869,Z1869⟩,⟨(R u60 Z2633 60),(R Z6320 u95 95),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3859,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1072 87),(R (R Z4827 u26 26) u29 29),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2046,(R Z5659 u29 29),Z2046,Z2046⟩,⟨Z2821,Z6564,Z2821,Z2821⟩⟩,⟨⟨Z356,Z4096,Z356,Z356⟩,⟨Z1301,(R Z4982 u26 26),Z1301,Z1301⟩,⟨(R u43 Z2219 43),(R Z5767 u32 32),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6863,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4432 u26 26) u32 32),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1518 u95 95),Z5250,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6056,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3324,(R Z7292 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7511 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1889,(R (R Z5502 u22 22) u112 112),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3930 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),(R Z4850 u29 29),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2062,Z5687,Z2062,Z2062⟩,⟨Z2847,(R Z6685 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z383,(R Z4209 u29 29),Z383,Z383⟩,⟨(R Z1355 u94 94),(R Z5005 u29 29),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2238 107),Z5801,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3047 u124 124),(R Z6920 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,(R Z4468 u26 26),Z565,Z565⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5271 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6170 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,(R Z7315 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7674,(R u65 Z71 65)⟩,⟨(R u87 Z980 87),(R Z4708 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1962,(R (R Z5604 u26 26) u29 29),Z1962,Z1962⟩,⟨(R u62 Z2745 62),Z6438,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z289,(R Z4007 u29 29),Z289,Z289⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z4871 u112 112),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2091,(R (R Z5716 u29 29) u32 32),Z2091,Z2091⟩,⟨Z2874,(R Z6767 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z404,(R (R Z4317 u22 22) u26 26),Z404,Z404⟩,⟨Z1390,Z5032,Z1390,Z1390⟩,⟨(R u107 Z2272 107),(R Z5853 u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z6996,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z610,(R Z4496 u112 112),Z610,Z610⟩,⟨Z1774,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6214,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7341 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7762 u64 64),Z141⟩,⟨(R u20 Z1002 20),(R Z4773 u29 29),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1993,(R Z5632 u26 26),Z1993,Z1993⟩,⟨(R Z2786 u126 126),Z6488,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z330,(R Z4069 u26 26),Z330,Z330⟩,⟨Z1243,Z4933,Z1243,Z1243⟩,⟨Z2175,(R (R Z5738 u29 29) u112 112),Z2175,Z2175⟩,⟨Z2892,Z6800,Z2892,Z2892⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4350 u22 22) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1440,(R Z5216 u22 22),Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z6000 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7161,Z3258,Z3258⟩⟩,⟨⟨(R Z665 u78 78),(R Z4530 u29 29),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1833,(R Z5453 u22 22),Z1833,Z1833⟩,⟨Z2574,(R Z6253 u16 16),Z2574,Z2574⟩,⟨Z3524,(R Z7384 u16 16),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7433 u64 64),(R u65 Z25 65)⟩,⟨Z820,(R (R Z4570 u32 32) u112 112),Z820,Z820⟩,⟨Z1876,(R Z5480 u22 22),Z1876,Z1876⟩,⟨(R u60 (R u20 Z2643 20) 60),Z6330,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1083 87),(R Z4831 u26 26),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R Z5665 u32 32),Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R Z6612 u95 95),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z363,Z4106,Z363,Z363⟩,⟨Z1306,(R (R Z4986 u26 26) u112 112),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R Z5773 u32 32),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6871,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4444 u26 26),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1596 u23 23) u29 29) u32 32),Z5254,(R (R (R Z1596 u23 23) u29 29) u32 32),(R (R (R Z1596 u23 23) u29 29) u32 32)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6096,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3337,(R Z7297 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7568,(R u1 Z43 1)⟩,⟨Z926,(R Z4656 u112 112),Z926,Z926⟩,⟨(R u45 Z1899 45),(R Z5589 u26 26),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),Z6390,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3983,Z247,Z247⟩,⟨(R Z1147 u94 94),(R (R Z4854 u29 29) u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2066,(R Z5693 u112 112),Z2066,Z2066⟩,⟨Z2856,(R Z6712 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z390,(R Z4214 u32 32),Z390,Z390⟩,⟨(R Z1359 u94 94),(R Z5011 u29 29),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2242,(R Z5818 u112 112),Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6927 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4472 u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5279,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3436,(R (R Z7319 u16 16) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7679,(R u1 Z92 1)⟩,⟨(R u20 Z990 20),Z4739,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1968 u46 46),(R (R Z5610 u26 26) u32 32),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2763,Z6450,Z2763,Z2763⟩⟩,⟨⟨(R Z297 u78 78),(R Z4012 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1200 87) u95 95),Z4885,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2098,(R (R Z5720 u29 29) u112 112),Z2098,Z2098⟩,⟨Z2878,(R Z6775 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z429,(R Z4323 u22 22),Z429,Z429⟩,⟨Z1401,(R Z5042 u112 112),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z5960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u30 Z3167 30) 62),Z7025,(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨Z614,Z4511,Z614,Z614⟩,⟨Z1781,(R (R Z5437 u22 22) u26 26),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6222,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,(R Z7355 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z156,Z3823,Z7834,Z156⟩,⟨(R u20 Z1006 20),Z4780,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2002,(R (R Z5638 u26 26) u112 112),Z2002,Z2002⟩,⟨Z2792,Z6518,Z2792,Z2792⟩⟩,⟨⟨(R u87 Z334 87),Z4073,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4955 u22 22) u29 29),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2196,(R (R Z5746 u29 29) u112 112),Z2196,Z2196⟩,⟨(R u113 Z2924 113),Z6812,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,(R Z4356 u22 22),Z495,Z495⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5236 u26 26) u29 29),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3263 u95 95),(R Z7176 u16 16),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z4536 u29 29) u112 112),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1841,(R (R Z5457 u22 22) u29 29),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R Z6265 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,(R Z7388 u16 16),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R Z7393 u16 16),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),(R Z4551 u29 29),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R (R Z5464 u22 22) u32 32),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,Z3830,(R Z7839 u64 64),Z163⟩,⟨Z1042,(R (R Z4803 u22 22) u32 32),Z1042,Z1042⟩,⟨Z2017,(R Z5649 u26 26),Z2017,Z2017⟩,⟨(R Z2809 u23 23),Z6548,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4079 u29 29),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1284,(R Z4960 u22 22),Z1284,Z1284⟩,⟨Z2204,(R (R Z5756 u32 32) u112 112),Z2204,Z2204⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4425 u26 26) u29 29),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1509,(R Z5241 u26 26),Z1509,Z1509⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6032,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨(R (R Z3315 u112 112) u124 124),(R (R Z7187 u16 16) u64 64),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7452 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4588 u32 32),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1882,(R (R Z5489 u22 22) u112 112),Z1882,Z1882⟩,⟨Z2666,(R Z6346 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,(R Z4838 u29 29),Z1127,Z1127⟩,⟨Z2055,Z5674,Z2055,Z2055⟩,⟨(R u87 Z2833 87),Z6662,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4202 u26 26),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1342,Z4996,Z1342,Z1342⟩,⟨(R u107 Z2230 107),(R (R Z5782 u32 32) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6876,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4451 u26 26) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z5261 u29 29),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u49 Z2496 49),Z6112,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,(R Z7304 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7647,(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4677,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1930 109),(R Z5597 u26 26),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6404,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z265 14),(R Z3999 u26 26),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u87 Z1181 87),(R Z4861 u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2078,Z5704,Z2078,Z2078⟩,⟨(R Z2866 u64 64),Z6726,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z397,Z4232,Z397,Z397⟩,⟨Z1366,(R (R Z5016 u32 32) u112 112),Z1366,Z1366⟩,⟨(R u43 Z2247 43),Z5827,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,Z6947,Z3105,Z3105⟩⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨Z1755,Z5299,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6190,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,(R Z7332 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7687 u64 64),(R u65 Z118 65)⟩,⟨(R u20 Z995 20),Z4745,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1985,(R Z5619 u26 26),Z1985,Z1985⟩,⟨Z2776,Z6466,Z2776,Z2776⟩⟩,⟨⟨Z304,Z4048,Z304,Z304⟩,⟨(R u87 Z1230 87),Z4900,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5727 u29 29) u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2884,Z6781,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4329 u22 22) u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1411 u95 95),Z5053,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2313 109),Z5972,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z7054 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4516 u29 29) u32 32),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u43 Z1801 43),(R (R Z5444 u22 22) u32 32),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),(R Z6236 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,(R Z7360 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7399,(R u1 Z18 1)⟩,⟨(R Z773 u95 95),(R Z4555 u32 32),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1862,(R (R (R Z5468 u22 22) u32 32) u112 112),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6304,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z3837,(R Z7847 u64 64),Z178⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4809 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2038,(R Z5656 u29 29),Z2038,Z2038⟩,⟨Z2818,Z6556,Z2818,Z2818⟩⟩,⟨⟨Z348,(R Z4083 u32 32),Z348,Z348⟩,⟨Z1293,(R Z4979 u26 26),Z1293,Z1293⟩,⟨(R u43 Z2213 43),(R Z5762 u32 32),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6846,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4429 u26 26) u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5247 u29 29),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6048,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,(R Z7277 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z7499,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1886,(R Z5495 u22 22),Z1886,Z1886⟩,⟨(R (R Z2678 u84 84) u124 124),Z6358,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,Z4845,Z1134,Z1134⟩,⟨Z2059,(R Z5682 u112 112),Z2059,Z2059⟩,⟨Z2843,Z6680,Z2843,Z2843⟩⟩,⟨⟨(R Z379 u16 16),Z4206,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1349,(R (R Z5002 u29 29) u32 32),Z1349,Z1349⟩,⟨(R u107 Z2235 107),Z5792,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),(R Z6916 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4456 u26 26),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1676 u95 95),(R Z5267 u29 29),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2507 113),Z6132,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R Z7310 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R Z7662 u95 95),(R u65 Z68 65)⟩,⟨Z936,Z4691,Z936,Z936⟩,⟨Z1949,(R (R Z5601 u26 26) u29 29),Z1949,Z1949⟩,⟨Z2734,Z6426,Z2734,Z2734⟩⟩,⟨⟨Z283,Z4004,Z283,Z283⟩,⟨(R u87 Z1190 87),(R Z4867 u32 32),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2085,(R (R Z5711 u29 29) u32 32),Z2085,Z2085⟩,⟨Z2871,Z6758,Z2871,Z2871⟩⟩,⟨⟨Z401,Z4239,Z401,Z401⟩,⟨Z1385,Z5025,Z1385,Z1385⟩,⟨(R u43 Z2251 43),Z5842,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z6977,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z605,Z4490,Z605,Z605⟩,⟨Z1770,Z5309,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R Z6204 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,(R Z7338 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R Z7758 u64 64),(R u65 Z128 65)⟩,⟨(R u20 Z999 20),(R Z4769 u22 22),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1990,(R Z5626 u26 26),Z1990,Z1990⟩,⟨Z2783,Z6476,Z2783,Z2783⟩⟩,⟨⟨Z318,(R Z4061 u22 22),Z318,Z318⟩,⟨(R u87 Z1237 87),(R Z4926 u29 29),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5733 u29 29) u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R Z6792 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u14 Z466 14),(R Z4336 u22 22),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5212 u22 22) u32 32),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2317 109),Z5984,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3238,(R Z7063 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u109 Z660 109),(R Z4524 u29 29),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1819 107),(R Z5448 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z6244 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3519,(R Z7378 u16 16),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7424,(R u65 Z22 65)⟩,⟨Z808,(R Z4565 u32 32),Z808,Z808⟩,⟨Z1870,(R Z5475 u22 22),Z1870,Z1870⟩,⟨(R u60 Z2636 60),Z6324,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨Z1076,(R (R Z4828 u26 26) u32 32),Z1076,Z1076⟩,⟨Z2047,(R Z5662 u29 29),Z2047,Z2047⟩,⟨(R u87 Z2822 87),(R Z6565 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z357,Z4098,Z357,Z357⟩,⟨Z1302,(R Z4983 u26 26),Z1302,Z1302⟩,⟨(R u43 Z2222 43),(R Z5768 u32 32),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6867,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4437 u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1591,Z5251,Z1591,Z1591⟩,⟨(R (R Z2456 u46 46) u64 64),Z6064,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3325,(R Z7293 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,Z7526,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,(R Z5505 u22 22),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6384,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3970,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z4851 u29 29),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2063,(R Z5688 u112 112),Z2063,Z2063⟩,⟨Z2850,(R Z6688 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z384,(R Z4210 u29 29),Z384,Z384⟩,⟨(R Z1356 u94 94),(R Z5006 u29 29),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2239 107),(R Z5802 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z3056 60),(R Z6922 u16 16),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z573,(R Z4469 u29 29),Z573,Z573⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5272 u32 32) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6172 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7316 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3758,Z7675,Z87⟩,⟨(R u87 Z981 87),Z4734,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1964 u46 46),(R (R Z5607 u26 26) u29 29),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u62 Z2748 62),Z6442,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z292,(R Z4008 u29 29),Z292,Z292⟩,⟨(R u87 Z1197 87),Z4872,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2094,(R Z5717 u29 29),Z2094,Z2094⟩,⟨Z2875,(R Z6769 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z405,(R (R Z4319 u22 22) u26 26),Z405,Z405⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨(R u107 Z2277 107),(R Z5856 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z6999,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z611,Z4498,Z611,Z611⟩,⟨Z1775,(R (R Z5434 u22 22) u26 26),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R (R Z7342 u16 16) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3817,(R Z7768 u64 64),(R u20 Z149 20)⟩,⟨(R u20 Z1003 20),(R Z4774 u32 32),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1994,(R (R Z5633 u26 26) u112 112),Z1994,Z1994⟩,⟨Z2787,(R Z6489 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4070 u26 26),Z331,Z331⟩,⟨Z1247,Z4936,Z1247,Z1247⟩,⟨(R Z2176 u46 46),(R Z5739 u29 29),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2893,Z6801,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4352 u22 22) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1442,(R (R Z5217 u22 22) u112 112),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3260 u95 95),(R Z7162 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4531 u29 29),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1837,(R (R (R Z5454 u22 22) u29 29) u32 32),Z1837,Z1837⟩,⟨Z2575,(R Z6254 u16 16),Z2575,Z2575⟩,⟨Z3525,(R Z7385 u16 16),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7447,(R u65 Z26 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z4571 u32 32) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1877,(R Z5482 u22 22),Z1877,Z1877⟩,⟨(R u60 Z2645 60),Z6332,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z193 u84 84),Z3866,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1093,(R Z4832 u26 26),Z1093,Z1093⟩,⟨Z2051,(R Z5666 u32 32),Z2051,Z2051⟩,⟨(R u87 Z2829 87),(R Z6624 u95 95),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z365,Z4108,Z365,Z365⟩,⟨Z1335,(R Z4987 u26 26),Z1335,Z1335⟩,⟨(R u107 Z2226 107),(R (R Z5774 u32 32) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z6872,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z531 43),(R Z4445 u26 26),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1668,Z5257,Z1668,Z1668⟩,⟨(R u49 Z2490 49),Z6102,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7300 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7595,(R u1 Z44 1)⟩,⟨Z927,Z4660,Z927,Z927⟩,⟨(R u45 Z1905 45),(R Z5591 u26 26),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),Z6392,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3984,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1175 87),(R Z4855 u29 29),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2067,Z5694,Z2067,Z2067⟩,⟨Z2859,(R Z6715 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z392,(R Z4216 u32 32),Z392,Z392⟩,⟨Z1360,(R Z5012 u32 32),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z5819,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6928 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4473 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,(R Z7320 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7680,(R u1 Z100 1)⟩,⟨(R u20 Z991 20),(R Z4740 u29 29),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1969 u46 46),(R (R Z5611 u26 26) u32 32),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2764,Z6452,Z2764,Z2764⟩⟩,⟨⟨(R Z298 u78 78),Z4016,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1201,(R Z4889 u112 112),Z1201,Z1201⟩,⟨(R Z2099 u112 112),(R Z5721 u29 29),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2879,(R Z6776 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z434 65),(R Z4324 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u95 95),Z5043,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2309 45),Z5962,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7026 u64 64),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z615,Z4512,Z615,Z615⟩,⟨Z1782,(R (R (R Z5438 u22 22) u26 26) u112 112),Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6226,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R Z7356 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3825,Z7835,(R u20 Z158 20)⟩,⟨(R u20 Z1007 20),Z4783,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2006,(R Z5639 u26 26),Z2006,Z2006⟩,⟨Z2793,Z6522,Z2793,Z2793⟩⟩,⟨⟨Z335,Z4075,Z335,Z335⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4956 u22 22) u32 32),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2199,(R Z5749 u29 29),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6819,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4421 u26 26),Z499,Z499⟩,⟨(R Z1462 u124 124),(R (R Z5237 u26 26) u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,(R Z7178 u16 16),Z3299,Z3299⟩⟩,⟨⟨Z724,(R Z4537 u29 29),Z724,Z724⟩,⟨Z1844,(R (R Z5458 u22 22) u29 29),Z1844,Z1844⟩,⟨(R u49 Z2588 49),(R Z6273 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3550,(R Z7389 u16 16),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3561,(R (R Z7394 u16 16) u64 64),(R u1 Z7 1)⟩,⟨Z752,(R Z4552 u29 29),Z752,Z752⟩,⟨Z1858,(R (R Z5465 u22 22) u32 32),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z172,Z3831,(R Z7841 u64 64),Z172⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4804 u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2018,(R (R Z5653 u29 29) u32 32),Z2018,Z2018⟩,⟨(R Z2810 u23 23),Z6549,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z344,(R Z4080 u29 29),Z344,Z344⟩,⟨Z1286,(R (R Z4961 u22 22) u112 112),Z1286,Z1286⟩,⟨Z2205,(R Z5757 u32 32),Z2205,Z2205⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6842,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4426 u26 26) u29 29),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1510,(R (R Z5242 u26 26) u112 112),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),Z7196,(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7474,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1883,(R Z5490 u22 22),Z1883,Z1883⟩,⟨(R Z2675 u124 124),(R Z6348 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1128,(R Z4839 u32 32),Z1128,Z1128⟩,⟨Z2056,Z5676,Z2056,Z2056⟩,⟨Z2834,(R Z6669 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z375 u16 16),(R Z4203 u26 26),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,(R Z4997 u112 112),Z1343,Z1343⟩,⟨(R u107 Z2232 107),(R Z5785 u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),(R Z6877 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4452 u26 26) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5262 u29 29),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2499 49),Z6116,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3378,(R Z7305 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7648,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4679,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1931 109),(R (R (R Z5598 u26 26) u29 29) u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6410,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4000 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1184 87),(R Z4862 u32 32),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2079,(R (R Z5708 u29 29) u32 32),Z2079,Z2079⟩,⟨Z2867,(R Z6732 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z398,(R Z4235 u112 112),Z398,Z398⟩,⟨Z1371,(R Z5017 u32 32),Z1371,Z1371⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5828 u112 112),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6954,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z602,Z4484,Z602,Z602⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6194,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,(R Z7333 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,Z7749,(R u65 Z125 65)⟩,⟨(R u20 Z996 20),(R Z4746 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1986,(R (R Z5620 u26 26) u112 112),Z1986,Z1986⟩,⟨Z2779,Z6468,Z2779,Z2779⟩⟩,⟨⟨Z305,Z4053,Z305,Z305⟩,⟨(R u87 Z1231 87),(R Z4922 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5728 u29 29),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2885,Z6783,Z2885,Z2885⟩⟩,⟨⟨Z455,(R (R Z4330 u22 22) u32 32),Z455,Z455⟩,⟨(R Z1412 u95 95),(R (R Z5209 u22 22) u26 26),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R Z7056 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4520 u29 29),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1807,(R Z5445 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z6238 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R (R Z7361 u16 16) u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,Z7401,(R u65 Z19 65)⟩,⟨(R Z774 u95 95),(R Z4556 u32 32),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1863,(R (R Z5469 u22 22) u32 32),Z1863,Z1863⟩,⟨Z2626,Z6308,Z2626,Z2626⟩⟩,⟨⟨Z182,Z3854,(R Z7848 u64 64),Z182⟩,⟨(R u87 Z1070 87),(R Z4812 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2043,(R Z5657 u29 29),Z2043,Z2043⟩,⟨Z2819,Z6558,Z2819,Z2819⟩⟩,⟨⟨Z353,(R Z4084 u32 32),Z353,Z353⟩,⟨Z1296,(R (R Z4980 u26 26) u29 29),Z1296,Z1296⟩,⟨(R u43 Z2214 43),(R (R Z5763 u32 32) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2982,(R Z6847 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z512,(R (R Z4430 u26 26) u32 32),Z512,Z512⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5248 u32 32),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6050,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R Z7282 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z7502,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1887,(R Z5498 u22 22),Z1887,Z1887⟩,⟨(R (R Z2679 u84 84) u124 124),Z6364,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z4848,Z1137,Z1137⟩,⟨Z2060,Z5683,Z2060,Z2060⟩,⟨Z2844,Z6682,Z2844,Z2844⟩⟩,⟨⟨Z380,Z4207,Z380,Z380⟩,⟨Z1353,(R Z5003 u29 29),Z1353,Z1353⟩,⟨(R u107 Z2236 107),(R Z5797 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),(R Z6917 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4465 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1677 u94 94),(R Z5268 u32 32),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3403,(R Z7313 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7672 u64 64),(R u65 Z69 65)⟩,⟨(R Z962 u23 23),Z4692,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1955,(R (R Z5602 u26 26) u29 29),Z1955,Z1955⟩,⟨(R u62 Z2736 62),Z6430,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z285,(R Z4005 u29 29),Z285,Z285⟩,⟨(R u87 Z1193 87),Z4868,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,(R (R (R Z5712 u29 29) u32 32) u112 112),Z2087,Z2087⟩,⟨Z2872,(R Z6764 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z402,Z4240,Z402,Z402⟩,⟨Z1388,Z5030,Z1388,Z1388⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5843 u112 112),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3145 109),(R Z6981 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z607,Z4491,Z607,Z607⟩,⟨Z1771,(R (R Z5431 u22 22) u26 26),Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6206,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7339 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,Z7759,(R u65 Z130 65)⟩,⟨(R u20 Z1000 20),(R Z4771 u26 26),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1991,(R (R Z5627 u26 26) u112 112),Z1991,Z1991⟩,⟨(R Z2784 u126 126),Z6480,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z328,(R Z4063 u22 22),Z328,Z328⟩,⟨Z1241,(R Z4927 u32 32),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5734 u29 29),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2890,Z6794,Z2890,Z2890⟩⟩,⟨⟨(R u14 Z470 14),(R Z4340 u22 22),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u60 Z1423 60),(R Z5213 u22 22),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),Z5990,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3239,(R (R Z7067 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u109 Z663 109),(R Z4528 u29 29),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1827 107),(R (R Z5449 u22 22) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z6246 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,(R (R Z7382 u16 16) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7429,(R u65 Z23 65)⟩,⟨Z809,(R Z4566 u32 32),Z809,Z809⟩,⟨Z1873,(R (R Z5476 u22 22) u112 112),Z1873,Z1873⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6325,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z4829 u26 26),Z1077,Z1077⟩,⟨Z2048,(R Z5663 u32 32),Z2048,Z2048⟩,⟨(R u87 Z2823 87),(R Z6568 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨Z1304,(R Z4984 u26 26),Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R (R Z5769 u32 32) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6869,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4438 u26 26),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z5252,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6084,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3327,(R Z7294 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7552,(R u1 Z41 1)⟩,⟨Z883,Z4648,Z883,Z883⟩,⟨(R u45 Z1892 45),(R (R Z5587 u26 26) u29 29),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),Z6386,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,(R Z4852 u29 29),Z1144,Z1144⟩,⟨Z2064,Z5689,Z2064,Z2064⟩,⟨Z2852,(R Z6700 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z386,(R Z4211 u29 29),Z386,Z386⟩,⟨Z1357,(R (R Z5007 u29 29) u112 112),Z1357,Z1357⟩,⟨(R u107 Z2240 107),Z5806,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3067 60),(R Z6925 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,(R Z4470 u29 29),Z579,Z579⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5273 u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z6174,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R Z7317 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7677 u64 64),Z88⟩,⟨Z982,(R Z4736 u22 22),Z982,Z982⟩,⟨(R Z1965 u46 46),(R (R Z5608 u26 26) u32 32),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u62 Z2751 62),(R Z6446 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4009 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1198 87) u95 95),Z4876,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R Z2096 u112 112),(R Z5718 u29 29),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2876,(R Z6773 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z406,(R (R Z4320 u22 22) u26 26),Z406,Z406⟩,⟨Z1395,(R Z5037 u112 112),Z1395,Z1395⟩,⟨(R (R Z2294 u112 112) u124 124),Z5859,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u62 Z3163 62),Z7016,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨Z612,Z4500,Z612,Z612⟩,⟨Z1779,(R (R Z5435 u22 22) u26 26),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6218,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7351 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z150,Z3818,(R (R Z7817 u64 64) u95 95),Z150⟩,⟨(R u20 Z1004 20),Z4777,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1995,(R Z5634 u26 26),Z1995,Z1995⟩,⟨Z2789,(R Z6492 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z332 87),(R Z4071 u26 26),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1253 u84 84),(R (R Z4953 u22 22) u26 26),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2177 u46 46),(R Z5742 u29 29),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u49 Z2902 49),(R Z6805 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,(R Z4353 u22 22),Z488,Z488⟩,⟨Z1445,(R Z5221 u22 22),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3261 u95 95),(R Z7173 u16 16),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z4532 u29 29),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1838,(R (R Z5455 u22 22) u29 29),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z6256 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R Z7386 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7448,(R u65 Z27 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R (R Z4572 u32 32) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1879,(R (R Z5483 u22 22) u112 112),Z1879,Z1879⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6336,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1122,(R (R Z4833 u26 26) u112 112),Z1122,Z1122⟩,⟨Z2052,(R (R Z5667 u32 32) u112 112),Z2052,Z2052⟩,⟨Z2830,(R (R Z6628 u64 64) u95 95),Z2830,Z2830⟩⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨Z1336,(R Z4990 u26 26),Z1336,Z1336⟩,⟨(R u107 Z2227 107),(R Z5775 u32 32),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z6873 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4447 u26 26),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1669,(R (R Z5258 u29 29) u32 32),Z1669,Z1669⟩,⟨(R u49 Z2491 49),Z6104,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,(R Z7301 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R Z7632 u64 64),(R u1 Z45 1)⟩,⟨Z928,Z4672,Z928,Z928⟩,⟨(R u109 Z1918 109),(R Z5592 u26 26),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z6396,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z256 14),(R Z3992 u22 22),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1177 87),(R Z4858 u29 29),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2068,Z5697,Z2068,Z2068⟩,⟨(R Z2861 u64 64),Z6717,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z393,Z4220,Z393,Z393⟩,⟨Z1361,(R Z5013 u32 32),Z1361,Z1361⟩,⟨(R u43 Z2244 43),Z5822,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u60 Z3076 60),(R Z6930 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4474 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,Z5286,Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3439,(R Z7322 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7681 u64 64),(R u65 Z115 65)⟩,⟨(R u20 Z992 20),Z4742,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1975,(R (R (R Z5612 u26 26) u32 32) u112 112),Z1975,Z1975⟩,⟨Z2770,Z6453,Z2770,Z2770⟩⟩,⟨⟨(R Z299 u78 78),Z4020,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1220 20),Z4890,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2100 u112 112),(R Z5724 u29 29),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2880,(R Z6777 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4325 u22 22) u29 29),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u95 95),Z5046,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2310 45),Z5964,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R Z7033 u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨Z616,(R (R Z4513 u29 29) u32 32),Z616,Z616⟩,⟨Z1784,(R (R Z5439 u22 22) u26 26),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6228,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,(R Z7357 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7836 u64 64),Z159⟩,⟨(R u20 Z1008 20),(R (R Z4800 u22 22) u26 26),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2008,(R Z5642 u26 26),Z2008,Z2008⟩,⟨Z2795,(R Z6540 u95 95),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z336 87),Z4076,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4957 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2201,(R Z5753 u32 32),Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z6823,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,(R Z4422 u26 26),Z500,Z500⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5238 u26 26),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2327 109),Z6020,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7182 u16 16),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4539 u29 29),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1847,(R (R (R Z5459 u22 22) u29 29) u112 112),Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6274 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3553,(R Z7390 u16 16),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38926 ok38926)
