import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s29912 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214359) (lf 3589) (lf 3589)) (node (lf 50160295) (lf 15420849438798) (lf 50160295) (lf 50160295)) (node (lf 15192072783) (lf 15348101308424) (lf 15192072783) (lf 15192072783)) (node (lf 8882779749193900) (lf 27938289676) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 71179) (lf 26213949470) (lf 71179) (lf 71179)) (node (lf 24878337687) (lf 8458838260885528) (lf 24878337687) (lf 24878337687)) (node (lf 126675) (lf 15348377609254) (lf 126675) (lf 126675)) (node (lf 16271074901) (lf 12116923801638) (lf 16271074901) (lf 16271074901))) (node (node (lf 55913093) (lf 17343522076702) (lf 55913093) (lf 55913093)) (node (lf 8740172337) (lf 13769710276672) (lf 8740172337) (lf 8740172337)) (node (lf 66435789) (lf 16246164740152) (lf 66435789) (lf 66435789)) (node (lf 129661) (lf 13493731358776) (lf 129661) (lf 129661))) (node (node (lf 98961) (lf 17349571573872) (lf 98961) (lf 98961)) (node (lf 31325523593) (lf 8458431312731200) (lf 31325523593) (lf 31325523593)) (node (lf 62770887) (lf 6907837511914504) (lf 62770887) (lf 62770887)) (node (lf 214297) (lf 17624184446032) (lf 214297) (lf 214297)))) (node (node (node (lf 6836920372497540) (lf 207203) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13080367549582) (lf 6766277536267288) (lf 13080367549582) (lf 13080367549582)) (node (lf 30253882057) (lf 29973563404) (lf 30253882057) (lf 30253882057)) (node (lf 15195757161) (lf 6203875992292366) (lf 15195757161) (lf 15195757161))) (node (node (lf 18558289187846) (lf 30102568995) (lf 18558289187846) (lf 18558289187846)) (node (lf 31748663) (lf 16515801341982) (lf 31748663) (lf 31748663)) (node (lf 25473561) (lf 15349183967274) (lf 25473561) (lf 25473561)) (node (lf 66450165) (lf 17623904999462) (lf 66450165) (lf 66450165))) (node (node (lf 48053911) (lf 15419383005238) (lf 48053911) (lf 48053911)) (node (lf 36419) (lf 16520099979340) (lf 36419) (lf 36419)) (node (lf 54887) (lf 32002333756) (lf 54887) (lf 54887)) (node (lf 100199486) (lf 8177092699136056) (lf 100199486) (lf 100199486))) (node (node (lf 60119717) (lf 13215383715870) (lf 60119717) (lf 60119717)) (node (lf 104011) (lf 7473269960645704) (lf 104011) (lf 104011)) (node (lf 33481411273) (lf 8175436989231112) (lf 33481411273) (lf 33481411273)) (lf 197931))) (node (node (node (lf 51718789) (lf 202101) (lf 51718789) (lf 51718789)) (node (lf 91699) (lf 17340433496088) (lf 91699) (lf 91699)) (node (lf 109267) (lf 15346492262414) (lf 109267) (lf 109267)) (node (lf 34557255401) (lf 7330463907602452) (lf 34557255401) (lf 34557255401))) (node (node (lf 38084233) (lf 13426107645976) (lf 38084233) (lf 38084233)) (node (lf 16546355) (lf 8738939655454750) (lf 16546355) (lf 16546355)) (node (lf 42523) (lf 15348380230704) (lf 42523) (lf 42523)) (node (lf 65400551) (lf 6697698719199280) (lf 65400551) (lf 65400551))) (node (node (lf 48575113) (lf 14183106911304) (lf 48575113) (lf 48575113)) (node (lf 30791799493) (lf 7472305472045110) (lf 30791799493) (lf 30791799493)) (node (lf 100003) (lf 16386432490600) (lf 100003) (lf 100003)) (node (lf 17694791418048) (lf 16383181627452) (lf 17694791418048) (lf 17694791418048))) (node (node (lf 14962185) (lf 32257417328) (lf 14962185) (lf 14962185)) (node (lf 10891856397) (lf 8458432923343948) (lf 10891856397) (lf 10891856397)) (node (lf 62248651) (lf 8177086256685064) (lf 62248651) (lf 62248651)) (lf 210235))) (node (node (node (lf 6977933276680327) (lf 221565) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 64309909) (lf 7191376222523416) (lf 64309909) (lf 64309909)) (node (lf 8600133718083732) (lf 14523474927652) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 9023792654438608) (lf 8597103459721252) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 7400970914441363) (lf 12528863702046) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33343) (lf 8458426749328414) (lf 33343) (lf 33343)) (node (lf 128667) (lf 34415140912) (lf 128667) (lf 128667)) (node (lf 34559355625) (lf 8388197859500080) (lf 34559355625) (lf 34559355625))) (node (node (lf 81439) (lf 14596229081166) (lf 81439) (lf 81439)) (node (lf 60657287) (lf 8882978900992054) (lf 60657287) (lf 60657287)) (node (lf 64346853) (lf 6483700898339848) (lf 64346853) (lf 64346853)) (node (lf 198925) (lf 8600955240108094) (lf 198925) (lf 198925))) (node (node (lf 61692587) (lf 17068237844544) (lf 61692587) (lf 61692587)) (node (lf 11759150178276422) (lf 8741145926484052) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 34020383467) (lf 34403273740) (lf 34020383467) (lf 34020383467)) (lf 204101)))) (node (node (node (node (lf 69253) (lf 221531) (lf 69253) (lf 69253)) (node (lf 62750385) (lf 15421654745172) (lf 62750385) (lf 62750385)) (node (lf 15192072777) (lf 15349175054344) (lf 15192072777) (lf 15192072777)) (node (lf 29679207) (lf 34409577484) (lf 29679207) (lf 29679207))) (node (node (lf 19682827) (lf 25812607040) (lf 19682827) (lf 19682827)) (node (lf 33201942183) (lf 8741137873420312) (lf 33201942183) (lf 33201942183)) (node (lf 114327) (lf 15349988228134) (lf 114327) (lf 114327)) (node (lf 13097123769017444) (lf 17615851905062) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 8139287) (lf 27425588812) (lf 8139287) (lf 8139287)) (node (lf 21998972989488) (lf 17068245184576) (lf 21998972989488) (lf 21998972989488)) (node (lf 114383) (lf 16797531170872) (lf 114383) (lf 114383)) (node (lf 26130208839740) (lf 34408003640) (lf 26130208839740) (lf 26130208839740))) (node (node (lf 15418974089360) (lf 12527383637016) (lf 15418974089360) (lf 15418974089360)) (node (lf 31329718981) (lf 8881056097806400) (lf 31329718981) (lf 31329718981)) (node (lf 8671741968485542) (lf 12112897269768) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 213279) (lf 17623922301032) (lf 213279) (lf 213279)))) (node (node (node (lf 9703941) (lf 203117) (lf 9703941) (lf 9703941)) (node (lf 16380783053966) (lf 7469964983286808) (lf 16380783053966) (lf 16380783053966)) (node (lf 30253882001) (lf 28366627852) (lf 30253882001) (lf 30253882001)) (node (lf 15195755057) (lf 8174888038719502) (lf 15195755057) (lf 15195755057))) (node (node (lf 27821153931) (lf 32250060867) (lf 27821153931) (lf 27821153931)) (node (lf 16257413657) (lf 7190140077239326) (lf 16257413657) (lf 16257413657)) (node (lf 59093717) (lf 15349989276714) (lf 59093717) (lf 59093717)) (node (lf 34021427925) (lf 17616121390122) (lf 34021427925) (lf 34021427925))) (node (node (lf 7656974857) (lf 13770118172736) (lf 7656974857) (lf 7656974857)) (node (lf 104131) (lf 15420856778830) (lf 104131) (lf 104131)) (node (lf 120549) (lf 67223100) (lf 120549) (lf 120549)) (node (lf 34560406241) (lf 13494536666172) (lf 34560406241) (lf 34560406241))) (node (node (lf 48057991) (lf 14589773260830) (lf 48057991) (lf 48057991)) (node (lf 5948486421909898250) (lf 7895894745720904) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 16524007557320) (lf 17616917786632) (lf 16524007557320) (lf 16524007557320)) (lf 198961))) (node (node (node (lf 3936775) (lf 211321) (lf 3936775) (lf 3936775)) (node (lf 63792787) (lf 7471614250740760) (lf 63792787) (lf 63792787)) (node (lf 109141) (lf 14524542906382) (lf 109141) (lf 109141)) (node (lf 34557255345) (lf 6485353923890212) (lf 34557255345) (lf 34557255345))) (node (node (lf 54862479) (lf 14590446446616) (lf 54862479) (lf 54862479)) (node (lf 16012827) (lf 7472852006637598) (lf 16012827) (lf 16012827)) (node (lf 113363) (lf 29976721456) (lf 113363) (lf 113363)) (node (lf 17075645566134) (lf 14317294483504) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 79387) (lf 16519569137736) (lf 79387) (lf 79387)) (node (lf 8036632798268098) (lf 8879680366084150) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576901) (lf 34421712492) (lf 27576901) (lf 27576901)) (node (lf 199555) (lf 34420609084) (lf 199555) (lf 199555))) (node (node (lf 12864009) (lf 13768360759350) (lf 12864009) (lf 12864009)) (node (lf 5984586550283113540) (lf 8740320219015244) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 17620139024392) (lf 62772907) (lf 62772907)) (lf 205117))) (node (node (node (lf 9293625257364484) (lf 215423) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32795871380) (lf 8458013627158552) (lf 32795871380) (lf 32795871380)) (node (lf 61011) (lf 29973575716) (lf 61011) (lf 61011)) (node (lf 9023792653377712) (lf 17616925126692) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 18969802318852) (lf 13770109259806) (lf 18969802318852) (lf 18969802318852)) (node (lf 16543263) (lf 8881051534403614) (lf 16543263) (lf 16543263)) (node (lf 25475661) (lf 15349991373874) (lf 25475661) (lf 25475661)) (node (lf 34559349465) (lf 8389847126954032) (lf 34559349465) (lf 34559349465))) (node (node (lf 19662099983374) (lf 17345008171086) (lf 19662099983374) (lf 19662099983374)) (node (lf 10890807817) (lf 7472856570040384) (lf 10890807817) (lf 10890807817)) (node (lf 64342693) (lf 6203737748031496) (lf 64342693) (lf 64342693)) (node (lf 206093) (lf 8177094309748804) (lf 206093) (lf 206093))) (node (node (lf 31856089771) (lf 14595410405448) (lf 31856089771) (lf 31856089771)) (node (lf 32132931215) (lf 8883532683341908) (lf 32132931215) (lf 32132931215)) (node (lf 34020383461) (lf 15966568210444) (lf 34020383461) (lf 34020383461)) (lf 214345)))) (node (node (node (node (lf 71303) (lf 215393) (lf 71303) (lf 71303)) (node (lf 62740135) (lf 16522776993888) (lf 62740135) (lf 62740135)) (node (lf 32401366733) (lf 14526151952392) (lf 32401366733) (lf 32401366733)) (node (lf 32409245391) (lf 34414305292) (lf 32409245391) (lf 32409245391))) (node (node (lf 35973764100) (lf 26881331267) (lf 35973764100) (lf 35973764100)) (node (lf 8668024526163094) (lf 8883524630278168) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8670640303869078) (lf 16795915839526) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34022484723) (lf 16240104994854) (lf 34022484723) (lf 34022484723))) (node (node (lf 14433815) (lf 28505364564) (lf 14433815) (lf 14433815)) (node (lf 67470015) (lf 14595417745480) (lf 67470015) (lf 67470015)) (node (lf 24202299093072) (lf 28371355708) (lf 24202299093072) (lf 24202299093072)) (node (lf 34560404205) (lf 8316593237949496) (lf 34560404205) (lf 34560404205))) (node (node (lf 26147) (lf 14176651090968) (lf 26147) (lf 26147)) (node (lf 31327621769) (lf 8742242753765440) (lf 31327621769) (lf 31327621769)) (node (lf 29676105) (lf 8174887233413128) (lf 29676105) (lf 29676105)) (node (lf 198949) (lf 17624997095532) (lf 198949) (lf 198949)))) (node (node (node (lf 18094597) (lf 197999) (lf 18094597) (lf 18094597)) (node (lf 50684589) (lf 8877339877325848) (lf 50684589) (lf 50684589)) (node (lf 32401363601) (lf 58488844) (lf 32401363601) (lf 32401363601)) (node (lf 15195218481) (lf 34396993550) (lf 15195218481) (lf 15195218481))) (node (node (lf 27824824975) (lf 33337188472) (lf 27824824975) (lf 27824824975)) (node (lf 65368759) (lf 8738252460682270) (lf 65368759) (lf 65368759)) (node (lf 59093705) (lf 15972893773866) (lf 59093705) (lf 59093705)) (node (lf 126583) (lf 7331841249937450) (lf 126583) (lf 126583))) (node (node (lf 9857679021583368) (lf 14594751899712) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 13578312261) (lf 17345807448148) (lf 13578312261) (lf 13578312261)) (node (lf 120551) (lf 14527778299972) (lf 120551) (lf 120551)) (node (lf 34560393921) (lf 34409577532) (lf 34560393921) (lf 34560393921))) (node (node (lf 15829951136902) (lf 17338552350750) (lf 15829951136902) (lf 15829951136902)) (node (lf 61710027) (lf 8459669337063496) (lf 61710027) (lf 61710027)) (node (lf 120427) (lf 16236078462984) (lf 120427) (lf 120427)) (lf 197939))) (node (node (node (lf 39654023) (lf 219513) (lf 39654023) (lf 39654023)) (node (lf 48588437) (lf 8878989144779800) (lf 48588437) (lf 48588437)) (node (lf 6128983214411523092) (lf 15972886433806) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32408720049) (lf 17614509198372) (lf 32408720049) (lf 32408720049))) (node (node (lf 28097979017) (lf 16514591809560) (lf 28097979017) (lf 28097979017)) (node (lf 21586252948506) (lf 8880226900676638) (lf 21586252948506) (lf 21586252948506)) (node (lf 114379) (lf 14527773057072) (lf 114379) (lf 114379)) (node (lf 13237654830239800) (lf 6909217270168624) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 81563) (lf 14595931543587) (lf 81563) (lf 81563)) (node (lf 8036632797480068) (lf 7473130105772086) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625445) (lf 34423815796) (lf 28625445) (lf 28625445)) (node (lf 204035) (lf 34422185020) (lf 204035) (lf 204035))) (node (node (lf 27544073) (lf 17066895667254) (lf 27544073) (lf 27544073)) (node (lf 15146256012484) (lf 8881882342146124) (lf 15146256012484) (lf 15146256012484)) (node (lf 16806894181) (lf 17623897135112) (lf 16806894181) (lf 16806894181)) (lf 213313))) (node (node (node (lf 27017941637) (lf 42803267) (lf 27017941637) (lf 27017941637)) (node (lf 8470160935) (lf 7895338547451928) (lf 8470160935) (lf 8470160935)) (node (lf 60951) (lf 15971281588260) (lf 60951) (lf 60951)) (node (lf 64875251) (lf 17617730436132) (lf 64875251) (lf 64875251))) (node (node (lf 28628560531) (lf 14594742986782) (lf 28628560531) (lf 28628560531)) (node (lf 50691767) (lf 8742238190362654) (lf 50691767) (lf 50691767)) (node (lf 32815693) (lf 28368205880) (lf 32815693) (lf 32815693)) (node (lf 9024343486091448) (lf 17624176057392) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 81553) (lf 17345813477460) (lf 81553) (lf 81553)) (node (lf 5911824443228325896) (lf 8880231464079424) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 8385168833792008) (lf 27577895) (lf 27577895)) (node (lf 203023) (lf 17623912863812) (lf 203023) (lf 203023))) (node (node (lf 16241464267940) (lf 17344189495368) (lf 16241464267940) (lf 16241464267940)) (node (lf 8389164252630158) (lf 8883536441438320) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408705709) (lf 24711819276) (lf 32408705709) (lf 32408705709)) (lf 210255)))) (node (node (node (node (lf 83595) (lf 221537) (lf 83595) (lf 83595)) (node (lf 50155151) (lf 17349558204528) (lf 50155151) (lf 50155151)) (node (lf 28105872017) (lf 15971274248200) (lf 28105872017) (lf 28105872017)) (node (lf 63299279) (lf 34422184972) (lf 63299279) (lf 63299279))) (node (node (lf 18427023725572) (lf 27686640707) (lf 18427023725572) (lf 18427023725572)) (node (lf 17068599) (lf 14041900161054) (lf 17068599) (lf 17068599)) (node (lf 31765077) (lf 15348110221354) (lf 31765077) (lf 31765077)) (node (lf 66448115) (lf 8598065800838182) (lf 66448115) (lf 66448115))) (node (node (lf 48050839) (lf 33337202808) (lf 48050839) (lf 48050839)) (node (lf 67470001) (lf 17344196835400) (lf 67470001) (lf 67470001)) (node (lf 67486417) (lf 31193878588) (lf 67486417) (lf 67486417)) (node (lf 17626208786652) (lf 7331843128985656) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 91811) (lf 17062869135384) (lf 91811) (lf 91811)) (node (lf 8177095005538440) (lf 7473132521691208) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407670473) (lf 12662653087752) (lf 32407670473) (lf 32407670473)) (lf 208165))) (node (node (node (lf 39129733) (lf 216433) (lf 39129733) (lf 39129733)) (node (lf 63267473) (lf 14179337542680) (lf 63267473) (lf 63267473)) (node (lf 8459670569717904) (lf 28374507532) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32409246441) (lf 8177087061991438) (lf 32409246441) (lf 32409246441))) (node (node (lf 41754247) (lf 10878087609368) (lf 41754247) (lf 41754247)) (node (lf 50688665) (lf 7261196016713758) (lf 50688665) (lf 50688665)) (node (lf 65385113) (lf 16795916888106) (lf 65385113) (lf 65385113)) (node (lf 61043) (lf 17623369175082) (lf 61043) (lf 61043))) (node (node (lf 48575127) (lf 17068653080640) (lf 48575127) (lf 48575127)) (node (lf 5840189336935760900) (lf 17074687635568) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124651) (lf 16246171031632) (lf 124651) (lf 124651)) (node (lf 34557248193) (lf 16381571008572) (lf 34557248193) (lf 34557248193))) (node (node (lf 27545125) (lf 27425579084) (lf 27545125) (lf 27545125)) (node (lf 14649955909) (lf 8882981316911176) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 8175849306094600) (lf 29152811) (lf 29152811)) (lf 210231))) (node (node (node (lf 43851399) (lf 211325) (lf 43851399) (lf 43851399)) (node (lf 64317077) (lf 7894513913724952) (lf 64317077) (lf 64317077)) (node (lf 8600134121530564) (lf 28358768660) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557252305) (lf 6908253586874404) (lf 34557252305) (lf 34557252305))) (node (node (lf 13380115) (lf 23126885918) (lf 13380115) (lf 13380115)) (node (lf 42445340733) (lf 8739764289181726) (lf 42445340733) (lf 42445340733)) (node (lf 128723) (lf 16247773255728) (lf 128723) (lf 128723)) (node (lf 33485089513) (lf 8317004481071152) (lf 33485089513) (lf 33485089513))) (node (node (lf 41760395) (lf 15420594372684) (lf 41760395) (lf 41760395)) (node (lf 60658375) (lf 8459666921144374) (lf 60658375) (lf 60658375)) (node (lf 62247653) (lf 13487288883208) (lf 62247653) (lf 62247653)) (node (lf 213919) (lf 17618542561342) (lf 213919) (lf 213919))) (node (node (lf 27554313) (lf 14182019800128) (lf 27554313) (lf 27554313)) (node (lf 16247379040964) (lf 8741145121177678) (lf 16247379040964) (lf 16247379040964)) (node (lf 12814822679300172) (lf 12114504722444) (lf 12814822679300172) (lf 12814822679300172)) (lf 222127))) (node (node (node (lf 13763258682500) (lf 20438877720) (lf 13763258682500) (lf 13763258682500)) (node (lf 24878343847) (lf 7895475986406424) (lf 24878343847) (lf 24878343847)) (node (lf 111303) (lf 14522670142502) (lf 111303) (lf 111303)) (node (lf 65922739) (lf 17620146364452) (lf 65922739) (lf 65922739))) (node (node (lf 55915157) (lf 16513910212126) (lf 55915157) (lf 55915157)) (node (lf 98881) (lf 14593001826358) (lf 98881) (lf 98881)) (node (lf 115421) (lf 15350798256184) (lf 115421) (lf 115421)) (node (lf 9024343214502072) (lf 34406430770) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 59063953) (lf 17347424090208) (lf 59063953) (lf 59063953)) (node (lf 31325523653) (lf 8739768852584512) (lf 31325523653) (lf 31325523653)) (node (lf 64869095) (lf 7329775102217224) (lf 64869095) (lf 64869095)) (node (lf 202005) (lf 8389851421921360) (lf 202005) (lf 202005))) (node (node (lf 46487207) (lf 16520092639308) (lf 46487207) (lf 46487207)) (node (lf 13040393805) (lf 15346490689544) (lf 13040393805) (lf 13040393805)) (node (lf 8882986311862476) (lf 16242520911884) (lf 8882986311862476) (lf 8882986311862476)) (lf 211285))))) (node (node (node (node (node (lf 5637) (lf 210267) (lf 5637) (lf 5637)) (node (lf 46485135) (lf 16520361074766) (lf 46485135) (lf 46485135)) (node (lf 13040392777) (lf 14523736024072) (lf 13040392777) (lf 13040392777)) (node (lf 8882986310277292) (lf 31703726092) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 3938827) (lf 51206288) (lf 3938827) (lf 3938827)) (node (lf 33200369319) (lf 8740313239693336) (lf 33200369319) (lf 33200369319)) (node (lf 108183) (lf 15349182918694) (lf 108183) (lf 108183)) (node (lf 16807945813) (lf 6697147621204006) (lf 16807945813) (lf 16807945813))) (node (node (lf 109205) (lf 25814976064) (lf 109205) (lf 109205)) (node (lf 11263474171670576) (lf 14594344003648) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 113357) (lf 16247775352888) (lf 113357) (lf 113357)) (node (lf 16807942717) (lf 14318368225336) (lf 16807942717) (lf 16807942717))) (node (node (lf 115345) (lf 17350645315704) (lf 115345) (lf 115345)) (node (lf 29180138181) (lf 7895893671979072) (lf 29180138181) (lf 29180138181)) (node (lf 62770855) (lf 7330049980126216) (lf 62770855) (lf 62770855)) (node (lf 218393) (lf 17624989755472) (lf 218393) (lf 218393)))) (node (node (node (lf 68101) (lf 202089) (lf 68101) (lf 68101)) (node (lf 16380783056038) (lf 7047752515075096) (lf 16380783056038) (lf 16380783056038)) (node (lf 32401365705) (lf 28364526604) (lf 32401365705) (lf 32401365705)) (node (lf 15195757137) (lf 6204150870201358) (lf 15195757137) (lf 15195757137))) (node (node (lf 18564731638790) (lf 30107574368) (lf 18564731638790) (lf 18564731638790)) (node (lf 16255315481) (lf 17065557159966) (lf 16255315481) (lf 16255315481)) (node (lf 31765065) (lf 28364535850) (lf 31765065) (lf 31765065)) (node (lf 33484557013) (lf 7330466860392490) (lf 33484557013) (lf 33484557013))) (node (node (lf 48049799) (lf 17068650459190) (lf 48049799) (lf 48049799)) (node (lf 38467) (lf 17069855797324) (lf 38467) (lf 38467)) (node (lf 58987) (lf 32804497468) (lf 58987) (lf 58987)) (node (lf 100195390) (lf 8317830188539960) (lf 100195390) (lf 100195390))) (node (node (lf 15691169481860) (lf 13765139533854) (lf 15691169481860) (lf 15691169481860)) (node (lf 20748875) (lf 7895482428857416) (lf 20748875) (lf 20748875)) (node (lf 33483510473) (lf 8316174478635016) (lf 33483510473) (lf 33483510473)) (lf 199979))) (node (node (node (lf 51726981) (lf 205173) (lf 51726981) (lf 51726981)) (node (lf 10774259140674578) (lf 6767926803721240) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108227) (lf 15346760698894) (lf 108227) (lf 108227)) (node (lf 32409244369) (lf 16237689075732) (lf 32409244369) (lf 32409244369))) (node (node (lf 23794622089) (lf 13770107686936) (lf 23794622089) (lf 23794622089)) (node (lf 16546347) (lf 8879677144858654) (lf 16546347) (lf 16546347)) (node (lf 38427) (lf 14524551819312) (lf 38427) (lf 38427)) (node (lf 65400503) (lf 8175442357940272) (lf 65400503) (lf 65400503))) (node (node (lf 56963721) (lf 14595423774792) (lf 56963721) (lf 56963721)) (node (lf 28641168005) (lf 7894517940256822) (lf 28641168005) (lf 28641168005)) (node (lf 8530729332999330) (lf 16798746208360) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17694254547136) (lf 34414305340) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 27554343) (lf 33331159160) (lf 27554343) (lf 27554343)) (node (lf 14651005453) (lf 8880645391555660) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 8317823746088968) (lf 62248619) (lf 62248619)) (lf 212283))) (node (node (node (lf 70153) (lf 210303) (lf 70153) (lf 70153)) (node (lf 24742807700) (lf 7261744967225368) (lf 24742807700) (lf 24742807700)) (node (lf 45639) (lf 15348108648484) (lf 45639) (lf 45639)) (node (lf 9023792654438576) (lf 17615851380772) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 76309) (lf 13424767036446) (lf 76309) (lf 76309)) (node (lf 8740695583) (lf 8880639217540126) (lf 8740695583) (lf 8740695583)) (node (lf 8811378329097370) (lf 34418286640) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34559355577) (lf 8599304093605936) (lf 34559355577) (lf 34559355577))) (node (node (lf 19657937923086) (lf 15420862808142) (lf 19657937923086) (lf 19657937923086)) (node (lf 8106588688450694) (lf 8883528656810038) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245573) (lf 6484113215203336) (lf 62245573) (lf 62245573)) (node (lf 199949) (lf 17623374417982) (lf 199949) (lf 199949))) (node (node (lf 31586604683) (lf 17343115753536) (lf 31586604683) (lf 31586604683)) (node (lf 11757088458443790) (lf 8881883415887956) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 32408721069) (lf 12117457523724) (lf 32408721069) (lf 32408721069)) (lf 206149)))) (node (node (node (node (lf 71301) (lf 207763) (lf 71301) (lf 71301)) (node (lf 62743183) (lf 16521166381140) (lf 62743183) (lf 62743183)) (node (lf 11829656495364168) (lf 28355622920) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 29679183) (lf 14319978842124) (lf 29679183) (lf 29679183))) (node (node (lf 44899979) (lf 25807586880) (lf 44899979) (lf 44899979)) (node (lf 6697699689188502) (lf 8881875362824216) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126663) (lf 15972892725286) (lf 126663) (lf 126663)) (node (lf 13096848487663700) (lf 6697697377021990) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14430743) (lf 27431622732) (lf 14430743) (lf 14430743)) (node (lf 21998972465200) (lf 17343123093568) (lf 21998972465200) (lf 21998972465200)) (node (lf 114335) (lf 34415145016) (lf 114335) (lf 114335)) (node (lf 26130208831548) (lf 6909218343910456) (lf 26130208831548) (lf 26130208831548))) (node (node (lf 18979) (lf 13214578409496) (lf 18979) (lf 18979)) (node (lf 29178038921) (lf 8459668263321664) (lf 29178038921) (lf 29178038921)) (node (lf 119401) (lf 6697143594672136) (lf 119401) (lf 119401)) (node (lf 215327) (lf 17624190737512) (lf 215327) (lf 215327)))) (node (node (node (lf 18092549) (lf 204141) (lf 18092549) (lf 18092549)) (node (lf 90673) (lf 7892177451498520) (lf 90673) (lf 90673)) (node (lf 32401365649) (lf 28368203788) (lf 32401365649) (lf 32401365649)) (node (lf 15195742769) (lf 8597100506931214) (lf 15195742769) (lf 15195742769))) (node (node (lf 38084231) (lf 32263446640) (lf 38084231) (lf 38084231)) (node (lf 31748633) (lf 7471615056047134) (lf 31748633) (lf 31748633)) (node (lf 56994505) (lf 14526160865322) (lf 56994505) (lf 56994505)) (node (lf 66448101) (lf 16240641865770) (lf 66448101) (lf 66448101))) (node (node (lf 9855475836790792) (lf 14044996081728) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 100933) (lf 15421662085204) (lf 100933) (lf 100933)) (node (lf 124645) (lf 15972899016766) (lf 124645) (lf 124645)) (node (lf 34560406209) (lf 14319173532732) (lf 34560406209) (lf 34560406209))) (node (node (lf 60649127) (lf 15414406987806) (lf 60649127) (lf 60649127)) (node (lf 54368971) (lf 8458844703336520) (lf 54368971) (lf 54368971)) (node (lf 17073763371208) (lf 13487288907784) (lf 17073763371208) (lf 17073763371208)) (lf 201009))) (node (node (node (lf 10228231) (lf 213369) (lf 10228231) (lf 10228231)) (node (lf 32662972051) (lf 7893826718952472) (lf 32662972051) (lf 32662972051)) (node (lf 15725791765) (lf 15349176627214) (lf 15725791765) (lf 15725791765)) (node (lf 32409232049) (lf 6696460157996068) (lf 32409232049) (lf 32409232049))) (node (node (lf 28097979023) (lf 14594741413912) (lf 28097979023) (lf 28097979023)) (node (lf 16541227) (lf 7895064474849310) (lf 16541227) (lf 16541227)) (node (lf 113355) (lf 15349990849584) (lf 113355) (lf 113355)) (node (lf 127609) (lf 15966568216624) (lf 127609) (lf 127609))) (node (node (lf 8140307) (lf 17069324955720) (lf 8140307) (lf 8140307)) (node (lf 7473132551373956) (lf 7191380249055286) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576869) (lf 34421718636) (lf 27576869) (lf 27576869)) (node (lf 199939) (lf 16386939738172) (lf 199939) (lf 199939))) (node (node (lf 27550245) (lf 14592994486326) (lf 27550245) (lf 27550245)) (node (lf 31863445189) (lf 8881057708419148) (lf 31863445189) (lf 31863445189)) (node (lf 61707947) (lf 8389841758244872) (lf 61707947) (lf 61707947)) (lf 207165))) (node (node (node (lf 27015844487) (lf 217471) (lf 27015844487) (lf 27015844487)) (node (lf 32797444244) (lf 8739488605966360) (lf 32797444244) (lf 32797444244)) (node (lf 42519) (lf 15349987703844) (lf 42519) (lf 42519)) (node (lf 9023792384942256) (lf 16239836559396) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 9716662359303172) (lf 14040692201502) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 32311) (lf 8459663699918878) (lf 32311) (lf 32311)) (node (lf 32817757) (lf 14526162962482) (lf 32817757) (lf 32817757)) (node (lf 34559349433) (lf 17623370747952) (lf 34559349433) (lf 34559349433))) (node (node (lf 50151063) (lf 15421668114516) (lf 50151063) (lf 50151063)) (node (lf 14112033289) (lf 7895069038252096) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 6485212726839304) (lf 60132005) (lf 60132005)) (node (lf 208141) (lf 17620154753092) (lf 208141) (lf 208141))) (node (node (lf 31855040165) (lf 15420044132424) (lf 31855040165) (lf 31855040165)) (node (lf 8389164252632262) (lf 8742247048732768) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408717997) (lf 16241447165964) (lf 32408717997) (lf 32408717997)) (lf 216393)))) (node (node (node (node (lf 75399) (lf 217441) (lf 75399) (lf 75399)) (node (lf 50157199) (lf 17072532811872) (lf 50157199) (lf 50157199)) (node (lf 28105874065) (lf 14311926571016) (lf 28105874065) (lf 28105874065)) (node (lf 63299307) (lf 34420609036) (lf 63299307) (lf 63299307))) (node (node (lf 18427023725572) (lf 26894737480) (lf 18427023725572) (lf 18427023725572)) (node (lf 8668436978551958) (lf 12530071661598) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111193) (lf 16797526452262) (lf 111193) (lf 111193)) (node (lf 33484564181) (lf 34403285030) (lf 33484564181) (lf 33484564181))) (node (node (lf 40185491) (lf 30109943392) (lf 40185491) (lf 40185491)) (node (lf 50688689) (lf 15420051472456) (lf 50688689) (lf 50688689)) (node (lf 47270115416) (lf 29981968444) (lf 47270115416) (lf 47270115416)) (node (lf 9024618900871388) (lf 8386961982651448) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 84643) (lf 14588967954456) (lf 84643) (lf 84643)) (node (lf 31329718921) (lf 8882980243169344) (lf 31329718921) (lf 31329718921)) (node (lf 31773257) (lf 8385993467518984) (lf 31773257) (lf 31773257)) (lf 202021))) (node (node (node (lf 9710085) (lf 205711) (lf 9710085) (lf 9710085)) (node (lf 46488209) (lf 12530070088728) (lf 46488209) (lf 46488209)) (node (lf 8459670569720008) (lf 28369779724) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15194169905) (lf 17617724668942) (lf 15194169905) (lf 15194169905))) (node (node (lf 54338191) (lf 33865670780) (lf 54338191) (lf 54338191)) (node (lf 25952611993) (lf 8878989950086174) (lf 25952611993) (lf 25952611993)) (node (lf 65389273) (lf 16246161070122) (lf 65389273) (lf 65389273)) (node (lf 31780467) (lf 8176266186360874) (lf 31780467) (lf 31780467))) (node (node (lf 9857679021582344) (lf 15419385626688) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5839625836689654788) (lf 16522784333920) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 124647) (lf 15971289976900) (lf 124647) (lf 124647)) (node (lf 34559353569) (lf 14319978842172) (lf 34559353569) (lf 34559353569))) (node (node (lf 12865061) (lf 24472789046) (lf 12865061) (lf 12865061)) (node (lf 54367883) (lf 8741144315871304) (lf 54367883) (lf 54367883)) (node (lf 29153899) (lf 34395420680) (lf 29153899) (lf 29153899)) (lf 202035))) (node (node (node (lf 43848327) (lf 221561) (lf 43848327) (lf 43848327)) (node (lf 64320179) (lf 7190826466705432) (lf 64320179) (lf 64320179)) (node (lf 29181184661) (lf 15346493835284) (lf 29181184661) (lf 29181184661)) (node (lf 34557254353) (lf 6486041118662692) (lf 34557254353) (lf 34557254353))) (node (node (lf 54878865) (lf 16518886776856) (lf 54878865) (lf 54878865)) (node (lf 21586252944410) (lf 7262020650440734) (lf 21586252944410) (lf 21586252944410)) (node (lf 128735) (lf 15352406777904) (lf 128735) (lf 128735)) (node (lf 13237654830231608) (lf 8175854674803760) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 79507) (lf 14595952257100) (lf 79507) (lf 79507)) (node (lf 20746823) (lf 8880504999811126) (lf 20746823) (lf 20746823)) (node (lf 30722629) (lf 12112894105608) (lf 30722629) (lf 30722629)) (node (lf 205711) (lf 34423760956) (lf 205711) (lf 205711))) (node (node (lf 14967305) (lf 17341773576246) (lf 14967305) (lf 14967305)) (node (lf 16245767640260) (lf 8742244364378188) (lf 16245767640260) (lf 16245767640260)) (node (lf 16806894157) (lf 17624970881032) (lf 16806894157) (lf 16806894157)) (lf 215361))) (node (node (node (lf 27017945737) (lf 26212320792) (lf 27017945737) (lf 27017945737)) (node (lf 5588619561984091158) (lf 8739763483875352) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 12041175985327126) (lf 15972892200996) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 65923827) (lf 8177090014781476) (lf 65923827) (lf 65923827))) (node (node (lf 76435) (lf 15419376713758) (lf 76435) (lf 76435)) (node (lf 50691743) (lf 8882975679766558) (lf 50691743) (lf 50691743)) (node (lf 59095765) (lf 29978818616) (lf 59095765) (lf 59095765)) (node (lf 9024343486083256) (lf 17624981366832) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 98975) (lf 16522781974624) (lf 98975) (lf 98975)) (node (lf 5912387943877872648) (lf 7262025213843520) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150759) (lf 17614233421832) (lf 29150759) (lf 29150759)) (node (lf 206095) (lf 17624181300292) (lf 206095) (lf 206095))) (node (node (lf 31721609898) (lf 14183630412876) (lf 31721609898) (lf 31721609898)) (node (lf 8389164117101710) (lf 28355598344) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34019330733) (lf 13081412923404) (lf 34019330733) (lf 34019330733)) (lf 216399)))) (node (node (node (node (lf 99979) (lf 197987) (lf 99979) (lf 99979)) (node (lf 62750375) (lf 17350631946360) (lf 62750375) (lf 62750375)) (node (lf 32405562063) (lf 15972884860936) (lf 32405562063) (lf 32405562063)) (node (lf 62770895) (lf 34423760908) (lf 62770895) (lf 62770895))) (node (node (lf 35990280708) (lf 27700043854) (lf 35990280708) (lf 35990280708)) (node (lf 8739122713) (lf 14179339115550) (lf 8739122713) (lf 8739122713)) (node (lf 23374361) (lf 14523744937002) (lf 23374361) (lf 23374361)) (node (lf 64349909) (lf 17618536269862) (lf 64349909) (lf 64349909))) (node (node (lf 41758355) (lf 33874073724) (lf 41758355) (lf 41758355)) (node (lf 17618139967664) (lf 14183637752908) (lf 17618139967664) (lf 17618139967664)) (node (lf 9022690991124688) (lf 31197024316) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17419646130396) (lf 8317005554812984) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 84517) (lf 17337747044376) (lf 84517) (lf 84517)) (node (lf 8177644761352328) (lf 7895344989902920) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481412297) (lf 6697693350490120) (lf 33481412297) (lf 33481412297)) (lf 197927))) (node (node (node (lf 43324037) (lf 218023) (lf 43324037) (lf 43324037)) (node (lf 32397157037) (lf 14591654406168) (lf 32397157037) (lf 32397157037)) (node (lf 8459670569193616) (lf 31193878540) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 34557255405) (lf 17620140597262) (lf 34557255405) (lf 34557255405))) (node (node (lf 54337159) (lf 10878095997976) (lf 54337159) (lf 54337159)) (node (lf 65372857) (lf 7472302250819614) (lf 65372857) (lf 65372857)) (node (lf 8741146621743256) (lf 16797527500842) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 61031) (lf 7330605104653360) (lf 61031) (lf 61031))) (node (node (lf 24870465161) (lf 17343530989632) (lf 24870465161) (lf 24870465161)) (node (lf 28642218693) (lf 17350639286392) (lf 28642218693) (lf 28642218693)) (node (lf 120515) (lf 34418303056) (lf 120515) (lf 120515)) (node (lf 17694793523424) (lf 34411153468) (lf 17694793523424) (lf 17694793523424))) (node (node (lf 14967335) (lf 27694014542) (lf 14967335) (lf 14967335)) (node (lf 10354461197) (lf 8883531072729160) (lf 10354461197) (lf 10354461197)) (node (lf 28087851) (lf 17617723096072) (lf 28087851) (lf 28087851)) (lf 214327))) (node (node (node (lf 52240007) (lf 212349) (lf 52240007) (lf 52240007)) (node (lf 48581269) (lf 8457463871340568) (lf 48581269) (lf 48581269)) (node (lf 7755433910044820) (lf 15972888006676) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557252273) (lf 7330466055086116) (lf 34557252273) (lf 34557252273))) (node (node (lf 39660179) (lf 23128259614) (lf 39660179) (lf 39660179)) (node (lf 97855) (lf 8880501778585630) (lf 97855) (lf 97855)) (node (lf 108187) (lf 16385212210224) (lf 108187) (lf 108187)) (node (lf 34559356649) (lf 17618538891312) (lf 34559356649) (lf 34559356649))) (node (node (lf 79509) (lf 16520106008652) (lf 79509) (lf 79509)) (node (lf 52792967) (lf 8741141899952182) (lf 52792967) (lf 52792967)) (node (lf 64344805) (lf 14311925749768) (lf 64344805) (lf 64344805)) (node (lf 220075) (lf 8177093504442430) (lf 220075) (lf 220075))) (node (node (lf 87595) (lf 14594336663616) (lf 87595) (lf 87595)) (node (lf 106063) (lf 8881882610581582) (lf 106063) (lf 106063)) (node (lf 12815647716463692) (lf 13488899500044) (lf 12815647716463692) (lf 12815647716463692)) (lf 198981))) (node (node (node (lf 13764332424324) (lf 26212376600) (lf 13764332424324) (lf 13764332424324)) (node (lf 25684176551) (lf 8458425944022040) (lf 25684176551) (lf 25684176551)) (node (lf 126681) (lf 15347303863334) (lf 126681) (lf 126681)) (node (lf 8813030826419378) (lf 17623367602212) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40184453) (lf 16518888349726) (lf 40184453) (lf 40184453)) (node (lf 8740698681) (lf 15417635553334) (lf 8740698681) (lf 8740698681)) (node (lf 58043085) (lf 14527775154232) (lf 58043085) (lf 58043085)) (node (lf 66451187) (lf 17617734106162) (lf 66451187) (lf 66451187))) (node (node (lf 78481) (lf 17074693664880) (lf 78481) (lf 78481)) (node (lf 27030030985) (lf 8880506341988416) (lf 27030030985) (lf 27030030985)) (node (lf 61198023) (lf 8174200038640648) (lf 61198023) (lf 61198023)) (node (lf 205077) (lf 17623379136592) (lf 205077) (lf 205077))) (node (node (lf 50160299) (lf 17069848457292) (lf 50160299) (lf 50160299)) (node (lf 15187877453) (lf 15346759126024) (lf 15187877453) (lf 15187877453)) (node (lf 8882986311862444) (lf 16379960389644) (lf 8882986311862444) (lf 8882986311862444)) (lf 212309))))) (node (node (node (node (node (lf 9739) (lf 212315) (lf 9739) (lf 9739)) (node (lf 62743207) (lf 17070116892750) (lf 62743207) (lf 62743207)) (node (lf 15187876425) (lf 15348369744904) (lf 15187876425) (lf 15187876425)) (node (lf 122479) (lf 31972685836) (lf 122479) (lf 122479))) (node (node (lf 11278859) (lf 24465409590) (lf 11278859) (lf 11278859)) (node (lf 25683650215) (lf 8881050729097240) (lf 25683650215) (lf 25683650215)) (node (lf 114375) (lf 28363487270) (lf 114375) (lf 114375)) (node (lf 16808995413) (lf 7330466323521574) (lf 16808995413) (lf 16808995413))) (node (node (lf 55913093) (lf 26222876736) (lf 55913093) (lf 55913093)) (node (lf 21998972991544) (lf 15418977730624) (lf 21998972991544) (lf 21998972991544)) (node (lf 129757) (lf 16383603694648) (lf 129757) (lf 129757)) (node (lf 16807934525) (lf 15967641958456) (lf 16807934525) (lf 16807934525))) (node (node (lf 115393) (lf 10878116183064) (lf 115393) (lf 115393)) (node (lf 31327621829) (lf 8458843629594688) (lf 31327621829) (lf 31327621829)) (node (lf 64868007) (lf 8174474916549640) (lf 64868007) (lf 64868007)) (node (lf 220441) (lf 8390129521055848) (lf 220441) (lf 220441)))) (node (node (node (lf 3412485) (lf 207209) (lf 3412485) (lf 3412485)) (node (lf 16378902432910) (lf 7188490004479000) (lf 16378902432910) (lf 16378902432910)) (node (lf 28105347729) (lf 28366102540) (lf 28105347729) (lf 28105347729)) (node (lf 15195757105) (lf 6908250634084366) (lf 15195757105) (lf 15195757105))) (node (node (lf 18564735573514) (lf 30102569027) (lf 18564735573514) (lf 18564735573514)) (node (lf 17068569) (lf 17340435068958) (lf 17068569) (lf 17068569)) (node (lf 23368217) (lf 29975148586) (lf 23368217) (lf 23368217)) (node (lf 65399525) (lf 8174891796815914) (lf 65399525) (lf 65399525))) (node (node (lf 6414433838244998) (lf 17343528368182) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 101059) (lf 17344733706316) (lf 101059) (lf 101059)) (node (lf 6381115388755739682) (lf 67151420) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 51302161470) (lf 17620151607352) (lf 51302161470) (lf 51302161470))) (node (node (lf 85543) (lf 14040017442846) (lf 85543) (lf 85543)) (node (lf 28088907) (lf 8458432386473032) (lf 28088907) (lf 28088907)) (node (lf 8742248285587656) (lf 8386543223336968) (lf 8742248285587656) (lf 8742248285587656)) (lf 203051))) (node (node (node (lf 13491068014725) (lf 207221) (lf 13491068014725) (lf 13491068014725)) (node (lf 48064147) (lf 7049401782529048) (lf 48064147) (lf 48064147)) (node (lf 124627) (lf 14522663851022) (lf 124627) (lf 124627)) (node (lf 32409244337) (lf 34398566420) (lf 32409244337) (lf 32409244337))) (node (node (lf 28089589385) (lf 14044985595928) (lf 28089589385) (lf 28089589385)) (node (lf 16546331) (lf 7191377027829790) (lf 16546331) (lf 16546331)) (node (lf 23789308515354) (lf 15349185540144) (lf 23789308515354) (lf 23789308515354)) (node (lf 64874167) (lf 17616928272432) (lf 64874167) (lf 64874167))) (node (node (lf 56980121) (lf 15420049113160) (lf 56980121) (lf 56980121)) (node (lf 30791801541) (lf 8457467897872438) (lf 30791801541) (lf 30791801541)) (node (lf 28627557) (lf 16798749354088) (lf 28627557) (lf 28627557)) (node (lf 9059734283993280) (lf 16248963387452) (lf 9059734283993280) (lf 9059734283993280))) (node (node (lf 27545097) (lf 33868030076) (lf 27545097) (lf 27545097)) (node (lf 12502469133) (lf 7895895282591820) (lf 12502469133) (lf 12502469133)) (node (lf 65920747) (lf 8388192490790920) (lf 65920747) (lf 65920747)) (lf 198973))) (node (node (node (lf 9804452357) (lf 211867) (lf 9804452357) (lf 9804452357)) (node (lf 32797451428) (lf 7472851201331224) (lf 32797451428) (lf 32797451428)) (node (lf 61017) (lf 15348377084964) (lf 61017) (lf 61017)) (node (lf 8495820645179568) (lf 12666411184164) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 11415071251) (lf 13216058474526) (lf 11415071251) (lf 11415071251)) (node (lf 17071671) (lf 7895889108576286) (lf 17071671) (lf 17071671)) (node (lf 113245) (lf 14524552343602) (lf 113245) (lf 113245)) (node (lf 33484559065) (lf 17620149510192) (lf 33484559065) (lf 33484559065))) (node (node (lf 19662099985430) (lf 16520374444110) (lf 19662099985430) (lf 19662099985430)) (node (lf 102985) (lf 7191381591232576) (lf 102985) (lf 102985)) (node (lf 62245541) (lf 7328538151626760) (lf 62245541) (lf 62245541)) (node (lf 203021) (lf 17623911290942) (lf 203021) (lf 203021))) (node (node (lf 16103487915146) (lf 14045654587464) (lf 16103487915146) (lf 16103487915146)) (node (lf 11759150178276366) (lf 8742245438120020) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 34019333805) (lf 13492657610764) (lf 34019333805) (lf 34019333805)) (lf 209221)))) (node (node (node (node (lf 75397) (lf 211297) (lf 75397) (lf 75397)) (node (lf 50157223) (lf 17070922199124) (lf 50157223) (lf 50157223)) (node (lf 28105874121) (lf 29966235656) (lf 28105874121) (lf 28105874121)) (node (lf 29152847) (lf 34411153420) (lf 29152847) (lf 29152847))) (node (node (lf 53302923) (lf 26222862400) (lf 53302923) (lf 53302923)) (node (lf 8668436978558118) (lf 8742237385056280) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 102039) (lf 16246160021542) (lf 102039) (lf 102039)) (node (lf 13097123365570644) (lf 8175441015762982) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 8138259) (lf 27700058190) (lf 8138259) (lf 8138259)) (node (lf 50691769) (lf 14045661927496) (lf 50691769) (lf 50691769)) (node (lf 115297) (lf 34418290744) (lf 115297) (lf 115297)) (node (lf 26130206734396) (lf 7331430812122168) (lf 26130206734396) (lf 26130206734396))) (node (node (lf 20003) (lf 13764334227480) (lf 20003) (lf 20003)) (node (lf 31325522569) (lf 8741143242129472) (lf 31325522569) (lf 31325522569)) (node (lf 16270021193) (lf 6908249828777992) (lf 16270021193) (lf 16270021193)) (node (lf 218399) (lf 17624996046952) (lf 218399) (lf 218399)))) (node (node (node (lf 5511685) (lf 207213) (lf 5511685) (lf 5511685)) (node (lf 29655601) (lf 8455127409114136) (lf 29655601) (lf 29655601)) (node (lf 32405562057) (lf 29978816524) (lf 32405562057) (lf 32405562057)) (node (lf 15195230801) (lf 17615845613582) (lf 15195230801) (lf 15195230801))) (node (node (lf 27821153927) (lf 33328799864) (lf 27821153927) (lf 27821153927)) (node (lf 50688695) (lf 7893827524258846) (lf 50688695) (lf 50688695)) (node (lf 65385173) (lf 14527771484202) (lf 65385173) (lf 65385173)) (node (lf 66448085) (lf 34404333610) (lf 66448085) (lf 66448085))) (node (node (lf 9857674860046344) (lf 14182435036224) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 11428729413) (lf 16521173721172) (lf 11428729413) (lf 11428729413)) (node (lf 117443) (lf 16797532743742) (lf 117443) (lf 117443)) (node (lf 34560402145) (lf 15968447265852) (lf 34560402145) (lf 34560402145))) (node (node (lf 60640903) (lf 16513918623774) (lf 60640903) (lf 60640903)) (node (lf 61709003) (lf 8740319682144328) (lf 61709003) (lf 61709003)) (node (lf 17074703682760) (lf 14311925774344) (lf 17074703682760) (lf 17074703682760)) (lf 204081))) (node (node (node (lf 10231303) (lf 214393) (lf 10231303) (lf 10231303)) (node (lf 16654588003474) (lf 8456776676568088) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128983214411523140) (lf 29967808526) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557254377) (lf 7329778860313636) (lf 34557254377) (lf 34557254377))) (node (node (lf 46473865) (lf 15415080173592) (lf 46473865) (lf 46473865)) (node (lf 16537115) (lf 8458014432464926) (lf 16537115) (lf 16537115)) (node (lf 128733) (lf 14526162438192) (lf 128733) (lf 128733)) (node (lf 16271069753) (lf 16241447172144) (lf 16271069753) (lf 16271069753))) (node (node (lf 8140299) (lf 17344202864712) (lf 8140299) (lf 8140299)) (node (lf 8036082504795268) (lf 7895067696074806) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30726757) (lf 34422242926) (lf 30726757) (lf 30726757)) (node (lf 201987) (lf 16799258171452) (lf 201987) (lf 201987))) (node (node (lf 14961161) (lf 15417628213302) (lf 14961161) (lf 14961161)) (node (lf 31864494789) (lf 8459669873934412) (lf 31864494789) (lf 31864494789)) (node (lf 8812479994762410) (lf 17623360262152) (lf 8812479994762410) (lf 8812479994762410)) (lf 209815))) (node (node (node (lf 27017941639) (lf 219519) (lf 27017941639) (lf 27017941639)) (node (lf 93751) (lf 8880226095370264) (lf 93751) (lf 93751)) (node (lf 60999) (lf 15350793013284) (lf 60999) (lf 60999)) (node (lf 124531) (lf 34402760740) (lf 124531) (lf 124531))) (node (node (lf 18977855382532) (lf 14044987168798) (lf 18977855382532) (lf 18977855382532)) (node (lf 32287) (lf 8741138678726686) (lf 32287) (lf 32287)) (node (lf 24422989) (lf 15972895871026) (lf 24422989) (lf 24422989)) (node (lf 33481405113) (lf 8390122004863024) (lf 33481405113) (lf 33481405113))) (node (node (lf 7824008685366414) (lf 16521179750484) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132489) (lf 8458018995867712) (lf 14114132489) (lf 14114132489)) (node (lf 118375) (lf 11288263542792) (lf 118375) (lf 118375)) (node (lf 197903) (lf 8600956045414468) (lf 197903) (lf 197903))) (node (node (lf 31856089765) (lf 16519555768392) (lf 31856089765) (lf 31856089765)) (node (lf 7825252091006094) (lf 8882984538136672) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34020383437) (lf 16378886643724) (lf 34020383437) (lf 34020383437)) (lf 203083)))) (node (node (node (node (lf 99975) (lf 218465) (lf 99975) (lf 99975)) (node (lf 62750379) (lf 17347410720864) (lf 62750379) (lf 62750379)) (node (lf 30253883081) (lf 14527762571272) (lf 30253883081) (lf 30253883081)) (node (lf 32409243343) (lf 16386939738124) (lf 32409243343) (lf 32409243343))) (node (node (lf 18427023725572) (lf 27418204227) (lf 18427023725572) (lf 18427023725572)) (node (lf 8668436843023510) (lf 13217266434078) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473621) (lf 34418281510) (lf 25473621) (lf 25473621)) (node (lf 65399539) (lf 8175853332626470) (lf 65399539) (lf 65399539))) (node (node (lf 41759383) (lf 30115977312) (lf 41759383) (lf 41759383)) (node (lf 34544644785) (lf 16519563108424) (lf 34544644785) (lf 34544644785)) (node (lf 47270115408) (lf 28374507580) (lf 47270115408) (lf 47270115408)) (node (lf 17626208790764) (lf 8598068216757304) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 85667) (lf 15413601681432) (lf 85667) (lf 85667)) (node (lf 8177645701663940) (lf 8883529998987328) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298765219912) (lf 17615844040712) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 204069))) (node (node (node (lf 18098693) (lf 209263) (lf 18098693) (lf 18098693)) (node (lf 63267501) (lf 13217264861208) (lf 63267501) (lf 63267501)) (node (lf 7895689420968080) (lf 29980392460) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 12955629021876304) (lf 7331837491841038) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 41754251) (lf 33860679747) (lf 41754251) (lf 41754251)) (node (lf 33470902967) (lf 7050089782607902) (lf 33470902967) (lf 33470902967)) (node (lf 65385161) (lf 16247771682858) (lf 65385161) (lf 65385161)) (node (lf 62071) (lf 8177090820087850) (lf 62071) (lf 62071))) (node (node (lf 20574972553) (lf 16518487007296) (lf 20574972553) (lf 20574972553)) (node (lf 5840188786643076100) (lf 17072540151904) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118467) (lf 16246167885892) (lf 118467) (lf 118467)) (node (lf 34559353537) (lf 15969252575292) (lf 34559353537) (lf 34559353537))) (node (node (lf 14962213) (lf 25814966336) (lf 14962213) (lf 14962213)) (node (lf 8247326714725514) (lf 8881881805275208) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28628555) (lf 6909211901459464) (lf 28628555) (lf 28628555)) (lf 205107))) (node (node (node (lf 52236935) (lf 199555) (lf 52236935) (lf 52236935)) (node (lf 47008405) (lf 7261195211407384) (lf 47008405) (lf 47008405)) (node (lf 29718055573) (lf 15346762271764) (lf 29718055573) (lf 29718055573)) (node (lf 34557254321) (lf 12116655366180) (lf 34557254321) (lf 34557254321))) (node (node (lf 14317311564936) (lf 17068642594840) (lf 14317311564936) (lf 14317311564936)) (node (lf 21586250322970) (lf 7473126884546590) (lf 21586250322970) (lf 21586250322970)) (node (lf 114331) (lf 15972895346736) (lf 114331) (lf 114331)) (node (lf 13237654827085880) (lf 17617733581872) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 79499) (lf 14595931543619) (lf 79499) (lf 79499)) (node (lf 20745735) (lf 8458842287417398) (lf 20745735) (lf 20745735)) (node (lf 30722597) (lf 12662652016648) (lf 30722597) (lf 30722597)) (node (lf 207763) (lf 7331843934292030) (lf 207763) (lf 207763))) (node (node (lf 27554353) (lf 13769702936640) (lf 27554353) (lf 27554353)) (node (lf 16247379040970) (lf 8883531609600076) (lf 16247379040970) (lf 16247379040970)) (node (lf 6561611630829422668) (lf 12113699413004) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 219457))) (node (node (node (lf 10464723799172) (lf 20438861336) (lf 10464723799172) (lf 10464723799172)) (node (lf 5588619561984085014) (lf 8880500973279256) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111315) (lf 16385209064484) (lf 111315) (lf 111315)) (node (lf 64349875) (lf 8317827504185380) (lf 64349875) (lf 64349875))) (node (node (lf 55913107) (lf 16513910195742) (lf 55913107) (lf 55913107)) (node (lf 50163359) (lf 8883525435584542) (lf 50163359) (lf 50163359)) (node (lf 59095757) (lf 15349992946744) (lf 59095757) (lf 59095757)) (node (lf 8777846451450040) (lf 17616928796722) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 115359) (lf 16522790363232) (lf 115359) (lf 115359)) (node (lf 5912387943877871624) (lf 7473131447949376) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31247911) (lf 6203875186985992) (lf 31247911) (lf 31247911)) (node (lf 208143) (lf 17624986609732) (lf 208143) (lf 208143))) (node (node (lf 31720821924) (lf 14595947276364) (lf 31720821924) (lf 31720821924)) (node (lf 107089) (lf 15343537888264) (lf 107089) (lf 107089)) (node (lf 31869737645) (lf 13493731356684) (lf 31869737645) (lf 31869737645)) (lf 218447)))) (node (node (node (node (lf 83603) (lf 202083) (lf 83603) (lf 83603)) (node (lf 62738063) (lf 11840996260888) (lf 62738063) (lf 62738063)) (node (lf 30253883025) (lf 16795907975176) (lf 30253883025) (lf 30253883025)) (node (lf 16524813913294) (lf 6202639041701902) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 73231) (lf 28496961620) (lf 73231) (lf 73231)) (node (lf 16257413687) (lf 14591655979038) (lf 16257413687) (lf 16257413687)) (node (lf 25473609) (lf 15348378657834) (lf 25473609) (lf 25473609)) (node (lf 34022484709) (lf 8177090283216934) (lf 34022484709) (lf 34022484709))) (node (node (lf 48049811) (lf 13770115551286) (lf 48049811) (lf 48049811)) (node (lf 99907) (lf 14595954616396) (lf 99907) (lf 99907)) (node (lf 54885) (lf 31730751548) (lf 54885) (lf 54885)) (node (lf 17626207213788) (lf 8387374299514936) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 20079518696452) (lf 23126941726) (lf 20079518696452) (lf 20079518696452)) (node (lf 8177645701663880) (lf 8458294947518536) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510501) (lf 6908799584595976) (lf 33483510501) (lf 33483510501)) (lf 202023))) (node (node (node (lf 51712645) (lf 219505) (lf 51712645) (lf 51712645)) (node (lf 32392960657) (lf 15416288133144) (lf 32392960657) (lf 32392960657)) (node (lf 43603) (lf 67216908) (lf 43603) (lf 43603)) (node (lf 32409246417) (lf 8390117441460238) (lf 32409246417) (lf 32409246417))) (node (node (lf 54345359) (lf 13421544225816) (lf 54345359) (lf 54345359)) (node (lf 65368729) (lf 7894514719031326) (lf 65368729) (lf 65368729)) (node (lf 47691) (lf 34415137834) (lf 47691) (lf 47691)) (node (lf 60983) (lf 17616122962992) (lf 60983) (lf 60983))) (node (node (lf 40184457) (lf 14045636759587) (lf 40184457) (lf 40184457)) (node (lf 30789702341) (lf 7050093003833398) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 16248990390376) (lf 124611) (lf 124611)) (node (lf 17694793523392) (lf 15970863194172) (lf 17694793523392) (lf 17694793523392))) (node (node (lf 12865033) (lf 28499320916) (lf 12865033) (lf 12865033)) (node (lf 14649955853) (lf 7473270497516620) (lf 14649955853) (lf 14649955853)) (node (lf 62773995) (lf 7331836686534664) (lf 62773995) (lf 62773995)) (lf 219447))) (node (node (node (lf 43855495) (lf 213919) (lf 43855495) (lf 43855495)) (node (lf 64320165) (lf 8738938850148376) (lf 64320165) (lf 64320165)) (node (lf 8600134121530516) (lf 15346766466084) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32407659185) (lf 8174890991509540) (lf 32407659185) (lf 32407659185))) (node (node (lf 47000211) (lf 23126902302) (lf 47000211) (lf 47000211)) (node (lf 17071671) (lf 7473264323501086) (lf 17071671) (lf 17071671)) (node (lf 128715) (lf 16795918460976) (lf 128715) (lf 128715)) (node (lf 34559356601) (lf 8177091625394224) (lf 34559356601) (lf 34559356601))) (node (node (lf 113301) (lf 17069861826636) (lf 113301) (lf 113301)) (node (lf 60661447) (lf 8881879389356086) (lf 60661447) (lf 60661447)) (node (lf 61196997) (lf 34395396104) (lf 61196997) (lf 61196997)) (node (lf 222127) (lf 17620153180222) (lf 222127) (lf 222127))) (node (node (lf 20492642436106) (lf 15418970390592) (lf 20492642436106) (lf 20492642436106)) (node (lf 10892383815) (lf 8883531878035534) (lf 10892383815) (lf 10892383815)) (node (lf 12815647313021004) (lf 12116652214284) (lf 12815647313021004) (lf 12815647313021004)) (lf 200005))) (node (node (node (lf 13764334260870) (lf 21918982174) (lf 13764334260870) (lf 13764334260870)) (node (lf 25684176535) (lf 8880638412233752) (lf 25684176535) (lf 25684176535)) (node (lf 111255) (lf 15348109172774) (lf 111255) (lf 111255)) (node (lf 125557) (lf 8390120394250276) (lf 125557) (lf 125557))) (node (node (lf 55915157) (lf 17068644167710) (lf 55915157) (lf 55915157)) (node (lf 8740698673) (lf 16517147189302) (lf 8740698673) (lf 8740698673)) (node (lf 66435797) (lf 15352408875064) (lf 66435797) (lf 66435797)) (node (lf 66451179) (lf 17620150034482) (lf 66451179) (lf 66451179))) (node (node (lf 98969) (lf 17349552955427) (lf 98969) (lf 98969)) (node (lf 31327621831) (lf 7473268886903872) (lf 31327621831) (lf 31327621831)) (node (lf 61197991) (lf 17614501858312) (lf 61197991) (lf 61197991)) (node (lf 206101) (lf 8390126299830352) (lf 206101) (lf 206101))) (node (node (lf 46487183) (lf 17344726366284) (lf 46487183) (lf 46487183)) (node (lf 13040393801) (lf 14522662278152) (lf 13040393801) (lf 13040393801)) (node (lf 8460567284127916) (lf 34408001548) (lf 8460567284127916) (lf 8460567284127916)) (lf 217429))))) (node (node (node (node (node (lf 4650039322884967428) (lf 218459) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 50160271) (lf 17344994801742) (lf 50160271) (lf 50160271)) (node (lf 15192072781) (lf 12662659117064) (lf 15192072781) (lf 15192072781)) (node (lf 29679211) (lf 67139596) (lf 29679211) (lf 29679211))) (node (node (lf 11279883) (lf 26220240950) (lf 11279883) (lf 11279883)) (node (lf 25683644055) (lf 8459662894612504) (lf 25683644055) (lf 25683644055)) (node (lf 126687) (lf 29974100006) (lf 126687) (lf 126687)) (node (lf 16807938645) (lf 8174891259944998) (lf 16807938645) (lf 16807938645))) (node (node (lf 77335) (lf 26894751816) (lf 77335) (lf 77335)) (node (lf 21998972991536) (lf 16518489366592) (lf 21998972991536) (lf 21998972991536)) (node (lf 115423) (lf 16385214307384) (lf 115423) (lf 115423)) (node (lf 26130208839772) (lf 16242520913976) (lf 26130208839772) (lf 26130208839772))) (node (node (lf 59060881) (lf 23125368856) (lf 59060881) (lf 59060881)) (node (lf 28104297097) (lf 8740318608402496) (lf 28104297097) (lf 28104297097)) (node (lf 60657319) (lf 6486037360566280) (lf 60657319) (lf 60657319)) (node (lf 210207) (lf 8601235755161704) (lf 210207) (lf 210207)))) (node (node (node (lf 5509637) (lf 199021) (lf 5509637) (lf 5509637)) (node (lf 16380783056014) (lf 7258858749180952) (lf 16380783056014) (lf 16380783056014)) (node (lf 32405562061) (lf 29976715276) (lf 32405562061) (lf 32405562061)) (node (lf 15195755089) (lf 7330463102296078) (lf 15195755089) (lf 15195755089))) (node (node (lf 38084235) (lf 30115962976) (lf 38084235) (lf 38084235)) (node (lf 31752761) (lf 6767927609027614) (lf 31752761) (lf 31752761)) (node (lf 31765017) (lf 14525355555882) (lf 31765017) (lf 31765017)) (node (lf 65399509) (lf 17615852953642) (lf 65399509) (lf 65399509))) (node (node (lf 78361) (lf 13769707917376) (lf 78361) (lf 78361)) (node (lf 102083) (lf 14596223051854) (lf 102083) (lf 102083)) (node (lf 118501) (lf 67216956) (lf 118501) (lf 118501)) (node (lf 34560406257) (lf 17623372845112) (lf 34560406257) (lf 34560406257))) (node (node (lf 10351222038742022) (lf 14177456397342) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 20223499) (lf 8739907365280840) (lf 20223499) (lf 20223499)) (node (lf 17074703682788) (lf 8597649457442824) (lf 17074703682788) (lf 17074703682788)) (lf 207147))) (node (node (node (lf 69127) (lf 203659) (lf 69127) (lf 69127)) (node (lf 63794867) (lf 7190139271932952) (lf 63794867) (lf 63794867)) (node (lf 108179) (lf 15348102881294) (lf 108179) (lf 108179)) (node (lf 34557255377) (lf 6203878945082404) (lf 34557255377) (lf 34557255377))) (node (node (lf 46473871) (lf 14182424550424) (lf 46473871) (lf 46473871)) (node (lf 16016939) (lf 7261745772531742) (lf 16016939) (lf 16016939)) (node (lf 114397) (lf 28366108720) (lf 114397) (lf 114397)) (node (lf 64868023) (lf 13080339183664) (lf 64868023) (lf 64868023))) (node (node (lf 7612489329617032) (lf 15420057501768) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 28642216581) (lf 8738942876680246) (lf 28642216581) (lf 28642216581)) (node (lf 30724709) (lf 34420670056) (lf 30724709) (lf 30724709)) (node (lf 197891) (lf 16386402865212) (lf 197891) (lf 197891))) (node (node (lf 14967333) (lf 13218604941366) (lf 14967333) (lf 14967333)) (node (lf 14649952781) (lf 8458845240207436) (lf 14649952781) (lf 14649952781)) (node (lf 62772939) (lf 8599298724896776) (lf 62772939) (lf 62772939)) (lf 203069))) (node (node (node (lf 19149321) (lf 213375) (lf 19149321) (lf 19149321)) (node (lf 32797451412) (lf 7895063669542936) (lf 32797451412) (lf 32797451412)) (node (lf 45591) (lf 15349182394404) (lf 45591) (lf 45591)) (node (lf 9023792654426288) (lf 8175440747327524) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 11415071237) (lf 13426109218846) (lf 11415071237) (lf 11415071237)) (node (lf 17071647) (lf 8458839066191902) (lf 17071647) (lf 17071647)) (node (lf 25475669) (lf 15349186064434) (lf 25475669) (lf 25475669)) (node (lf 33484559033) (lf 8319478382252080) (lf 33484559033) (lf 33484559033))) (node (node (lf 19662099985422) (lf 17070130262094) (lf 19662099985422) (lf 19662099985422)) (node (lf 14114132549) (lf 7261750335934528) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 5851894024521736) (lf 64342725) (lf 64342725)) (node (lf 204045) (lf 17624985036862) (lf 204045) (lf 204045))) (node (node (lf 23801976485) (lf 14183093541960) (lf 23801976485) (lf 23801976485)) (node (lf 11759150178274318) (lf 8882982927523924) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 31871310509) (lf 14317294477324) (lf 31871310509) (lf 31871310509)) (lf 213321)))) (node (node (node (node (lf 99973) (lf 213345) (lf 99973) (lf 99973)) (node (lf 44912271) (lf 17345800108116) (lf 44912271) (lf 44912271)) (node (lf 30253883085) (lf 15349980363784) (lf 30253883085) (lf 30253883085)) (node (lf 12885191691914318) (lf 15970863194124) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 13904191757451) (lf 26886348872) (lf 13904191757451) (lf 13904191757451)) (node (lf 8668436978558102) (lf 8882974874460184) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126615) (lf 16247770634278) (lf 126615) (lf 126615)) (node (lf 13097123769010260) (lf 17616925650982) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 8138247) (lf 28499330644) (lf 8138247) (lf 8138247)) (node (lf 34544647865) (lf 14183100881992) (lf 34544647865) (lf 34544647865)) (node (lf 24202299093072) (lf 29980392508) (lf 24202299093072) (lf 24202299093072)) (node (lf 34560407277) (lf 8175855748545592) (lf 34560407277) (lf 34560407277))) (node (node (lf 22051) (lf 14039212136472) (lf 22051) (lf 22051)) (node (lf 31329723081) (lf 8881880731533376) (lf 31329723081) (lf 31329723081)) (node (lf 31777385) (lf 7330462296989704) (lf 31777385) (lf 31777385)) (node (lf 220447) (lf 17624191786092) (lf 220447) (lf 220447)))) (node (node (node (lf 9705989) (lf 209261) (lf 9705989) (lf 9705989)) (node (lf 40831582257) (lf 8736602387921944) (lf 40831582257) (lf 40831582257)) (node (lf 30253879953) (lf 55343116) (lf 30253879953) (lf 30253879953)) (node (lf 15195230769) (lf 16236883769358) (lf 15195230769) (lf 15195230769))) (node (node (lf 41755279) (lf 33323806787) (lf 41755279) (lf 41755279)) (node (lf 48590489) (lf 8456777481874462) (lf 48590489) (lf 48590489)) (node (lf 56994457) (lf 15971283161130) (lf 56994457) (lf 56994457)) (node (lf 8883537143515348) (lf 17617732009002) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 9857679021583380) (lf 14594341644352) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 13578310213) (lf 17070929539156) (lf 13578310213) (lf 13578310213)) (node (lf 117411) (lf 34418293822) (lf 117411) (lf 117411)) (node (lf 34560402113) (lf 16243326221372) (lf 34560402113) (lf 34560402113))) (node (node (lf 31052353159) (lf 17063674441758) (lf 31052353159) (lf 31052353159)) (node (lf 53843595) (lf 8881057171548232) (lf 53843595) (lf 53843595)) (node (lf 17074703681736) (lf 15961199507464) (lf 17074703681736) (lf 17074703681736)) (lf 207153))) (node (node (node (lf 37556871) (lf 215971) (lf 37556871) (lf 37556871)) (node (lf 48588453) (lf 8738251655375896) (lf 48588453) (lf 48588453)) (node (lf 6128138514200037396) (lf 15349981936654) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32408720081) (lf 8174203796737060) (lf 32408720081) (lf 32408720081))) (node (node (lf 54862473) (lf 15419375140888) (lf 54862473) (lf 54862473)) (node (lf 21586252948522) (lf 8739489411272734) (lf 21586252948522) (lf 21586252948522)) (node (lf 113307) (lf 15350796159024) (lf 113307) (lf 113307)) (node (lf 13237654830239832) (lf 34405906480) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 15899) (lf 14183643782220) (lf 15899) (lf 15899)) (node (lf 8036632260609156) (lf 8880230121902134) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 34423809652) (lf 28625477) (lf 28625477)) (node (lf 203659) (lf 34421659708) (lf 203659) (lf 203659))) (node (node (lf 27554341) (lf 16517139849270) (lf 27554341) (lf 27554341)) (node (lf 8318658068976836) (lf 8741144852742220) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 121453) (lf 8390116636153864) (lf 121453) (lf 121453)) (lf 211265))) (node (node (node (lf 27015844485) (lf 221567) (lf 27015844485) (lf 27015844485)) (node (lf 7664854567) (lf 7473126079240216) (lf 7664854567) (lf 7664854567)) (node (lf 36375) (lf 15352403632164) (lf 36375) (lf 36375)) (node (lf 30729779) (lf 8175853064191012) (lf 30729779) (lf 30729779))) (node (node (lf 18977856170500) (lf 14182426123294) (lf 18977856170500) (lf 18977856170500)) (node (lf 16543263) (lf 8881876168130590) (lf 16543263) (lf 16543263)) (node (lf 32815701) (lf 16246163167282) (lf 32815701) (lf 32815701)) (node (lf 9024343486091480) (lf 17623907620912) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 81561) (lf 17070935568468) (lf 81561) (lf 81561)) (node (lf 5912387943877872708) (lf 8739493974675520) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29151847) (lf 8174062599686152) (lf 29151847) (lf 29151847)) (node (lf 200975) (lf 17623375990852) (lf 200975) (lf 200975))) (node (node (lf 23667758244) (lf 17069311586376) (lf 23667758244) (lf 23667758244)) (node (lf 8389164252632206) (lf 8883534293954656) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34020383405) (lf 34405900300) (lf 34020383405) (lf 34020383405)) (lf 211277)))) (node (node (node (node (lf 75403) (lf 220075) (lf 75403) (lf 75403)) (node (lf 62740111) (lf 17074680295536) (lf 62740111) (lf 62740111)) (node (lf 32401366729) (lf 15352396292104) (lf 32401366729) (lf 32401366729)) (node (lf 63299303) (lf 34421659660) (lf 63299303) (lf 63299303))) (node (node (lf 35990280714) (lf 27431608396) (lf 35990280714) (lf 35990280714)) (node (lf 94777) (lf 13767022252062) (lf 94777) (lf 94777)) (node (lf 23374409) (lf 14523476500522) (lf 23374409) (lf 23374409)) (node (lf 34021435093) (lf 8316590822030374) (lf 34021435093) (lf 34021435093))) (node (node (lf 40185479) (lf 32263460976) (lf 40185479) (lf 40185479)) (node (lf 67470009) (lf 17069318926408) (lf 67470009) (lf 67470009)) (node (lf 47270113360) (lf 29985120316) (lf 47270113360) (lf 47270113360)) (node (lf 17626208790748) (lf 17617735679032) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 87715) (lf 16513113317400) (lf 87715) (lf 87715)) (node (lf 7614145052117128) (lf 7262026287585352) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510503) (lf 7330599735944200) (lf 33483510503) (lf 33483510503)) (lf 207141))) (node (node (node (lf 18106885) (lf 211313) (lf 18106885) (lf 18106885)) (node (lf 63275697) (lf 13767020679192) (lf 63275697) (lf 63275697)) (node (lf 8459670569719952) (lf 28371355660) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 12955628752379952) (lf 17618529978382) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 54337163) (lf 33874059388) (lf 54337163) (lf 54337163)) (node (lf 33468804761) (lf 7190827272011806) (lf 33468804761) (lf 33468804761)) (node (lf 56988313) (lf 16383600024618) (lf 56988313) (lf 56988313)) (node (lf 31780407) (lf 17620147937322) (lf 31780407) (lf 31780407))) (node (node (lf 40185481) (lf 16518897262656) (lf 40185481) (lf 40185481)) (node (lf 5840189336398889988) (lf 17347418060896) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118435) (lf 34415151172) (lf 118435) (lf 118435)) (node (lf 34559345345) (lf 16244131530812) (lf 34559345345) (lf 34559345345))) (node (node (lf 10242569) (lf 26888708168) (lf 10242569) (lf 10242569)) (node (lf 105037) (lf 8742243827507272) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 7331424369671176) (lf 28628523) (lf 28628523)) (lf 207155))) (node (node (node (lf 39657095) (lf 201607) (lf 39657095) (lf 39657095)) (node (lf 64317093) (lf 7472301445513240) (lf 64317093) (lf 64317093)) (node (lf 32939281045) (lf 14522665423892) (lf 32939281045) (lf 32939281045)) (node (lf 32408707761) (lf 6697147352768548) (lf 32408707761) (lf 32408707761))) (node (node (lf 75283) (lf 17343520503832) (lf 75283) (lf 75283)) (node (lf 32801341) (lf 7895339352758302) (lf 32801341) (lf 32801341)) (node (lf 108235) (lf 16246162642992) (lf 108235) (lf 108235)) (node (lf 13237654558650424) (lf 7331842055243824) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 41760403) (lf 14595960645708) (lf 41760403) (lf 41760403)) (node (lf 54366919) (lf 8881054755629110) (lf 54366919) (lf 54366919)) (node (lf 26511909) (lf 18269345800) (lf 26511909) (lf 26511909)) (node (lf 209815) (lf 8176268870715454) (lf 209815) (lf 209815))) (node (node (lf 27550217) (lf 14044580845632) (lf 27550217) (lf 27550217)) (node (lf 16247378252996) (lf 8459670142369870) (lf 16247378252996) (lf 16247378252996)) (node (lf 12815647716463716) (lf 13488094190604) (lf 12815647716463716) (lf 12815647716463716)) (lf 220481))) (node (node (node (lf 7047339141565572) (lf 21917409304) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25684176563) (lf 7473263518194712) (lf 25684176563) (lf 25684176563)) (node (lf 114393) (lf 34418280484) (lf 114393) (lf 114393)) (node (lf 64874163) (lf 8388196248887332) (lf 64874163) (lf 64874163))) (node (node (lf 78485) (lf 16514593382430) (lf 78485) (lf 78485)) (node (lf 25819966622) (lf 13768368099382) (lf 25819966622) (lf 25819966622)) (node (lf 66437853) (lf 14526164535352) (lf 66437853) (lf 66437853)) (node (lf 9024343482937528) (lf 16241715607602) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 41759377) (lf 17072546181216) (lf 41759377) (lf 41759377)) (node (lf 28104298181) (lf 7895343916161088) (lf 28104298181) (lf 28104298181)) (node (lf 62771943) (lf 6485350165793800) (lf 62771943) (lf 62771943)) (node (lf 198933) (lf 8319482677219408) (lf 198933) (lf 198933))) (node (node (lf 31721609892) (lf 15420581003340) (lf 31721609892) (lf 31721609892)) (node (lf 10892384841) (lf 14521856968712) (lf 10892384841) (lf 10892384841)) (node (lf 34019318445) (lf 14318368223244) (lf 34019318445) (lf 34019318445)) (lf 201041)))) (node (node (node (node (lf 99987) (lf 204131) (lf 99987) (lf 99987)) (node (lf 62750351) (lf 6414433812757528) (lf 62750351) (lf 62750351)) (node (lf 32401366673) (lf 34418266120) (lf 32401366673) (lf 32401366673)) (node (lf 123505) (lf 6203738553337870) (lf 123505) (lf 123505))) (node (node (lf 10611334663) (lf 28505350228) (lf 10611334663) (lf 10611334663)) (node (lf 14970393) (lf 15416289706014) (lf 14970393) (lf 14970393)) (node (lf 31769177) (lf 14524550246442) (lf 31769177) (lf 31769177)) (node (lf 34022484693) (lf 17620146888742) (lf 34022484693) (lf 34022484693))) (node (node (lf 41758343) (lf 14182432414774) (lf 41758343) (lf 41758343)) (node (lf 35395) (lf 15420588343372) (lf 35395) (lf 35395)) (node (lf 51747) (lf 31733897276) (lf 51747) (lf 51747)) (node (lf 100199534) (lf 17618540988472) (lf 100199534) (lf 100199534))) (node (node (lf 45435525) (lf 12528188943390) (lf 45435525) (lf 45435525)) (node (lf 8177645701662856) (lf 8739769926326344) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407669449) (lf 7331012052807688) (lf 32407669449) (lf 32407669449)) (lf 207143))) (node (node (node (lf 43330181) (lf 199029) (lf 43330181) (lf 43330181)) (node (lf 16518490708112) (lf 16515799769112) (lf 16518490708112) (lf 16518490708112)) (node (lf 42563) (lf 67223052) (lf 42563) (lf 42563)) (node (lf 32409246385) (lf 6203739358644244) (lf 32409246385) (lf 32409246385))) (node (node (lf 7258857692533894) (lf 13424765463576) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17068248624280) (lf 8457464676646942) (lf 17068248624280) (lf 17068248624280)) (node (lf 47643) (lf 14523746509872) (lf 47643) (lf 47643)) (node (lf 65400563) (lf 12668021796912) (lf 65400563) (lf 65400563))) (node (node (lf 24870464137) (lf 14045667956808) (lf 24870464137) (lf 24870464137)) (node (lf 27567426181) (lf 7261199237939254) (lf 27567426181) (lf 27567426181)) (node (lf 124579) (lf 16248993536104) (lf 124579) (lf 124579)) (node (lf 17694793515200) (lf 16245742149692) (lf 17694793515200) (lf 17694793515200))) (node (node (lf 27550247) (lf 30109933664) (lf 27550247) (lf 27550247)) (node (lf 14651005509) (lf 7895482965728332) (lf 14651005509) (lf 14651005509)) (node (lf 65919723) (lf 17618528405512) (lf 65919723) (lf 65919723)) (lf 220471))) (node (node (node (lf 52252295) (lf 219517) (lf 52252295) (lf 52252295)) (node (lf 64320149) (lf 8879676339552280) (lf 64320149) (lf 64320149)) (node (lf 8599858840176788) (lf 14522669618212) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557239985) (lf 8385997225615396) (lf 34557239985) (lf 34557239985))) (node (node (lf 47001235) (lf 26217626654) (lf 47001235) (lf 47001235)) (node (lf 17071647) (lf 7895476791712798) (lf 17071647) (lf 17071647)) (node (lf 104091) (lf 16797529073712) (lf 104091) (lf 104091)) (node (lf 33485083321) (lf 8317829114798128) (lf 33485083321) (lf 33485083321))) (node (node (lf 57750676) (lf 17344739735628) (lf 57750676) (lf 57750676)) (node (lf 54365831) (lf 8742241411588150) (lf 54365831) (lf 54365831)) (node (lf 61196965) (lf 6202225919532040) (lf 61196965) (lf 61196965)) (node (lf 201993) (lf 8319480261300286) (lf 201993) (lf 201993))) (node (node (lf 45438603) (lf 16518482026560) (lf 45438603) (lf 45438603)) (node (lf 14919441935) (lf 8459670947676244) (lf 14919441935) (lf 14919441935)) (node (lf 12815647716460620) (lf 34402748428) (lf 12815647716460620) (lf 12815647716460620)) (lf 202053))) (node (node (node (lf 13764334260868) (lf 21244184094) (lf 13764334260868) (lf 13764334260868)) (node (lf 33201943223) (lf 7895888303269912) (lf 33201943223) (lf 33201943223)) (node (lf 108231) (lf 14523743888422) (lf 108231) (lf 108231)) (node (lf 16808995443) (lf 6486041387098150) (lf 16808995443) (lf 16808995443))) (node (node (lf 76421) (lf 17339227109406) (lf 76421) (lf 76421)) (node (lf 8740696625) (lf 17341780916278) (lf 8740696625) (lf 8740696625)) (node (lf 113365) (lf 15972897443896) (lf 113365) (lf 113365)) (node (lf 33888789738) (lf 13081412925496) (lf 33888789738) (lf 33888789738))) (node (node (lf 115353) (lf 17349552955459) (lf 115353) (lf 115353)) (node (lf 28104298121) (lf 7895481355115584) (lf 28104298121) (lf 28104298121)) (node (lf 64872167) (lf 6485625043702792) (lf 64872167) (lf 64872167)) (node (lf 211225) (lf 17623916009552) (lf 211225) (lf 211225))) (node (node (lf 62743211) (lf 14596215711822) (lf 62743211) (lf 62743211)) (node (lf 15187877449) (lf 15347295998984) (lf 15187877449) (lf 15187877449)) (node (lf 8882986311850156) (lf 25517651980) (lf 8882986311850156) (lf 8882986311850156)) (lf 218453))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d88ef212185821369b6e1879ab615f805a09381d138adb5a0759b3e1ec8b16332849e6cb8e0b38285826db4e0b6d6842a7f74bbb07584b66cf4a3f38a899a38e41d76d69fbe6e39ab62ee81d628e8a3e2a99b7a7e883d66c1810a0ee8f423a48ec23829fc26b24e0b6ad810a291c05a04841d72ee87b26c79b920ea9b82326982a1ec9b1e7ef9b8e291807e6b280866de88960ea9b826d6863e011801e6e48bba2b2832660b83766bc8e0a2be8b522d386ca365866e3f081d63a99b2e421850a3459b6e33685862a18b866c14a476d68bba7f983d66c19fc22914e0b2be83622d380ba02f8dd236d8921291dab62ee9fe60f59b06042831e6d69aca01685861648a467e94d9b3d08e924174a476d69fbe6e38a4638298262dc8b76262900a3ac90ce3914a472ee8aca6ad87b26c79b5a1809fbe6e39fe23669fe60f584aa6c19aca0c7810a01685b23e28f8e3e48e923a78ea63d090823b383ba04c8a461db8d1a22488966de8fbf19286a1366cbba1ec9b1e6d686027ef9b8e011808601f9b7a6b2863e22585b23e38e9e3ef908219b8d1e1b28d963669b826e48c9a2d65fe314b9fbe6cb9fe27f9807e1335fe32ee9b5a0f59fdd2eedfe2021864a1ec9b1e6d686027ef9b8e6e18e067fc83422a68bba1db86a23be88922559ff612a9b2e3379fee3465ff760a9fc52eec7b26c79b5a1809fbe6e39b863819ff20d08a9a16c8f8e3e48e9e3a990824158bba2ef8a468015fe31ec9b1e6d686027ef9b8e6e18e067fc83422a69ab66de863e018878e7fd9aca12a9b2e337a00a19a86ca7f88ea64158bbe30f8c5e7ca9b82803caee2d45fe36de863e6ad80626e1878e7ef9b8e2a687b26c79b5a1808e067fc83427fd9aca12a9b2e337a00a19a86ca4218d123658d9a6e08b562be9fe1802dfbe6e39b5a6e18e062a687b26c78fbe3f08e9e3a990524218bbe801cd1230f8c5e7ca8d966e0a0032bb8b4d7ffcfc27fed0664215ff71e3806218f8e062a6889616c86727eb8f8d7fcdfbe6e39fa27f99b7a01f9aca2259ff17fbd0823a78f8e16c5fe71ec9b1e0c983462af83aa6e041d706c8cde0c88fb63f08e923a98f623bd90861218d1615181d57efdb5a7ef87b26c784ba12b9b3e6cb85826db841a7f8c3766bc5f976ad9b7a1ec9b1e0c985820f29b6e2e184266e187a67e55fbf7ef9b59417cec20484eaf3ab905d3cdd0aa3cd5f971e39f957f6caee3708b4d3cece9e3ce5fb72fc8b7e2e089c50d7ca86010835e2a1804236382461494f4742b8f451ecc7b27f687b27ed85866d65fb70fc9b051ecdb5a7f89b6e1ec9b8e1609fb53dacea63da5fe31ec9b8e6d683f67efdb0612b9fb97edc4ae6cb5fa704883ba592dfea3b04efb19280862b586993aac64a0218ad61a747b36bc9fa66cf87b20e19b81301ceaa3be47b31ec9aca7ef9fa26de88962a99fe26cb8cfa0c98abe0d180166ad964a7fc9fe67fb9b06380810a301876e7ed5ff36ad9b7a60a9b861e9878e58e89fe2305fef7ef9fa26de87b26b288962af9fe26cb83260d19ab659280162a9831a7f99b060429fb61db8bfa2988b622d38d9634783ba41f9feb42a8f417f9cb860f2564b6d69ab66de8cfa3288cb66e187a6381878e592963a27f8e397f8c31a1ec9aca7ef9fa66cf81b233784de1218f623a48fb641f9fa26de863e2a9806a2258d1619b8d9636686ca6e09b9232d8b597f7c58e6c15fdb1009b6d1ecc7b26c1807e7ef83260d19fa66cf8abe6e083860fc9af11ecdfc26d647a71ec89961e95fcf7dc82bd7efdfbe6de8ad60f69b866d69ab60f39b060cf9fc21639b2e12b9b8e2a69b8e3819aca016810a2db982a7f38bba7f5c1327f4d05a3b4d0163b45fcf192876e1a686a27f2c9567f1c9fe22e5fc312a9fb97efdab60f39b0604283da6e19b5a2a7878e7ed9fbb1639b2d7edc06218f84aa12b9aca6e3889604c86727ecceca7ebd08e3ef5fab04281317e9c49e6cb9b5a16385826c183f66db5fa30c980862b583453c9d08e3c95f9f2a880660ce503b3a7903a2925f9b2ec8f4242a904d7e5c45606a93712ffcbfe2948c057e4d0ca3c35f8b7e49f8a20287ee5015f937e293da1fd93cd7e3c54215594857e2d3e64fc87fe4f2562f2c8962d7e1c33e07f84d57e0c2aa04689c53f5c612426909e3e94b5f41d8fd52d6cb5e2938b597dfc37e0d99add7d6ca127d6599f1c486f22485867667999a2484b8f619986a248473f2e38c390acc2ae0b682b201047331cf88f21cc5f7b19288ae2b386a12e3cb8e2e289c57ddc96e0a35f730a982aa0105f6f4079f6b42e8ff57d9d0ba4074feb1d987e53add0da1f08eb63fa5f632388e417d7ca121ab875620687d97d6c6ae1f85f571ab8a0e20a87d97d4daea6c383866c85f4f3c390ca3bf5f4b0a782ce7d1ce423fbcf1a40b90d93eecfba42b8fed0abc2360ab82d97d0cbca2f98a857cfc94e1518da57cec5c67cb5f373138c467a25f3324a89ce2895f2f08882c97cadb8a6e18c4a6c75f272508a1d) (ReplayFast.packedGroup 6 0x868dab61844f0f2338f0d867cf9e183619b37e8df62a16197267a1932708e353f4d09e3f4618f2528261862c0ce4db615f8578261861c7ee58f618336a9092431d0ca431617f6bc8da9813cd86350a04d85ec5d635e8e4185dc5da80be02e85cc8ce2329f4585bcd8615b8ded85acd4215e8de1817cb9e817616724f85da80b607b28586ae20ca079858c542814cd6e36a5fc3257a051227c87a22748b37f090991a0c8b281a86822fe4f0f1848f9e3e990ca4278f0e42682ca857c8e236a615b153861158acb1e2c99629855c6a61b960af256a0ad854c5321168611853c65a1b76147132a146133612b1738d6a1538212253a12a4316053356a051852c212097614701f83453ffd02e3ff4fe34328fe1850caee30e42671169381095c266233825582bc88282b606b220a06960ac88260a50773eb861541cd07641c613f23e891e379613b3608b2e37761372c78da984cc36e6c360af34fa0ad84bcf9e184605322089fa8145f5374383b27d4612b4328f9e4248efe1848daa0eb8261849cbda2808e3542dcd6a824451b14690b56b2c5be084860a6b29f953e8dfa63e860931769f45082c20a82461232468916147611f397846e18d60cb275a0c9431d0c6390451b42e9095145c51624785197d1df460b2611b35688b9845c5ae182611335a85c27f8610f0b29aca1844eb71d18c163ad8e49842dab6183610735a8e41840cd6a36960ff35a9f6583ec93e6e2c9d66e25fcb2209fc93e1d0ba3e160f721e865a2264f734328f71818e0064244fb31718fb281860f380886117f1c8827f160ef43290c67fb60eb22081f225788b97f0d09e7f060e7283885a2588a357f0d0222894fb33c385ae7f04faf3ec8fad809c9d616ba025838d0d63f9d0763f960df2818bda836c8561ea60d735689fa38b60d3177a095833cd6e175a0cb390a00a2895b8f176829e6e34a1f24e881228760c72be8b51389cb2e389a0c337d8e2d82fc83e1f860bb3618de582dc9ea2138a35389cb3a3898a8582cc8de0964e272f08dfa38960978259f2d82bc9fa22e60433e78faa432902e3c3902a81082c982adfe6084a0a740c82ca3c7cfb23c74f774278f75828d09e3c0609f2e99f21826cd8235f8a85825cfee7fb609307a8041823d0ba42d8e19822cf9e3ea90ca40b8f0e40a82ca821c97e2895fdf1729fde7fc5ab76ad90c5820c216174a07d80de0363c3607f250829e812e04a0b2601f2ac8b513c6cf1a807860d81ec1621f6607722089f622e607328182bd81bc88222e606b19d88b1819ca0620987561e860630889f95817c7421eb605b22088b1815d02e40a605307c88b9813c56237960278098a25812df4e09740ff0849f9503ec0fa00480fd811c9ee38b4e972bb8ab23a560432338a2580fcd2a3528a8580ec5ae3856037432901980cd01a176829e08490ca3c382c980bca2640690ca6e3cf0e4319b8d3dfcfb23df602b7cca027182a02340aa01f40b8fa9806c96a2d18ded7cadf2a3fd60177cca0137fba00b406a00743290c57fdca022f68e317fccd7a1728e417fbcd7a1778e417f9c9422895fe33909fdf4319fc34328f9e1825fbf2758e167d990b623290ba7eed01e2895fa742e90b57e5c5be0a782c93f3cff642e8fcd7dec87a24a88a27db9f317d9ce1639090b67cad0ba4335b8f7d882c96e2ce162899b877d990b56e0cd2234e8a856cbd02e3c65b1f3699af340a902e4285acb3c39ab74328f9d60bc95627f88b560ac9f619d88b5609c55225382614bfcb0e2c2892102fc32a2c380bd4bec3c22a14f07428902e3c1508b2ac8b4d421cab62d34ec742b8ec63ac50832ae999e2d5505f32890472ac8afa2d34fc72dc8fc102bc0ae2484f934198f913f0c10e0ee4f8f2828e2d3d9dfea3c84f634058fc50cec3160ce4f432bc8a853c2c6b60104ebb18f889619b4eb304181213a9cc3e2fc4e9f6678b513a5cc722d44e8f0c58a960ce40bf02f836137cc0827de4de337888f637c4e2b4239045301d0ae3b14bbb3a3800d19cce96003461f18f8aa62258671075c61e0219b5a00581d66cf833e1279b2e1639f966c14baf42a8f611ecc2621a8ceba3c2461f6e49fbe6e381d66cf861e33786a1187c1d66cf861e1a8c49e6cb461f38a861e7ef9b8e6d69b863818a9a1ec9b1e0c8858e1609b066db86a22af8ad66e09b7a317863e2eb842a6e246a36d68bba6b281b27ef9b8e38a9b863818a9a6ad805a30188922259b7a19286a22808e363a4c9ba1ea4c0734681da301908938ac1d66cf9b5a0c98aca0d183d61279fba6c14e0b3d9908e3d2461f0759b3e6d69fbe6e387b26c79b862a68e061878e2a6e08c5e4bf92fa1279b2e3378bae3829b892ebcb662b78bad38ac61e7ef9b8e6d69b863818a9a0759b3e1ec8abe3758b4e1278ada2bb9b2e6e29f2a0c88cde2d992fe2ebcbae292904e42a9035187dfbe6e39b5a6e18e062a68bba6b281d66cf8c3e38a9b823758c826e2849e2d99b2e2eb832233781b241390523a48e9e)) (q (ReplayFast.packedGroup 6 0x80de0368ab62e72808bda1e762e33428da58b7c96a2d187298b6c85606a62d77e98f118b4c11601062cf2ac8a3d8b2c17a1f94fb74028fb58b0ce5e35086368b08a3d847c5e284762c720887dd8b0cca237862bf01e8fbd8aec65227162b78159f3182fe0be6bc9f318acce6a80662af2738a218aae0367cc603322c830a80c62a70d480418a7cf767fbd0d27fb628f2de8a8580cc8b280ca28d401d0063d88669876c01687662937ec866980cc8b28a988b28a7a29280c9f31891c29e89162a70c0930d8a8c5e218d629f0c082e64ce629b0e49d898a5e29651d8942595629724d892a51e62930c0937d8a3c3024de628b2b1869985bc22285b62870889fee8a0cd7a23990d189fc6561eb627b1d787ad89de05628962731ab87d589bd0be89ae05628a626726f87a9898cace1a75fbb7ee88a1897c69e2b187a9896c2da895c16a05c8041879c756879625388c8e3585dc29e85d503730c9035893cad63ef536b3f9902522cc8b20bd9369892c5d20a79f2d891c5da86a624330c87d5838c7c28388e3d82cc82e88246eb1ba86e6225a0b188fca0a88ec2060af6237237826188cc9ba1eb622f04e82d985bc29e85b622b3508de1889d0d208588e5888e19a271621f2458ded7fdcbda3a49ff5886cd8a1238cf5427c9528464c23254909d1d8ca861d88c221f562173088a85884cd6a38f61c32998d5d3f3cfce226423b08ea1c12e8cba2383620f19587a5814c546814620b1ab87d9881c95684662031d787a187fc216151826187ecd6a83261f72b08bf5426c24642661f32598e6628d61ef2598e5228d61eb05987dd879cc321f761e333e8e35877c9ce3429f327dbdf6e2265fbb7da9fb9876ca067f361d78388e45874c89e7da901e288500340090d908dc23601061cb2508a2d871c11e01061c312281c186fcace1a661b31d587d585bc5d27d161671d187c584eca227db88a1432d0ca23060cf2ae8699824e092367607f33e96157e7d0127e7a07e1958cfa23060bf3429615824c8da1b7607f2c68dad81adf924068a2d7e7cfd24048b1a1b788da36a5f8f1d187c17dfc0821a65f7b3b481357d2cd8637a50cb3be84d542ec6ae1ca50b701c807a22d50af02a892142ac68a816509f2798a35426c23a010508f380a1bd1a0c8821a04e273938e250acca160ac506b0a790b5419c29e85950632739f79410c93e833503f1769f4940dca1282f4fc30c68fc140bc54e7e350170de9f7d0c5c3167e744870c884850d3c31a0d343bb0c783b919ac63e19a466f18f866d199c63e19948a321e88a1226c87a226500340b90013a6d08e3a64ef34238ef13afd08e3af467342b8671239d09e239501342790993a8d0ba3a84fdb4328fd93e0d0ca3e04f9b3e690693f2cf9a3f24ee74058ee53bdd0663bd500b42a90092eed0aa2ee500f42a90613b6d0aa3b64a4b40f8a49402d03629250074108a49262d012262500340389893f6d0062624ea34028989239d00223947533f68751003cea20034e9b3a6800d7cfcd6a6e3c29e824582f25589f681a561735b9f3d584c97285b560b220982d187c06a1874fc70c78fc53faca123fa469319286911a7c64a1a74cf72228cf5070c88e07043470c983450d8c32a0d84a372838a35230c88223048b722088b522fc88222f476b19487691a5c64a1a5469b19286991f6ca121f646c719386c50f2c32e0f247df28487dd1f5ca121f547e328487e11f9ca121f9449b0cc84990abca160ab48b322c83064da4f0301e87a122cc8b23c09369581c24217a82db28582d9389ca0a3508e263784f035828f0258188bb25688b9583ca0a25a8d423798de238b8d822d0a1993c0df3240690ca3c048bb27f888208188b9580cc16391552b7cc946b406920b4329b8d40ac65a1b849872038ba67bf42c70b189861f148bb35388b91ecc9421ec9f313fdc7561ea47b31ec90313c1c21281f4f036e382e254a4e3b3938a0a350a13a38b8e3a86648b3582946a5848f0658589d686c89d6155894222c8ff62898f0240a960e40b8b1e4288dad481e0623694ff73429606220a1c13c0c8b2275855625092064828a263fd902a408960640b909e22089fe08190a23c088b68708dae36986862c588e209880c64da88621ce86b67f348b3275855625089565818d0a580960e2c788b1580c9563fd96053c1d61251aa1c63c19601871d60a872a11a87161cf0d58b11872e1ca58261af06780f93c1cd6a3c1821286b61cb255a1c75819f3240690ca6e3a1af87195293fdc87a27589427cc901e40a902242e902e4278ff64288f0286b61c70b89369870c9fe33e820622e61af1558d0a2268da636b86562388b1609880c686b8731846c9fe220820684648b322c8dad38ecbd23558e3986fce823858b4633e8de986ec70224860b7283a0b586dcabe2d461b3580a15f7f9902a408902e42790a23c0a15d86bc8624da615f25385560338b2685750b708490b53c1c94e15580ce2c982623c18da986ac2120b261a73508de5) (ReplayFast.packedGroup 6 0x10681aa0f9811e327804290a845a94091a647d8f064ba58df8078a0e285a3fa8fd8206652832a07f81e60c489aa268890a23ba50a06780a603d98de93b872a106864a87158df029832a8078afa8f098de67c83be106804267a860290a59f326a89a20f9811e010a42a913845a1808c9a61699fa67c87824ad642b2838a1649991ce54a9261652c34a6799a1e90a98620ea83a610c84366529a36606989a6908fc68f08f4e6898ed2943c0623ac650b060a4458fee3fa09ea3f5941e40e320a42d8fec91223ba3f9940c6020e9981993fc4aa14298d667a839a60764fb243891262ea4f712a852192bca1617b999667a83760e9a4ad93cd94216399cd645d916641837e67f59170dd83aa64564ef67a83aa69564eb12aa3f5939ca6a0d68041938d8c660083a266a64df903a4ce112a4db2be8361935c90a23b8afa327872e2d564d32838e7e67164cf029809e112644f9139a51932c39668d601f170a4c216d89aa2438912263a01e9328526147832a0d4848a0af84aa07f80420ef83dd932c90e244a3f612d84a207f81e60f7852a0cba2a70efa2a5931c9a6283898e900ce2e9008e35807ca1617691cd637c9a226387a21eb8722215a01d636d8da637838e669878261358df616878267e58db61087826375867242890e24488ee63698660e399f1930c5d61708a16176954d92fcf4a2b9809a3ce834d92ed8c664c988e66d805e2aa8f673f18f660ce58bb62e998a631836a63e58bb92e98ba0e3990592ec3760d998cd92dc36664a64b3382848592bd912607a4ab2bea4a702983616a0cb6e0ee5a0f6a083aa68364a30eb97f1927c62e671649b18699953e5c5b20488ed23e559276848376649649738199b1921e4969219835925c3ae0e999fd924e48e63e98020db98c5923e48e0d9837a5fc648f5fd839262e648b2d98bb1921c3aa0eb9811920d8d26648366643647f91f83b20e698e591fd8360e797f191ed83e0e698ed91dd91e38199256a2da7e3819a898bde2f6117630f8c39a5191ce47291d98ba0e5991591dc37e0d998e591cd8c666a837263e646f161993191ac9aa263a3fd88ec9aa263a23985bcd7a85b646726388ee12a84ae81b58cb16098c9918c6ca219645f119a445909e42666485f6662645b2838e868cc8e7d915c9d685d63378cd8121914ced23ac644726a898e91182bd913da1a18099c5912ca0e3888e81911ca0e28581ee0c4644300a8a8590fc90e2448a1617b8432148643b37a8e7d90dc5ee100852190cc10e0ee642f2698a0e2638e823a18d4238d642b643841a687642717e85fe67964232dc83b9907ca0e39d85763a0641b906840e1009885906d89e1019911905c0a6010641318899c5903caee2848b7a31c8c39902cc3e8f264072f38a85900cbde3a163ff12d82bd8fec1ee0a363f726aa3f326382bd8fbc4c20af63eb37b8de62cba03d8abc92a8ab63e78f999fe662839663363e78f999aa0e798c58f9c38e0ea98e58f8c3960e89b0d8f7c96a25c80f509ac26a8cb63db0189fb319a9fb204963d704283b98f4ce5686957831a987fa1f1574b5d2973a1fe97818f3c80e20088125cb574b1fc88065d263cb2de8bf18e9c0a209aa3a58f1c95a27e8d3e8164c2b30a86ba1f56223280a2218f0c71a2ae807a1a763bf3ef872d8eec93a1fe8a218dcc93a8dc60a724e8a2d231c8c6237a0a628863b72008c168ed8e3e23288da288936a1f063b743590da3f9a0561f088c628863b301e8aba1c686998ebcb862b283d62fe63ab07c88b58e1e3867339c9e0e09add8e1e3860da839a6bd63876d0836e7465aeb27e8a023ef56732b18ace28f562f58b83960df83ae6b3562f58b83a20dc9ae958be3866b4562b58a962e59c63a701c80f58e8c4d68e7c1ba126639b4bb8b1a4a3639709e80e98e4c2b62715caf0dc837e72b5d5f1639d5d84ec92a84e603724aa0358e3c9d285f638b2078a358e1c38a723617f24f8b1e85f8a258e0c93e289637f2748a218dec9fe81663770888d6e24f85de8c0e302804e01228963732758a218dbcef6076636b253825d8d9df4238c63631d9804160ac95660a62ab05381560105f2f8aa9f2d8d7c6be05687d98d6cd7a8325fbb2739fb98d5cd7a1395b1f6c78a258d4ca028d3cbee38c634b1f4886d1f2c7f21d187c98d1cbde38c423f3058e4908dc23e08d63432e78e198cfcba6386633b031872d8cdcf263b263332f783ed8cbc1b6092471f24f871d8cacbde0f8604b084a0498c9c0823ef60638188da91c7c93225394fd1bec71e1be89218c8caf62bc89218c7e31e1f657c354189425f0631f10f87d58b3cab68b3631b20687a18c5cd7a8bbe2ee2886313085825d8c3da963819aa18c2c65a22752074818e416bccda66bc8a218c1c94e404a0a236a88e2097630325f9f458bfd6168bee06285e62f73d18f55582c5c6088a08a182468721281a9080c68608096098afcde22458d4a1cea2be1ca62f33558a3d7fdc9ee2139ff58bbd0c640662eb2cb8de1))) (q (q (ReplayFast.packedGroup 6 0x60f839263b4f5b23998de1ee85761569056602999260d8f5a91699960f5a46d60dd802631a4e20db98fa18699929168f92671580b23998de1ee8576156980a0fba48e5fd8afa2ac8b4e0d8a4d62f8801288e8fbd5ffc3c20efa4e691083615fdd7f660d839263957f70e5a4a1415c7ba637898e269862e38b4f932be8d193d5c4422c18c39239c8e63cdd8de92787b9239c8e663787ba1568f5692a90565fda30e3cd861a3e457f7637862e1ee505763787ba18b98de1ee855a23989a62638e2e8ef861a6974f573d58f5b1ee861a6374f5741588e663787ba15c855a26a89123d6837e5ff8f5663597f664457ff63787ba15c855a26a8912634990e5fdc3260cf849e12d80a607083625fd83be93957f32c183613d5c8e64158f5a0df98de1ee855a17c97fe602a472610841e108988263a8c521178f5630198ca12897f20168eb1602e46a1ee57ff63787ba15c855a26a89120f783260cf849e12d81c25fd858663d57f7029836203a8b06939814e1134f5b63787ba15698e668d9a565fd83d63d657f7269898e6a28e368ef505763787ba156833618b8f35239d8de1ee855a12e88e6664a482634a4aa93248e741587ba12e98de1568f3623957f362983660e598aa92a98b5415c7ba12f891226a84a607084ba6378576156898e23b905639797f291c832a02983620f78a4e2998a6a0ef8d5e42d80415fccc9a0fb50571ee84ba9078e220fb4f3763b83660e5992a92a9a8d239c7ba12998de660858292647bb637890e23b87ba3cd83260cf88e637a8dee12b84c2415999266086221609995415c91226a81c223b890e37b991692180a6188a4ee147836293983be90aa4f20ea8f5b1619961239d7f241598de3d685e22be8362029841a90a8f361ee890e23b862237984ae239a4f15fcd0566378f5a1788afa0d880a610c8436106980264c99b6623810e3f18f4e3b4984e5eec04a04850576378f5a18899c6637a4963d6cf36637890e23b87ba8f4891218d8dc23d6852690a8f92916a4768ef99ea0dd99113e4c3d690384453d6d8de1ee86363708f360d0832624388ee8f489a62be8f5a3e4a42a0d8802a02ca3f612a8cf62a183c2113a40e415a3be1619969415d99667a83a660750471d1a3b53e4e01e3cd4f5b3cd8afa243891202999760d84f371ee98de8f998ba2b68afa0298362178863637084d609e80720c080e91eed8de1eea3e662e8afa2b680a60d885e218d83ee346cc9a4224adb2b68d1a631839a6004d1b0e9838e5fc4adb66298ce0e498111eed8de17ca3fa1ee83d62b68d1a650985a0428f36645a48667f80a60d88b066838b72314a2f60ee4f373cd86226864f373cd8635346cd1a8fd4f379038c9a4118445346cada0dd83a60ea87ba0f5a3fa90a84aa34685861609939346cf3616399d260299da34699013cdd9525ff98f66588d1b10ca4dd2b6c7ba0f5a3fa90a99328fd84aa1639981239c3a660f47bb1ee88c726a84c28fc47bb8fea42a0d0832663785f2269890e26388ee1ee8892919a05a33d864a2318d1a2b688e668183766474d1b269898e38da42a2688a0e18d8e7692b8a860f099492b6c41a0f948e7645992691d8a9a23999ce6418cde0de8d1a6049ffa1c6a3b24158b5a1db8c3e2ef48e70e9837664097f6337871a3468b5a7fe8c3e3d648c723b898e816864a24389a633da06e2248e3690a998a66f99b26608e062a68cde8ef8d1a665907e3cd858e64c83c20ef841a2a1820a63e8ada02384de0d347bb637833e0d0a3fa66a85b6269898e38da42a9048f9292d88c618889a62638e361ee9a19231ca0e28596ba5ab952a55947bb2848a0e285854257a97de5ee97d28928d7a0a78222273892a21e8f123c58ea223987ba2314f933e48b4e645a4a69216497188a4953e4e42a17c86223e46497686837664a4f938c38c3e16c8f923d6cf5a11759ab269898e38da42a283863639da4ae66aa4968ef999667a83769319911925e4d292599bd934e4c691dd92691d8e060dd9a05931c9a2242898e23b80a69218cb22d5872e1ea8fbd92be45a92ba3be92de4b63819a060ea83766a28afa64764b768499260ea8afa6a264af67aa4ee0dd8afa64463bf285a3bd916ca1666599be66c8e068efc5da175956566ac3628ef991666298fa0e199a98efca12268890a285898e23b8c8232c8b5611184520ef817e1ea81828ef642b66499e60ea83a60dd9a36606a4aa64363fb63785e2807c90e244997793a851d65ad9763819969652cc262e658df8078a16637994a66585ee158a3f612fa4c6934594b652a3f6637a01e242890e24488ee12d84be0f7841a10798d66968b8e627a3372aaa1c701799fb04199f38cd8339652d8de8078a1665285ee158a3f612da45a92d98ed652d9120d9a46a63558df8078a168fd98de93e85ee92ba4ee66558df285a01e637999266585ee142841a660858e64c58df0caa3fa8fd8a0e28581fe08181e6071831280789aa268890e24498de921a4ae0d4a4fe147a43e) (ReplayFast.packedGroup 6 0x1b74da336888ca36b5a8f30ca2716a2c29e3f651c713584c633a84993fac16e3fa51c347091c601051ff47f92020105a5f07c9fc568bc5c216b9a2d696cd6a1739f65695c166690c8328825a3735a8c168385a2f35a89da3429f65689ccfa687c9f2254820681b5a1b276a309684c9e28cf5a0f3969ff5619cb866195a070caa4e55d2e3ce5d259ff2ad9fd967ec0728e559f30e7a3e167ac9ce84e57c31c797c1679c5768b059db24aa1dd674c94e81459cf281a0d966fc94e87f4753191875160dcace60d59b727aa38909ac0a209a59b3281a20166ac92a273a1d1610c952610599727ba1ed664c5c2841598b173a02d660c7e21f786be8d84a1f2878812409907231b59777e49f960a788d63f646c702a86f61b1596b19289fe08188b5658c5ae8cf59537839be21e39e01652c7e6219590f192864e29a8a5a255990d650ce5664ecd4228f593385b924148dc94224d92d548bd22e48d592b192865228188561e8522f4858ba648b592728198ed632c9fe632591f25489e68165917194864e20e81661f65913192864e29a8a5a258885e643cb4e1ca590721298b5640de4276e837674e58fb19298c963dcdfe27158ef19286521eb58eb7bb9dba3129ef1639cd6a8bb58df21287a1636e39a4ba58a321898b5405d62e628901672783926bd58d7118a2a1634c9c23e358cf1fa989e63398d21fc88064a058d34a787fa49f58cf19286528b958cb257a3a962dc64a19380e625b872d62ac64a1948a022f687ad629cbde28f58a358b9b2272e836e743589f192864e8b7589b25ca04d621c95a620c9fe22d587f25c88861938d8608c892161ae0360b258670f48bf9618d2561969261616c5528da415305487661f650bb20b90b9610c9e622d583722b869d2e2caee2e28a85607e00a85e581b3c798134378e45600c94e8bea0515fdc2fa80c57eb30b8c262a147bb12887ba22c4f5b2c48a852e3cb9a2a149ab283898f3758e85243c0a603a490b5fda4e123be08a18448e7274a17512cc92a80444a323b84b212885f2242890e8fd88e626384aa90f498f9428ad9243d8966268602623490b17ca44623b84b2128818e066989e62597ea3d6839a62048ef12c84a217ca426911818e62585f662644b312884b223b85c262748ef91a84b217c85c263588ee911981e063839266544b326a898e8ff84a217c84b2242840e620490b17c84a212c85b624298365fa836e906490b17c84a210384b312c890a62388ee600836e10c98f9242c90a0e583920d998a25fa9812621490b23b843292344b3285988263184b217b48ef2838a160a081820c444b32838a1613d855e0c4818292344a317c8a0e12c981a1288e7e1588dc628585ee93089aa26382be12d88ed128d81a12c813a17c87ba26a89a62438a0e244898e61082be12f84a212d8cf638d88ee930856214a83563a1832a32a8bc231d8bd22a1844e00d83c923bc90a243891223b8b8e696a336635584328585ee269898e26a82be12f8e3612d8a0e13d85623a18caa326a47160fc05e67c581b12c89aa26382be12d981a63b58372838a160a0819a0c4581b61f89aa263981a12f82bd606e3366a8581313da4a912cc4b26044f5b8fd84aa3d6581317c87ba913a446066a3f6604832613084aa8518abe686983e0ec9a8d604e47a686580b0a7a1a93cdc7fa82948c72af972d12cc4b2231813a17c87ba3cd980a0c98aca6048aca1ee972e911890e28388ee06aa3f632984c237a8e85604cc9a912a3f612aa145602c13a23184b23cd9812602a3e6633805e17c8c9a9129a122aa99f9602c13a23184b23cd981260298d20e39991602c13a17c860262ea3e69418c9a91299be106a4b93cdc5f26028f35604d85a6138602618580b90ba4461ee980a32c8abe5cb81a9602c9aa263a3ee269890e283898e23b8e3690e572f01d83453cdc5f23cd8a1617b850a62e4f37268898e17ca4461ee8ada06787aa26a890e2448a1613284c601c81e637c85ee148832a0d4841a047986601098da48544b3231813a17c8f363d6a446069819a26a89a6242890e283891226388ee0cc82be07f81e612c8e3632a8e8637a84020308ab226a89a224288ee0fd811e0108a6a192872e2d44f3717c8a0e3cd8e813d6c90e2448a1690d4f3717c847291148c7231986a61685f661848c7231a42623188e766599ea1809a1d231c5f291188c62399a5d231c19a23183363cd8f5a91f99e93d6c3363d685f660483a267f4f5b91f99e53cdc10617c8a0e32d8e863708f36679839a6064f370178f362aa99f13cdda5a17d9a11231c1a606685f21ee89a2242890e283898e23b88c632aa44a3a18dea9418ab23d68f367e8872e1e88b52415ca622fe4f3763585f663348c7066a42e3cd8cb6231a47e6334f37269898e38d8f353d6ca12268890a26388ee6069a2e6349a421ef9fa2689872e1e887821b4972d3cdc90e28388ee39f8e8232d8de9239da1a17d9a511eec7ba118a45d1eed8de1ee88e63d684ba3cd862e)) (q (ReplayFast.packedGroup 6 0x114649f2f8847a0fb645f2ae8b4d90fc0b20d8643b174a0a93c0ca0626f8f027dc63d326f99cd02dca0626f9f721a387a102bc0b602b639734da21982ac9d682a62e324ca2e1087cd0a08763070ed8449897e376528616789787a141fd00a41f615b16f829e7ce980a5284fb32778d0a80e4b6b3ec893e41d901e7e9901a3e09f92275829e16f85ae2da59771d588261ea4e0b071a3052dae03a65d9f9616982ce1688e1a33f8b6a086810e382848582cc13e4c7608704e82cd808caae0ce4f1b3c682c96bcc93e1738d6a084a0da406a0867d15a9f24f9075696c67663250bb277a03942dc5526b24fb314e8fb13e8c5ae3e88e153dee02241d44e735b82221398f7a8159b2e42d50a346690924289f9281590b78219f39425cbe21ea50772758a25400c93e6bc4f0f41d90a5382ce0a0ee4eef35b853a171822213a8daa0df86112d7c45a185421f202821d1b0c53a15494a11aac7f2859413f1b082fe04f42c719682c5087c9da1968b1a08742c724c89da22641f327f81f20af429b3a29a9d0a5c45a2c7854e3c3421f2518b5d04fc6c204f821e0a59fc2504887a276829a1738d6a664900240f90de1d0874604e8fae500a0b2508845a856429b04f821e0a586c27f094124f58932153a43904fc13e0879a5a0a5942a50494222788d0a92b42970bd86c1087e39642586c104fe3961b0824e42d90966969a5e25b82f650a914245294122788d6a814893234290ce43490d6436a3d27da87724048fe66cb889a22882960a68d9e195806a1df81d22c58eee42e8bba500821e1aa813e0b15a5f0bd93d5696e3961b090962579a5e33e82f650a89e216b9a5942de3961b086ca42590b690f89461b089e2173a1064339f6a0bda45e504643f0bd942987bc9e280e50b71db90b60a782f6834939942dc95e27f9e4242d81f2824c232157828d425c2f64ee4d573558d322a146c38e586c2824906a87b830642593221d1909e4c9887a27690030a7900187bd09641a830687b932e0a78d6a66490ce4348fd26e3903e23388de04e909e4c98dae1d09f564c68b1a202a14d87bc306425906a27c8e5a20d8c2228d932623c887a2768d6a0a7903e400813a87b60938e5a49e1b0509741aa4a290f4ffb258882a28d4b5f2268ffa7da8b5e425a0913f5cb1e3684b973f58da51dacb961da64a30c1a49e41aa4a268b932592bcba68f4c5ce8f464a3278a49e173a1064339fa66878cfa80e649f41a83064c55e031fa9e013c2c64e3c264773e9861191bc5522538d6a17392058e2c6ae8e2645f342a0f58f8cea23c4519b35b853a36946c341a829e8e5a45e52c99924369b2e51ea476545a3e252c854e28294b266490da6cb90d24048d6a466919e7e59f4e233845690b8da62c58cfa116932a54386c22f78e351b0cdf62708bde282a46e0fb82be0ef833e0d081e6010a19a5fa83521b0647766490ce7e98f861db89e216ba03a68b85a233e94fe120a475926cd8a5fa64971d18dad921c1c6921648f28282bd921c57e5856483266a33591fcd0a385647b26f82bd91dc20688e84d11b0cd8e1b08b1191bc47a0f9646b3548bd238d646720c9f59400d002664645f16f94b1916c0ce098644f154a1458e5c2fa8e5644b4bf8361911ca5a29a8b4d8fbca4e8fb58f729e8a7619498f5910ca5a29a8b4990fc3064cd63970c2a395893c086893643b2c9a42d90dd6721a4642f35a85da860642b0a984998e8e3a21326427081a41f27f82bd818cd6a8418b1e818641b27f820643243cb2e183c9904c3260cb83dd903c8f623e852116ac29e16a60cf1c2a0cd8fecac62e08bf18fccb862fc63ef2988bf129cc09e03a4a532948a7235763e70f68bfd7f2c9fe12e9fc98f8e24a52563d380d90b238363cf2b08ac623063bf1fca37d88ec9fe7f2dfca88e56171518d6e4048f7658584e633e848213363ab1af87e58e6c3024d5639741a83024ca61eb20f8c3287a638b3fa87e28dbc176010415b1af815a26f87d98dac9fe2306363282a33f38ba33727082bd8c9c9d2289630f0cf83ed8c2cbc62a162fb0a982398bdc5da841400f8db800d8a9c4528a9844d6a3c82e6a362e72b1a3258b7c0a603c47737e99f6a2788932342889a1dc8dad7dbc8061969f6e2885b1f35a9b1d8b0c7de1f986ae21d606f278a175432d0ca81b47731dc8e0d432c956432623b3be88c1882c326131620320193d987fc95e69761ef1d087d91a0c9561a061df282820635690c9874c9d27f95067274906586fc2126e3614716b9ac93e8cfa2183613b28c9e55838ca327864f0f0a785be3c3a059836e006814605b0a785be84350c74318f9d814c5ce8415f4f170a1a2664582716f82126029f4e6096037801a10580cc94e1548da9807c78e76b451b1468e0d68dc7461a99a357fdcfda41b5fdb193888624850574228ab24155e43632895e86f9a5d780de3e6fe87827925aa30aa876604758970cc832a148589375b9dfa1639e853f3d896624892136bc87a2768ea11b7cfce) (ReplayFast.packedGroup 6 0x3fd93fd1a2c54e3f544e713980b608382f624f8d6a173a0ca4289f3250744e708382f602d84e67f09a5a24f8d6a173a0ca1a193e293594311a1d01a19ee00666444e70839fc208382f602d98ca192a1fe2b3893e35a85ce83284e619e8a2628b897e1fa87fa390916650390da1d58c2a6cb82ce04ea2c634da215139c93e35a85ce8329a5a4f8420f02da52228682c20c4820e139868624f868a4289f3293595011a2c5ce35a893e4288a267cc8a2e25f9502532880239094ee43687566909b2e82146876bc80b5139e5223658a1a0838e8613988820b08a1a948831202d893e6bc8d6a17390a22898a2e25f87ea39090da6cb82ce04e868693587fa46991a253d8a1281987568d7868a1a387da7dc86ba888468702d893e4288a2e6bca2065348802531a4e251b467b80d9019139c20e0b08a1a948831202d893e6bc8d6a173a0ca54784e639290da8158a2e9358802493a51253e44e73028c1636a94f9083c2c2286a5220c480b6139893e94a90767cc889e40fa0de2f689ae268875621587a624f8a2625f9f3264a9af235a85ce46494ee7d1a1063cd820e43694ca6cb867a0b3813a11c86861c5a3c21bd8cca926892140fdaf2542489f0b08a1a9488312227893e94a8a2e41d82c2286a5220c480b62159af235a903e04e820660a924e1fea1e653e524f6bc94d9428e0da40650632c68c693bbc7ae1e9875621c467f2f688461e740b7948893e02d82f694a867d35bc332882467f41d9f324f19fc24ed41530369f7502dc4e68bea52224f8a1a0b0831235b80b694a9f3228ba4d649792625b487ea20096fa81987561aba35e054815b19f804102dc93e081982a94a907628ba4d65b887ea2009252493a23e02d815a5b34dab05988261f7c7561f74d6f0b08a1a948831235ba52a7cc906a52b4d6f93b893e94a907628b87ea35b8daa49a972693aa23e1d5a35e02d4dab227906a52f4d6f081982a5b696e2227e0de26fa23d1b0cbee38d453b24f853a1718222822861235b86c2289897e7ce8f164048f7636a837e13a46c340690223dc90123bb44e78dd90620bda52224f946613981c60ad820657b8b6a57f901e4089f6a82895fa52894922fb99da27387ea883889d139d46641882f613990a21b099d261695fd1b0c93e60a96921b0985a41da4d65a7585b4069f922daa1595a4cd5a86450a341882f694890a157fdf326bc949157ec21261655ef52196827cc9022828a149519d0620bd84e6948893e57f95fa5199f3293595ee88195f1519d0620bd96924069f9216f980a51955ff22c946691395fd6e1c9d641d9b8638659db2fb8a0689f99ea26ea1e1418c2c2286a5220c481ee4189366674c4e6281a5223658a1a2fba0722708e8638c59cf223888a126569394888b1418e5224e38b6a4e946c32da96c1139e3761b084e65a482f683789ba26f8bda281a23e38d82be33e81c66bc90625245693139a52228682c20c49fc259ed52a4e546c38dda5221b082f6428d06a52146c3948938d139e5221b084e60bda25e2da893e41d901a7e4a24a52144e735a82c2286a5220c481ee281893e59e93c64e9853a17190a21398cfa120a1fe134938a2f8a0720d0833e26fa5261ea88461a7567b0b08a1a94883122da893e41d901a7e4a24a24f90764079fa640689d6281967a5a0887a6768d0a6a286568178e0d59ec93e41d902240481ee87f982a33e967a2c98d9d1b0e52228682c209386c20c456332f8a3d11b0cd6a93e963209396921b0821236599ce7cc96ae85685be820a4863c559cf093901a7e4a1595a4d692805971158ce4fa281820660a99d20af824e1b0821224f89be6738be28568f167e49012828901a36a826228b86da58c59d324f96925b8a24a3c59f92404a0a240699d266f86da28b64fb24f907694c901a7e4a536913a4fa60265370818a060af829226fa0aa6738be217388b18b1c7568b1653324f90764089012342855636965131d5881a9444e0b24f8b1a93588124088e0a7e7652f7a18e067bf65230c082fa948906a85d89d24c7636f05ba36d85fc55635aa17d948c93e948907694ad01a176a035948c2fa0c0906a948a3764c4652341a82fa0c0933685d89ce9489325949ca0694961932818bee864a071948cd5a948652726f87ad948ca0608188c215684d6281a522270a071948ce362fb9fa189fcbee81c8a06071a27e66a614b24f8556852651f42685258bec1e68be641b156a419946ca062fa83ee2b587ad3c0cf020af65171d5881a89c64e31d58a0a2fb8e3228f87aa20689c226ea4e20af651328186761e8489b281889a2288656071a50b91e87a1835c20683589c290764eb204a4e9941e4f243365031ae892193fcb1631a64fb174968193ccf8616964ef64a926d93ac7fa5c064e72b18fbd938c7ae60dc08260d64df810860d935c81228b64d380d9091932c23217b64c71d5a0dd930e2763ea618335aa18165dca022fb997592ee0363e764b70cf83dd92bd52a53250370599035928c4f2)))) (q (q (q (ReplayFast.packedGroup 6 0x7a38c5a7a54bd37849cda0da9d250a2cbd28bc42730a28272248539709f80720618a714decfe280199da7e35327250a0c942ac2321474e4b2038a2902dce4a4ed80b60c2941139bc96639b857627b9942350a33690c40b702d8e4a0be93b502dce4a4ed80b650789d642a40b74c98e4a4ed80b68cf93ea4d4d01a87450ab85d9fdd392ce4a93e93964de4e4b392901a17090a944ecbde393993942ad96293e9396482913a4d44e4b658a4fa4e5941228a8a2624f894224e941a4c993d2361856e08c90aa5058e4a203985a4fa596393e939650489d265861fb24fa1f941fc8ca89d4d1741f8d158b7c56207b823225c84c60a385220cfa2dd93ed3965079412275a4fa85d935193ed41e4e5941227582de4c9a4ef2508a26930d0323eb854a16b85c21825397930941e0ba9352286a16e4e580b64fa813e9219419930c5ae0ba935216f920a3e7860a0bf854a4c961f320da1f1658c0b64fa53ff2758942930996144fc7ce406513b504916650680b64de93ea44e94162038a2a4ff901944ed13e44ea4eb1588e25459c93e45954673e79466801a4e32328e414ded41202d93ea27493964de9326250a49b6078a254ded3960b7a16e4d440b702d9379921c96691ace5281353ff80193fe39161e717aa1e590cce2e3788de62bca1998d7c216151825d8cfd20a7f7c2e64d45a0f14d9fdd629dab685e468f35a85527f840b71a398a65069a0e50480b64d482de4c982e635a93b6170a4d27e78cfa8cf58a7393a3f91a3d41690c941a1a394120bf82ea8d793251a3d41690c941a2fb8a0a02d893e1a3935228b82e60b7902262993251a3c7ea200868d90ce43235086c190ce3fa394941239593b62fb8a0a26e87aa1fa85c25be93520b793262508a2e406a00685e8e464e593ff30585ea87993fd5bed46a5be63fb2fb9939629d3b66299416404855235aa0328d782ea5049f4e8f4cc66821635f35aa1be4d458a740493b6154894e35a8da633e98a68cfd3b62539412282999282190da1fa937a8158bde2898e3627489ba1ea93e98cec55284458a70bf93260ba9352084830a4ed8e5a16f9f964de8f1e62990de350a10650663373528ab2378500718f90052e3c88622289ae26c8b8d347caa634763132dba4317ffc77e1b48669347c8963ae9ffe34763032258eba7ff8d158b1c8fa14080b98aecafa02e62a32f887a502ec0be0d880ba248627f1c6a20d89ac3d6231625f312a48988fcc469224d933648ce233b84d105fca7202782de05f62230438fc60518ee63d3621f00583be0d1596314d9961885c5368c4620f2ae8b55882c5c239161e7090817a878c2a20b6617306c81d1856c36e0e49d11852db661b59e75846cc523179f1d3adc7f63ad61178fb9089837e0de7758c4e77260df3158c527bd60db28187562089095822c28203a46e723388de1b9489f28582a222760871a1a069820c8e2431606b24f8a2d1f3cfe280187cd817c5ce3918fee86a5fe7342a46d7e7c94e1548da57deddca792838e73c5f7725c8de57cecbb27de9059696c10604a5a4302980f5686dca6733837e72444eb35e84e967fc46a5fa8cc51f3c7ce676c8da38f59d30128a8a1e3998b1b58669658c5ba84542cf0a785be0b354c717394c55ffc23236197fd616df5e945843a10f85251b0ca061b057ff15b98955bec29e85c8a2d531e0067e494c542ace4e8064d47351895a42a56e381a98095b6c7968fe56cf24b9a195b1cc8267f569f0ca97fd1bac94a1ba567b2519f9d582c9d666255ff278996157bcb363774203334879a33141eb19d820260a895666c81c607a8f0a8ce8259056df5e206817605b815a1e854fb23ca21d53dc56a8a854ef1738c1651b4e4b28a9f3239254d32f887ad531df620b454932f888461ea548f30d87e551be00639154671738f9e822a0067d853fb4068a2949ac6ba86c525f41996c5493e05641d51a32508536582508f3bfa0a27e4902242351931d5a3a9428e0566cb908f7f9897e86a506725082121778d7a8c0503f806896a4234fd7256a0753d6e26a4364f3725090752f0c1fe0af48c33cd80b623082f67f088e654a93e9230c0b63f58a1a365a5223cd903e230906654a90a1230ca0a8358206881a11a356a1de3a188f223da23a23084d2192833212384f29208e3691a8bc231d8c9a3d6503f3f58f3602d903e0bd9fc214e967940fc93e14e903e27491671a18a25428daf2537503f6bc948d3f5e5223cd80b63f59fc2239952a5ba4fd7948893e02d90a2274a52a2894b3f2cf903d3cdcfd645982f602d8f3623994e93cddaf23cd51672da8f3724fa52202d8f35428d06a5294fd794880b63f58b6a23993f940fcb322a14fd724f8f3794a907628989d25bd4e0b1548e09392c8024ff4c2b1d7811d227c8868ae44e70848552816420f2758e1902dc4e608380b69488c2a3658a1a3a18a0607b889e33ea33d30ac0b6139820e2f68a0607b889e33e89a38cd8e35227c5ce35a893e39090d2404854e369468f) (ReplayFast.packedGroup 6 0x192863a8f182de4399196170892a2738a0e8aba3168bb901a45f8d7635ca0067f69602391896a4698c1a4618e4e17a9eb2196865e462900a2f6904e2ea9ec9283d13620091a6235d1361fe87ea633989e4a648b719292da8f193011a8c6a248d88b615285c216ba1461829fe24798faa232924d22dc8861a88e02283913627c98f60a4923622d874627892c2170a0fe2358ea122dc8861a88e0228389f263d896648d864a477925a47882b622d51df47791da496c54a85151df277830647792432598e6682d51df44091de455523729e8a761a88e0237f889e27f89f228185ae19285c248d92d64ac9a0e4909fda25a928e19685ea79452371708a7a29d8e0237f889e27f89f248d923b16b907640c8fae4a046a344d8a7629e925a17086a24808dfe0a8889e27289f227f8a0648d92f24b892be7cc87f21d1901a8c5a2ee3f8924a23685ea358c7c6090a22d1a8c5c24969136192a3c61a891e224d92c24799f324069022801a0a25809f6247d8d6247480ce8a046a3192a3c617091360ba92361a890de40ca17a580923a4b392424a3896a7f652cf192a3c67cc92d228b523b192a3c60ba923644d99061fe8a2d1a8d1360ba864a8f185c21a899064b392867cc901a801a17a580923a4a485ea39398ce0b89eba62a88694b3d13617087fa4b3864a8f182ea48d87fa28b901a801a17a64e6283152826164ec2e244352cf0ba824e007802a17a82e203b80ce4b359070ba82e245352cf6dd9b6e39388713dfc2168a0a1791a8cf7e1a88fae192a3c60ba9236170896a7f692ce490821614d8612098837a13a52cf192a3c6170913635892ce436a0567cc8a2e20092d94b3e17a580939d358c96a192864e39398ce2d18a2e1cd901a031a0063909f62358826214ba019496d13616f80fe3c790de58080fe7e4901a22e925a48d92ce7cc8a2e4b892d363392d94b3d2f24ba913a48a525b2598a0e03f8f1e43782c209392ce93ea46a49652c719292c54b3cd621708e414b1d2f28f192d54b0c306440525b0c1916d2d7c54a2d7518f33e90b944dd18e0c1913548fc65a6df51df16b920a435829e42ca05e3128e19463d23e463a53249692c625091de4b4929f93090754a0c54a182521b1548d6a8b851df4b1921a4b089ce85d91de0b89135486e53249685c248f918e4b18942192a3c64b3855235a91669348da62748cfa486929e081a19148fd23e0bf92c548fd23e4b382de23091dd48fd2824b4a532496990648f84a3128987d641c64a63292c224aa53249685ca8d652834a082de477528319298ca4b0928251aa2ad4b2c93e64e528363392ca20388124a79282641913594cc30244d5fdb3618a160909fd98c2cbd68c24eeb2d98ee92a3ca8e1b58eb9938c3ce5cb63832dba3d58ade106802a381894e4e241d5d130e39d114decc164de4fe72008c163f956638ad90d9552c2ea598954a0c1a16e4d95af38948261552d54a4e256770c288b1552c2fe55283064c3554b6bc954a0c1966e08496756bcd66e0c1821239496777cf938559bc2ea598c3064ce554b259a04d520c36a7614d3334c9af14e2d38a94c966d4e2e536552938a520821285d9f3e273966259d538b0bd93898a7c2228a784e994dc2e24e265330c1938984bc5ca83b853684b619f482a19d7f1c95a7f1652b16ba1118afe10a39147ef259a0e62168b4680689e68af47632458d7e1d846df24b865a1fb86a61b765234dc88064db65136c39aee0d99ad5662c05666264fb00a803e0929fd991ddd1a0e59cfd8d1c1ee35b618f21287a9861c0ce863566322e9661725c39672558270a7a049589c0c66094f3f3cf87fa8614f3f58987f25864ee73b98f3d3e6cb7a31f8bf93bacc462b987be0518c1e3e68ee93aec06a3ae633f01ea289895c91637762170128782662613b1e093c97d1e13a79842b389582b151bc5ce51b5e437908695235c8d62349f4583fd0ce3c49f627e55f4f1549f4d5e0c20a82b513f397a345435c5ce48285ae8674fe744fa2ad25ec7fa25e97823f990d6841497b24f8d6a25ea2ed7eec9ce4594f7b16b8f7a183520724c8d0a35a920566ed98e38199b96bccdf6886593b3429fb95b0cd4e3f556bf27a881e1e856b37d099395aac97215e828d5a2cc0a391555f353a0e9526e3222d4539f526955e0b8939d526e33e5aca4fa5aa96c2526a0fe5a29af291d96bd5b0e2167f096c193ee33e54a96b191de33e5ac88ba54a96a98cfc3064e762f30819fc589dd0128b86253828a475885d39e83f968a0bd82e20c1949a55796b287dc29e16fa0a9233c8ce41d61d30a7a0a983fc3024e75fdf2808bee8945d630cc832a145598b2a499896c1dd621b59b057e3c8c204f5f372ac8bf17a3c9de342a0fd7a0c05e741cb6e0429caf04c99db59283b9658c26622c58634d0813e4eb585b6189251507dcae741541b08b90ad505c78e8f64a53294a1f5504c32a0cb84494fac94a88553d32bca322667869e2568b594edd3b67cd9e7a3109e7d4edde82)) (q (ReplayFast.packedGroup 6 0x381938918cc63265e481719a8fba205593b1e39a6164cdf32574592b1e19a69645c92e83d59135319019641ca0685958df6379c1a7b587867b858fb1b4a13963dc9ae1f558df6379efe1e09c2d637c77e1e39c21636c6126ad8e45633dbee6fc877e6fa4eeb02681063ba58b73a18e823708e353d0cd8a3d042c734282c562ac6d619b58a3325a349519c5ce5194d1f01a8d1d627c91e8b156fb16f96f95a4c93e860567b253a35d1b7c9da1b747ef39987ed592ca9e7ff5627066a089585e20687748b727488b500cc03600c485b0bf8859358c9d23584ebb2a98eb9534c076690476b64584a1046c11a1da4d4727d8d4540fe2b240f5413504a2a5520c216585435f758835d51bc81259e53fb22198f500cc03287653db08196914b7c93a93552d30819fc94b3c29e27585ae93752c70d585254b0ca0627f8fbd4a5dcce0e29c914a4c37a0dda5114a1d2864a49cb60df9ce54a4c3720d99db94a1dd3a7428396726527f2a9a301493d24e49f9f520ea83a66bd527f4939aee73f83ae746524f493927e0de837e6d0527f4939b0e0e29d85493c3760e183826c85247493924668683760e19cb9493d24e91d838e0e79d0d493dc9272383aa72752470d9837252052373b68ec148cd58655d8d0a56051af7bd9efe3109f0146acd0a02d467f19f9285465c7ce4fe517f0ea839e6b45137829946e406504725a8735402c9d24114e3f2868311251cc1635e8e3d235cb22855465f8019ff118ec89672144a319784a218e8302458465f18e830a18e88d6230865d1f1d2da342930119fcd0a4a6465f197863a0c09101197c2e618ec94619f87c618e900a1289136192864e04f865e258991244b88420bf872e58990f5197d14e19792b144dd906479991244051070ba914d251c9461f1900a44d867e821880245549471f1900a18e9136197917d19fd136402863a1f19106465864a19f916e16ba0fa33e8d0a25180b519fc64a1948a0a19f917d465d92a45fc93e1708d6a821916683287f227392be88192ad441c7c618e9106216919e45f8d6a86f91ad45fd10618e885a453510718e82fe628914d216c3062164947255a379216c64a007864e00a896221691951f1c4a225192ee44d87c620087f245892f664a92b91f1c4a240289464bb913618e910646a917e4b79f324069f9203f91fa8018fe2273892a170a2ee2f69ff223692f6491824217aa1e204e87c648c874630692b9441d17e4b791064bd98a2458510748d92ed251c4a20c191611a1c5c2305a2bd18ed00a128913618e894649f86864bb929624e91069354687402863a2518686128863a9108946636924d4a0d1e604f92b11a1d136128927e24f88021a18a2d49fd2924bd92ea1fea085493ca7629a92ea44d8c3a3a18c167c55237200a2ae441d01a8018bd9251c2ea18e900a128894647d92f666490da6cba246469830e455494740284a244d894647e8bda4369b2e89191aa0c39161251ca7618e8a6a30e84a2910913625191d21ff8b1a3059a367bc91da2149101251d00a44189462c68306483855290b510766490da6cba246461830e449463b18e830627c864a194910621387a1483c2fe43d510712882ea458912e286813e440463b40284a244d863a4a5928e24f9992436a0568ef927e306920d18ec63a4419136274900a128924e48da1760b891f9493c63a441913640284a248d9161492c242878523724e86868ef510744d863a40284a248d912e44d84a2402863a48d8c1a44152371fe992a82192b9470c2068da463b4708639480c8568a8463b18e92b1477c9f663e51c3128914e4bb813e46bc2e2479519703a872d45fc95665a50e73429261402d11a12892720b891ce23083064994f5b2549969306ca0619286525344a172fb994122dc92a7db465f192865228198dd128c4a2306911a19782e2473465f28584a2306918219788b64994c1b306830237fc2e64404d6327889da4b14c1b306865e22d88d70c0914d22dc5da0a7894282aa1aa7e48f1e40690de44d96027cc8a2e23588b5306ca160c090f5285c2fa0bd84a24464a0f3d6a1791a8c8024f6465f128830a0c19119128c4a21a8865e0c190f5197c2fe128412b04a964a6a0463b64a914d128c63a1a8919e283865e1289931283c63a1a882de0ba919d227c5321168605197c63a47986a20bf917918ed13618e865e227864a28392028f191e27cc901a8018a1647d8bdb1709601285c01e00f803600a8e4e85e989a4704a0f16f913618e865e22796fa85d880223589ce22d489f275889e16f829e80b489f007803e00d802a227901a801a17a12891c1227c9d68ee8a2a47487ea62d9101197c63a1a8917a0a7960a1a8863a45e85be28396f918ec6a244d8a7629e863a38089d637f82de17082a222789fe2819196462892a1fc87468efa3168bb901a45f88da17a8fe2358463b28586a229d8a7a18e91ae37f987e492a17a436a05619789ca227465f44da3ba4a68a2a1fa880223598b650c463b1a89136) (ReplayFast.packedGroup 6 0x7bcd4de5a8830e5e292ae4a982f25e5a4ea2309791537c30e5e290664aad4de4a8c2f602d430f0c180b50bcc5c20bc94de02d92a20c397894a8c9d64a8a17656a52a317082f253782ee02d42f302d92aa4a885ae1a3978a0bc95aa761c54a6b24d170a7a05d1a3c68e27589427ef9076832901a4078d7235da0067e98e463868a9a2d98d1574edff214da1a16bbc3726bb5d1b1769601235c94a03388d5744c8068295d0f6d99cda733c3a27a45caf1e198cd23dc8f223d8b1165ec65265e5c9f265899e0475bef2bea43d6e0dbee6e0a4aa6fc9d8a723c3667475bf30da9d116fbdcd273183a60dd9ae692a9ca16fadb827349cc60e99ae56e0db826d4838e6ca5b830e6a2996bdc64e19487d6128483f1938652128883e8905a871769a731759559645c8f2895565315da229373cdce2d556372769915587ccce2bb8cd527ec9fa37d8d2e38b4f3f3cf965258d8806587597b193997a12857eb30c84a25fa5a6b350a2e9698c3927755a1b29f8d8a6868041690c49614a5a1b1258cf565ec83e1f6597324f8a2165bc5da54e59673618525657d2fe8c89245656cb2e6e059572418902147594f293a1c1651c9c2267a34d054c22e0544a032fb8a023bb593f64f839a0e99cb964fdd860e49ccd64ec9d657f880e89b48bf1a688bd183c60e3e78faa59ee006815a251527e0a252081c659e4533153854a14c949d64dc29e16fa042182592f09085ea896592b25c857a86946e32528fd2828a2361b858f3310a489638ca9e018866962fc3da7e858af2fb898d622ca021ea5847256869d60cc95a24844fb13e89215f0cabe2d3471f5f0871e24a893654448cf23382c95fede625fe9df1111c32a0cb84455fec59675657ef312a08d5a9c0ce1ec564f0a7a439586c01a03c519b116943141fc5c21829fe241f8fa932accaa64e9a713eed65a305964d3e9cc4a2d9878e2ec4f6f3db83960e498313dbd7ee0eb98e13c8ce066a14d9b26b8882264a24e3aa870a1ea4d673b48f6d32ac78264a4b972aa8339294e4229148f4d221c09a050479f3819815137cd9a908447f2dc9cad0cdcfca3b58135074c1d262f89b6264a3fe26d89920af81d262f83260cd847e64f88860f9879e18a81d262f847e01d83360c981ee18c84de112479f64f83361e7992d221c33664b81d262f88c61e7c3aa657447f5fe833664b847e0e9993d137c9b626b888622384dd18cc18229c44df029804203a8182047433711f81d262f84de0f6993e0cd97fa0c983820ec98f26578afa2af840a2e344df0cd9a3607498be01f97fa12d834664f8abe0ec995d0cdda360cd809e06199f90cdc1d262f89b22649a3613099720cd972e2b2994638d8fba659433707498be68d84c265c847e01d832626d89b226b8886220888e26483da047994638d99660108e06029833663c9966611993e07498be26b8902241899265587ae1e384aa148993613796a511fc1d262f84b668d43378938eaa1c387a9074c1d21e7995e32a8d6611f819a18c993e0a080fa189879e23f88ea2e5807a1ca89b624184020b68a520c441d307483360f7879e6578406359c37263c4cab1e7995e0e5992d263c07a939479f1e7898e62b479f1e7847e220a3c26558aae01b863264f827e03e86ca1c8833a6568f2e3d8866a1e098452ebc28203e498f0719a351e7c336074847e06683dd11fc9ae23f899223a97fa32a898e6568d6611f8ab22ae99661e799561cb877e1b493c911fccaa5fe836e63c8afa0ca8bae64b81d23c8846211f4f233288c8a2e34d670748bae119992d263cbae64b863264f862632a8bae64b8cba11fc63264f8caa11f898e65e4cab65783a25fe4baf0e497f911fc47e5fe839264b4a372ac8c9e2d4447f5fe8a3611f4a5328c997928dca360e8995d28dc99223a8cb632e8a3511fd97a28c847d18acaee65b447f5fe863264f88fe23a83a20db995e63c8dd62d68afa2eb41d318c993e23f88ea653862a65e81d229497fa0e8836e65798f23758cb62d68afa11f885e2ebe45e1cb4a5365e862a653863264f819a11f8caa32d8cbe65783720a08a5263c807a2e541d30748aaa6538bae657837263c8406622a1c66114baf65e862a653863264f8dd632d8e852e5c886223832a029804226d89ae03a81860474a53655996665789ae23f899223a995a1ca879e1b3877e586462b6538632189993d074c1d26539a1a65c863264f81d2220997a3718e2229441d36599972653863264f997a18a88b212f994662b80660c58f223ca8bae3bd81d216b9549074c45664f997a18a88b265c84be129993662b81b26518dc622081d2093a29607685821848fa63ea90128159f3259a8b964668d661215a3726d89920af594f64b994e0e5995d653d94e0d998f1653d94618c993e0e497fa92a84f665385fa15688b118cc6320e3992d65bc88a2218ab28a3463318c99460da98f2100994e17d89b624184060b688fe26b840a1f9996e17695720e78c16657997a32d957d686ccaa65e4fbb))) (q (q (ReplayFast.packedGroup 6 0x11b847276786233618562784a01a0e983760e39ac9186c4ae148456b14282f6186856a7618ecd186c50a0bda28d142c312186935611b85da5849e622d1a236767856e7848d860dd9d264df850a867461b895957a576854e844456b5bb813e5c6446f74e9ab655e43f707683f615a846e0c094f60c2a29915ac30a11b82fa515856a7848636178853e556456b15a9a7218643f70c283f60a782fa8a085da8259a110fdd5da0be94561559e1218885d61569559076c1da81392a60fd8aea304a4866adc5ee1769e61304cc129219d39304e4863b94aeb076a04e4a983f62ba8c120c194df76184013c6c29e3c64c1330482120c19f3e4f04aeb53783064d785c26649ab62ba54df0c193413b9c5ee55385d67984c13529813e52e440382c93310fdc31228294de8a785da79885ee136840276185da79897160a7980a0fd8f123c79d9e3e190de35085a67468e4628f8e2e0ed96fe30289ba059a4661f9844a2c3a229100e29e1769e6217b84da52c950e89683f710483f610384027a89d5a7189d263048c16026810e3b981458a7d57a57585c279885ee136a25a10483f610384027a89d5a7189d263048c16026810e3b98149537e28e8a0971a53797d58a3d45655ea33a5764ecf3b394e14a9c30a81381da8a3a29e17892a58a7c3028e6a29b85b93998a5c40a749628f0c093568a0a16e1769a118a0df8e41a94e1813c2fe0be81da8a089728a385da798a04e17b628f0bd93558a0c2f689bd356895d426890df8e4fb5a1379885e25ad41db07682fe0bd9a125084bff57fa2d603f4aeb182935e1549309076c1da0c18bfe2ba578f17693412bacaea890935a4fc978e50c62432baa256767a2421169341890e242896c45a76762434eb920a42c93c687bc9e238661b303e9b6686c93152bacaea890a239658ccfa87b4aeb8959d9e7988aea4d68b9e76793be658829e83f8f8616983b60f94aeb17b84da3129ea210f843610a9c627499d5a026a3123d28f3a0d3845a2ba934286f9315895e236798a25317685c24d0623b176a239890c5da4d28ba64d8623b170957d88dc5ee0fd841210384021369d5a7a89c62749a4be3f1622b3158c527a18a367a45acb6d99cda5349d252ffc30a076c1da2ff83022e79aca684d42a4d59a124fb5acb5e695d65f6978f278920a5e34bff0769e9e0c08bfd58fc29e8f855cb1028bd12ffd42a4fb8ba650841db0c481da58f8bfe11995ca2ff84667679a4e69482b60ae9fb62ac8aca604de920e59cd9572dc0e2ff9c8a01684de0f78b862fc8ac22b19ea679d8896135970657294fe14b9ac9137e3ae2b29d5a8f2810a1379ea158fc9fe7038206722a3ce0168bf22d88b86756810a6768121076de9e604963e88a9e9e604963e0c484660fb820688e8d4e076a22f53894563b3c13e54441db722a23a12b9df206c8312703805a22484ba0769e123bd82523b39b663ac8182718622b88a831158fd6662e9963d88ac4667039e9e0f983ee0eda24e79d878e5bb95ae877c5ce83f829e93c581354595de5f6971e17680fe8238f1e3129811876e17a5595a13684a1c348290b1869c37a72852c736392c5188c622186c61a8694623784862277f61b303393a9869c62e7984e6b11d8e6a18d4f0f0d99cd93adccc64e747cf30587cd1a2c78e7a742cb116854e3c3868908fc5ce08f8eb643688de6cb82c94b3c5be4b361a3177a29d49fc06a49f59836bd998169ace4e69a58f32a298f162aca9262a58a306598a1627c906627521390492117f8c64e7f858e31e398e11fbd2421fb564b015964900cc02200c619f0bda2dd05fc18605f53d329393d11d8cd821d860ff176a0fd3c2cf0a1ce579311a8be25e4616303f8fef3fb9d19817ca12363a5017f8ca5a29e9fe1537d5da116a08d3f5c64e19494dd3c6c5be3c648bf3f588bd5fbd7ee817615724e8a255aee16e5ae5d3b17b85c2798536b1729d393b9cee60d347f33eb8b5d1f2c7f24da87c9853cd861588de94dad36a28a613b1f684a160bc5620ac509760b8b5127ac9ea42560f7128a2a982ac99e270a401823c5ce867608b07d833e1316043201a14d80be09a8fa5fff3608d7e8c25fe35fa86528b284a142acd8642a5fcb0f983ee106a4f50acc5ea147852612283520ac5f770cf84d57dbc81e86c5f5327a83ea1eb87aa2108ea9629c3fa756489f629889d7bcd81e7cc59e72faa40517fde6217f9e115e5c9ea2078ff5235c7fe235509721390955e4ccca28c8cc55e3d0b2386578b0eba1615decd8a14757338b0886d5bac99626e8e2d398ce62635468f17085ae1a356a315b8d867dd563b1188e5653d55ab2af8ad237a54df1f984a11f3c8021f352ab2f383c20f952a71568e56350a13e4aa42f34a996ea0bc95aa4abc2e202d52ab1568e56361a04e6798d426508de2149896a8cda0c54a9c30202d42f34aa82f25e59ef25e394de5a8830e5e285ce4ab92a641a90a25e490da3918c0a305977a5be963a1fa88128be856235097327e1a389) (ReplayFast.packedGroup 6 0x40790263f69f6a41c829231a82be07188a233e8e2e866873e20c91551d8c6ca1be9e9e2b2832601886567a187321e081363b28ec27eb9fea19a8a3a2a99ea68f59d5a2e1a3ae0f58c022cc921635546fb018878e0cdc33663846236d99c0e09e81da28686221be83da2b28f9a1d88cae8f98bfa2828b7e2e081a638b886e12ea2c21019e120e09d251d8c3da3b186561b29e861cc87623288aa68f990563509ea51bedc0e018827a1b29e9e1e398e23f28ed63ac8132718810a62946236d99c0e09e86ca7368aae1889e9e3b187627a19cce6939a520db839a7499e124178afa6278dbe1be47631e0a3d9188dcda6d980626388fca0db8ed67498eb211bc406718427b09e9d9e11b862279d8efa8ec9811188c46e70386221d88c9601d88667a18c7a7a891a23b09fea3e98aca3f1927b75692130f58345468c0760188eb23e9dc623cfc09e06280f1219c06274688663b28ec27eb9fea3cf9e922a486ce19a4f3f31ca26a7a88ecf756810a9084c971d88622703806211b827a7679cda21a8f2e3b488667a18c9e2ebc3967a4486b7368aae01883391d8c622703846e09e81da28687628eb9d5a21a9e86067887521ac10a018886633f8ec27a49fea1f4a4227a847637678762736486774681351d8c3960d994de7a44623703846e09e86227a18762219819e7a78a9e76780620768a1a21a8bae7188eb23b58eae3e98c327a84baf01d809e03c48671889e86703827a11b83ee0679e9e1e393711d8c6227a19c0e7a7878e2a7827a767806211b81da286887606281367188eca3b08ed63c99fea3aba3123e99d5a7a887621f49e920df842274947d32bba1b51d8c33a73646237039e9e1e38a9e09e9d9e018846e0768a1a6939a52318866604d9ea23b28ec27eb8eda63887fa1b39e922bb87d21d8886601d82f603d808e027862271848670fb8c323cf47631fa9212948912e4f983ee01d8abe03e8b5603c89721d894191f4d64286d83ed11bc27a7679b662eb846e7a19b6609e9d9e7038c967a78ece703827a7679b6611b8c967a79e8601281da28688661ed90068eb9d5a04281223b09fea3b6a4227a887d2718904b0248145401db662eacbaa7674c977a1804a0768a1a2a7878e04d8eca3b08ed67eb8eda3ab998a3e99e927a88c8621987b61f49c620248623041814511bc46e7039b6609e9d9e07687ea06a83020b882f63258bae76786d21e096ca56294c223091a25cf86225a54c97059974911bc27a7679b660768a1a11b8c967a188763b3cc9e330c3ae7a44c977679c0e63e8bad11cdd3a203a20111bdc0e6d9827a76781da7a7846e7a184722ebde763be8bab0e49cd911cc1da6d99f3e01286561e38a9e4f281368528ed67a48eae3218fa67a8446f7039e9e1e1a5224f283ee1b48ecd09ec46e09ea33e79d846e703847209e8cae7a19d1a3289e923b180621b38a927ec427b11c846e70381da2868baa7a181a232e8c9621a9e9209e8bae736427b01d80fa03c80aa02787e626589be09e82bd2ebc39e2eb9e112eade9e1fa9d1a401818671881062ea9e92330840a7498cfe79d8efa0dc9cd933fc6ce33f50077469e9e4019e924f286ce79d807a79080f9401dd1a2eacc8a8ec9ea279d80622a7866704d9fd288f447311b9c0e0768a1a1999e867468471199c1a221d44730669d3911bdc0e11b86667a784722ea4cff1e08bbb2a4a3d92eadb6632b9e863289e921b693ca1e08bb9199cc3e6d986667a18cba3259ea27a49b660768baa2eede763be9d0d2eacb662b78a8a012878e1b599d249e8f62401905a4128baa2ca8d6a27583b233f9001199c78619984724f246671e18c3e01286da1b49e9279d8c8a3be9ea27368b662a89f3911bc1da286846e7a181a621d446f703964a3b186667a49b662ee804a0498eca7eba21679d8efa11b4ec704281066b246676d9804a0768a1a2ac98668319d5a749810a02586667a1887621981961ed9c620518ec63b746671998bbb1e08bb9199db662aca0c674980966199d5a042831e01281263b28ec27eb8ebe1998bbb79d8efa53d46676d9863e1b486662ee866a03481ca2a994f672284c27a9564b6d99c0e0769e9e7cf964a0699e85592de9e1e1964a7a48c5a1b69739592de9e1e1804a04d8eca7eb964a79d8efa2ae9cda83183f57cfca1a21d9e861e19d3b4fc88124f25d1b1e187827a7a33e79d5acb6299c616adc7861e39e8669cc70e79d5a131019d2553ddb667369d0e0db94df2aca0c674952a710b9c61077c2520774ee72bea1b50c5c3167224ecf3be9e75304df7e0af4aeb508845a4ee446f0e89cd9076c1da0ba81da0b881da0b9846e17a9e6217093b911bc1da2ba846e0b993b92bac2de076468b8529e9115ade761a29c0d142c80a4fb446f4ca9a0e4e643f70db9d25076c1da0fd846e0bf850a15a8aea30486228234c1311b856a2ba83060bf94dd2bac9f283983060bfa1b115ac9f283983060bf80fa6d9930a0339345142dd3a6ad8ee511bc50a0bd856a)) (q (ReplayFast.packedGroup 6 0x79d45977369d9e2eb9cda76781da0ce814a38a8595052dea2076876e2c1814a0ce8aca3d88a352c1dd5a2dc9c0e8f5810a21bcb6e3d3414b7679cda2eb9cda76785967679cda21b8a3692a814a113838e13d9e11052dea27679c6221a9e861ef8c56076876e1069e62703810604b8ec23b48eda3d7814a173845d21bdd9e1659ea2076876e1079d5a703805e11f486b0ce886a28d81da703879a79d9d9e1db886e7a88c7a2de859a7a48a923259d5a042a3da1b28cc201d80a62c180f22098c39325ca3621a8f660ce486f0ce886a2b28a3601d81da703879a79d80621db927a11fc10a11f486b0ce81da7369c0e1e69e760189d9e1db886a3cb8ed23ac8132718810a756841e165c366749433b76781da1db9e9e21b9e923178a8a0ce9e867038c967a885963304c972a298f2199905a0018b6f3b4812d165c5967a7433b7a7886e7a49d9e0ce8a360769c0e2db8c967a88cc201d80a65fc94d203c9612215962a10883e5325de9e0768a360ce886e7038b6e7a4876e63c905a3b48c95330c37e7494c9701d81da1db8f3e718810604b4b6f28d8cfe69c486f0ce832628d81da2af88c60f9886e2bb859a2e487a6192a3c289f8a8634996c2256a09a12d8de521bc33a28d8abe01d81da6939a527a8886e33387a68f0871a2d48b5a4f4a3a65b0486f7a79d9e7038a360ce8abe01d81da1db872221b9d263cf9c62041812e0dd8ed67848eae12ea25e2a69ea521bc7220298afa03c88562d4459b1c88599165c43a1089c627568b6e7e6a3110cede9e7679cda7038596749833a2eb45970d99d9d0ceca36736805e7678aa2076876e92a838e78484f613c9e6277c833a3cb8f323b48eae1658eb2897886d28ddb667678cc207690063259d9e6d98a36703804a1db81363b09fea36f8d0238acc722bb8b7a10e8e967d78c3936fdc0e6d99d9e7a8837a7498ece7a89e860f5841e71881aa1f787be4dd4a37076876e1e69e76703805604d8eca3b09fae7fa998a7a48d023279c0e1e69e760c9876e2be8a3642286ca206866a1288a3a2a9a3d67a99d5a2e1a03d325d0066d99d9e076876e7a79c0e01281363b08ed67fa8eae8e09d5a3258e2a703804a076876e04d8ec27faa38236f9d5938ade867a79d9e7a8a23e2a69ea612e83a67844c971db8c967a88dbf1088d030de9d25325e25e0de98f22a78a9a7499e9279d9ea62be80861c2a20e353a2612dfce0286d97c20d19fa21b28d96350807e79d9ea63479c89137c0fa03c80a674983861374b2b2a794151d8c70a3be459b32187d1137c28278443373af80d109ec50624841df8be8041076c1da79d81de2b1827a263a3b27a483363259d9e0ea84dd0cddcda0769e7609ea3b27a4807a0cd839676743370e783727849d26029962509ec1da79d827a8939b660cd9d9e0e984df4b49e110cdc1da79d827a02181de2b183da0d1427b6d981da79d81de73684de6d98ac67038ec6736804a0488ec27fa83a27a4827a71884060fd427b32898667569cda3f1836e0cd41df0769e76192827a7039e9e077870e01ea3b26ad9e867a48c5a2a2859a0c98ad689392c22ca8cd64fc80d61d84b2b2b5a4e275682061ddc10a2db9c8a2ec805a7f5459b7a49e9e7a18c5a7039cda16683ee3359641166c05e2a286660dc83378a59ea1077de9e0769e76703827a0cd8ad602192c289383266d9864a1669e861c29e920779c620e29d2602c87630819fcd077c1da79da24e703804a0778eb1166c1da79d9c0e09e83368939b66012878604d81df3b28ef222492d20819e120779c890cddb667368336137c39276743370cd9e861c29d0d0cddcda2a89b660129a4e69487861999ea2743836e5728aba322a0022bb9d266278dbe66741db09e84de1b283362df9c0e7678cfe7a78e2e1c89e922a487ea018863e0768a1a3d99d5a0c7810a8f689d21669c6206287627a88c522dc8ade9088f4a38a9fae40e8b2a19b8d720ea8d02400459b2a4810a8f6877627480626928eb23b28ec27eb9fea0df866e9089d268ab9ea240684363f6859a7984f672b28f6301d921138bdc0e7a18d571e080621bf813628e8a923b09e927faa26a8f59d5933fc6ca1be4b7f0cd84de2df9e9e32bcaca325c3da5cb4b7f137827a1b29c0e6ad8b7e7a187227a498e23d8905a2a781da286a3da63c81067a898a27184bfb0418cfd2dfd8e23d8905a2a7a3da88f810a041886f7a892a675643371379c0e09e86ca7368aae0cd9d9e1bf9e861c88bad1d8cc7a8d246ff01886231e0a29204d4337703827a13783367a78ec67368aae1b281da286a3da1e09e860688cae1bf872221b9e921889d5a1d88b7e2eac3726844b7f7a88aae7038062219cf667184763102873f0dc9d25188c3d20ff8fea0f2433701886ca6ad8335137c6227679b663309c0e09e86221b29b662ea87621fa86fa7a78aca0c980620769a4e6929a522c58c9e8eb84de7568a0a04281223b28ec27eb9fea8f5a42228e8b767a8866a19b8aee274892a8ab901a) (ReplayFast.packedGroup 5 0x6d783a678241330eb83aa6cc412b1b28699014c14a014812a31f8b7a04c8cae0f68aca6d98bf605f9e920e2a29505fcaee2df4133014814a04a81da1db9cda04c9b661029d260dc9e923a586ca1c69e760cd806e2ab866a7568fca3b5831504cdcda0dba29504ac05205281da1db9e9e04a9e922a29c0e0ce81326d9840a7498386784817e7a187a63168ad693884b61dd9d5905fc05205281326d9833a01d81da7a7812a7a49c0e1db81a210583fe7189d5a0419a823d38ed27ea806269c84dd04cc12a7a481321cf412b7a7805205281da3228aee703833a86d817e05280520ff9d5a04281da1db804a04a433b0769c0e7a7876e73683367a09d590cdc14a0ff805105fdb66166871a1e94133014840a052405305f9e92052805204c8cae0f681da1db9fa27039e768528ec62ee417f052805204c8cae6d98aca0f69ea2076876e0d19fa201f9e76722863e05f9d5a0c78b720cd9d262b9838278484ba1279ea677c8aa60fd433704c805205283da2b2834601f9c8a0048cae6d99c0e0128ec632881da1db8406417a0c69369c6215886ca0249e1204982520cd8ec905fc132014814a0f68aca0d180160f241337369ea205281da1db813205f43170ce9c0d04cc14a0149cda7a881da1db83fa71883f2749809a7038ec601781323b28ec23b6831679d879a7a187be05143173c9a02105fdc0e7568ec62dc99da0ce40537a89e9e2d9814a076876e0149e922b78c4263c904e4149fea4039fae0c585966d9807611b9d261879d5a3f1a4223079c6204087b605f461f9388ad22b59ea679d83861879e1212d9c8911bc3f27568fc611b45977a881da1db98f24168ed2165873f0e29d25165c14a076876e0fc9d5a703810a01281310c5dea2076876e63c904e7fa814a73683167568fc62ea9c610cec05e7ea4317736833a1cf40537a79ea205281da1db80522af9c0e0c59b669389d5a042886e90843170529c0e7a881da1db804a0c58abe2d983f20f39d260d19fa20c68ae601f838279d9c8a784863e2a784ba1279ea677c83f71878cde3ed40537a781da1db9cda703805e01483177419d59014dcda076814a7a89e9e0149b66703805e1db83f274983fa71881063ba81327a18eca06887223c980fa2f4827e0c540537369ea2052859675683f60148aa21018865165c3f60cec3f2052dd9e21a9e92165814a0ce8a363d9837e0ea9d2678480a65fc843613c97f921ac596052886a7a1833a28d8e9670386ca1c68d56))))) (ReplayFast.packedGroup 0 0x4cc132))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,775953399111605554180),(12,53815435),(20,131132),(43,8670640303840903),(45,55648340),(46,4439649723683007655),(47,52260007),(62,26883465353),(63,38403325465),(70,27702433451),(74,15695472822345),(76,15967650347057),(79,16265550367),(84,13837351069831),(86,2032878055304154662034),(112,12252775786643),(116,55399466),(117,14315832778760),(119,6838365628992644),(122,1324230947668871358722582),(124,55915673),(128,4620181838528613040),(130,7507624615810182),(131,26130206736956),(135,4406376756714057),(141,6836922120737924),(142,24602290323),(143,2129680297355394586),(149,19248976242696),(153,16515797647921),(154,12528190827145),(156,8670639495410329),(158,2051487104609281724054),(162,34426184421),(165,16270000671),(166,2328765925627339309172),(171,25543124622),(172,2272450800899027971204),(177,11971292707461705),(178,8330655597116),(179,38403325454),(182,13078081645710),(188,28507678796),(195,59091028),(211,20217230544390),(215,586227236880787430946968708),(216,30917873286),(238,40024692234),(256,4474758906970652184),(273,31993716899),(284,8458294955917905),(287,7638073743876),(289,21043474884114),(294,32528492178),(296,105667),(300,6678159584799),(313,8323793436185),(314,10911423485725718),(318,2272956331817466426039),(322,4042412788826546761),(325,13081444705446),(326,25924050409564),(332,17066897736249),(334,8328092872223),(346,17623912847932),(358,16455282543241),(362,21586250322975),(383,9020280668452913),(387,4404721040783408),(390,4440174873483496086),(392,3524013168269828),(394,16455825729186),(396,20438651524),(398,4256613390003505724),(407,108298807),(409,2003440213949422084),(410,11406618723912196),(411,11406619797654020),(412,7081983121665035268),(414,108327489),(415,4547101281371875912),(416,2254834587440967422636),(417,7775921141808),(418,9023168515707452),(419,2255218479089337369),(420,15696548434117),(421,14595962014340),(423,15696547383940),(424,4330502425338486344),(426,11758256690334734),(432,17419646114477),(433,15833180768905),(439,4088545417140809),(440,7586881547922321928),(441,11547631627283976),(442,1551520861901215186039304),(446,14648642061),(447,6882838219277),(455,17072550654041),(460,15970888681608),(468,13940306100655626),(472,16039743163045),(474,59082385),(476,14680489358301722),(487,7433265167522312),(489,31730014916),(492,3418732770896904),(494,114368),(497,4548087268424084080),(498,3876959087794702),(499,28396335963662),(500,16524813635749),(501,16383207118022),(502,14321487285390),(503,16383207119502),(504,16383207115918),(505,16383071587470),(507,17143555265208),(508,29770717100057),(517,1034821963283160926724),(527,63276689),(534,32405557955),(545,18559501082122),(550,6132227945704501333),(551,7774041307191),(552,11970670340647444),(556,50419776),(557,7984500742729),(558,127701),(559,2301023187322036889732),(560,31769119),(561,31317904009),(563,6351139608725044762),(565,22555175719449),(569,25467423),(571,896254645896069791254),(573,16386434642598),(578,15972895377544),(579,11496591528580),(593,51300834871),(606,4263985434360846),(609,4620003840698401357),(610,29699183514650),(611,16315023723145),(616,17418838718612),(618,9058907632533689),(634,16591646725293),(638,34426185429),(640,2337844476380269599376),(643,13043277879),(645,17419501666989),(647,2039434103625912880),(655,34426185964),(657,35975862794),(658,7173748923172946978),(660,3908422256038916),(668,10464725373572),(675,11407790846519817),(694,15349185595528),(698,8459668271710257),(714,7500104735242),(719,4367979984651125922),(726,33349030600),(727,22005416228889),(730,8606200398367),(738,4530145099213014178),(739,4295746193206367394),(741,39222266372),(744,13378666927278684),(752,57750661),(756,17616925706300),(758,51300834881),(766,7226434788877),(767,4405822163795481),(769,201485),(772,8037182554081946),(774,32400311981),(776,34418830032),(778,14110350187659),(810,8318039591262733),(811,31856085641),(829,17212950832818),(837,14781005337),(838,17694253765350),(839,4371124198607381),(844,66447031),(849,33480354509),(856,17141265644109),(857,157453),(859,48318100),(868,8742728906655892),(870,16249124653733),(872,25854794059832),(874,31998188177),(875,28667450528794),(883,8636213729792185),(888,17625670340792),(892,32936921749),(895,26223124510),(898,2032983180077932249625),(905,8918789685604514),(910,8918789691376802),(911,13215385854049),(914,24204447889485),(920,8917133973089965),(922,8777495997935789),(923,8918787538125474),(931,39219120644),(932,17280321822925),(934,7154040715702963204),(935,1163919969537734050679446),(936,28668391363610),(937,8882779749193841),(938,28506688165),(939,208749),(940,35974289924),(941,2365478987759284707382),(942,22280832846357),(943,203529),(948,207629),(950,199439),(953,16523999661733),(955,2217868583338583885968),(956,203541),(957,204565),(960,2032896069147661767302),(961,3417152224506388),(962,1097585026463819270525060),(963,17614213505575),(966,4474831650326),(967,221983),(968,4403690527253647421),(969,203557),(973,47277457945),(974,203559),(976,4457805617201508002),(977,201515),(981,2217922977413740975246),(982,59091651),(986,204595),(987,15971281604657),(988,211767),(989,215863),(990,4404724128578608),(991,6058338184729),(992,211771),(993,213819),(995,34426189044),(996,17694253765287),(997,4367268376220676),(1000,4406030335507504),(1003,222017),(1004,26130210138689),(1006,8458845524385364),(1007,15696548432516),(1008,20492642438671),(1009,40026002959),(1011,2272847610314550177806),(1012,215881),(1013,62490254),(1014,28393513456666),(1016,211791),(1017,7778342313486),(1019,38550150687),(1021,16247379041997),(1022,17622442811081),(1023,219989),(1026,15192071757),(1027,199535),(1028,215929),(1029,15966584522888),(1034,3026854291336740506632),(1035,13218607067705),(1037,32400837777),(1038,7155734524663464994),(1039,919961765460238958186510396),(1040,16265820215),(1041,8776878598490248),(1042,18564731638793),(1048,6633563740605292617),(1049,13033553433),(1050,31735321),(1052,217969),(1053,47277458008),(1055,6678154344504),(1056,2291836020967344802454),(1057,17075376607974),(1059,19323208351257),(1061,4403973528182958797),(1062,6838365632402564),(1063,66437845),(1064,29493690908185),(1066,8773990094824601),(1067,4439367835568378503),(1069,8323796581913),(1070,26130208827969),(1073,84208702),(1074,8600133716504724),(1077,16794279967),(1081,3825926647516031552),(1089,26214211680),(1101,3876957475602975),(1102,34022482605),(1103,8918858411901613),(1113,16265820225),(1119,6203737762984456),(1123,26146317314625),(1124,16383072345223),(1125,3876959088057870),(1126,8882973800694321),(1130,14587889250933),(1131,4620076147974136400),(1136,64072388),(1137,12668854413458),(1143,28642215577),(1151,2327141174671534258206),(1152,16588959996561),(1153,8606197251128),(1154,211487),(1155,30250180632),(1158,13237930102653465),(1163,8882981872425069),(1164,2328764796420014506014),(1165,139021),(1166,4404724128578585),(1167,4618591512634364424),(1168,33483506381),(1169,15967660887204),(1170,25549422222),(1171,15967660887176),(1174,16794271257),(1175,2328763736210821889561),(1178,16386294390477),(1183,4230180149168661),(1184,7895344335090272),(1185,8177091641690192),(1188,3320853204712841767),(1189,4185825808123709449),(1191,8602976813593),(1192,55652948),(1194,31594995885),(1195,55656020),(1200,30659676804),(1201,15899748822678),(1202,8606200408596),(1203,8602970775583),(1204,28641948325),(1207,47274312265),(1214,4367592538999445154),(1215,8142874722520726),(1225,8605797743641),(1236,55323171353),(1242,8738594841),(1246,28396331507277),(1250,66148476),(1253,12736898866825),(1255,32260022326),(1261,8390129546748476),(1268,2217814786571769293956),(1270,34013026989),(1274,9856649445257748),(1278,17347162244762),(1279,8602970779161),(1284,1125715986284700167117956),(1286,4439367835569164935),(1287,3428939595761613872),(1305,43109351967),(1306,180767),(1307,1990149273418728523207224),(1312,7590545883695443481),(1315,15902035250318),(1316,8494579525980845),(1318,2217814681019461767318),(1319,14825281289743897),(1329,55448976910),(1332,13766353039497),(1339,28396331237919),(1342,17625667178168),(1354,25471519),(1362,59070588),(1367,33477995161),(1386,8777844433973413),(1403,4620463864878575817),(1406,9859947973849620),(1407,26130208037441),(1408,51300834878),(1409,24603604110),(1410,8602970766874),(1411,4620604802744283298),(1413,34013026488),(1414,13763663172230),(1415,9023792384680112),(1419,12116951109737),(1420,16588953958033),(1421,23380213668425),(1422,17419498516141),(1423,19734859387935),(1427,8602968145433),(1428,17626208522433),(1432,100450901),(1435,59070494),(1436,34426178245),(1437,59070528),(1438,29536120259134),(1442,100261438),(1444,8329040788536),(1447,2236169731246202365060),(1448,17625670315673),(1449,3418735060726294),(1450,17131724417160),(1452,2365749661827406060194),(1454,8881879389356063),(1455,15489719178436),(1457,34558303977),(1459,23376050819604),(1462,17349582624453),(1464,3418942160256537),(1466,34426185931),(1470,13040124447),(1484,2217904611379554885774),(1502,8562883862291606),(1504,4566418394878383238),(1506,13237650787688969),(1507,13215383715903),(1508,8495820106472109),(1509,31734472397),(1518,35973764105),(1520,17074703682725),(1530,16662522611874),(1531,1008835473269615378757858329),(1533,28504840256),(1534,17617734161468),(1535,33468270233),(1536,16267636249),(1538,38402539033),(1542,75291710),(1543,180791),(1545,3100492875706900),(1546,28642218644),(1547,2301058017575806250116),(1548,4494255868762229910),(1549,32935873173),(1551,13431478794),(1552,30254925972),(1553,8776605868591748),(1558,3826243866034473536),(1560,3681703572411826240),(1562,1750392832935080982),(1567,17140997254809),(1568,29046966420),(1569,33476151444),(1570,17417757629130),(1572,17620150080592),(1573,16929735394966),(1574,17626208497305),(1575,15835324567191),(1578,11406963394220548),(1579,8917961160350345),(1581,2374918673597477271744),(1582,15349185596580),(1583,31861334693),(1586,55937177),(1587,4258729891365941260),(1588,34426185883),(1589,17618138394285),(1590,7567882874928),(1591,17623916054605),(1593,4263987183132734),(1594,2199422119911302156368),(1595,31733160643),(1597,16383610035910),(1600,4186671471643906128),(1601,7473408101683332),(1603,8742245595452099),(1604,47395913230),(1605,17625670340807),(1607,32808217284),(1609,61971139),(1610,17626208529561),(1611,3501243204868056196),(1612,6349949326872068638),(1613,3419215024386079),(1614,8605126662721),(1615,8175442373693449),(1616,34022480065),(1617,17626196957851),(1618,1135567161026332116225166),(1619,17350658477780),(1620,8317005546682424),(1621,14525359287986),(1622,2338007347317143078050),(1623,2134605751262761797782),(1624,26146317310529),(1625,8773990094818454),(1626,56732355),(1627,14591655979071),(1628,24205521631312),(1629,17413864512145),(1630,32397664910),(1632,4294759441364491396),(1636,100201025),(1637,34022474448),(1642,6677218756628),(1644,27971127435),(1645,17622441762509),(1646,8599510254410288),(1647,19257708261896),(1651,55405747),(1657,4367838968524921506),(1658,7984500744212),(1660,12668041744933),(1662,20036260486),(1663,1211162225437074199763618),(1665,15896651830404),(1667,8739909145),(1670,2310247085608601717892),(1671,64078549),(1673,59091573),(1675,8606197258817),(1677,108180),(1680,4440104917056171155),(1685,27836125841),(1686,18427024251396),(1687,15420046491720),(1688,9023165822945801),(1690,17419511123640),(1697,15417631883327),(1698,28393513456671),(1699,32400839881),(1703,47277470305),(1704,27827707019),(1722,17416687291012),(1723,3320499291467827720),(1724,812829860432145820680),(1725,62496963),(1729,1921998196476869644842),(1735,4265293525332024),(1739,219935),(1760,9023235636682916),(1761,8604455579708),(1762,8605529321532),(1763,30948886),(1786,17616928327816),(1787,31320526479),(1788,17615851909669),(1827,9019865933308453),(1829,3428587606671647270),(1831,29706755211),(1835,2180469704383663479352),(1860,47270107721),(1879,9020278788618803),(1880,25549696675),(1889,8739896857),(1920,9020692989516344),(1955,8606197251132),(1980,25471543),(1993,24202299088921),(1994,196437),(1995,3418733584072218),(1996,92324437),(1997,8882986311865036),(2000,4566173758381447842),(2001,15487404637244),(2002,8777707397673143),(2003,16257409049),(2004,4259329128054479530),(2005,15489718391438),(2006,16383207117454),(2007,27836912270),(2008,100170775),(2009,4406171002764348),(2010,213845),(2011,16385488820934),(2012,13353362459780),(2013,16792293812357),(2014,9021517648185424),(2016,8811378329081483),(2017,32797448837),(2018,8458432946446417),(2019,31758879),(2020,211743),(2021,38403325462),(2023,13237654830219801),(2024,51730597),(2025,213885),(2027,203589),(2029,1192254240421764630419610),(2030,16265816641),(2031,8605529308220),(2032,66431641),(2033,33484286612),(2034,1163882317823269557054613),(2035,7753915220167812),(2036,187149),(2038,17140191948447),(2039,17418830579885),(2040,32397673631),(2041,4406372993351193),(2042,199467),(2043,110128671),(2044,100172343),(2045,25369856480282),(2046,204661),(2047,4494292362021395106),(2048,17074705257188),(2049,211839),(2050,196449),(2051,16524813650120),(2052,6678160371231),(2053,13041430047),(2055,1921998405724320063501),(2056,39209683460),(2057,4404724128578616),(2058,3418733988575288),(2059,1211226788970686950502562),(2060,13237654827074073),(2061,108327486),(2062,26130208831553),(2063,8777776389260450),(2064,3027142944476187890246),(2065,17626208790753),(2066,1587452352362197524),(2068,51302924831),(2069,220001),(2070,4474294779414),(2071,8142461599575702),(2072,8330246388792),(2073,27836909713),(2074,47276409424),(2075,16802683423),(2076,53818516),(2077,16796599294612),(2078,14252096437905),(2079,25871438343705),(2080,84179991),(2081,16265814081),(2082,12668319904389),(2084,14868009003144),(2086,8777913827689634),(2087,4620287239821255245),(2088,215833),(2089,47270109257),(2090,4566385344844487323),(2091,34022468244),(2093,17624591610061),(2094,9024343210291383),(2095,4406374609219097),(2096,17626207217372),(2098,8605797756990),(2099,16039743163012),(2100,14433818),(2101,67238613),(2102,32400841389),(2103,9023170136826479),(2104,4637629982074502200),(2105,17624591612105),(2106,32806906521),(2107,108293663),(2108,24266715721776),(2109,7259132839403140),(2110,8606205395516),(2111,109085215),(2112,25854794051640),(2113,100201022),(2114,26328300025904),(2115,1173121188927124502),(2117,8883536471118540),(2118,9023586195264049),(2119,17418424774839),(2120,13700725567154),(2121,17419646132941),(2122,16257400345),(2123,4474160561689),(2124,3320851128609951269),(2125,13237654829445176),(2126,14320815146638),(2127,17625670316183),(2128,16524813914830),(2129,8598673440281),(2131,17143959761079),(2132,22005416229943),(2133,47270115401),(2134,17615851899401),(2135,8328099959321),(2136,7775921126937),(2137,3970641080187719812),(2138,17626208522393),(2139,28191),(2140,18973426985476),(2141,25475103),(2142,195639),(2143,8330248763417),(2144,8329038429240),(2145,19251266073110),(2146,13767018557961),(2147,8318657665536657),(2148,17418830568084),(2149,34021169307),(2150,8918925657080994),(2152,7530630175),(2153,9018628712450057),(2154,19662099985433),(2155,28104011913),(2158,2273154701721233337481),(2159,30948889),(2160,195103),(2161,13431479821),(2162,47270109209),(2163,8671741968485559),(2164,8602969980441),(2165,87874622),(2166,13457771915180062),(2167,8739902495),(2168,25543126158),(2169,54357663),(2170,32400839825),(2171,26130206726716),(2172,17143555274959),(2173,8602970766873),(2174,16808985150),(2175,64072345),(2177,66431689),(2178,100195393),(2180,100201070),(2182,33618519735),(2183,30646553227),(2184,7638342180358),(2185,6903672443376266777),(2187,4475466169718980632),(2188,17280321821380),(2190,16518485696575),(2192,7895337480273951),(2193,74989081),(2194,75001375),(2195,28507736741),(2196,25811296319),(2199,12814753958238257),(2201,16247379040923),(2202,16317833628297),(2203,8741144862728288),(2204,16383207118025),(2205,14821226855311928),(2206,16247378249867),(2209,6058338184735),(2210,16313948932740),(2219,47270111824),(2221,16265820222),(2222,4439755276799274151),(2223,7567882876976),(2224,2217904611242115932302),(2227,34426180325),(2228,3500820990655270020),(2230,8493544826543240),(2232,13237930111314488),(2233,16315023723157),(2235,4158434066866238),(2236,64073941),(2237,100200991),(2238,93843),(2239,16270781977),(2241,16378901371947),(2242,4367980190405057186),(2243,31721609861),(2244,40025478671),(2246,7754814358917828),(2247,14321487285439),(2248,8213862748890262),(2249,47270113357),(2250,8918231200126116),(2251,6414433838246534),(2252,17418420312740),(2253,17625668504248),(2254,16257415193),(2255,16313948932745),(2256,26145243576380),(2257,48318105),(2260,17626208770733),(2261,10911423485731862),(2262,8602976812087),(2264,34426185876),(2265,1211263844870033907473058),(2267,7296518382493316),(2268,24206058496073),(2269,16265801247),(2271,24202298040397),(2273,8175441031532648),(2275,4265433113074232),(2276,8811378329097365),(2277,33618242231),(2279,32528492181),(2280,16800081341604),(2282,16383071558791),(2283,16524537583269),(2284,31326309001),(2285,7778344148554),(2286,24202299088457),(2288,31328406153),(2289,34022468292),(2290,8882986581084364),(2292,4265088441942577),(2294,3523669570886154),(2295,17140310936708),(2299,17349582638796),(2300,8882986310277291),(2301,114324),(2302,17626208508589),(2306,8882917590800497),(2307,14936870577318),(2308,46226083),(2309,3500680253165605508),(2310,16796194276023),(2311,55915668),(2312,40026002954),(2313,109210),(2314,32528492187),(2316,620167079386043755004522658),(2317,9024613790093509),(2319,30917873295),(2320,17074703667395),(2321,33349030595),(2322,4006810749037784198),(2323,8606191992345),(2325,32817695),(2326,9857681311412758),(2328,8459670569719881),(2329,16383071298190),(2331,8330642996761),(2332,15972895378596),(2334,57775764),(2335,13378667592854076),(2336,128660),(2337,34022474423),(2339,66401428),(2340,15348109232264),(2341,28667451054618),(2342,13043281975),(2343,16588953962641),(2344,4294124613665644686),(2345,30917873289),(2346,31320526473),(2347,3826099816826420760),(2348,20562438546962),(2349,23667758213),(2350,84210238),(2353,17418428455569),(2354,13219816616599),(2355,16378902418055),(2362,8918789685604002),(2363,8602977862169),(2367,12963875762264144),(2369,26327896839194),(2370,15146256009364),(2371,35988446733),(2372,3320853204712845320),(2373,31998188233),(2374,15764327850157),(2375,1163494918183321801921668),(2377,31729223835),(2378,16808968760),(2379,9023445001366096)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29912,get4 s29912 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29912 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497d0420be9329410c35e915943639de1762738c8b22e80b5306c14a947458b8c383e63fb83be108a51d0d7c35e50a835e0b988c24d8435f0b9835e390835e150893e41d90224048c1a162a41a33e893e155a101162cc8a24f907640780b6162a1f9322c35e23082e64d24c1b0be88c21dcc2e64c2458b7e987721628c8911dc1c608192ca02d435f15081a239d84762f88c1a90483ee0f985e24aa83be8bea30e0d0814a0d7909a362852539dcd9615081a239d45430c282e615093a6150939a15089d685d933d150c2e6410854235ea1be4d550430b993e6150c2e641085424d8504315082e63738942275a499373c2fa4c2454341985420b082fa373454315088ba17680b624aa359150c2e615082ce0be854249789d641089424dd5043915945d177d55681c45430b990420be85de410854206893f26a1a106434820652053f341093e70bea16e515504341088c24cf504315090420688206175a10652090d1410c2fa2309309150d04250982e641082fa15085df556854741a9495150d0420be81a2150854657785de526454741082fa15085464d585de48180b5150d456177854250550430b990424e880b6805935d410c2e641088c24f9956635a85564fc53e74f99361410c2fa41088c250f50430be940e2759041503d40e51855572f888650b3c2ce576525f49795e9373cdce528549f1758e5d526d49e7fb513f58f980906ec4d606e84c9397e10652790d1373e16e51845775ae95dd15cd19252641a30c082e6068455b75e858e75341a315c85761568a0a44f8e5e2f78a3e37d8dfa11d828a12ea32a0cb97ea3338cc60688a363738afa537462727489ce0bc457715d8625544cbca7d0a09a57b46270c29512189852e4d5935e4d6934a35aa38d544c30a189a26e230862f23993f5189c55a2fb862e1899511390e2424d5455b0b9830215d8559159c8c250a455b156943615693621568d6a176829e39090da6cba16e4e9856686a9335156c30a555830a0be855a2309561555d35e9159425156c52e1569555558d06a4ca55574cf930a8bf85d6600920633e8b2602da2f2255934553ddd5e77d54df53d94de856a1a5544ca3e12e83ed53dd4de6b983666be54df6caa15a731541b1e683ed505d512545920653f541357797a204f97dd503e37654853f36a788c2408a27655553e782f80b5146cd6a342851a8b8525f4979521359da5a3598485402d00a4d3537b2de8c394ddca26406920a92695614bec3ee0f983424be53730099619231d89a350992a35fa3a2360a13e46884ce5aa849a231803e5ac52a733e8e0693f8de939dce76635529301d8072135527b8db8fed48dcd322fb92aa8c383ee0f983420ef8a8642692c52e8cd0e2e8521748d8145484cdd640551a30cc8326132519336da1b942bcc4277050ab15f84cd422c48e5de505f5e299bd416c7f64de4dcb1528dc92edc88e2ed50570128eb13f2c4563f2504f395965140fc56e42a5007244989d400ca827f847ef1fb903d0acd8960ac4fef3f59411227c5c222747cb27487c93faca7a6864dcf2ad8dcd3f2c34a4a440e325b80e1168c21261a42cf85b96b5086c5be0a789d624a9f327cb9b8a406901e3419f923e09fa67e582ce16985a2386821a92ca3113edd0b259e90bd3e9c8ba815993105ec17a5034f9b7cc80b53d9c55684d4f63277a341233e0566cb88cd3d5c0ce2048b221ba4ddf2568ddd3a8c87a2778ea13c0dbde3c09ddd07dddb61e09bdd038c55e08c81f6038828d14fc53e9164f3f3f787913ccda6e6a4878e61e46df2c58cfa1b74f1b6df9aba1e39ba13c0c78e76d4efb361823215b852135bc5c235b4eeb170a2bd3b3e17a4e74c972778c953b1d896905833533fccfe5484ebb7609e223179e1d3a5c3be6a84e933d5844d38bd4b639994b938ac29e5fba0fd372c24e40b853e5a34dbf61893c135bc5da35b4db33fba24535bc5d65534d5734282f1340da2651444fb13f84f933fd4ea04f9461328c5c23284cdf0848f191d7c75e27a4cc335ea2267fc4ca38429991325c9e20bc4c8b277a47d100c4024c24b571b28b552eac3d67e8469b1a68ba931fcbc2641427b14082792efca620d84bbb01598a92edca0a0a989c52ebcd6e80f4bab79e9b5a1b59e652e2e19a33d9f412dfca069424b6f193865284e4b072818f012b7ca0a2a8c2be0a8831128dc72286b413304c9d9675f83b26c4499f5eba4665d8499b2ed8a3a2ef490f02890ad21ccdb2372a1ba076486f2668e9121ac99a88c4867267a26520bc87246488751ddc4c2378469b1a69e6a1b69b551cfc10a8f6469b1b386d26d7461f1588de1165c88260c44df37da2ce2e242870a1826e248446f1278cf50fdcabe80043172b583150f2c8ba89342db08d82d90d4dfae3ae434712385210cec0762434337426852104ddf6e23c99b504bc22e50696a9001c12e00181350c5c08622e869d077d2d289341db03c80fa25c9419068c82e1288b3d05fda46688889662c414b0d481dd) (ReplayFast.packedGroup 6 0x389c95a25a915645380b644992de4088fd28288e2644b8f5622d4e2725a91264558d4a121914e4b790228288fd2204895a02d8a062a881c63d599e937dc42e0f94dcf8798311352c00a09944870b782fe099848607b857a19284a2284987e007865200f8a6a296802a281a0da63b87a2471881a0f6836203c8b5249343e70f98265351c4a219286525af48b315e81ee35084cd121c4a2284864a632987e121489b1898a29208c4a220887fb30c9af50fac3ea099477335295aa135430f16b8051099c7fa099830e1dc88ba22688c24e1489b226933a1fec89a099877235191ba46c830222c8dce1fe868e4e247fb2268d46099830e22e95460c088b21dc8a1a835a2063a1952e459a08627487fa54ca4c654d4dcf2268d460bd9439351c772351a4564e24d4735182660c38772286a0ae0c088c285d89d2356a0d65918e86920a125351c266081830d226c266226830d337c93e639426709982de0bd8772273a1764ce4ba320190291ecc54a24a89ce28990323eb901a3dc85ca08584ea184837a1ec4267099877224a89ce289901a801a17685e95260b89365099c772273826685d943a1dc8ba222c89ce85d892a289901a801999255191b646f85c240c8fae152907e18485ae116938a93a9541099c2e2099877224a89ce289901a8018ba222c99924e142670b88ba21dc892a2738a2640c8fae15882423619896406a00622c85ea879a1e214984a21018cde0998e264c3a4ee4e24cdf12885c2763861216b854a4e2947293a960251f4c1b15296a52e8c89217c97f51dccba259d87723068ba20c19385306cba20c18cde3068ba1337ccde2e88d46552938237388ba0c389de16b8e29373cba233790d65524d4727c82fe39983068398d4603e930e862854a1589b51351d30e4d989f2834a0ee0a48efe0af81c64fa936d337d66e2e847733378ba255287727f9966d337cba20c18c1b0bf930d2e8cc1a2e8937d31fd2125374c1b0bd937d2e8cc1a54f8ba20c088b1306c2e24df4ba30b085f22e8938a173947a489922a41a920a85b966a3e795f693a898a5994ba354f88b24969479285c5ae33749cb80d8efe57e49a7176a506841498b116854a18448d7189a175234c9d616b9935226c2a290947730ba830e0bf83060c2933a4c388b21d4da1e33ea46d0c3c7520c396551d4c7524ab95391d4c75257c90664a894751d4d2a20b0996e230965e51da17687490a248286264e290da4068e463028752393965a3ee92de94596211d4d476250920a4068a2e1faa17618989ca230965e488921e350856258398d25ba8c7d16ac45616a85e118de0de7789f163199f0118bc35614845e71799dba7738c4677445e71798c5a3139dd9179d0ae76f45e363a8c563189f0916acc523199ef9162d56e23096f1151cd46425453f252853d150c9d63ed8e0d142c7f64168c1641b8c6912cc16683d400b0c08009118c64a81984a10d7c83264341eb11c93d61429421068d94681c400b00281a207a8e56118963a18d85e6285854222e835e121d14e443910212c80b50d7c00a07a8d42395963a1508f8e37d99420688a0a121a3628e783d62f996ea468904e44e8a1611886360d7960e2bd88768c79f8a62445436508be60688d42468904e44e8e5627b8e6e29a84a23fe8b5112cc62612c42e74e6a16e4d542cf26c89a68c8a19907ac00a06882ce39882e607a435f866a36507ac35e509835e4d781a200282ce1789d620bea11e4cc8212250942e85d920a18b89ce3bf901a02d92de28b93de1fa81e90d7c2fa0d782fa23081a20b385e2118800a847877237f935a1509616189a17d150dd6248d435f4ca906a4d542cf0b9835e0b3933d121e0c28e8435f0b3835e0b9935d0d7c35e068949d0d7c2fa1dc82cf0be835e85b830a0b085460b3435f23093a20be88c24199331044c94e3d9400b0c282e60029362044800a0d785420b981a21788e6a4d7411300282e64d5854216a800a0b981a211885e20448dfe8be9d62361848605683be0f983de0d0a3ca49e935a4029349056dd6230641131d485aa00284624aa894227585420688a2640990724088fd24079fa67da85e209382e637f935a0569346235934e1d5a51a044415b22e80b68be8a0675889d625a889a162934e1d58159162dd622758d863f98c1604e858a2e78e1a4a98e0d226c7ea200889a4d38cfa7d79f868db475300282e637345ab0d782e64d7800b410800a50a44870cf9f860f783ee35283c22fc41137588d8603e84868038c3680f8a860448de9121e2fa758927a07f833e8c39f86022a03e1e69269044c8fa422400b410835e15081a25099146453925e084829e17685e239a9422482a24636c9b8e42c8f1e50088d24378e46302800a4fb89e22e9898a383874233ea2c27e1a2fa8db400b410925e0d7942606885421788e6a50885da8918f1e4378e463038f123e182126e38d7235d8db248290b20a7914a45084da1db88ba02d89de3a88ba2292903a3da8752002811212185a9)) (q (ReplayFast.packedGroup 6 0x2fdc37a0984bdf0b894212ebc2f65084b8b172a3552dbcd4a55f4b530bd93592d2c83e37a4b3f2be97c12c6d7ca54a95e12c1ca0a38d49a70a789a52a1cb920d742cf361864e149400b00282cd056c00a0564a83002951129ec00a4be4a77002a36d29ac00a60b4a5b0028ec528bc00a2e244df00284dd288c00a2eb4a1f0028b05052c00a052433700283350b6c00a0b649f7002a02d27bc00a7ff489b00299e50acc00a0ac485b002995920fc00a8264837002992d208c00a3d047fb002a30908dc00a08d47c700297811dac00a93a467f00299fd194c00a2cf464f0029099192c00a86644a30028e3911fc00a80f420b0028209119c00a7f344630029f710f8c00a7d0435f0028a85010c00a01042d324280b90b1c6ca2d4421f4bf8521058c97237a40ef2f7826500fe41209940370f8826500ac00a0cba2d1007c00a28fa33627b896690c400b00d801e4008d4a002864a632802a3d6831100ac83e007c162352803e0b484a229d8a6a2968bf2007802a2d2821e4949276495926e2028b1a2e99eee03b9f11087c01e00a816200f800a19298ca27f8f5a0b8876a230917a4748e0a47d40ef20e8e8900ac00a0b4835e128401f002864a632800a3d68162352800a0b48e8a65a800a0b4864a0078a6a296802a25580ee07a8b4a21d9ef67b5821e6e4416300289f619284a28198d4a4778f5a0c482a228493f900fc2d200d9306002864a65a8f5a24992ee27591c233e8d4a49c90764079fa680e4037002864a35691c1002c00a00d830628b816245b400b128803600283060bf801e00a89f23fe80ee2968a6a00f82d22d28a7a28b8d5e1929f1a6e99eea087c6d6449400b00285f228b82d200f8e79058c2d246a9161002ca2e0028d4a49d400b352800a0b490e649c403f1fe8035002c00a00f8d4a495403f3518035002c76e0028162352803d058ca5a28b8a762fc8036128865220a9f566bd841637d403f0b492724989252087926d002c0360b484a220d9af6302803e0028e7249c9262494a2127ca82c5002c03e128803620d876e29e82d22968a2e357864a29d9eea7c1877e7c88c02002985900fc85a00dca2e0b484a21948d4a058847e00d927649c92624958d0a22d92526a38a2e352803649d82d249c9262342847e4958a7a2968d5e29d8bf23a2a09e49b4037058803600f900211984622da867d118c4a219390361184467058847e00d803e40087c61288c326bd87ea226901e7e98bf61198e0d1f1c2d24ae8b6a47644670b48a2e3528a7a2968d5e39f864a7ba878e70d403f00d847e0588bf60b48a2e3528a7a2968d5e1928a762fc8e8a00f92f64b687c64ad893e2da9eea7c8877e28891f640882de404921a469403f0b48d4a28b8e8a296847e29d8bf200d8a7a35784a2194803e1199de67c88c5e2e99f1a44b9a5691044670b48d4a28b8e8a296847e29d8bf200d88222e98465208c2d235592b9119c5ae7a7403f099803611f8a5a28b8a762fc8a7a0b48d5e119a446458912e02d8b1e2e98d0a7c340370588a2e0b48d4a4b8847e4af80362968a762fc8e8a4c0845a45b864a2a084663c0403728b847e4af82d24c1801e00f803600a90027e391fd19fcd0a478447f20899262e7876e128864a00786528198a0638aa1661fa847e1188a7a0b48a5a28b8d5e29a8b4a3528e8a7c681622fd893e288901e7e9867e49b93023ec92d919fcb1a449447f1fa8a5a29a82d22d28d4a28b8e8a0588bf619287c6118893e2db867e7a49ede70980622888a1e40990724188c0a11f8fd675c84267b185fa43992752fdca2e27389d64b844630b49161058ca2e4b592f245382d24bb84a219484621da92b2058a07a65e928e08792e92dbca2e2c6867d1f1ca2e0b487c64bd4a834c08a762968bf6128864a118922e4af9ee2203865a7bf88324a647fb12888361fe4a2f28b8b6e35282d22a0927235aa1be0bf91812a0ca2e2db8a820b491628bd90da6cb80fe4834a2f2a08a2e4404b6f3528a2e0b48b6e47e91ce4789fba4794b6f2db8a2e23587692dbce260994a83352846228b82d20c182f61da871e1898a26406a0060b4920a47e99924734a2f0b882c20b4916202d8a2e84190da8159f324414a2f1708dfe446476b0b492824bb448711982650b4cd4a12182d2128801e194803e2a0864e0b882f669584b21f98b6e30287ea1da8d6228b926685d91cd28bc4861da8d6228b919e45e91364614a2f1218a2e34591e528bdf26406a006882476b35282d2118848649592b24628a2e47644871da82d312182d21288e6245344870b48486352911a28b90024404e6b44e826528bc94217390a24368e463029af63f587ea04e991228b448712190f5398c9f287c42d312182d243d4e272fb99250b4ce260ba8d4a4468e2644082d285ba48644342d31288e2645585ce08482d2207912e2ff916d0b4cb6e6bd813a302981a0b44e571b39b71389ce264538c8a352911a7cc901a7e480fe4409fda7bc910d38ac4a21928652281a319) (ReplayFast.packedGroup 6 0x3e82ea07993624d29346033828a835869248f80b527ac96612849831d4830627ca0e6252a12a03f854a0848f16828a1864f78e6a4f8494b34089f22eb87520c1a0e627a896639882ea0bf89824c2934e25286a633086de4cf4cc3330887a322498334089f22eb87520c1a0e627a896639882fe49693221a986de4c4a0d226088ba8a1892e02d46df36188ba15880b637986de37b4d030c182ea0bf81e64d2925a4c74baf2eb83060ba82fe0798a1a49684012ebc30633f8e020c182ea0bf81e628684022eb8dca4d24cff0ba935d1d4c2ea0c18d020798e6639687520bf85c233f920a83f829e42c8f8638b85ae435a1ee1698f0b1158b9e0ed83e538bce5a3999435340c1e63998e5a1d482fe170935e33fca1a04f8d6a3728cfe27885ae68b8d027d94dcb286813e154a52a4d84a9b1fe846a29e47530bf82ea07987520bc8e5a3998a9a56c95b6512855217092052a6c1e61d482f23968e662868a9a372906a33f4dcb17385ae7a34a9b0798e660c193f51d4ce6607983064fd82fe0ba8e5a39981e62868a9a56d875233f4a9b0bf82ea0798a9a5128d57154a5292a6c2fe0c182ea39981e6286875210049eb0ba82fe4d1925a4c6453340b853237294b9079c2fe079484f29f8d5e134475f0308041199cdf63aa8d55079c84e079896225491023aa834b2f887a5079c6660d2884e1778be21e9910208184b612a82ea82d830a4908c3e11a83e6079a3c23d0842a1458e2e35b86534009e1d079c84e2f887a644085de0818eaa07984b6130832602089ea1d689ba1d782ea82d830a490876e30f8651199c84e2f887a644085de0818eaa0c9875e07f81e612d84c212a808227a875a26e82ea82d830a490876e30f846a0f99106194cf0a32086528868e2e17b8d6e6f99b36789a0e27889e2a0128a9a199510782d924230fa3c20298f4210a851638b8d6e74551032f8846a0fb50f710a8cc938bc53240b8e2d425d91a6488e066424f2326c89ae4258f2268c4e2f3728e2d439df5a4dc998107fc1fe079804142be2fa15f49f715e89f500ac1e607f8029045c1160cb802a1939a413fbcaca3fb509b27987a5425da7e69e89c52a1caee2a14163361816141cd0723158c627c750737bf8c4a7c050630df9c9503dc6ca03d48171b380622a48782205504f76d86ce77250430e39b2140dc6ce2a486fd40ac6be118500b64f900a0e89ca5409c1920c4500b0eb993d179d3ba20093b1178c9425b841c3070804116ac5e616a8c5e178459720f8595400c37e7604fef2af8cc93f5cb120d74fbb0ef811d22cc38274042fb3ee8e16516a16e482939e40682fa22c9f3292184b13eece165168d4a52d951e0a7960a2f74e9707f8add385c2e24cb4b8b4348f762e24d7f279979522cd51a2308bdd0becbde22c82fa5408d7e0b795cd35fe4565f342fb27f8d7e0bea1fe33e955e0b78d82275a23a3eda1fa38585ae5c84d835f888c25794d7f22e951a4cb82e2230945922cc12e54088b2286932e0c0857122cd09e12c457383588ba3a1412f0be812e068ca1a2f7412f0688e8604b833222c412f0688e8625c8a0a1ee88b207b8d4215e84d639c834215c99ce2d4812e1194b5335f8d82231c64a0f88e3515ccd4207b89722828232824a14e15c89b60af41a30bf88c612c81a22d497a6274a1760b795e12d4c2de2308b51068c1ee06848c707ba16a15e88c51a0ce521a042673a58265068c1a20994fb35248265177c5de0994f738c382653dad41a0994f6758c82651d7c75e0994a2f28b82653d6e0aa0994f5782282653d0d7920994ec77d4826527bc9ee099489b22682653a8dfca0994e737dd826539be3fa09949eb27a826538ee3520994e2b4aa8265389e4b60994e0b65d8265280ca020994dff62b82651fec7fa0994df74808265358dfde099467f19f8265355e49e0994d474f6826534fe1920994c233fb82652fbd69e0994beb8cc82652f9df8609943e30f882652f3cbce0994bcb2f282650f6c3da099433f0cf82650f5c3d609943cf0f382650f4c3d209943c30f082650efc3be09943c70f182652f1cbc6099447b11e826511ac46a0994be32f882650fbc3ee0994bd72fa82652a0cbe609949fb2f582650d0c34209943df0f782651b0c6c209949e72fb82651a0cc22279895282b8d3e8f189fa351a04628f808237e879a8a28a821a04d4759c8d526474c030339b692f7cd4a12c8bde0c18c01345c3320c981ee15e84c530cc21224d853683ba1a24da8efe2fd4c0330082fe4cb4c034ef8c0250c925a0ba9359300c2ea4d6a16e921939d2f7cbde50b84b20ba82fe4d6906a4cb4bdf0c184b129eca7a0994baf7f9875202d499f8cd8d421928f8d12ccd4a5c58bae5438bde57584b249697d912ccbae54397162f795d603f8f1e4378ece5c58bae543854a5c58bde57585ce2eb950e03f8f1e43799925f585623918c0a35082667e1a2fa22e97be24d8f168288f120a782124b9a05a8128262071a1925e68aea92580ce12c899d))) (q (q (ReplayFast.packedGroup 6 0x7cca0ca40690222368d768018fd23918b66312903a38590521fb83aa4c68a862ec41d3074829a1338e7645744cf0a688c2074429b0a684ce43c429b35291160a6916a17081d225092390a6cd4a445829a44c81d2438887e19084ce43c8942191915e1708f7e442862a1da915118ac80218a46473529116074916627489ce44a862f35180b5133c2de43f429b43f829a0b790f10a6c1d2250887e190a1e63df9109074d14a07484ce452829a4578966352911627c90e218f82c218b916a39486820bf90f219191323fe99b6448a43692185c217b80fa30046474528d4a44582fe43c84ce858915118bcd4a45291160bf90f2173829a457887e191913e2778c8918ac6421918c1687587c1133d14a352828a445429b452829a0bf90f10a6d14a41a81d30ba90fd062c62e0628086220a24e0c9890224188ea352829a2ea81d2133871a18a84c212a8dea1cf8f421488e311cfc9b622380a60108e4a30a44cf062829a2ea81d2220a24e0c9888a226879a1cf89b623f88ea1ce8afa81c84aa38b429b0628d4a1338e02220a24e2b589ae240899223a8d9a1ea8fb2210862a1308dea3a2829a1e7805118ac18a22086291cfc18a02188828938ad60c989b622398be1cf83ce366870e211840a1018b8e30a9a05211c9b6211841630a875d211c8fe2408a9d0a6c88a2208d5e0a6479f3819a91133c4ce06288821308629133c62e133473f220a24e26b899262f87a918bc18a220a24e26d84b681c44cf06284ce22084aa18ae24e26da071133c73e0f581d23d0873e18a845618b879e352890223a8dea14c81ee133479f0f581d2220818a8938326222889a8f08afa38b462f220818a893873e0c9888a2268902241862d1cfc79e220818a89389b21b08d4a220818a89389ae240899223a8d9a1ea8fb237a88421cf479f220818a89389b21b08d4a18a89ae240899223a8d9a86387aa3ec8dea2108e8a01486024f1462b062862a211998e65f99ae0f5879d211d8be0f39a3a677879f16381d118ac882062a24e26c89ae240899223a8b9e38d862a6618d4a0f38d9a3ec8ec637a873f3a29a1518ac99226d82be35289922e7818a021888289389ae24088ea18a83ce366a18e3b18dea07b8e320ac831118acd4a26c899238d8882062a24e26b890223a99c236687aa3ec8dea2108e89062c6ca2119a3612d84c2352873e18a818a294879e66699ba32a878e6124cab5bd854a07b94e91e7c6ca68d84b613084aa0628a522e783420c989b6222899232a83aa0e983763c890962be835e1e78e5a0f08b8d1e7c79e60e4e5b92a84366554cab1b2884668d84b618a818a2948d4a1b28caa1809a221be985d32acb9e5bd83aa0e98e5a61b9a66608872232a4e5b1df878e61c98761c897e5294d9ee1be985518ada3612a84c212d89b22648e360f581d23d089b268d84aa130899238d832622283e212d862a24089061488d4a2948b3638c4a53352890223a8dea38c462b26c9a36130899238d83d60c9888a0f8807e23f88ea2be8f59062da3612a84b624089060629956148862a10681d118ada3612d84aa1cf90023d09a3612a84b6062807e18a83b62408906148995626d89ae22384320478a5a441462b01f858e0ed8902241852265589b626b888e10c811e296910d062c62a06281d118ac73e0d09a3612d807e0f599ae680862a0dd991918ac88a2238bed062c73e68d84aa13084b601f832623f890224188ea0ed83e6396902e61599ee0428062062862a6fb9a0a2948fcd062c8fe23a87361ca818a02999f940bc32668d807e12d84c212a873e39683b623f88ea40b8f5a92a9106163910f0e99805441c3a6605502f68d84aa1cf9003663858e65f4f5b1cd872a06281ee0ce4e5b352890223a8e5a37a8e323d0d9e216399c9396c3b60f9862a38b83b61128e4b07b863138bce2e663990a0de981538bc58e65f98060de98fd1cfda3612a86ca0f383da074873e68e858e677473f38b9a221cf985d38bce2e16399d538cc1ee14c4e2f1cf858e6144dfb327a3ad2a7cb122e3473f2a7878e1cf418b26d89ae22380d6062811e010484737e8842211884a0c989b626b888a23f8902241899223a8d4a1eb89e6226a07207b84b613084aa38c873637a833a38b4e3324089062be8b3638bc5223a285326854dfb26b89921e84de753f94522309505372c4f29294d3b0818aa1348c3b245f4d037889ebe0e19d2d1afc6be05d87d932ede0e0e19d211d7c90623f888e1d748f323c88fa030485b32e8c9e0fb467f2828e4e03b8a3e38c8d3a3488dfa216867d330c54a8614baf14da0f12d2c9d23924a8724ea04115cd09e15c42cf75882cd28bd1a22d2401f394801d22fc95a22f453f085853d146c9de146406f01ba021099c32e2a1416f05b826527ac33233a835d267c46227149833508e4e28f9a6a468899d252ca8228b44033528f59052c32a05242b309082b10a2c94a0c182ea0bf81e6286828a4cd840243b89e90a2c75225289820bf89f28398306) (ReplayFast.packedGroup 6 0x79b4a2b5c196825c494ae593957527dc3923f29c910e7c39e27d481b402881927de38627d9aee6b549f70e8929526cdb466ce878e6aa499304297b925ec97a7c59f123129dd5262dc8e734497b8469dde3108c5e778496719286c1251c56211f848e13249076bca08218448b37b88c5e7b743670d99cdd22bc8ae6db9eaa1b59eb522bc8ae6da86da7ab48af1b48e55229cd2e354835d227dd9a7a28c527a548977159c4a2259c39213df3250a47ab1ea971d211c41e06a436774a83667694843633878272b9e350ecc8fe2228fd50e7e3860e783b1207c9962819731206db4267c9ad51b7c6de26647ef189a2b5058c56e05847af1eb8c5a3139cf91ebdcea3109ced1e7c46a42146df7f480051aae22e53988c2512422b2ae8e9d015c22a932404f01380566ed46a732d8dd62d6468328187ad13bc4ee17b450b2e98509191d0727779de23119dc9179c64e14a45472aa8aae7b644770c9832e00d43c70f180b622e93c221384750f1c1e64ee892a273889e07983c611d86aa0c443c707993ba2738845079d1121fb83c639881e61a093c5079c8a615180b61fb83c639893be07993ae2e989e20ba93420bf864633ea1c2383454722e87ed0f1d3b2322896607993ae27c887a0f185e60ba8e660bf9342839816a4ea89361a9a2861b7938d0f1c2fe21041e744481e615193b217986820f14547079881e0bf816a11d99960ba879e4d088b24e3a25286a8f127e98c8a4f189de1518e0e33e86451e7c2ea0a79341179c81a4ef8c161ed93c64ee85e62758a2a465901a04ea00625196024e385b61e7924a4d0481b4ef82ea0bf881a4d048a70ba8905206cdb205a479f4f1a4564ee45472e78a061d597963fd87ae4ee87ea2068a2a4ea901a24ea49a4e385464829341151c79e4f08d863a082a209086aa81c80b622988ae220a05e1518ddd241d38e22ce16e4d047ef0bf84751aad1128be86aa1fb85624448be634a824217a92c62a647ef0a893be0ba82de1fb464719193c6277887a11d856205a91124d0978e85d93ba23a8e668be93be891913e36c8f1e1d093b24378e462f98c0a05b887f29da3aa010464711d887e322447711d890611d83c619188b111dc47605a93c241a934111dd3c205a82ea0a893ba1e7847639f897a90780b525ed3c64f0894e41d9022404901a801a212302901e7e989d635a8d0a3838d9e2e78b1611a8cc50f1d3c2213887e0f146831a082fe241c87e02d48eb259a0b922cca0a34e487f21093c235a816a21fa1be4d0489f926938d21fc2ea4ee816a24d89ce4ee9112926938e8be8e961aa484f0b782fe4d088c24ee48474eea1760b79341210c8420ba934285ba4864e348430c482a221093be1fbd3ba273831205a8936926938e1fb9605210d3ba273816a24d9112926876a4e347ef04e8fe637393b11e7c79e1fb93b91e7c4764ef879e4eb8a062a844774f184764ee47ef0b788c24d0479f4f189e22e98d961e782ea0a893ba2d2901e7e98e0e342a42602d47c315899651eac8c2561479f4d09f8e4f0473f29d99811aac2a220d46470ba81e6286828a36f458b16296ed190dc266ef83726f0462f02084d10ccc332213462b0fe83e917cc97227d43b30e183b26b3459f0ff83e9139c54a05a44cf729a13273f429b6c488b275f429705a82ea28682964d885be0a2920a2f78f9e26242970a58a1a0a28bde17085ae05a9f461709e62152845a77f8eea3758c4e79642970ba82964d885ae17c85c20a28e7a798429705a828a0a585ae50d943211684e50a5c29642d94350a5c0fe7e48f9e9138b5e50b416b05a8d4a4c5416b05a9336083932a0a282fa0a593120a6930a11690d50a5c16a4cd85ae083932a0a2889e0be4173081a07105ad0ee3529316167931217082960a884ce0a6960687982fa04e816a05c932219f93328ad897a27489ce4c681fe4c7982a02d42973528e3e16793124ca829692193310a5cd4a4c5932a0a282fa0a59309167c62a133859d18ac62a4cc8d4a4c585ca8ad89d2273862e4c7462b18a932a85e90da81588ba3e6462b0ba859f85b93090a6c29a133c2ea4ca43c715c80b50a6c20e4cd82a243ba1e658181724c8813a05a88023f987ce02d901a1f1a06a4cc420f083829a0f189d685d933e172a35a87e892a322935d0f1c4ce22e80b615b85c23ed83c64638be50f1c4ce07b85c222e80b67cc901a8018e4630282325aa897215b8d861dca2fa17c87ba5ff8fb618a848212383c6167a07226d890e118459f7cc901a8018e463028f8224aa0ca236864216b8f7a16784568c146433f8813a29d94c64d386aa4d243c727580a611880420afa48226489964bf835e0f18b9a2e785ae386462b07b82325aaa2fa15b8d8640f8efa296841a10c82aa72782bd133c5c287e89d685d935d0a6c20e28685f20c4420f08382de4c485ca8d6a1fa24a8c8a4cc420f083829a0b793310a6c9d6459420f36189d607482de43a85ae170907e22e85627ef8fb618380b63418d0e083892a)) (q (ReplayFast.packedGroup 6 0x35284ee92842db0a882d9070c462070430354280fe574421b16b82190b4c88a29982d2405426f173946618442377699b161b59da1089cd4a52f971e561829e16841e778c9e461e398cd074c926620871d06cc22601041af0aa8c29063e52681c41433528141049c64a39f408f3c39d9d003cd4a39e4003003818e023830a04980027a5841210a83e5063c2ea023414735283c5050c28a079408f352808d03ec16a083809b0b79361023c0027a581460b0808e7668412105840a0ff9e5e7179d22755809a04381423b88ede3ce8f463f08a42175834d023c1460b79e9e063808e0009e9606b9e8a5b180fa6d8837a0e483a674883f673540fb7a6800e28d80fa8ec9e7e1b29e6e2a986fe70141af00383960eb837e06b418f0009e960038c923209d9a7a283ae0df839606381af6d89d220ce9cd5051de9e0009e9600383120518c923209d9a0639e89051c00e0c49e9e0009e960f18e8204b845a7668412049e252797408f1db9c060018ec23b68eca3ce808e0009e9600381460c4818e766841204984161029e5e7179d220268ae2174834d063c3ae0ea82366d84147701800e0b082de0499d9a0fb83ae0df9b620ce9d21049c0027a583fe105840a7559c5e748810a221408f0009e967a79e8a3208aee02396c628181263758b424688e8219298b5049d6c63208e8a8008aba358408f7a780027a5800e281808e3bb80ea16783ed03aceaa0c58d463a2408f3248c8e0fb834a21981723aa406b0bf82f9000c06a717808e0499c060f39d560009e7e11a80e9000cfc63d38ed204187be048800288840eb003808e051806a71781260f39d563f18f4a7eb9c0601d832630280ea029818e03e8a361b2870e7a29e6e32e80622a4863a19b418f0bf80da20b40eb03a84620bf99fa20782bd051c08e049818e01a9c5e6d89c06025cfc63d38ed2415408f76681260c9800e0f980966d8808e78383aa0dd9e8a748833a92a8afa10682324228a79023c1260259b6201d806a7179c0600384b61279c8677b81b20c8805a07481063ac8eca3bc8e9a85c808e09380e9025c06a7179d9a70183e604980920e9837a0129e0e748841a12d9c8601a9c5e70181060498d4a1279e5e00381d277b832206c86723b781420b0a25101ac26e6d881ae09b9b621019d220e09e0e0499b621019d22025814670183fa1039d567978b7204283ba3d28f3a0d384e201a426f04983020c6840670181260c0831a00383ce755810a79f807629c809e03c896e1b29a3a68fa4223d29fae0a08cba7a2871a79b80621e0866a2a99e9a09ba32221c879d0c6dc06003807602780f276683e61079d220df9e8a1c69e6e1e98bb10c0dc06003812601d809e03c87227a2830276683e60df8aad0c0c1260f39d560428406049800e0f39d56027807603c870e79b87227a286ca32ea42212e93963d29e9a0d49c8508dc28278341472b98145049c12618a83ed051c406748412773583ee0fa812605183026d841470fb81460fa9cd61c883f2748831a0da9e0d051c3ea0fb9cd67a2837208d41270cb9c5e7018c0a79f87be0c09b620499e8a4ed881679b807a00390e611a9405049c3026d89c5e7019e7e1ef805e04183f2748809a0da81467838ede301836e79b8782049436f1c6831b1a99e9d0c0c36e08dc3f2748418f0f39d55003c486003406b1279ded003c3ee0639c5e766806a08d9d220c6809a0de83760df9b627839e8a01d84ba12d8abe70181060039e6e1c6a3c222f8b5908dc2367a59d9a01a8302315889e79f9e9e2cf8ee6375872278383a66d84303766806a0c08ee67a283ae0ea9b62783828253443030f9841a7978236766818e01aa4660c09e9e0679b620eb83a67a283f77838dd62cf430308d9e960639c5e01a9e7e1ef83025c082e216f95c108dc2362e69d2108ddd9a08d819e0de9b6108dc47a2bb8476063806a68e9a3e06a83ee0f980761f48abe2e486ca03980d61c087261c683f60998d9620f847e336892229483be08d864e8cb448b2ad89e906bc1ae0f9418f06383e60609b6206bcb66766406b296845621181ae1228069211c1ae6d88b8e7a79e8a32f83ae766448b21183e506bc46a0678baa01a832a2a79e7e3328afa8eca4aa79b84da70183ee0f9878201880763fb841a10783c20d78c221229c5e33681ae3599ded2eac06a2e6c4220f9406b2a79d222e69b6201a9e6e8ec846a11e406b7488b9a6d8806a066847b7a2837e766406b2ea8b8e7488a9e11e9d9a2ec9c05003c63e12784b618e9dee72181b201a800d2ecde7e19587820dd9e0e12e863a47082f118ec4ba12d863a7a64b9b0de838a7668b9a7a24bab7a78cb60fb4b9b32d9e9d2e3ccb27a74a9f37d8f662e38a9e7a281728f04a9f11e9d9a0f988562c58cca0df8a9d2e3c47a76683e66d8a2da2d9c37a2abc41e7484a9f1089d21240dfc202d43b324083b115dce6639385763938a9e8768fa64364a9f393952a22ea16e5ab4a7708b890e0a34a5b11a9d99294dc867a6927e) (ReplayFast.packedGroup 6 0x16b83f2324c2de05a43f30fc9436282915a2d99a0e322c3fa4e849cf50989ce27480b605c93f50fccc8a4e88e022d9888617083f1322d4262d99a0e08340e307b80e20af47cf20087ce406a1c9105c42e10583dd210cbe2279800d190c6421e09db67b7837e74d41e721081e528acd4a28a4127352812513bcd4a13b47ab35287a9015cd4a0154c2b352a251162cd4a16245333528531304cd4a42b45733528571301cd4a4094aa33528aa1300cd4a42a4bf33528d6d2eccd4a88e4aeb3528ae92ebcd4a48c49ab35289a92eacd4a472431335283112e6cd4a5b94b8f352956d2e2cd4a5bc4b7335296ed2d9cd4a4f04ae7352938d2b8cd4a4f14adf35294a92adcd4a55c4aaf352967d2a9cd4a5bf4a9f352970529ccd4a5c34a5f3528e89296cd4a5c94a53352971d290cd4a5c44a373529729280cd4a5bd49cb35294a523bcd4a52e48bf35294b1227cd4a52148873528e7d21ccd4a3a048473528e8520dcd4a560482f3529579207cd4a553481735295751f9cd4a56147d3352944115fcd4a15f45ef35285ed1efcd4a5c847bb35297191e7cd4a5c2476b35296851d4deb21b49eb905dc17607f472394b9f050d1c64e0d146a719390891a8c96a6114673220818a3aa466f35287b9039c0e6007466711fa14d186c4ba186463b1cc801d0ccca5e0c98331038c1ee8d1815211880e290a8f55183c9fe8818d5a470840230443f735283f517de27200745d71a28ca61a645a30f983de128caca2fc447b2eba1c90f1cba6000428b11692cd09bc5be178406b2008bda802a1c9007c06a0078e6a09b83c618e801e0a285a2250929d11cdf324069f9203f426f09b82e218e801e0a2806a22e85a219995a109bc3c618e801e0a285a2250806a22e911e02d85c2273a49a4e4876a48e93e103ac24262585f5007cd4a18e80ea0c185d60ba85c20f1806a36588ba09b93e2921801e3948d4239b85ee14ba4360a7a1be7ac9ece2328d7249fa04909bc3c6496863903ac26e18e85a203a82e2116806a566952a22e975503acd4a18e80ea3a0830e4f840eb352863a0f185a225085c20938ade07180ea11ca1ca4069022801a0a2104df62152825d03acd4a0f1824e2b7826e1158a02279983628f80ea0fb43c718e84a2104860e0bf82f6168829e5be960a1fa847a07a93e20f1875618a460f01a841205a830622ea4ae16844a301a863a0a285a222e841292b841218e828a01a88ba16882f625c8d16128866d104c60e0b78411183d4460b88169175c3060ba93450acc3060bf816909bc5d609b860e01a8d8628282a21588bc20ac460f09b82ea16882de01a860e52288ba85e9662532460f18e826e0b8936a4e445d718e826e0ba85a20b885d6170860e4f845d7175826d17dc5ea4b1908a2a645d718e82e216b93e109bc06a22e826e17d85d519bc20e199d52a5d745f70bd80b60bf952a16845d709b84130bd934509bc26e511863a170806a22e959215286123eaa0567cc841109bc26e18e90d6173806a4828f9e184852e17585a20c193e2007cd42468801d175cd4a01a863a286952a5bea1760c489d217588020f188ba5d78e0a18945d75dc9756351973909bc06a18e828a168826e14b952a4b388ba260975d01ac63a01a82ea0b885f64f743f317a9e6101ac63a0fc806a175828a566906a5db45d718e85a217d959e170a1d254aa1765dd975a2748d465cf406b18e866601a85a217d94d60a7952a582975a7f0977501ac28a01a43f30fc85d60c182fe4c645d718e85f617594d5199c63a511959e0bf85f50fcc63a199959e0fc85f5199d06a19983064f74667352863a1738c3e16885f6874952a5dd85725d6463b352863a0b893a918ecd4a55a866622e8d4a18e85a254a96d1199cd4a18e85a223096dd197e246176981918ecd4a0c193a918ac9e662245f717d82f6168862a230934518ac2de17dd992436a0561689a9e4599f3227485f653694ca35194c117dc5a245989d266490da8159f326a79b2e434901235a8d9603f9f9e33e862a0b895a256485f6562462b365999243685a235a90d24049f9e33e9166274a0567cc9a9e4f880b64f285f71008171175c2f64f745d37fc85360858b89168d3d616882e256545a335296d669794ce0a785c203f906a834a0fe3c797665a690de1588e464f58c0a22e975209385d20a7928a16897369258dae0f1874287a84b22ff976a0598a0a35087e60af8e7240a45d353381c608485ce6e388ca1529825168cd4a28194ce2a880fe3c790de66497661738e4630288ba19984b236c8daa0f1459f7a19c0e1e09e75138c5ce272447b1a893d5104c3f2565440f1979019102cd0a87e893e275a0fa17d9b1d0fee2fa0a88bc220d43f71d48e790fcc3064d143c74f383c60c197450f1d3ce0b8958e230974e54a88ba5d04223088894214d88ed0c5cc9a32783150e0db561e39aad0dbc0760fb43531348dc6131434f33c8ce6134433b11f8de10c8cbe20fb431b0ef83dd0c5de766d986d27a1430b)))) (q (q (q (ReplayFast.packedGroup 6 0x23dd3e792836a73c40672cd9045002c0e200280b60b7808e026400b002813624c80e202381460198a0a0b7816a170a1067d390d24369012828a0567cc914641783fa4e640e330a800a04d8d6a02381460198a0a84190d2436901281580e202d89321538da68608cfa2c78b26076801e03b9f322c18e4226e8fb1038c08e0c49fc2019400b023800a03888ba02d80f285b9ef24d540f3023933e54a9399038c0660b7816a002808e05180e24e6936a39a8ae9038c00a05180660b784e622e80b61709f3240c8fae1848e6a7bc845a4e7400b05e8d8602381460198a0a19b856234c8982468814207a823225c816207b8772002a0921358d3e0388be638d80f232b815107ac08e0c441db02384b254a9359050c17a15891a2050417b3508065050c4a601940eb27983ed023c2fe05a808e084814628681422f784e6116a059023c2fe05a8a1a0508bde05182ea023933e1169369023c066023a48604d408f0ba82fe05a8a1a0508bde051894e1548c2a818406703a806605e933e076824e051808e03f9f924068f364e685ee0a5417b0768146019808e1728d7a4da932605e9356050845a2f7417b07681467fc90d240485d21208c3205e41db05a82fe03a80660b98146083808d054ca76054887607a99a268a860267d417f0fba3f20f740fb16b9b8503ac146019808e03a80fa0ac85ae30a817e03f8a160a78f121158f867e985a60ed88ba02d8f620f9417f05f80ea15880fa05081a20198c2a02381462f988ea28ca2fa16b90fa0ac854a11698da1a18c0a1cf934d05fc0ea03e806630a88ba02d808e2778cfa0518142068845a3e840fb01983120938146023820e02380ea22e80b6019831207b81464d585ae03e8cfa87090b903ec2325aa866e15b897236181625a892928f0817e46481d903ac146023813601980ea05a82fe15980fa4d5a0524339fa616b8ca22698f0a38440fb04d80ea05188c203e40eb019824e0c481460fc808d019c14632480667fc85d24da90d2120901203a817b02d824e13688ba081813681f8c0103ac53608585ca7fc90d23dd84ea82889362fd40670ba80662b9808e4e680ea22e80b60b7816a277a4ed03ac06603a82ea0b7816a02381364e69a9e40c8fae2b9855218584564089012406a00624f888635a9b86884a0322e78c5e3028b163ad40eb0198ae616b808d019c08e05180ea04d85ae01940eb05182a258182ea17a82420238d8615887c2101817a10380ea21c440f17f9d9d05ec5ae051411321c8051023c1124e9808e2b8817a02d840e50a81420ba9362466a12d103c08e04493a61ec8ae105ec17a22e8135044c17a04d8562044417b0238d6a05e942a0baa1be4d8409b27f809905ecae205e9fba02d417b28689fe023824e026c2062a8408f0448ae205a82fe02681360b7808e15793a5026c16a0bf942a044856e02693a5044c11205a82fe182411310386ae50c81120a881362b885520ba942a1f585ca4e9960604e87ce05e47d7044840e1ab82ea50a943204d8ae292e96928f486111abc11210381362b8814211a888618285527629e1217e9e2e17a8e5e4e9460b50a81120b080fa2b841134d8840e04d906a0448169103c40e1829362482901a1f5816a1ab82fe21380b51f5cae24d8920a3e785c2152919a184460b2b885c2103860a4e9a17a436a05622e80b67cc82ea50a460b0a88d8609082ea17a9606149919a21c840676a440f10393a636180ea050942a22e80b654a9361026c16a1ab860a02d892a80480991abc16a353a1fd182c97e8348099103cae2050942a22e80b61039f3114ee0f287242cb1ab801d044c2fe0b78539019c0660b2811233e831287f80b60518c2a153860a80a8f9e4829355159ccfa0c4a1fe02d8d0a14ec5664d841130bf816a0508a1a0518bde35a81121fc90a5129ca0a0fe42cb0b784a5019cd9601982ca0bf87d50b2c53a019814620a82ca4e7482b8bf816914ec14614e8a1a01982ca2f747d7211805114ec4a60198d962118146157854e7844067051814201984a6157853a2828d32038801e1538b2619ecda219e909114ecd9615387d5129c1468ce8169019c1461538066380846a0508c3e36580ee00083ee0cf834212f9be212986de1db860e3ef44bf28284ba12d89a1129c0026f899521b740670508d9601988867a9408f4d8853a50a4067051854e11a8142365882a15f84ba12f84a609388867679cda7229df2019a1723bd8f2a3a3808e0e49e92749a4aa6d9482b0508d961f5c88678443f30bf816a35581350f8c96200741370fc8cfe2d985ce0fc82fe05a821205081a227c915a03f829e85ba0fe4828db23c793a27da9fa63bf940a437a2fa3918c0a04d93f657f94364278d3202d8dae1d083e220a8cc200743e31cfa2721f58bc200786ba27096360f88cfa2c149031fa880a17d413735f800e04d43f3273816a0fc935e5098b66083952a2409435273c3f209383110fcd42645682a232489420fc943628289ce9268c890fccb66) (ReplayFast.packedGroup 6 0x206cb7a31c8166850440f318840e019443716184366cd440f3209b510b7dac26bf8fc66d240e318e840e03885860b7440f115840d047c32a1188aca0d8814a0479c9e26e8b820af835e130a219200c41e06a842220083d615e480301d8abe92aa21e052458f7519d921639d751f6c7da5fe439f4688dc20e747db1f694f51fccc5201947db161858275447d738189991f3cb2279344e320487fe0b895be2a997b213894f11f0c42e06a47bf0f889521a7438f0e3895e1a747b385e8aad1eaca4e2958a991e7c88e26b89b63ee80411dccc9e2be82c51b6c22e1b647536e78c5a6e5473f25e8cc6019473b23e891a1ab47372bb82c518ac62a26e8e391ccdff631a46a73358065177c90e03d45ab2be807692a832a89a841a0ef86a6068457b16a8cca019453f158857a095944a50f981e744425714f9f32408a0a215280ce095453f15281c6177853e1589f324088fd224b80ce1b98c1a6cc80662378e6a16b8ba256d453f7cc90228288fd224b80ce306853e2378ba255445df17786e601945df1b285dd1cbc2ca18286991cac5ca019447b15984791c9c99691e401f1ab84a6007471b857a17e0198a9a5fa8d8e0d0856e87347172f88ccd1b9c0ce4b788122c890223f4a0a21b98cc11c4c07a1a5470f059870b0b2860a1f84707158815a0ef814e06b470330f81111bdc0b618e46f302d80651bbcc3e2048b220b19db91b6c40a24845bb11a806514dc90618488ca431447b0d086ad088c2ca1f8421725085ba019853608582221169af1088c22201980c641982e21b686ee872901a15ca0062f684791bbca0a0b8848600f87ea200880e06a95a6053815627981fe3dc84651b6c486031816606a87ea607a1c911edef256e4223019847a116822111ec0660b8845a11e467705981a911ed3fe16e8536093847a18487ea20488022038f9e3ea95c656d9f92815875628187a27cc867605146d322081ed019c2e201946170b287d9002c616002460b1828009037c0de00240b702d8009035c0d600240e703980091b2c85600246c32148009171c826002430320e8009064c19200241a70698009065c196002419b0668009067c19e00241670598009057c15e00242ef0bb8009053c14e00241830608009061c18600242e30b88009062c9ae06241470c08a4104dc14604d43f30fc88bd088c5c6088455b29f89450fdc55a767412f361812d013c3f6221404b012804d151ca9615146bb11a83dd1adc6ca25d46931b286911a7c6ca1a746971b286951acc6ca2d6401f1ce801d1abc72a007469b1cb801d1a3c70a00746871c3801d19dc6760074617212801d182c83200745ff1c4801d037c0de00745fb1bd801d175c6f200745d31bb801d172cb46007456f2cc801d159cb36007455f1c0801d153c72600744eb2d0801d139c71a00744b31c1801d120c71600740d7035801d036c0da0074473255801d102c6b600743431ac801d0c3c96a007411736281150bec5da44f41a311d8a7904bc24229a406706884b201982fa0c3812e0d091ea47c868d0d0c12e01984b287d82f90c3c4b20c3840a01984b2224830e0d08b6a2c64343019830e0d084b10bec2f60be440b2db88c21ef434310295e1019c30e0198d8212c430f019887204b8342019830e57943430bd82fa22e84b20198bb20d0a1d25f3434312c82f60be847204bc4b20198a5a275a1762db4067019812e2f7857254a879d097c6ba523412f019812e0be825e2f78a1a2118572350826e23587ea12086c1097cbde019825e04b82fa2eca362071854a3c1425f2f7857201988c23508b19019c12e0be85725738b6e2f79f32406a0063b3901a8018066921825d019d01a8018bb2019825f66495e1019c54a12c894234c9022828901a8018a0a47b85623509f62098825e03181c61358d3e0d083ca03388c600786b201944871218009136c01e21780090bdc2f600244cf10781ab06a8009129c1de129800a06683ed129c98e881a33d120ce1e21b44576c186ce1b69b01103dd6a75986d26c241df89381de585423b0f083dd00bc5da17e8b8d009cd8a01d802600b84960cd84ba12d8fea2708239101c46a0f590f50fec84618d43f316b95150e6d6362a7438f25b801d0dac7aa28d43670d99062507434717b841a15883450c5c7526dd43136e69a6273d43072068d2264f90426b742eb2bd8aee1f842e727d84cd062c8fe06299490b7c8ae18e42b321a818e1308b0621c42a3406902240c9f928288fae14f82fa854a24a1f442970cf814908cc212816421f363821d083c1fe11940c330e8b02030420b0cf8326281820605c91c26208032119818e0a98d3623c9a0622641ef25680ae08241eb7499d9e0df9e91076c73600741d7282899d05ec306002416b0fb8ac205f41570558009058cca621c415337084d5051dd9207583a6781414323e864e8ae413704d81426c4839a72a41430e9838e6b641376cc9cca0e49d7d03cc31617540e31cc869a00740b7218801d026de721e09c09)) (q (ReplayFast.packedGroup 6 0x6a42a70048016054822a00f802209e817a07894de3708566172896621c427b0048016054822a078802208e803e20f83de0ef86a2139a3c2220827a0d78b2e0a985de24381b24f442a701998ba26a804d09eca6644082c5078c02208e803e0f783be1a880122be841e0d781aa02984e68f0804203d81e2349a07508ac15200480161a8802208ea3b23ef812a2208566172827a0ca883e0d78d260a98066375900601382290a9c32a0088ada0cb831a050427b05480120058fbe8ec802292494de31f8db6370839e7f1831a1b481a9054c17a004802201e808207c83ee5378c9a2118c7e054425f114844a0ef864e17b424715b8065021ccd2021422f05e8885087d2c2119420300480220f7842606a41f301e817f13383dd036c84203640172b18aba15e401300484da005410316b83c502dcd368bc401700881a60fb801202d800a04080163888e1e18283de1a3868612c83be211803e0fb8ac60f7811a405890a2ed817e2998356681849a18b417f2f2883e28b835e25284f20b44017008801212c8686174868e06982e20058bf20c1890a405827a3db99c1005c02200486861a381a60f782021069015004c48605e80223da83ee0f7803e2b18b8604a8692004801601e808227f82be06489be07c817e91887c609788a610041f306489fe0af803e0bd80220fb83de2e18ac60b8885a31e8ca608794de08b84c634d88ba07c87f908bc9ea33a835690a421f13584d213b830a2fc82037389ec60e89b7507ec9be0a9887d07cc35615f410306983ee2b1817d036c202021c636019404f69d99c63159a99008c04e89380222b5808604a80da013a24e00881fa2b580860c992c20408465036c326036846207c402301383ca00841df326a115008c486013a24e081817a2b580864b08326119812a11ca2f234d84ae4b481de19b8672221822e091821e0d780220f083f5008c04e89392d22b5808604a84728bc84ae4b082060c98466035867219b840a09189220ee80220dd83a60a59af90eec00677a9e12762837a1609d1e1449e2d08bcad6021812a0358532055800676281aa0eb8762793417305581a902cc5660d7404f05e822e0c980860bd8ad64b083d601381721e683da02c417318c80d606b820d02cc32606a814e02c404f08b8be21e6879627983d60f682e20bd80862b583261a7817222e84621ac8a5e01981561af81aa02981ea013852e127989220487fe0fc95be2a9a1465ed404f1ac8a5e01987ce01388121ff83f215597b108bcad6021832612183e60ee86ca002819e06480661a7817235188ba1188a5e1ac897a10888f208b924d0eec3e62b580864b0866e19c832621b88667e08172083869e05580d606a432f37a85d624842df12e846d0a3c83e221422f12e84b681d41030218ad60e3822e83a81fa12e828d02cc156083406f1a780d6083404f03580a62c89901011cb620ee40070119afe01b804e6d183d60c19aaa0119afe0139b460f59ad601b9b0e00180661039b4a3159b3e6d480b26d38aaa87181926b040b32ac8e22370817e1b08a5d013c06e6c38006013806501bc06e0699b3d01bc0466bf83d26d180060198c463169b4a10f9b41013cc4a3179b4a1039b41001c46a040924e30f80b20119afe01b83d66d19aaa0018ed23d79b321b78e066d39b52380846a6c38dc2013845d040c0466bf9b5211a810232c84cd040daaa02c80063b58eae0119afe01b83d66d19b5211a9b0e6d08a8a8979b4a32384cd02cc0466bf806e0f59b466aa876e1e189b26cf8ad6021812a02d406f11a9aaa0119afe0cb9ad60fb805e2f884360b784c6132806e37c8f2e6ce8ed294381226b0810202c81fd10dc46a94442df0119afe11a83ee2e19aaa6b5805e6c382de3cb8ed23ac841e6b042df6aa805e0e58b966d09b4e2be848901bdad6132806e37c9b39065c41a6cd4047011819610d9b31065c486011840e49340476d280466cf819611a80663118c4e6d19b420f68585065c0466cf9b4a0ed9b0e31580666aa83e60428be29088f4e3b4812229180626b19b3a081a2e5011db4a0659b0e0ed9aaa0f783e60428aca9088f4e3b481220018046018876e6ce876204a9b4202d87f1065db4a0ed846a06580666b082de6aa810e3d38ed2048800601780621db9ad66ce83da1d89b463109b41161c4860ed9b0e00d8c560198c9a6d4443f0ff840f6c39aaa10f9b460f983ee161840e6cf45872af8aee321842e6b0810616187626ce82c62ca45870b1800910fc58610f9ac1161c81a31c8b7a16185c685045876aa85860018ec27fa8eca7eb8f26041881a31c8ab22bb85926bf83de1d883ba6ce8a3a01882c619a45932ac8c72164a3c9161c81a31c80662ac8b9e6aa8c0a1dba3ca10f9ac22098eca3c98586164cdfa6b5805e2e59b4e3889b51161daaa1db88263b09fea04187ea6cc8b166039afe0f787620ee85926ce8b761e2873110fc42e0f7843e16148279438eb26ce8046833481b20681a9161db366cc83d61619afd) (ReplayFast.packedGroup 6 0x5ccc3e8fb415f30f96d9056cbc601941533998065050ccb201941273208065045cc76019411331c806503acc2601940e330b8065036cb2e01940c3333806502ac9fa01940a32ce8065023cc9e019408b326806501fcc3e21c406f30f8845013c33e022403313a883d002ca32058400700181a6002806e03a400b013800600481a606780321b2800a01f83de0198b22405841a08d9b720e49cdd01fc00600480a21a0875a1d0818e01f8a0689e81a60f9804e0bd82e2064819e00c86ca01986c2171800a1fa8872044897a10a8c3a2bf820a12d8236056808e1808eb9028c0060b88a06069803e064819e17186ca2f383d606b8e92389820e17b814a19380c2112406f001801235889e6130818d013c00606980321b2800a1b0804e03a81a60fb819e0198b220588311013c5b600180120698192067803201384420f5818e12d924d013c04e001801206980321b286c20f584220ac873d013c0060698e2a16d81921b285c63a4403301b8abe0b8804e1218e2a00f800600486ca1b0800a1fa86b20b180da1cd82f606781922be844a11483be0f585b6063868212a807e12d874222e83360238066116829a00c85ae82986e60a894a1023ca2a21e8226277808e8dc882e44f88bd023d01a0a89a8a207406f013848600186c200283ee2ac87720678162537404f00180121b2800a3588d421ac403b6ff9e5a79590367944007121800500cc5ae0fc95de1528231005d04e77540070058b7e001803201f807210581a900cca0600587a21d58b7e00c800600e804e2de806e850803e18e80d607f406f28180161e887562df800600e804e2f589e62de803e0b8806e20f808e028842e85080aa02d87062fc40b77199ec67049eba2fe9eb102ac03a05e804e2798871028c2f6028a14203840a3060844202980f5023c00600e817a01389e62f580162df8a061e8875601b842a0f784b61cd88721dd406f071817a2978b7a01982f685084e22c89ef5005c03205e800600e804e2f58b7a019803e1e580220f7806e8fd842a10b842206a8a1e01e86be02a80d6028869e16586b24a187fe20480160d9403366c806e00c404f00d87a5001c0b60018716013806e66c404f02d8066191804e0f581169338171013c17a02d80661918bd6013808618a8a0600387a226b8756045815606a80d602880a61ac82c68c88dda02387fe20497b62a985ae2f4411700f81fe00140db20f8af22d340070018b7d02ee4ce07f40b705e800e426834a21c40af24380ae06a40b30c3847901bc00e00d80222b1803e28184160c681aa020820601b403b1b2846a0d28be200dc0220fb40172a982da16f95bd003c486001c0120088006003807a07c9015003c66e0048006005802208e80ba003803e0ec400f004802208e800e00d80b200586a2243803902cc01600f883d00ec03a0048036005800e1a880b624883420bd80f500ec02200180ba4918036004801600386a208e891a24780a22c480da00e80b213e83de045845100ec276028826a092803a06f847e13440db05782d611440bb0048036005800e008812629983560f786a202e80a6912832a0364127004801600386a200d802208e832a20f8126029835e0d8888a248831a193412724688fe2c380b500dc012001802205f9015003c0120018016008823a0038a6600d8b0e2c2835602e866e049830609c857d049c022001800e08e803619b835a004801604984820e380f5049c01200180160038a66008823a00d835602e8b0a0d68b0e29b89220f780db2fb81b608740bb008888e2fb83dd00dc0120089016491803615e80da29b801636380ba0bf857d036c9e612940bb0a38085027ccd20194037004857a0058b120d080da04a400f004800615e8016008823a003a472405924600d809e15f838e09f827602d88820ec8dfe0cc40b724885fa1b1812a05987dd027c022001800e4058012005823a02c888a0f780b6114809e04540b70088006491901691c801215e80160368fbe04a847217e84f902cc03e0d74037005803613f8d8a111835d00dc57e09f8d91003c012005802208e832a0d7800e362a43e92981a9003c022004800600d866e019801608e832a0d7888a15e80b21ef80ba18d800e210864a38884a633d84f20c140b30fe806500dc012001857a2f880163ef812a11c802208e832a02d835d001c012005802208e817a05480b207ba3b23ef812a22081e2001832a0d7812606c891240181426fa83be3e4803506cc88219b9081049c82233b8ce213484ca22aa0ea15f400717585fe008823a92494de346847600d835e04983be00189220a38ce26ba8e35001e492247864e00186da06c400714c857e0b98005078c152004801607b812a8ec81e107bc0b200881ee0c886b107bc02202c801200581ee0c88b4d07bc4e6078c02202c817a2be856e21194dd02cc1520048016008823a00f81e2220888a1a780b1078c0220048016054822a078827a5378dc2924823a00f883e0f783be0a9869e7f181ee))) (q (q (ReplayFast.packedGroup 6 0xd588f62c4844a0ec891a0f5995d01cc5ba060801600f819e0068026015857a01c823693380768f7815a199407300585ba00f801a0f58b8615681ad015cd8616e803e02281260368dd60fb83e60db85aa0ef812e0878346114402716e803e00980da1ca80a201580c2056856216e822a11f835e4a4855a03d83d6933405715885ba044803b0f9836e0af402716e809e18780ea038847d006c5ba00f819e0058182006806600e82360f981ee056802603881e204480720ce403b001801600685ba00f819e06083c203982e222e85ee7989eba7199c1200ea3b2036a4aa7ac847e114a50e1e09ece0448ed67b28eae1f5403b00186a626380b5006c01600e8dd636e828216e819e060805600683ee15e80e2068807312da4820b7401b04583d600385ba04780a69298a6602c80f600680721268351015c5ba0f98116009403b00581820678056045802606781820058056056811602285ba2e783d60ef811e106800616e803e04780ae039800e054807a33e847e35380b23258e0e42c90be801a0563ff80be00e87e216b87b28ee839a2dc411f11480ab0b885ed01ec1ba4a480420299245015c182005805616e836e02b807a04980da1ca8dd236da4aa19b81a2114888a02a85ed01ec5ba00f819e00583e603983c20fb802215e8272038842200e847e3408e0601e40af0b8824901edec20e19d31015c5ba00f819e005818201583e60db83be039807a04980da1ca8dd236da4aa19b81a2114888a0d180ab0bb85dd01ec5ba0f983ee15e827210882b1015c19e022811600382e203985ee7869be67859036787402700385ba00f81ee08d844a933807692980be1e7a3de19b80b20a185dd005c182067802603b80160ab826601e822e7929bfa0159e3d01ec00616e8022003a3b20f78422491405716e9036793811292a9b8289a8449005c17a00180560a0852e00980aa03b8b9e16e803e0b88016162836a278802e7e3851a20b87d2205871a08192d20d3a39500bc8360b087b9005c0060b880560a0852e00980ee0678016263871e1708006221802e02b941257a952a5f4402f001a52a1fb9411005c006015828230482e200980ee221801614b80aa16e803e060819e08192d227fa4820c6820e8e580d6078812a308809e47081d216d8b1633e8149005c11e015828214b802603b8b9e060819e16e807601e80de01c8016038845216d85ea13b84d233e994e6108886074809e2c5802e052c67a00180ae50497aa54895ea20185e102bc00616ba026167979d00bc36a86085421ee401700185ba01d83de037807a047802602a80ee00f818206781ae2d58d8a12380ae114852a045824207a80b6005858200b864277e40af16e80ad047c0560a0866e00980aa03b85ba00f818206780a60d585023728506047814a03d80760b6414b13d80de05e814a22183be1f6411f2d580de15382d5015c02602a815a16e803e06080560448822047844e11483be0d581ae2d580de308864e125851d047c006009815a16e803e02a8056208811203b81de047850e0d581ae2d5888a153855e19b8921047c02606085ba11283d616e811e2629d89047dbf27318376728405700980ee060819e16e822604780560f780af10a82d1015c0aa16e803e01d83d6008844a19b81e22228d8a123a40e14880ae01580f61ce411f0098182029841a0d5823601d811d089c02616e803e06082260d581ae0b983d6113848e04587d90b9c02616e80ee06782db0f784220b4c22e027422700980aa16e803e0608452145848e078402716e803e0fb83e60db8226038842a10880260ef864e0b48526362821d0b4c5ba00f849e0878d8a17940270ab85ba060822603880260f9842210a826603982b10abc2f614c42670a0857d039c2e22fc402700183e6108842a0db83ee00fa3b22af82662d583be03980d601082ae0098bf215f85327889e161be9be5089c5ba0fb819e03082260b442d7035855e1e789210b4c3e60fb819e15e83c20db803e06082e205e8802221845209784be17b88221868ea29208b050b1c2d206382c50b4c17a0b042cf265876608342c700188e628042c300182c223985890afc42210a83be0b342b31949d15002c0220028a4e2b49f4a0af400b008800a28b9f4a37a8a6224582b1002cd4200882c618e81da245834253e8dea28883c200283e50b1c0220b1819e02c42c701d80a60b18d2a12b80220c9a4a611f821e36181a20f08dee01f84da0a9a12210c811d0b1ca2e7d28bbd0afc0be0ace4a607642a70f886ad0a8cc3e4de429b30f87350a3cc3e0b1427f30fa461085cc3e08540671ea806509ec6f6019416b30f816909dcc3e16842731018065062cc3e06240f303c806509acc3e128424b15d806508ecc3e2cf42371ae806508cc67e019422b17c8065089cfee019421f2a68065082cc3e15c41f32fa806507bc9ee01940ef03b8065078d7ea01941bf587806506dcc3e30e41b330f9fb506bc7fa01941a730f9f35063ce6a019417f30fa115) (ReplayFast.packedGroup 6 0x79cc26ee98c26319c3e4158eca7eb8a8e71f80ae0aea39102bdcc63878161017c3d200d83d6003819e72d403700d83d20039bce0e8819e6a9403700d805e04183d60f48b160e890161079abd017c3d2003803604183720679c4e1079d0900dca9660f401f3888169003c0b6003801e0f48b860f5803609e9bca72c8a968718182712403700783d60f480b602b87ea00d9cbe0e89b2500dc3d21f0401f02d800e02c801e00d9db1007c3ce0ff80ae02c87ea2c59c2a0898a968719c7a06183a2091400f2c586561fa86ce18e819a00380b202d8a921b386fe6f5400f1b38a9202d80ae0f486fe6f680b60f583d22a486ce01786561fa8b16007800d017dbde731805e188400f0f486ce19587ea2c5842e0a0827e05c800d0a0c0b66f78bfa716427f0b282a6019401f09f801e0a9830e015427f0d082ca003427b0908ac6049415f2b1815e05385f5003c2a200342770a6800d09cd1ae0034103040800d09ac64600342670a3800d001c00e001827d098c6ee003425f1b9800d085c216003425b0018695095c0061c4424b0018691091c752003401f001801d090c006129416b003800605a423f240800d08ec00609d800d08dc702003418b001818a003406b01a800d08cc28a003422f00188d508ac00e0018269089c7ae003421f22c800d086c23a003420f142800d082cb4a0034203082800d07cc00618941ef001a22d07acdb200341e3416800d077cbfe00341d308f800d070cb5e00341b706d800d06fd93a00341b3003800606c41bb2f6800d069c006069800d046c006046417f003800605f41af53b800d05cc00e0018171068c006585415f057800d065c006432418f57f800d056e3b60034157001a3b1054c986003414f0038006902414b51b800d051cc0e0034143314800d04ec45a0034137305800d04ccc5e003412f312800d04acba600341270018ea6003411f00194e1045c0065e141130018b9903ec00655440f700182f103cc0062e340ef00195b103ac00656b40e700191d5038c0062dc40db318800d031cc5600340c31fd800d02fc80a00340b7319800d02ccc5a00340af313800d029c80e00340a3001977d027c006569408f2c8800d022c812003407f0018a0101ec006272407300194e901bc006512406701f800d015c06e003404f31b800d010c00656d403b00189ca2e3906a2e2402b00a882d00bc546871402b00180722dc40270bd88bd006c17a20b4017071825a03181a9003c00616e82e20bd817a00f8016019802a00380262dc88be20b89e204f87ba22e801a2a78692033887a1969b1a1178f52197a1be0be900e35d874a1d18c1d009c006003802a16e803e019801605e82f60b885ae00988ba006869203c83e601583b68774027001802a16b800e05e82f60b8a22e761800600382f60b8817a88b802a35595d9003c02a38085ba005817a0bd82e200385ae00b803a25080fa2e783ee008802609e88861a2403b275803a00186aa0a785be08688d22338de614b90be08189fe65890c900bc00616b85ba00f80660b888ba006869224e80f241d80fa0f9901a0ed9f923e0802e010829e16f85a5010c00603c85ba5129452201856a14f8136050813100bc006010804e0bc400f001802a27585ba00f806600582f60b8800e22e801a1a4893a41d901a40790227e49f6a3f4a0a200ba2462e3881620180ce19696366c686ea0ea86e100be1761f4400f0bd82e200387d223088ed003c17a0b0800600a817a0b8858a275801616e883685786f206a813a0598ab61f28c0a003802609e402b001801616e803e05e82f60b8802e00a82c61f48b8e1f989d208c81f220d8022009a15e09e402b001802e16e803e019801605e82f60b8807a08c81f200a860e00889d21c78026289827a4069022801a0a285d803a33085c27d8407b001802e00582f60b8807a022808e56d95ea2749165023c00603f88c27e493525ea408b51888c2548407b00182e222e8626006893a289901a7e4814601088d6518404303f8255006c5ba1bc804200681a900bc00600585ba00f817a0bd82e200b807a5779516504829e16f821203f88ba3c597c6828854a24d8cc28438262010872a0eb83920088202737407b001801616e803e05e82f60b880ee08c81f212f83e688b8022170802609e924e15280ce065402f0018b7220b8a5204f823200b407304f87b9015c00603c800256b9456013c0ce0e040431ca827900ed166517402b001818e1838626235916656c402700585ba00986f2091803e06a821e053815607f804e010849207088fa2468699009c01616e82e200f8026022808e06a814e05581fe01380428be80e617b8315009c5ba00f80660bd82e20058f720f983ee0ef8b560388af62be8af200981921d7845219b825e17b892218691c21ad402716e83e600f81be06a815600a84629238885006c022105800d005c19e005801a00985ba15880560458039015c18200585ba00f819e0068026015856219b8d8615e80722938a62)) (q (ReplayFast.packedGroup 6 0x8602079806e1e0805678e406f0159bf5000c0160ae817a0008056026405f005817a010805a02f82ba00f806e6f287860179db101bc01605e804201680be0ae803e1df87826f5805f015823e088876605d405b001801616784b6016860207d405b7808015010c0160018042772859e18084b6792404301083d605e82ba0ad803e284805a0198e1e01789c61d9816602e81a9017c8fe63d405b0ae817a010803e015caca0538e220158b5212a8c3625240430168006005804218084b607940430108001016c01a6f3405305e80523808235014c5ae00140430059c021e39e6500ac20a005401b005a01e76f40070bd817a005800600688be274802685d8a0e2b787d2879889d009c0162748746056401b00580a600940070058006029817a0308aa60b8882e02f85da8918f1e4378e46302870d001c0160b8800600a8baa00689428df901a0788ab6121816605b860a06a861603581fe1c9402b00a8202005803a001817a2a7887a27685da07a82fa8918aa61d08f1e18285f6437968900ec8e6005402b005802a274a17600a817a019805e0b8805a00187e600e806d00ac016001817a0b8805a0c380660178a5204a80422a9860a1cb815e7bf4007005817a0b8800600a817a0b8805222e805b00580860da4053001820200582e205e802b20588e62a74007005817a224865a001819e060805e0959c6a0199e667058106380807a0168f95001c17a0018236014807a01581c6923802a350a19500ac01619688922a0824a0339b55001c01619682e205e824e01c8c0600480061ed802a0199c6e6df80ae706402b00582e205e807a071a48e01f8b9e8658cfa22d8d4200a407f0058e0201e85b23e28eda0b8824e05e81c69238292073807200187b60048c0619689da21e807e1d38f966eb904a6ac407f0058fda3cf4073005865a224817a01c9b7a7b59c1603280660158e0201e81c6094a48278c8f963758dc60429ed22c1800e115407b005865a0b8817a5b399aa3fc920a20b4073008824a0208aba2b18ace92083ea0fb8b060ff806609c406f0108ab501ac166185404300589e204a830e1d1820e0788b163f790b21e48e0e1958cfa64581d900ec0160c3860a1cb815e054401701b804201f82e203c817a03882f601e82122508486176803a85d81ea178908e07c81121faa0ae0598015010c2e201a804205e80e901ac04201a817a0bd811d01ac21201085ce03f920a07a8f1e3bf90de3918c0a05e80a20598cc21c2404301c806e010806a17390a24368e46302813604581661c2808a09b406b010820208b4043010807202a80f67cc9022828901a80189421708411010c07201b804202a80f608580fa7cc901a80181f203981c692385c201aa2b60aa8e4602780ee30285623508e7207e40ab01b8202010407301b80aa03d82f6080807102ac89208b80b501bc10202a85ae0bd806e0b8817a03a8f3640c8fae070406f04082e201b41030bd80aa16b9d8602a823205e811d02dc2f601b40ab05e80e2275817a03882e285d80f1021ce02221808602d80aa16b9e1102ac10202d80aa0b895da0bd81de07b410302d80aa154813e0b882f651540b704080ab81b82e227880a602a99724079fa6021812a380818e3838cfa2eb89fe081819502ac2e206f8835021ce0202a80b6278812e021889234287ba0b8a1762eb408738080b622180aa021813204b82e27e38bad04cc9e214ba2f227f820611c80be04099720529021021c7ba29c80a64708012121808504bc9e204a8e0e42c90be815812e029a3268ab9972249a2f229c412f7e4812e1da82e2892882d04bc562040c2e200a40ab01985ae040818e42c90c28018fae04b85c202a9e6104bc06614b856205f9e921708e460508605020c08209641270ad82ba06c411b18285f502dc4ba121816902ccac204940330f983ee0088f0263780320879c1a7b8812e7b9842e16680b271b8f1a1ed80af04180ae41540330fb80226378f020f9803270b813204b9c2670c8abe02c827618240b32bb8b9206d40330fb80223cc98de3c083e600f878e0678f1a00c83ae7c440336a58abe0de9d422be821a88782660f0830e00c82968ae408701781aa7089b92772808602c839273c40b36e483d675b810a2648ec27fa837a9089d3e10e9f01021c05e06a83e610b8269017c19e021819a01783ee12e80221c88a3e637807d021c19a0679c22017818271d80867bd81567b580629438eca3c980b20f5a02273c40b30f7849e62440872c5800e02183de2de84b612ea36208a405f7729c2201783ee09a9efe00881327b59ef61be8abe09d405f00f805e0609c75017de4a7de9c220419dca00883d62b29ed675ba50e3b09fea9089f0262483aa05384ae7bd84de3e3400f003839600d400f00d81420f5800e0179cee108837e726405f067805d02bc092485405f00d83d60f4805e108962d017c1420eb9ae100dc3d60f4800e00d9cb60049cb20179ad21b5860a04681920049cb26b486d61369cc6) (ReplayFast.packedGroup 5 0x1e807e031400701e807e027400300f800a0b882f6000944e009817a515400300087ea00282e20bd800651780165158082337400705e80060b8800a0bd945601780265138002004a3c6514a2ae4088fd2406a00624a8082365803e8bb8e462368d7235d8c0a051801a071a48e26f811a02380bd006c05e8ab901e7da892a020800a0bd82e245d917266a88a20228a4a7fe8071002c03a001817a0bd848601e829e48280aa006800a41b94f214b800218281a21fa801202394fe0138086028806e6f2401b0a780ae02e90da2389b2e02640170c08001002c0764828f9e007400705e801a0028006005401b00582e2002801a084a2463c5a0a2030401700582f601040170bd82e20158082002946a855400b05e848601e82e20058b9e00380320028b16013906e41ea05600a801a0298059002c0160088012064819e00b83de08e8b7a0628aca00d800a6139baa6f29aa66f18126043863e01280920c780466ec8f4a7eb8ebe3a68bba07280d1002c022064819e005801200b823a2de80360f7818a2b28052716988e7129abe711888604980620e2810a0c381227108eca0029fae37188962ee405300580220048192067802e08e81060148ec27fa80460199d4d014c10641581220189b1900ddd4a7149bd26c88096774402f2e183d600d81a602c9c526f4802e72e4023005800e00c9dca22180222e180360699db9008cd9666999a20f780222b29dae049858e72084ae0149dc5005c0660054033017806a016401700c8015001c25e00140cb14d8005031c53a00140c3330800502fca8600540bb00581d200140b7636800502bc1ba00140ab83f8005014c05234740a706b8005028cdae005409f8168005026df96001408b1988015021c65a0054083274801501fc54a001407b04e800501dc5be00140730148d1101bc77a005406b0308015017c0a6005405b01497b5015c0525184043014951500fc5c2001401f1848005006c052577400f18280031218002006800e0fb83de2e181a6015400f000801a007816600583ee2a080be0f7800e06a82420109ce6707802e71c401f005800602f83ee007813a772401b00f816606a861603580de0b3400300880021c9806a05e80021c986be9209a3600f8a1200681d601d8675006c01600180be016865a04e801601480be7729bce221801a6218aca05c82625f1405b0199ed5015c01600180be04e808e76e40430ba8265000c006005817a010805a0ae803e12d805e03680c6))))) (ReplayFast.packedGroup 1 0x5e82e200280020848005002c002002803e01e807e00495be00380ce0324013000807e01e803e04d80b5002c03e000805e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u84 := (R u20 (m.sepC 19 (by decide)) 20)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u93 := (R u29 (m.sepC 28 (by decide)) 29)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u61 := (R u63 (R u45 (R u29 (zu 60 0 [62,44,28] (by decide)) 29) 45) 63)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29912 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u87 Z1179 87),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2057,(zp false [3,23] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2785,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z194,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),Z194,Z194⟩,⟨Z1394,(zp true [11,41,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,24] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2949,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,61] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1636,(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),Z1636,Z1636⟩,⟨bk109.2.1.2.1.2,(zp false [27,53] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3158,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(zp true [55,61] [32] 0 1 (by decide)),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1873,(zp true [31,38,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3434,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 48 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1195 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2086,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2086,Z2086⟩,⟨Z2841,(zp false [6,18,23] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (zp true [7,47] [16] 0 0 (by decide)) u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u20 Z1422 20),(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,27] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u90 Z2985 90),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1890,(zp true [35,38,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2668,(zp false [3,27,51] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1254,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2871,(zp false [9,23,39] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z384 80),(zp true [11,31] [32] 0 1 (by decide)),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1467 29),(zp true [14,31,59] [] 0 0 (by decide)),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨bk45.1.2.1.2.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [23,27,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u80 Z608 80),(zp true [35,38] [32] 0 1 (by decide)),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1771,(zp true [26,31,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.1.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R Z3314 u127 127),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u20 Z997 20),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1956,(zp true [37,38,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 61 5 (by decide)),Z139,Z139⟩,⟨(R u90 Z1353 90),(zp true [11,35,37] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,(zp false [17,23] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2887,(zp false [17,23,57] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z455,(zp true [14,26] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R u63 (R u29 Z1576 29) 63),(zp true [14,38,55] [] 0 0 (by decide)),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨bk109.2.1.2.1.1,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3089,(zp false [23,39,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z724,(zp true [38,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨bk107.1.2.1.1.1,(zp true [26,55,61] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3372,(zp false [30,51,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u87 Z1072 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2017 u47 47),(zp true [41,47,59] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2762,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z2762,Z2762⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 44 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z1183 87),(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2066,(zp false [3,27] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨(R u63 Z2792 63),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1404,(zp true [11,47,59] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z2968 u26 26),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [27,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z828 80),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1877,(zp true [31,41,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2626,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,⟨Z3462,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z1199 87),(zp true [11,14,41] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2090,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨Z2847,(zp false [6,23,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z330,(R (zp true [7,55] [32] 0 0 (by decide)) u8 8),Z330,Z330⟩,⟨Z1432,(zp true [14,26,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2989,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2989,Z2989⟩⟩,⟨⟨Z579,(zp true [31,35] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3302,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3302,Z3302⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1913,(zp true [35,41,47] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R Z2677 u84 84),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1290 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2155,(zp false [6,27] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2875,(zp false [17,18,27] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u80 Z388 80),(zp true [11,41] [16] 1 0 (by decide)),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1474 29),(zp true [14,35,41] [] 0 0 (by decide)),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3047 u127 127),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z618,(zp true [35,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1778,(zp true [26,31,61] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3318,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1001 20),(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1964,(zp true [37,41,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 62 2 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,35,55] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2891,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 Z1584 29),(zp true [14,41,61] [] 0 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk45.2.2.1.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3095,(zp false [23,51,54] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(zp true [38,61] [32] 0 1 (by decide)),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1850,(zp true [31,35,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3378,(zp false [33,39,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z1125,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1125,Z1125⟩,⟨Z2032,(zp true [41,59,61] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2771,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2771,Z2771⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z1187 87),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,(zp false [3,33] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2816,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1410,(zp true [11,59,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u107 Z2241 107),(zp false [18,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u80 Z1661 80),(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3195,(zp false [27,30,53] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1882,(zp true [31,55,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u20 Z2647 20),(zp false [3,23,51] [] 0 0 (by decide)),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3488,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 54 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u87 Z1229 87),(zp true [11,14,61] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2094,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z2094,Z2094⟩,⟨Z2856,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z335,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z335,Z335⟩,⟨(R u90 Z1443 90),(zp true [14,26,59] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2999,(zp false [20,33,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(zp true [31,41] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1748,(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),Z1748,Z1748⟩,⟨bk113.1.1.2.1.2.2,(zp false [33,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3306,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3306,Z3306⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [7,14,61] [] 0 0 (by decide)) u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk109.1.1.2.2.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2681,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 59 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1336 90),(zp true [11,26,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2178,(zp false [6,51] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2879,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z398,(zp true [11,55] [16] 1 0 (by decide)),Z398,Z398⟩,⟨(R (R u29 Z1489 29) u61 61),(zp true [14,35,61] [] 0 0 (by decide)),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨bk109.2.1.1.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3074 u64 64),(zp false [23,30,33] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [37,41] [16] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1782,(zp true [26,37,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3323,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1005 20),(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1991 u70 70),(zp true [37,47,61] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2745,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2745,Z2745⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),Z182,Z182⟩,⟨Z1371,(zp true [11,37,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z489,(zp true [14,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u87 Z1603 87),(zp true [14,55,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3100,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(zp true [41,61] [32] 0 1 (by decide)),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1859,(zp true [31,35,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3385,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z1143 u94 94),(R (zp true [7,35,61] [] 0 0 (by decide)) u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,(zp true [55,59,61] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2776,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2776,Z2776⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z1191 87),(R (zp true [7,55,61] [] 0 0 (by decide)) u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(zp false [3,51] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u20 Z1418 20),(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u90 Z2979 90),(zp false [18,30,57] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u80 Z1671 80),(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u80 Z2481 80),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3208 u94 94),(zp false [27,33,39] [] 0 0 (by decide)),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1886,(zp true [35,37,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2660,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2660,Z2660⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 55 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1237 87),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2100,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2100,Z2100⟩,⟨Z2867,(zp false [6,39,51] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z343 87),(zp true [11,14] [16] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1451 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.2.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u63 bk43.2.2.2.1.1 63),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u63 bk43.2.2.2.1.1 63),(R u63 bk43.2.2.2.1.1 63)⟩⟩,⟨⟨(R u80 Z597 80),(zp true [31,59] [32] 0 1 (by decide)),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1756,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Z1756,Z1756⟩,⟨bk113.1.2.1.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3310,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u20 Z993 20),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1949,(zp true [35,55,61] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 61 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1343 90),(zp true [11,31,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨Z2883,(zp false [17,23,33] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [14,21] [16] 0 0 (by decide)) u22 22),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(zp true [14,37,59] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk109.1.2.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3080,(zp false [23,33,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [37,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3331,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u20 Z1009 20),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1995 u70 70),(zp true [38,47,59] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2757 u22 22),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,(zp true [11,38,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,55] [32] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1625,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [27,33] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3104,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u80 Z812 80),(zp true [47,61] [32] 0 1 (by decide)),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1866,(zp true [31,37,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3415,(zp false [39,51,54] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨(R u87 Z1175 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,(zp false [3,17] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2781,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2781,Z2781⟩,(zb 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u87 Z1180 87),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2060,(zp false [3,24] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2786,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1395,(zp true [11,41,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2952,(zp false [18,23,30] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1647 u64 64),(R (zp true [21,31,41] [] 0 0 (by decide)) u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [27,53] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(zp true [59,61] [32] 0 1 (by decide)),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1874,(zp true [31,41,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3437,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,(zb 51 2 (by decide)),Z35,Z35⟩,⟨(R u87 Z1196 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2087,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨Z2843,(zp false [6,20,23] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1423,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1423,Z1423⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2986,(zp false [20,23,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(zp false [27,39,53] [] 0 0 (by decide)),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨bk45.1.1.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2671,(zp false [3,27,53] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 57 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1278 u26 26),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2872,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z385,(zp true [11,35] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u29 Z1468 29),(zp true [14,31,61] [] 0 0 (by decide)),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk45.1.2.1.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u80 Z609 80),(zp true [35,41] [32] 0 1 (by decide)),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1772,(zp true [26,31,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(zp false [51,57] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u127 127),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u20 Z998 20),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1959,(zp true [37,38,61] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 0 (by decide)),Z141,Z141⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,35,38] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2888,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2888,Z2888⟩⟩,⟨⟨Z459,(zp true [14,26] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1578,(zp true [14,38,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3091,(zp false [23,39,57] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(zp true [38,47] [32] 0 1 (by decide)),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1833,(zp true [26,59,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3373,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1078,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),Z1078,Z1078⟩,⟨(R Z2018 u47 47),(zp true [41,47,61] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2764,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2764,Z2764⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z1184 87),(R (zp true [7,41,55] [] 0 0 (by decide)) u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2072 u8 8),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u63 Z2795 63),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1407,(zp true [11,47,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z2970 u26 26),(zp false [18,27,30] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1651 u16 16) u64 64),(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(zp false [27,30,33] [] 0 0 (by decide)),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1878,(zp true [31,47,55] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2628,(zp false [3,23,30] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3463,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1201,(zp true [11,14,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2091,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨Z2850,(zp false [6,23,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z332 87),(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u20 Z1433 20),(zp true [14,26,41] [] 0 0 (by decide)),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u90 Z2990 90),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,37] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3303,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3303,Z3303⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk109.1.1.2.1.1,(zp true [35,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2678 u84 84),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1296,(zp true [11,26,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2175,(zp false [6,27] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2876,(zp false [17,18,30] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z389,(zp true [11,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u29 Z1477 29),(zp true [14,35,47] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk109.1.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3052,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1779,(zp true [26,35,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3319,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1002 20),(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1975,(zp true [37,41,61] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 62 3 (by decide)),Z174,Z174⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,35,59] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.1.2.2.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2892,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,37] [16] 1 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u29 Z1585 29) 63),(zp true [14,47,55] [] 0 0 (by decide)),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨bk45.2.2.1.1.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3096,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z756 80),(zp true [41,47] [32] 0 1 (by decide)),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1853,(zp true [31,35,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3380,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1128,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1128,Z1128⟩,⟨Z2043,(zp true [47,55,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2773,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2773,Z2773⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1188 87),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,(zp false [3,39] [40] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u87 Z2817 87),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1411,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1411,Z1411⟩,⟨Z2242,(zp false [18,57] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z2975,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u80 Z1668 80),(R (zp true [21,35,47] [] 0 0 (by decide)) u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3205,(zp false [27,30,54] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1883,(zp true [31,55,61] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u20 Z2648 20),(zp false [3,23,54] [] 0 0 (by decide)),(R u20 Z2648 20),(R u20 Z2648 20)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1230 87),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2096,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z2096,Z2096⟩,⟨Z2859,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,61] [16] 1 0 (by decide)) u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1445,(zp true [14,26,61] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk43.2.2.2.2.1.1,(zp false [20,33,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,47] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1753,(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),Z1753,Z1753⟩,⟨bk113.1.1.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3307,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u20 Z990 20),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨bk109.1.1.2.2.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 59 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1337 90),(zp true [11,31,37] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2196,(zp false [9,17] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨Z2880,(zp false [17,23,27] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z399 80),(zp true [11,55] [32] 0 1 (by decide)),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R u29 Z1490 29) u61 61),(zp true [14,37,38] [] 0 0 (by decide)),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3075 u64 64),(zp false [23,30,51] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [37,41] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,37,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3324,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z1006 20),(R (zp true [7,26,61] [] 0 0 (by decide)) u8 8),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1992 u70 70),(zp true [37,55,59] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2748,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2748,Z2748⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z185,(zp true [11] [16,32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1383,(zp true [11,37,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [17,51] [46] 0 1 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,47] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1606 87),(zp true [14,55,61] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.2.2.1.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3101,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(zp true [47,55] [16] 1 0 (by decide)),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1862,(zp true [31,37,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3388,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2048,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨Z2778,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2778,Z2778⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z1192 87),(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,(zp false [3,51] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨(R u87 Z2832 87),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1419,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1419,Z1419⟩,⟨bk43.2.1.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u90 Z2982 90),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1673 u94 94),(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2482,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2482,Z2482⟩,⟨(R Z3209 u94 94),(zp false [27,33,53] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z883,(R (zp true [7,11,61] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨Z1887,(zp true [35,37,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2662,(zp false [3,27,30] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 9 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1242,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Z1242,Z1242⟩,⟨Z2101,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z2101,Z2101⟩,⟨Z2868,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z345 87),(zp true [11,14] [32] 0 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1452 90),(zp true [14,31,41] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2294,(zp false [20,57] [46] 0 1 (by decide)),Z2294,Z2294⟩,⟨(R u63 bk43.2.2.2.2.2.2 63),(zp false [23,24,39] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.2 63),(R u63 bk43.2.2.2.2.2.2 63)⟩⟩,⟨⟨Z599,(zp true [31,61] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1768,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R Z3311 u127 127),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R u20 Z994 20),(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1950,(zp true [35,59,61] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 61 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u90 Z1347 90),(zp true [11,31,55] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(zp false [9,51] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2884,(zp false [17,23,39] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1572,(zp true [14,37,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3083,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(zp true [37,55] [32] 0 1 (by decide)),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3337,(zp false [30,39,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z1042,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1042,Z1042⟩,⟨Z1996,(zp true [38,47,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2758 u22 22),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R Z2758 u22 22),(R Z2758 u22 22)⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1391,(zp true [11,38,55] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.1.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2942,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,55] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1626,(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),Z1626,Z1626⟩,⟨bk109.2.1.2.2.1,(zp false [27,39] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(zp true [55,59] [32] 0 1 (by decide)),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1867,(zp true [31,37,61] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3417,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u87 Z1176 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,(zp false [3,18] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2782,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2782,Z2782⟩,(zb 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 44 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u87 Z1181 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2061,(zp false [3,24] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2787,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1397,(zp true [11,41,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2958,(zp false [18,23,39] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [21,31,47] [] 0 0 (by decide)) u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [27,54] [40] 1 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3177,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1875,(zp true [31,41,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3439,(zp false [51,53,54] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 51 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z1197 87),(zp true [11,14,37] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2088,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨Z2844,(zp false [6,23,33] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u20 Z1430 20),(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u90 Z2987 90),(zp false [20,23,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z559,(zp true [26,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u49 Z2505 49),(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z936,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z936,Z936⟩,⟨bk45.1.1.2.2.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2675,(zp false [3,27,54] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 57 4 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1283 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2873,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z386,(zp true [11,37] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u29 Z1469 29),(zp true [14,35,37] [] 0 0 (by decide)),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(zp false [23,27] [46] 0 1 (by decide)),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u80 Z610 80),(zp true [35,47] [16] 1 0 (by decide)),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1774,(zp true [26,31,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3316,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u20 Z999 20),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1961,(zp true [37,41,47] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z156,(m.conC 6 (by decide)),Z156,Z156⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.1.1.1,(zp false [17,24] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2889,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨Z463,(zp true [14,31] [16] 1 0 (by decide)),Z463,Z463⟩,⟨(R u63 Z1579 63),(zp true [14,41,47] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2329,(zp false [24,27] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3092,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [38,55] [32] 0 1 (by decide)),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1837,(zp true [31,35,37] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3375,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z1093 u93 93),(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z2020 u47 47),(zp true [41,55,59] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2769,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2769,Z2769⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u87 Z1185 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2076,Z2076⟩,⟨(R u63 Z2801 63),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1408,(zp true [11,55,59] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z2971 u26 26),(zp false [18,27,51] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u80 Z1657 80),(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2435,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z2435,Z2435⟩,⟨(R (R Z3182 u61 61) u64 64),(zp false [27,30,39] [] 0 0 (by decide)),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1879,(zp true [31,47,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2645,(zp false [3,23,33] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3465,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 53 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u20 Z1219 20),(zp true [11,14,55] [] 0 0 (by decide)),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2092,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z2092,Z2092⟩,⟨Z2852,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z333,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),Z333,Z333⟩,⟨(R u90 Z1440 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u90 Z2991 90),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,38] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1742,(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3304,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨bk109.1.1.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2679 u84 84),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 59 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1306 u93 93),(zp true [11,26,55] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2176,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2176,Z2176⟩,⟨Z2877,(zp false [17,18,39] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z396 80),(zp true [11,47] [16] 1 0 (by decide)),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u29 Z1480 29),(zp true [14,35,55] [] 0 0 (by decide)),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨bk109.2.1.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3067,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [35,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1780,(zp true [26,35,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3321,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z1003 20),(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1981,(zp true [37,47,55] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2731,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z2731,Z2731⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 62 4 (by decide)),Z176,Z176⟩,⟨Z1360,(zp true [11,35,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,33] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2893,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u63 (R u29 Z1588 29) 63),(zp true [14,47,59] [] 0 0 (by decide)),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨bk45.2.1.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3098,(zp false [23,53,54] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z776,(zp true [41,55] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1856,(zp true [31,35,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2575,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3382,(zp false [33,51,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z1134,(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),Z1134,Z1134⟩,⟨Z2044,(zp true [47,55,61] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2774,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2774,Z2774⟩,(zb 36 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z1189 87),(R (zp true [7,47,61] [] 0 0 (by decide)) u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,(zp false [3,39] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2819,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (zp true [7,37] [32] 0 0 (by decide)) u8 8),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1412,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1412,Z1412⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u90 Z2976 90),(zp false [18,30,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1669,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Z1669,Z1669⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3206 u94 94),(zp false [27,30,57] [] 0 0 (by decide)),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1884,(zp true [31,59,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2649,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z2649,Z2649⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 54 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1231 87),(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2097,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z2097,Z2097⟩,⟨(R Z2861 u64 64),(zp false [6,33,39] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [7,61] [32] 0 0 (by decide)) u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1446,(zp true [14,31,35] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [20,39,51] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z593,(zp true [31,55] [16] 1 0 (by decide)),Z593,Z593⟩,⟨Z1754,(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3308,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u20 Z991 20),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1939,(zp true [35,47,61] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1341 90),(zp true [11,31,38] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2199,(zp false [9,18] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨Z2881,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z402 u70 70),(zp true [11,59] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R u29 Z1492 29) u61 61),(zp true [14,37,41] [] 0 0 (by decide)),(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨bk109.2.1.1.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3077 u64 64),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [37,41] [32] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨bk43.1.1.2.2.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3326,(zp false [30,33,39] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z1007 20),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1993 u70 70),(zp true [37,59,61] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2755,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2755,Z2755⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1385,(zp true [11,37,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,55] [16] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1615 87),(zp true [14,59,61] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.2.2,(zp false [27,30] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3102,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(zp true [47,55] [32] 0 1 (by decide)),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1863,(zp true [31,37,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3390,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2049,(zp false [3,6] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2779,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 48 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u87 Z1193 87),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2084,(zp false [3,57] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R Z2834 u127 127),(zp false [6,9,23] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z300,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),Z300,Z300⟩,⟨Z1420,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1420,Z1420⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,24] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2983,(zp false [18,39,51] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1678,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1678,Z1678⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3210 u94 94),(zp false [27,33,54] [] 0 0 (by decide)),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1888,(zp true [35,37,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2665,(zp false [3,27,33] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 55 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1243,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Z1243,Z1243⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2869,(zp false [6,53,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z346 87),(zp true [11,14] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1455 90),(zp true [14,31,47] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk45.1.2.2.2.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨(R u80 Z602 80),(zp true [35,37] [16] 0 0 (by decide)),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1769,(zp true [26,31,35] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3312 u127 127),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u20 Z995 20),(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1953,(zp true [37,38,41] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨bk113.2.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 7 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1348 90),(zp true [11,31,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(zp false [17,18] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2885,(zp false [17,23,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,21] [32] 0 0 (by decide)) u22 22),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u29 Z1573 29),(zp true [14,38,41] [] 0 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk109.1.2.1.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3085,(zp false [23,39,51] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(zp true [37,59] [32] 0 1 (by decide)),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3339,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1997,(zp true [38,59,61] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R Z2759 u22 22),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1392,(zp true [11,38,61] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2946,(zp false [17,53,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1627,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),Z1627,Z1627⟩,⟨bk109.2.1.2.2.2.1,(zp false [27,39] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(zp true [55,61] [16] 0 0 (by decide)),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1869,(zp true [31,38,41] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3418,(zp false [39,53,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u87 Z1177 87),(R (zp true [7,37,61] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2054,(zp false [3,20] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2783,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z2783,Z2783⟩,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 44 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1182 87),(R (zp true [7,38,61] [] 0 0 (by decide)) u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2063,(zp false [3,27] [40] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R u63 Z2789 63),(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1403,(zp true [11,47,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2963,(zp false [18,23,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z512,(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),Z512,Z512⟩,⟨(R (R Z1649 u16 16) u64 64),(R (zp true [21,31,55] [] 0 0 (by decide)) u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [27,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z821 80),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1876,(zp true [31,41,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3460,(zp false [51,53,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u87 Z1198 87),(zp true [11,14,38] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2089,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z2089,Z2089⟩,⟨Z2846,(zp false [6,23,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u20 Z1431 20),(zp true [14,26,31] [] 0 0 (by decide)),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨bk43.2.2.1.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u90 Z2988 90),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z565,(zp true [31,35] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,38,41] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3301,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3301,Z3301⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk45.1.1.2.2.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2676 u84 84),(zp false [3,27,57] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 2 (by decide)),Z88,Z88⟩,⟨(R u90 Z1284 90),(zp true [11,26,37] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2874,(zp false [17,18,23] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z387 80),(zp true [11,38] [32] 0 1 (by decide)),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1471 29),(zp true [14,35,38] [] 0 0 (by decide)),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z615,(zp true [35,47] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1775,(zp true [26,31,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.1.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3317,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1000 20),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,(zp true [37,41,55] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨(R u20 Z161 20),(zb 62 1 (by decide)),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,35,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,27] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2890,(zp false [17,27,51] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z474,(zp true [14,31] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u63 Z1582 63),(zp true [14,41,55] [] 0 0 (by decide)),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3093,(zp false [23,51,53] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [38,59] [32] 0 1 (by decide)),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1849,(zp true [31,35,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3376,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z1122,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z1122,Z1122⟩,⟨(R Z2021 u47 47),(zp true [41,55,61] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2770,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2770,Z2770⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z1186 87),(R (zp true [7,41,61] [] 0 0 (by decide)) u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,(zp false [3,30] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [7,35] [16] 1 0 (by decide)) u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1409,(zp true [11,55,61] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z2972 u26 26),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [21,41] [16] 1 0 (by decide)) u22 22),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1658,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z1658,Z1658⟩,⟨(R (R Z2456 u47 47) u64 64),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3186,(zp false [27,30,51] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1880,(zp true [31,47,61] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u20 Z2646 20),(zp false [3,23,39] [] 0 0 (by decide)),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3467,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 53 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(zp true [11,14,59] [] 0 0 (by decide)),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2093,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z2093,Z2093⟩,⟨Z2853,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1442 90),(zp true [14,26,55] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.2.1.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2993,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,41] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1745,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1745,Z1745⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3305,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3305,Z3305⟩⟩,⟨⟨Z982,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z982,Z982⟩,⟨bk109.1.1.2.1.2,(zp true [35,41,61] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2680 u84 84),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 8 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1335 90),(zp true [11,26,59] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2177,(zp false [6,30] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2878,(zp false [17,18,51] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z397 80),(zp true [11,47] [32] 0 1 (by decide)),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R u29 Z1488 29) u61 61),(zp true [14,35,59] [] 0 0 (by decide)),(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,⟨bk109.1.2.2.1.2,(zp false [23,33] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3073 u64 64),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [37,38] [32] 0 1 (by decide)),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1781,(zp true [26,35,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3322,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u20 Z1004 20),(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1990,(zp true [37,47,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2734,(zp false [3,53,54] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 62 5 (by decide)),Z180,Z180⟩,⟨Z1362,(zp true [11,37,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(zp false [17,30,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,38] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u63 Z1591 63),(zp true [14,47,61] [] 0 0 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3099,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(zp true [41,59] [32] 0 1 (by decide)),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1858,(zp true [31,35,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3384,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2046,(zp true [47,59,61] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2775,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),Z2775,Z2775⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 10 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z1190 87),(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,(zp false [3,39] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1413,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1413,Z1413⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2978,(zp false [18,30,53] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u80 Z1670 80),(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3207 u94 94),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1885,(zp true [35,37,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2659,(zp false [3,24,39] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1236 87),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2099,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2099,Z2099⟩,⟨(R Z2866 u64 64),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [7,61] [32] 0 1 (by decide)) u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1449,(zp true [14,31,37] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u80 Z596 80),(zp true [31,55] [32] 0 1 (by decide)),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1755,(R (zp true [21,47,61] [] 0 0 (by decide)) u22 22),Z1755,Z1755⟩,⟨bk113.1.1.2.1.1,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3309,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u20 Z992 20),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,(zp true [35,55,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1342 90),(zp true [11,31,41] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,(zp false [9,20] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2882,(zp false [17,23,30] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z406,(zp true [11,61] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u29 Z1523 29),(zp true [14,37,47] [] 0 0 (by decide)),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3078 u64 64),(zp false [23,33,39] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [37,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,41,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3328,(zp false [30,33,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1008 20),(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1994 u70 70),(zp true [38,47,55] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2756 u22 22),(R (zp false [5,6,33] [] 0 0 (by decide)) u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z189,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z189,Z189⟩,⟨Z1387,(zp true [11,38,41] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,55] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1621 u93 93) u127 127),(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨bk109.2.2.1.1.2,(zp false [27,33] [40] 1 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3103,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u80 Z808 80),(zp true [47,59] [32] 0 1 (by decide)),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1864,(zp true [31,37,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3412,(zp false [39,51,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2050,(zp false [3,17] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2780,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2780,Z2780⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 48 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z1194 87),(zp true [11,14,26] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2085,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2085,Z2085⟩,⟨Z2840,(zp false [6,17,23] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z318,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),Z318,Z318⟩,⟨(R u20 Z1421 20),(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2984,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2984,Z2984⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.1.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1889,(zp true [35,37,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2666,(zp false [3,27,39] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 57 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1253 u84 84),(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2870,(zp false [9,17,23] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z348,(zp true [11,26] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R Z1464 u84 84),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z605,(zp true [35,37] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1770,(zp true [26,31,38] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R Z3313 u127 127),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u20 Z996 20),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1955,(zp true [37,38,47] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 61 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1349 90),(zp true [11,31,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,(zp false [17,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2886,(zp false [17,23,54] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u29 Z1575 29),(zp true [14,38,47] [] 0 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk109.1.2.1.1.2,(zp false [23,57] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3087,(zp false [23,39,53] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [37,61] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3353,(zp false [30,51,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u87 Z1071 87),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2006,(zp true [41,47,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2760 u22 22),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2760 u22 22),(R Z2760 u22 22)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1393,(zp true [11,41,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,24] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2947,(zp false [18,23,27] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,61] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1630,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [27,51] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u93 93) u127 127),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(zp true [55,61] [32] 0 0 (by decide)),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1870,(zp true [31,38,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3432,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u87 Z1178 87),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2055,(zp false [3,20] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2784,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2784,Z2784⟩,(zb 41 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
