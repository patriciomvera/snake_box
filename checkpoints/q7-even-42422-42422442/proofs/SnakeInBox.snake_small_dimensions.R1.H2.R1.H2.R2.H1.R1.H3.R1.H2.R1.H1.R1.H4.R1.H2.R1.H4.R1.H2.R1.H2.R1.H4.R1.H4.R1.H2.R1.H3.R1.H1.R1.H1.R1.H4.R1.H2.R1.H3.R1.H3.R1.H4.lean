import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s23661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658521640) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 8322023452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035269) (lf 9002812823478508863496) (lf 128107132035269) (lf 128107132035269)) (lf 7852679219)) (node (node (lf 110511187370119) (lf 954875284275494988) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 819747495453573160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027448521) (lf 1098959680723877908) (lf 14027448521) (lf 14027448521)) (lf 3490055)) (node (node (lf 927828394321764490) (lf 954842291477413904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171315) (lf 7527109350565335220276) (lf 7852171315) (lf 7852171315)) (node (lf 680011) (lf 7231925407792333471780) (lf 680011) (lf 680011)) (lf 3227973)) (node (node (lf 12282175639) (lf 837753100017549336) (lf 12282175639) (lf 12282175639)) (node (lf 1523884) (lf 102262903668794) (lf 1523884) (lf 1523884)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 1089541) (lf 107214463828020) (lf 1089541) (lf 1089541)) (node (lf 6912663591) (lf 6715389548831227346974) (lf 6912663591) (lf 6912663591)) (node (lf 15772246155) (lf 1071944681640542220) (lf 15772246155) (lf 15772246155)) (lf 134706483601589)) (node (node (lf 10403029131) (lf 810727101253779472) (lf 10403029131) (lf 10403029131)) (node (lf 15906218149) (lf 92365419708456) (lf 15906218149) (lf 15906218149)) (node (lf 64327135043605) (lf 91270202916902) (lf 64327135043605) (lf 64327135043605)) (lf 3375385)) (node (node (lf 88520417992841) (lf 83569326391320) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098977826827436180) (lf 7822347327737772490804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867216195738) (lf 8781587019075087368230) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3391829)) (node (node (lf 720660063086346376) (lf 83571205996568) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592305) (lf 954873078608461896) (lf 4362592305) (lf 4362592305)) (lf 16040911015) (lf 878304192119652376))) (node (node (node (lf 13221601413) (lf 107214598537270) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 7600878300367170224158) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 8707664920497642422284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958569)) (node (node (lf 80999653353768227677749252) (lf 7527028265980833103888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600043) (lf 7379517379178834346028) (lf 7449600043) (lf 7449600043)) (node (lf 974943) (lf 130852622024752) (lf 974943) (lf 974943)) (lf 3227941)) (node (node (lf 15944596496403) (lf 6862945483724127797272) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362526745) (lf 100062001102902) (lf 4362526745) (lf 4362526745)) (node (lf 778271) (lf 1099008059235991600) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 819749693805658140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 114359947386960) (lf 125908377247941) (lf 125908377247941)) (lf 7315742763) (lf 107212585271320))) (node (node (node (lf 13356032135) (lf 113262784528448) (lf 13356032135) (lf 13356032135)) (node (lf 92919873962120) (lf 900806795214782494) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071971074416656526) (lf 738678309751390228) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1711436586065690716)) (node (node (lf 1140973575) (lf 6863008529720864587792) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 94566322012204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385289) (lf 6567788577942053109796) (lf 5973385289) (lf 5973385289)) (lf 3277113)) (node (node (lf 810731505810817156) (lf 7379508360984463310872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 918836583665762362) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925283) (lf 3482023)) (node (node (lf 855771350710796430) (lf 918834384642424860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486430125394151096454) (lf 87970057420808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906480301) (lf 13087244316)))) (node (node (node (node (lf 1106053) (lf 878304193461829676) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 112158508154908) (lf 99517145063557) (lf 99517145063557)) (node (lf 7969930299079227113608) (lf 8560226073697495678984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846348531)) (node (node (lf 110511187370117) (lf 113262784675918) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416811) (lf 819747499480105000) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724066449) (lf 9002893894868871446548) (lf 114912724066449) (lf 114912724066449)) (lf 3178765)) (node (node (lf 9346855575561) (lf 954842294161932304) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852171301) (lf 900818886352961588) (lf 7852171301) (lf 7852171301)) (node (lf 1007643) (lf 8781451909986754379812) (lf 1007643) (lf 1007643)) (lf 3408201)) (node (node (lf 12282224791) (lf 927825091357048856) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 109957605818432) (lf 35738356244511) (lf 35738356244511)) (lf 15906676901) (lf 837748699420712976))) (node (node (node (lf 1409392645) (lf 878304194132918326) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 774706005648179230) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 8707601870102859120652) (lf 44535388872717) (lf 44535388872717)) (lf 134706416484532)) (node (node (lf 13624270987) (lf 954842291477118992) (lf 13624270987) (lf 13624270987)) (node (lf 4228259883) (lf 927833890537193512) (lf 4228259883) (lf 4228259883)) (node (lf 134704738771141) (lf 801734202898137130) (lf 134704738771141) (lf 134704738771141)) (lf 3440925)) (node (node (lf 7674566190327676371080) (lf 6641539518842936737816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015642841255) (lf 954862085371232308) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389402717) (lf 8707664936990316838954) (lf 8389402717) (lf 8389402717)) (lf 3359063)) (node (node (lf 972865490711134344) (lf 86865713807388) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1614019) (lf 954875279510765644) (lf 1614019) (lf 1614019)) (lf 7047274569) (lf 107212584779800))) (node (node (node (lf 7231862348606289805445) (lf 107214866481210) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 837756396404949022) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 747685508603494414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389615731)) (node (node (lf 81000834017453136398098436) (lf 6862963493724590800912) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362477613) (lf 819749696624312364) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038938879508502) (lf 882809991307231294) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162407)) (node (node (lf 46731190542357) (lf 756688308603781144) (lf 46731190542357) (lf 46731190542357)) (node (lf 532533) (lf 900819987475267638) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 8560226096787239862322) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260771)) (node (node (lf 1279072873654419468) (lf 94566321848348) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7822338331541218279556) (lf 950357388916310052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943787) (lf 107214463729692))) (node (node (node (lf 13745036271621) (lf 10939531328) (lf 13745036271621) (lf 13745036271621)) (node (lf 127554691563656) (lf 954849988864278558) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535523156041) (lf 855771900063236116) (lf 44535523156041) (lf 44535523156041)) (lf 1958079)) (node (node (lf 2080497675) (lf 7600878292670588829712) (lf 2080497675) (lf 2080497675)) (node (lf 133602945179827) (lf 954857685445673004) (lf 133602945179827) (lf 133602945179827)) (node (lf 794713) (lf 6567806592340562624548) (lf 794713) (lf 794713)) (lf 3506491)) (node (node (lf 1237015) (lf 6863008534118911098904) (lf 1237015) (lf 1237015)) (node (lf 12819325099) (lf 102262903406650) (lf 12819325099) (lf 12819325099)) (lf 8929278100447367282850) (lf 3408249)) (node (node (lf 10805772432) (lf 100063880069148) (lf 10805772432) (lf 10805772432)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (lf 16040943823) (lf 837759151492251678)))) (node (node (node (node (lf 1138823) (lf 107213926957100) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 8322285596) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443753096) (lf 6567707499954620760076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852679253)) (node (node (lf 110512261243017) (lf 5829855753602429288464) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055082509) (lf 7600896320263237877800) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 90170691289124) (lf 1728595) (lf 1728595)) (lf 3375377)) (node (node (lf 44533509398541) (lf 774702701744455704) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170901) (lf 98962489475124) (lf 12148170901) (lf 12148170901)) (node (lf 2056413) (lf 765703199339659302) (lf 2056413) (lf 2056413)) (lf 3457357)) (node (node (lf 1677910025) (lf 7822320290746845429784) (lf 1677910025) (lf 1677910025)) (node (lf 4228341815) (lf 112156629106752) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 107212048171024))) (node (node (node (lf 4630683653) (lf 918841538581725238) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 7527082316872943042590) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 6567806579146423091212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974951)) (node (node (lf 1155085) (lf 6715326490739862650896) (lf 1155085) (lf 1155085)) (node (lf 3288653839) (lf 6715425585324827770924) (lf 3288653839) (lf 3288653839)) (node (lf 9003002018649834406084) (lf 1062942981286101034) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3359007)) (node (node (lf 936836693155217544) (lf 7379409281792660979736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107989974220161190) (lf 7527109351664846848054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820701) (lf 8781695107665167712298) (lf 6241820701) (lf 6241820701)) (lf 3391835)) (node (node (lf 3959660571) (lf 810740295393411100) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 116556554829908) (lf 46734412161093) (lf 46734412161093)) (lf 13282128667113555558440) (lf 954852741401444376))) (node (node (node (lf 79187223900077411688054791) (lf 954865386523361338) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112224777) (lf 837756398552432670) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 936836692953399310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8255266875)) (node (node (lf 112709673787525) (lf 6715425569931664982032) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477585) (lf 7822257251347178405932) (lf 4362477585) (lf 4362477585)) (node (lf 2023635) (lf 1071961175657136190) (lf 2023635) (lf 2023635)) (lf 3309867)) (node (node (lf 83418980840616371454885892) (lf 7527046284777389129752) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532505) (lf 918834387863830582) (lf 532505) (lf 532505)) (node (lf 1925349) (lf 9003056040948131495986) (lf 1925349) (lf 1925349)) (lf 3211625)) (node (node (lf 10551960982613777399822) (lf 918833285130780700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1044926379995062310) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 107214866432028))) (node (node (node (lf 40134926082057) (lf 10939760704) (lf 40134926082057) (lf 40134926082057)) (node (lf 7181131819) (lf 774711499179786280) (lf 7181131819) (lf 7181131819)) (node (lf 44535523123217) (lf 1098966279941685268) (lf 44535523123217) (lf 44535523123217)) (lf 3227907)) (node (node (lf 113809185431691) (lf 837748699823554576) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213631667) (lf 819754092523339828) (lf 133603213631667) (lf 133603213631667)) (node (lf 729113) (lf 801730896981262372) (lf 729113) (lf 729113)) (lf 3408193)) (node (node (lf 3691192343) (lf 7600878297068635340824) (lf 3691192343) (lf 3691192343)) (node (lf 12550758555) (lf 7822338323837052616762) (lf 12550758555) (lf 12550758555)) (lf 7047258149) (lf 3187075)) (node (node (lf 417827) (lf 954865381221548060) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (lf 1958125) (lf 900827138461597726)))) (node (node (node (node (lf 1204363) (lf 94566322036780) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 756691603112132638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 87970325856268) (lf 15772262603) (lf 15772262603)) (lf 7852564565)) (node (node (lf 1006739467) (lf 684626312492679184) (lf 1006739467) (lf 1006739467)) (node (lf 11611234469) (lf 900812289283194920) (lf 11611234469) (lf 11611234469)) (node (lf 1728707) (lf 936838893184614436) (lf 1728707) (lf 1728707)) (lf 3178773)) (node (node (lf 10035389090457605750792) (lf 83567178907672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148056213) (lf 7600977391653600460852) (lf 12148056213) (lf 12148056213)) (node (lf 1728667) (lf 1098969576328527910) (lf 1728667) (lf 1728667)) (lf 3440975)) (node (node (lf 88520954912905) (lf 918817895189413912) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 113258019799104) (lf 105015911309471) (lf 105015911309471)) (lf 15638257863) (lf 107212584484888))) (node (node (node (lf 11074084997) (lf 954870335600754742) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 810734802667208734) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 936825693676109836) (lf 130306960629957) (lf 130306960629957)) (lf 2023655)) (node (node (lf 42333143965709) (lf 711647912404434960) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485327) (lf 810742497369554988) (lf 7449485327) (lf 7449485327)) (node (lf 9003002017000365523092) (lf 107762877497392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490079)) (node (node (lf 12013707411) (lf 711652312329994264) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 900819985864589366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1044949469739221040) (lf 14832804045) (lf 14832804045)) (lf 3408225)) (node (node (lf 12550660251) (lf 900812289282998300) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 91270203203622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1049465172316979368) (lf 83569326710808))) (node (node (node (lf 10134610055) (lf 107214866743354) (lf 10134610055) (lf 10134610055)) (node (lf 7046766601) (lf 954849988058808350) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967751) (lf 765690005200125966) (lf 131405666967751) (lf 131405666967751)) (lf 16846315707)) (node (node (lf 918828891648401546) (lf 7600869285471334072336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 918828887084367916) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1099008062188847212) (lf 2023575) (lf 2023575)) (lf 3326257)) (node (node (lf 99516071190661) (lf 774702707113295896) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576115755) (lf 954863183003811894) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990887) (lf 9003083079038570184784) (lf 1990887) (lf 1990887)) (lf 3244397)) (node (node (lf 720663361889681550) (lf 98964368424988) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13893181639) (lf 7674485120582419595272) (lf 13893181639) (lf 13893181639)) (lf 15906726093) (lf 112163272884252))) (node (node (node (lf 79791760605869320014209028) (lf 927851487487967304) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 837764100167843978) (lf 7379508369780556333096) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395921) (lf 6567788569145960087572) (lf 53331750395921) (lf 53331750395921)) (lf 3293443)) (node (node (lf 113810124955787) (lf 837748703850086416) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 7822239241346715402292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311240331416) (lf 1062939679261065252) (lf 119311240331416) (lf 119311240331416)) (lf 3522881)) (node (node (lf 3691175943) (lf 837753097870065688) (lf 3691175943) (lf 3691175943)) (node (lf 12550840493) (lf 927843784262795322) (lf 12550840493) (lf 12550840493)) (lf 7852564549) (lf 3416479)) (node (node (lf 1466531) (lf 112155286831132) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 7674611221371986198536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941737) (lf 107212987924510))))) (node (node (node (node (node (lf 90117) (lf 107213658783784) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 109959484866588) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 7674701293364533772296) (lf 128107668906181) (lf 128107668906181)) (lf 16577896691)) (node (node (lf 84122371432581) (lf 112163273048140) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 7231925398996240449556) (lf 114912858284177) (lf 114912858284177)) (lf 3178761)) (node (node (lf 927828394321764486) (lf 79171280175120) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412517) (lf 7822257255745224917044) (lf 64324987412517) (lf 64324987412517)) (node (lf 679963) (lf 7674647265562168016932) (lf 679963) (lf 679963)) (lf 3260741)) (node (node (lf 10671546515) (lf 837753101896597528) (lf 10671546515) (lf 10671546515)) (node (lf 1474732) (lf 918844280247222336) (lf 1474732) (lf 1474732)) (lf 15638241445) (lf 878285499884830736))) (node (node (node (lf 872488965) (lf 927848737702264884) (lf 872488965) (lf 872488965)) (node (lf 6912532487) (lf 6862963501421172195358) (lf 6912532487) (lf 6912532487)) (node (lf 1679437) (lf 6272631652368769122316) (lf 1679437) (lf 1679437)) (lf 134705544077493)) (node (node (lf 11476770955) (lf 819734300642738192) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 92367298756648) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400632900) (lf 936839992696242214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3424537)) (node (node (lf 114909770817679) (lf 83571205439512) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499191) (lf 927840485727911988) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1062942977795948586) (lf 1810525) (lf 1810525)) (lf 3424597)) (node (node (lf 7969714099905612644488) (lf 810734797835190300) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028272) (lf 954873080487510088) (lf 175926223028272) (lf 175926223028272)) (lf 16577781927) (lf 83567178965016))) (node (node (node (lf 11074183301) (lf 102258876825635) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 7822239229252087496734) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 9002812825677532119052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958553)) (node (node (lf 81000834017446539126980612) (lf 756683908678221840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449436175) (lf 7527091331768779194412) (lf 7449436175) (lf 7449436175)) (node (lf 974919) (lf 134151156957232) (lf 974919) (lf 974919)) (lf 3260709)) (node (node (lf 46731190509587) (lf 756688304577249304) (lf 46731190509587) (lf 46731190509587)) (node (lf 532535) (lf 100063880151094) (lf 532535) (lf 532535)) (node (lf 12986944728738600517712) (lf 9002866889763781591090) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539297)) (node (node (lf 1279072873654468628) (lf 837764092583575580) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 127554087092307) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059) (lf 107212987154460))) (node (node (node (lf 7305658333200028598407) (lf 116559171977280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580068) (lf 7822338308443889827870) (lf 127554691580068) (lf 127554691580068)) (node (lf 1071971074416623758) (lf 765699907515662356) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436585663037532)) (node (node (lf 2080514063) (lf 819734301314039824) (lf 2080514063) (lf 2080514063)) (node (lf 92487031319405306755432466) (lf 900814491796176940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729173) (lf 8560036937906308562980) (lf 729173) (lf 729173)) (lf 3359035)) (node (node (lf 954862087250813074) (lf 7822230218754297856024) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104749883086422042) (lf 927843783054721082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990851) (lf 3309941)) (node (node (lf 88521357598865) (lf 927841584031383580) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 855771899257929736) (lf 1646665) (lf 1646665)) (lf 1067481769849749676) (lf 810737553727979550)))) (node (node (node (node (lf 1138821) (lf 94562295316515) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 113258019799068) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 8707800026287440527368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224480056519836713138)) (node (node (lf 92919001391241) (lf 113262784905294) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741897609229) (lf 837761893963087912) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 9002947938064399990804) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 26939175854093) (lf 79173159485456) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171285) (lf 918833285130879028) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608356753915930) (lf 9002812838871671652388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424585)) (node (node (lf 12282159239) (lf 954846689523925016) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 109959484866624) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 878304191582781456))) (node (node (node (lf 2483134469) (lf 100066497396790) (lf 2483134469) (lf 2483134469)) (node (lf 819747502366670982) (lf 6715425577628246376478) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928820162573) (lf 9002749775282748817420) (lf 59928820162573) (lf 59928820162573)) (lf 134705476960436)) (node (node (lf 11476885643) (lf 79171279880208) (lf 11476885643) (lf 11476885643)) (node (lf 3288686607) (lf 954855486422417448) (lf 3288686607) (lf 3288686607)) (node (lf 134704738771093) (lf 882798996190953514) (lf 134704738771093) (lf 134704738771093)) (lf 3473693)) (node (node (lf 936828446616682632) (lf 6715326495137909162008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642742935) (lf 98964368785460) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 9002812842170206535722) (lf 6510321693) (lf 6510321693)) (lf 3408215)) (node (node (lf 972865490711117960) (lf 954849988058529820) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630403) (lf 112158508318796) (lf 1630403) (lf 1630403)) (lf 7047274537) (lf 918817891967852568))) (node (node (node (lf 1105927) (lf 900827140340645946) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 7379535385880762466334) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 765699907113009166) (lf 1695823) (lf 1695823)) (lf 8389615723)) (node (node (lf 95117487743115) (lf 774698305040252944) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 819749698503360556) (lf 3288702993) (lf 3288702993)) (node (lf 1777863) (lf 936853186835775550) (lf 1777863) (lf 1777863)) (lf 3227943)) (node (node (lf 46731190509573) (lf 6715389545532692463640) (lf 46731190509573) (lf 46731190509573)) (node (lf 434217) (lf 900819989354315830) (lf 434217) (lf 434217)) (node (lf 942183) (lf 8781587025672157134898) (lf 942183) (lf 942183)) (lf 3309923)) (node (node (lf 1302559) (lf 819754091852234780) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1098994318561935396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846250155) (lf 100066497314844))) (node (node (node (lf 22541666230281) (lf 6442999872) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 954849990743326750) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 936836693356052500) (lf 53331750412365) (lf 53331750412365)) (lf 137455464202430)) (node (node (lf 2080497671) (lf 7822239221555506102288) (lf 2080497671) (lf 2080497671)) (node (lf 102816485367955) (lf 954857687324721196) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510288921) (lf 8707628904894762926116) (lf 6510288921) (lf 6510288921)) (lf 3522875)) (node (node (lf 1677910035) (lf 819738699360550936) (lf 1677910035) (lf 1677910035)) (node (lf 12819325083) (lf 7822320309438543102010) (lf 12819325083) (lf 12819325083)) (lf 1876069) (lf 3424633)) (node (node (lf 303139) (lf 102258876825628) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 738665108900970504) (lf 57729259986953) (lf 57729259986953)) (lf 1958119) (lf 878304192522305566)))) (node (node (node (node (lf 1204359) (lf 107213927219244) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 6641584558137745408030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 9002677717688710758412) (lf 1663051) (lf 1663051)) (lf 8389566565)) (node (node (lf 6198790635083801870468) (lf 6346364587667236257808) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 7822257249148155150376) (lf 59926672416805) (lf 59926672416805)) (node (lf 696403) (lf 801730904363253796) (lf 696403) (lf 696403)) (lf 3408145)) (node (node (lf 10035244958226898321416) (lf 810731499300290584) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16443154611) (lf 98964368523316) (lf 16443154611) (lf 16443154611)) (node (lf 1810587) (lf 936839987327270950) (lf 1810587) (lf 1810587)) (lf 3490125)) (node (node (lf 1677893641) (lf 900803496679899160) (lf 1677893641) (lf 1677893641)) (node (lf 34638576148511) (lf 112158508154944) (lf 34638576148511) (lf 34638576148511)) (lf 7449944167) (lf 79173158985744))) (node (node (node (lf 4630814725) (lf 927848737836482614) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 7600869293167915466782) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 8560054939110678544396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974903)) (node (node (lf 15944059559947) (lf 6862900443329807499280) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449485351) (lf 6862999537914772619308) (lf 7449485351) (lf 7449485351)) (node (lf 8117540287063797563540) (lf 1098971778305130538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3408159)) (node (node (lf 1543675923) (lf 7600770210677578252312) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 7822257256844736544822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369933) (lf 9003056036550084984874) (lf 8389369933) (lf 8389369933)) (lf 3490139)) (node (node (lf 3959676955) (lf 819747494782369820) (lf 3959676955) (lf 3959676955)) (node (lf 55531042054213) (lf 950373879711924232) (lf 55531042054213) (lf 55531042054213)) (lf 15638257833) (lf 954870333587488792))) (node (node (node (lf 9597689991) (lf 954870335869190202) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 837756400431480862) (lf 3288670217) (lf 3288670217)) (node (lf 100949364644900102929432590) (lf 1071944681774759950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056435)) (node (node (lf 112711552868493) (lf 6862999522521609830416) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 837764095133827116) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728663) (lf 1098982773421408318) (lf 1728663) (lf 1728663)) (lf 3326251)) (node (node (lf 99516071190675) (lf 7600833261072361553944) (lf 99516071190675) (lf 99516071190675)) (node (lf 335897) (lf 7822347328837284118582) (lf 335897) (lf 335897)) (node (lf 1990885) (lf 9003074055346641010738) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 10551960982613777367054) (lf 927840484519739420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1071947978161938470) (lf 5302198343) (lf 5302198343)) (lf 68726792233005) (lf 10939269148))) (node (node (node (lf 79790579942186610048679940) (lf 8322048064) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 6715425583125804515368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 738671705970737172) (lf 53331750412305) (lf 53331750412305)) (lf 3252619)) (node (node (lf 87420906365063) (lf 7379535378184181071888) (lf 87420906365063) (lf 87420906365063)) (node (lf 6863008549520194945170) (lf 7379517383576880857140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368585) (lf 882795691481890852) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 2080563219) (lf 7822239225953552613400) (lf 2080563219) (lf 2080563219)) (node (lf 16845856939) (lf 918836585008037946) (lf 16845856939) (lf 16845856939)) (lf 7852630117) (lf 3219847)) (node (node (lf 1351843) (lf 102261024309276) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 747672308155727880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960209) (lf 954870333990141982)))) (node (node (node (node (lf 1597579) (lf 107213927448620) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 756691605259616286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 936836692819181580) (lf 13758980235) (lf 13758980235)) (lf 7852433461)) (node (node (lf 2885787659) (lf 684626314640162832) (lf 2885787659) (lf 2885787659)) (node (lf 11611234445) (lf 918826688061112360) (lf 11611234445) (lf 11611234445)) (node (lf 1990867) (lf 1062939682751217700) (lf 1990867) (lf 1990867)) (lf 3277077)) (node (node (lf 10035389090457605734408) (lf 918817891967795224) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16443154597) (lf 7822338320538517733428) (lf 16443154597) (lf 16443154597)) (node (lf 2056395) (lf 8560090982201348735014) (lf 2056395) (lf 2056395)) (lf 3457359)) (node (node (lf 119307817394325) (lf 7822347312344609701912) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325111) (lf 116554675683392) (lf 12819325111) (lf 12819325111)) (lf 15638257831) (lf 878288798956634136))) (node (node (node (lf 13221568645) (lf 100062001020963) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 6863008537417445982238) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 1062926485121531916) (lf 121509793800333) (lf 121509793800333)) (lf 2023607)) (node (node (lf 42334217707533) (lf 711647914283483152) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210727) (lf 810742499248603180) (lf 4228210727) (lf 4228210727)) (node (lf 729159) (lf 114359947362352) (lf 729159) (lf 729159)) (lf 3522847)) (node (node (lf 12013723795) (lf 6346436649659320827928) (lf 12013723795) (lf 12013723795)) (node (lf 3691421721) (lf 918834384642506806) (lf 3691421721) (lf 3691421721)) (node (lf 14832795852) (lf 1098992666072973360) (lf 14832795852) (lf 14832795852)) (lf 3440993)) (node (node (lf 12550627475) (lf 92365419511836) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 10738098224) (lf 117111747322053) (lf 117111747322053)) (lf 1925227) (lf 107212585041944))) (node (node (node (lf 11208351879) (lf 107214866972730) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 86867861569566) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 9002812826777043746830) (lf 131405532684431) (lf 131405532684431)) (lf 16846250171)) (node (node (lf 918828891447050372) (lf 7822230214356251344912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439284424723) (lf 927836086473326636) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108004269683425430) (lf 1099009161700474990) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162419)) (node (node (lf 117108257235077) (lf 6715425574329711493144) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834533905444192282) (lf 954863184882860086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892547) (lf 9003083092232709718120) (lf 1892547) (lf 1892547)) (lf 3309933)) (node (node (lf 855771900802187414) (lf 837769590141796380) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13490512007) (lf 7674512142180183867400) (lf 13490512007) (lf 13490512007)) (lf 15906726061) (lf 116559171977244))) (node (node (node (lf 84122371432583) (lf 109964249792584) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578930204834) (lf 810740298346299432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750363153) (lf 6567806583544469602324) (lf 53331750363153) (lf 53331750363153)) (lf 3318163)) (node (node (lf 113810124955783) (lf 900799095143661584) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 819754094670823476) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1071946878650023972) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 10268893331) (lf 7527109335172172431384) (lf 10268893331) (lf 10268893331)) (node (lf 12483723436) (lf 927843786141843514) (lf 12483723436) (lf 12483723436)) (lf 7852564517) (lf 3441021)) (node (node (lf 88253503491431971867082756) (lf 113254932676636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 936823494652854280) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941713) (lf 878301994170105896))))) (node (node (node (node (node (lf 155655) (lf 92367298560035) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 954875276826345500) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 7674728314962298044424) (lf 128106595131529) (lf 128106595131529)) (lf 16846332147)) (node (node (lf 92918464454789) (lf 112163273277516) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 7822239234749645635624) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448465) (lf 8707664924895688933396) (lf 14027448465) (lf 14027448465)) (lf 3227913)) (node (node (lf 927828394254614662) (lf 79173159223312) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 837768493180338228) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 8560090981101837107236) (lf 1007691) (lf 1007691)) (lf 3342661)) (node (node (lf 12282159251) (lf 900803493190172696) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 927851479636181056) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 107212047613968))) (node (node (node (lf 1409359877) (lf 107214464090164) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 774706001621647390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 738667307924226060) (lf 59928551710733) (lf 59928551710733)) (lf 134706416615636)) (node (node (lf 13624254603) (lf 837748699420655632) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 900812290893873192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 1071947981517602854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3375389)) (node (node (lf 88520417976457) (lf 6198817661073102192664) (lf 88520417976457) (lf 88520417976457)) (node (lf 3691405351) (lf 927840487606960180) (lf 3691405351) (lf 3691405351)) (node (lf 6510321749) (lf 1098971775351783466) (lf 6510321749) (lf 6510321749)) (lf 3490133)) (node (node (lf 972865490711134356) (lf 819741997224149020) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 565315) (lf 109959485063240) (lf 565315) (lf 565315)) (lf 15503777959) (lf 89620398735384))) (node (node (node (lf 13221666949) (lf 102265520652346) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 819742000042917918) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 9002947933666353479692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693418338862825560)) (node (node (lf 81000834017453136398098442) (lf 756683910557270032) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600039) (lf 7600878308063751618604) (lf 7449600039) (lf 7449600039)) (node (lf 581655) (lf 936846589766008882) (lf 581655) (lf 581655)) (lf 3309861)) (node (node (lf 15944596496389) (lf 7379454317788934766616) (lf 15944596496389) (lf 15944596496389)) (node (lf 450601) (lf 7600959378354602573878) (lf 450601) (lf 450601)) (node (lf 1585320401457348696) (lf 8560172053591711318066) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162467)) (node (node (lf 1279072873654468620) (lf 94562295316508) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125907840311429) (lf 134154579869812) (lf 125907840311429) (lf 125907840311429)) (lf 16846282987) (lf 107213658325020))) (node (node (node (lf 1122313) (lf 116561319460928) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 918821193724297246) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071970524325265550) (lf 87970862727188) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023663)) (node (node (lf 43432789811215) (lf 7379517363785671557136) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619602099) (lf 918828890305691692) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973385241) (lf 8781397866791225835556) (lf 5973385241) (lf 5973385241)) (lf 3391803)) (node (node (lf 954862087049461892) (lf 810731502253277208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 954865381221597242) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1990819) (lf 3252619)) (node (node (lf 10805821592) (lf 954863182198259740) (lf 10805821592) (lf 10805821592)) (node (lf 44535120453701) (lf 936836692550746120) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 819744752982736926)))) (node (node (node (node (lf 1204357) (lf 94568939257900) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 116554675683356) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 8781587002582412951560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2007157)) (node (node (lf 110511187435657) (lf 116561319559252) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 7379535391378320605224) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399313) (lf 9003074038853966594068) (lf 14027399313) (lf 14027399313)) (lf 3260685)) (node (node (lf 26939175854089) (lf 711652306021744664) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 927840484519837748) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 9002947946860493013028) (lf 1810643) (lf 1810643)) (lf 3490121)) (node (node (lf 1253401) (lf 83569326686232) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 927853678659469376) (lf 35738356211743) (lf 35738356211743)) (lf 16443547813) (lf 107212047908880))) (node (node (node (lf 4630618117) (lf 107214598045750) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 6862999530218191224862) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551661581) (lf 747674507178983436) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 13624500363) (lf 79173158928400) (lf 13624500363) (lf 13624500363)) (node (lf 7449485355) (lf 954855488301465640) (lf 7449485355) (lf 7449485355)) (node (lf 134705007206549) (lf 936842191719497770) (lf 134705007206549) (lf 134705007206549)) (lf 3490077)) (node (node (lf 936836693155233932) (lf 6862900447727854010392) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802505322663) (lf 837769590544482358) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 8560172049193664806954) (lf 6241820749) (lf 6241820749)) (lf 3424599)) (node (node (lf 1269787) (lf 86867861291036) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 954876377143345230) (lf 1663171) (lf 1663171)) (lf 7047258185) (lf 918841536568459288))) (node (node (node (lf 1006706695) (lf 918841538850160698) (lf 1006706695) (lf 1006706695)) (node (lf 2751766537) (lf 7527109338470707314718) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465414) (lf 87970460073998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389615675)) (node (node (lf 112709673787531) (lf 774698307187736592) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 837764092986343468) (lf 4362477609) (lf 4362477609)) (node (lf 2023641) (lf 1044939577892864062) (lf 2023641) (lf 2023641)) (lf 3162411)) (node (node (lf 46732801187861) (lf 6862963498122637312024) (lf 46732801187861) (lf 46732801187861)) (node (lf 434201) (lf 7822338321638029361206) (lf 434201) (lf 434201)) (node (lf 106994141370981130044981282) (lf 9002947954557074407474) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342691)) (node (node (lf 10551960965571011592206) (lf 98960341893148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 855775194236043302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772246187) (lf 107214597963804))) (node (node (node (lf 40133852274697) (lf 13087014976) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959791659) (lf 86869740879902) (lf 3959791659) (lf 3959791659)) (node (lf 44535523155985) (lf 1062937482922655764) (lf 44535523155985) (lf 44535523155985)) (lf 3162371)) (node (node (lf 5301854223) (lf 819734303461523472) (lf 5301854223) (lf 5301854223)) (node (lf 133603213615283) (lf 94566322274348) (lf 133603213615283) (lf 133603213615283)) (node (lf 729161) (lf 8781415881189735350308) (lf 729161) (lf 729161)) (lf 3350935)) (node (node (lf 2080579607) (lf 7379517368183718068248) (lf 2080579607) (lf 2080579607)) (node (lf 12550824107) (lf 900822186498523194) (lf 12550824107) (lf 12550824107)) (lf 7315726437) (lf 3449251)) (node (node (lf 319523) (lf 900822184887795740) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 6567779555349635563528) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055) (lf 89620801388574)))) (node (node (node (node (lf 1335431) (lf 94566321848355) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 6715371534432717832222) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302231115) (lf 738678309214519308) (lf 5302231115) (lf 5302231115)) (lf 8389566549)) (node (node (lf 7379382255801213173892) (lf 6715299469142098378768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 837761896110571560) (lf 59926672416781) (lf 59926672416781)) (node (lf 680003) (lf 855774099891798052) (lf 680003) (lf 680003)) (lf 3457297)) (node (node (lf 10035389073414974177288) (lf 819738698689249304) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 7600959377255090946100) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 1044926379994775590) (lf 1728715) (lf 1728715)) (lf 3359055)) (node (node (lf 10330573011789929414664) (lf 7822338305145354944536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341791) (lf 954876376337989696) (lf 4228341791) (lf 4228341791)) (lf 7047274535) (lf 79173159247888))) (node (node (node (lf 9463472261) (lf 954863182198259747) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 7822230222052832739358) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 8707628891700623392780) (lf 130305886871749) (lf 130305886871749)) (lf 2023667)) (node (node (lf 42333143932939) (lf 711647910256951312) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228259855) (lf 810742495222071340) (lf 4228259855) (lf 4228259855)) (node (lf 9003002018649834406036) (lf 97867272699952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3440927)) (node (node (lf 3422724115) (lf 7822131139562495524888) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 837769592691966006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241755165) (lf 1044932977064558640) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 10671579283) (lf 837761893560287260) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 747675609039421454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241449) (lf 83569326448664))) (node (node (node (lf 11208302727) (lf 102261024309283) (lf 11208302727) (lf 11208302727)) (node (lf 7046832169) (lf 918821190502973470) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644899552838074382) (lf 6567779558648170446862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056427)) (node (node (lf 774698310208405636) (lf 810727102059282448) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 837764097012875308) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023623) (lf 1044949473497514064) (lf 2023623) (lf 2023623)) (lf 3211569)) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 11511056562061215858712) (lf 927841585239539766) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1876163) (lf 9002947961154144174142) (lf 1876163) (lf 1876163)) (lf 3178861)) (node (node (lf 86441664369572064459407374) (lf 954862082686615580) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4899528711) (lf 1098994319501459506) (lf 4899528711) (lf 4899528711)) (lf 13429720636300764741676) (lf 13086752796))) (node (node (node (lf 79791760605869319544422404) (lf 13087244352) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 6862999535715749363752) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 6567779561946705330196) (lf 53331750395977) (lf 53331750395977)) (lf 3260675)) (node (node (lf 113809185431687) (lf 7822257235954015617040) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929043885775664726162) (lf 7527091336166825705524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368537) (lf 936838887815643172) (lf 14564368537) (lf 14564368537)) (lf 3473729)) (node (node (lf 2080563207) (lf 819738701508034584) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276715) (lf 918836586887086138) (lf 105015911276715) (lf 105015911276715)) (lf 7315693637) (lf 3375485)) (node (node (lf 1368227) (lf 102262903357468) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 7674593206973476683784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1958121) (lf 107212987695134)))) (node (node (node (node (lf 1597587) (lf 878301994975412276) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 756691607138664478) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1044923083876270092) (lf 15772278987) (lf 15772278987)) (lf 68727329169461)) (node (node (lf 5033271307) (lf 684626316519211024) (lf 5033271307) (lf 5033271307)) (node (lf 15906218155) (lf 927833887450071080) (lf 15906218155) (lf 15906218155)) (node (lf 1728659) (lf 1098968479770247204) (lf 1728659) (lf 1728659)) (lf 3293461)) (node (node (lf 79724190736521) (lf 927825091356753944) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154581) (lf 918833286473154612) (lf 16443154581) (lf 16443154581)) (node (lf 1663131) (lf 9002812839971183280166) (lf 1663131) (lf 1663131)) (lf 3539279)) (node (node (lf 119307280490633) (lf 954846690329395224) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325087) (lf 116556554731584) (lf 12819325087) (lf 12819325087)) (lf 16577847527) (lf 878294296514854936))) (node (node (node (lf 10000375941) (lf 100062001127478) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 819741997895434270) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1071933684510490636) (lf 130305886822541) (lf 130305886822541)) (lf 974965)) (node (node (lf 24740957888517) (lf 6715371526736136437776) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449436199) (lf 6863008545114027376684) (lf 7449436199) (lf 7449436199)) (node (lf 729111) (lf 127554087092272) (lf 729111) (lf 729111)) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 6641584554839210524696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450613) (lf 927841584031465526) (lf 450613) (lf 450613)) (node (lf 794719) (lf 1062977062656868400) (lf 794719) (lf 794719)) (lf 3473761)) (node (node (lf 12550627467) (lf 92367298560028) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 104464342736958) (lf 125907840344261) (lf 125907840344261)) (lf 7449976939) (lf 83571205496856))) (node (node (node (lf 13355835527) (lf 109964249595968) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 86869740617758) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071971074416656582) (lf 7674728318260832927758) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1711436586065756268)) (node (node (lf 918828891648401540) (lf 810727104206766096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 63225878470707) (lf 954857684640202796) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 6272640672762163413028) (lf 1777753) (lf 1777753)) (lf 3309875)) (node (node (lf 117110136316053) (lf 6862999526919656341528) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957909034) (lf 100063880413238) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1990891) (lf 3342701)) (node (node (lf 855771900802187406) (lf 100059853537308) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15503843527) (lf 9002677715489687502856) (lf 15503843527) (lf 15503843527)) (lf 15906676941) (lf 116561319460892))) (node (node (node (lf 92918464454791) (lf 109964250021960) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 810740300225347624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448525) (lf 9002776801278559600660) (lf 14027448525) (lf 14027448525)) (lf 3326211)) (node (node (lf 711647915559436422) (lf 918813493921579024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3557187621) (lf 819754096549871668) (lf 3557187621) (lf 3557187621)) (node (lf 1007709) (lf 1098968476816900132) (lf 1007709) (lf 1007709)) (lf 3178821)) (node (node (lf 10671562903) (lf 7600896311467144855576) (lf 10671562903) (lf 10671562903)) (node (lf 12483723436) (lf 954865382027067450) (lf 12483723436) (lf 12483723436)) (lf 6778560549) (lf 3506557)) (node (node (lf 88255274414894044227608610) (lf 116553870213148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 1044909887320358920) (lf 128106595147973) (lf 128106595147973)) (lf 1908945) (lf 837761900606865448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92367298781224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 112156629106716) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 9002893888271801679880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443662515)) (node (node (lf 92919001325701) (lf 954876383787122766) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131661) (lf 819747497601056808) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432137) (lf 9002812830075578630164) (lf 14027432137) (lf 14027432137)) (lf 3326217)) (node (node (lf 1187857) (lf 954842292282884112) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 837768495059386420) (lf 3557072917) (lf 3557072917)) (node (lf 614427) (lf 8707664933691781955620) (lf 614427) (lf 614427)) (lf 3375433)) (node (node (lf 10671546503) (lf 918817891968090136) (lf 10671546503) (lf 10671546503)) (node (lf 4362592315) (lf 954873077803057216) (lf 4362592315) (lf 4362592315)) (lf 15906676933) (lf 878301992559493136))) (node (node (node (lf 4630585349) (lf 837769597188259894) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 774706003769131038) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 6567779557548658819084) (lf 59928820162629) (lf 59928820162629)) (lf 134706416615604)) (node (node (lf 11476787339) (lf 79169132396560) (lf 11476787339) (lf 11476787339)) (node (lf 3288686631) (lf 927833888658145320) (lf 3288686631) (lf 3288686631)) (node (lf 102762974726248130400632852) (lf 93469226172458) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3391773)) (node (node (lf 720655664502898824) (lf 6346391613663047041048) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3691405335) (lf 954862083492184116) (lf 3691405335) (lf 3691405335)) (node (lf 6510321741) (lf 8560090984400371990570) (lf 6510321741) (lf 6510321741)) (lf 3539285)) (node (node (lf 972861642219094152) (lf 837756396002066460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 954875277631717452) (lf 614467) (lf 614467)) (lf 1908841) (lf 83567380529176))) (node (node (node (lf 13221798021) (lf 102259078201402) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 819742001921966110) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 8781695091172493295628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056315)) (node (node (lf 81000834017453136196747268) (lf 6715389541134645952528) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449403407) (lf 7822239236948668891180) (lf 7449403407) (lf 7449403407)) (node (lf 974871) (lf 1098976176351641650) (lf 974871) (lf 974871)) (lf 3326245)) (node (node (lf 29139004497941) (lf 756688306724732952) (lf 29139004497941) (lf 29139004497941)) (node (lf 450585) (lf 7822320307239519846454) (lf 450585) (lf 450585)) (node (lf 1585320401457348688) (lf 9002893911361545863218) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3228003)) (node (node (lf 10478164980977407000588) (lf 94564442800156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 747687703667327012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819) (lf 98966985670684))) (node (node (node (lf 40133315338247) (lf 6442975267) (lf 40133315338247) (lf 40133315338247)) (node (lf 127554691580040) (lf 927828391100006430) (lf 127554691580040) (lf 127554691580040)) (node (lf 1712209) (lf 801728704534691860) (lf 1712209) (lf 1712209)) (lf 2023615)) (node (node (lf 5301739535) (lf 7527091316375616405520) (lf 5301739535) (lf 5301739535)) (node (lf 100617462112403) (lf 927836089560449068) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288969) (lf 765702099828031524) (lf 6510288969) (lf 6510288969)) (lf 3440955)) (node (node (lf 954862087250813060) (lf 810731504132325400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325107) (lf 102261024358458) (lf 12819325107) (lf 12819325107)) (lf 1597603) (lf 3375481)) (node (node (lf 10805821584) (lf 100062001020956) (lf 10805821584) (lf 10805821584)) (node (lf 57729259987013) (lf 1044923083607834632) (lf 57729259987013) (lf 57729259987013)) (lf 1958123) (lf 878301993499017246)))) (node (node (node (node (lf 1597573) (lf 94562496806956) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 116556554731548) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769480) (lf 9002947931467330224136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389566579)) (node (node (lf 110512261177481) (lf 13087244384) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964941) (lf 7527109343968265453608) (lf 59926403964941) (lf 59926403964941)) (node (lf 941365585509941392) (lf 765702107344224292) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293453)) (node (node (lf 26939175837705) (lf 756688302966538264) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170917) (lf 954862082686713908) (lf 12148170917) (lf 12148170917)) (node (lf 1810635) (lf 9003083054849314373668) (lf 1810635) (lf 1810635)) (lf 3391821)) (node (node (lf 1677910037) (lf 83571205734424) (lf 1677910037) (lf 1677910037)) (node (lf 4362592287) (lf 954875276826345536) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 918841536031588368))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 810734798640676894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 765688905688498188) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 974963)) (node (node (lf 7453250302387237781643) (lf 6641539514444890226704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228259879) (lf 92367299018792) (lf 4228259879) (lf 4228259879)) (node (lf 134704470204565) (lf 1044928582776586282) (lf 134704470204565) (lf 134704470204565)) (lf 3522845)) (node (node (lf 936836693155233928) (lf 711652308303462424) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 855784546461073558) (lf 7379535399074901999670) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369941) (lf 8560226092389193351210) (lf 8389369941) (lf 8389369941)) (lf 3359067)) (node (node (lf 2080612379) (lf 86869740339228) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 113258019946574) (lf 1613893) (lf 1613893)) (lf 7047028777) (lf 927848735823216664))) (node (node (node (lf 2617319431) (lf 927848738104918074) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 7822257243650597011486) (lf 7046766629) (lf 7046766629)) (node (lf 100948774286038799349235726) (lf 855771899660582926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8255332411)) (node (node (lf 95117487743109) (lf 774698309066784784) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 7600896322462261133356) (lf 3288670225) (lf 3288670225)) (node (lf 1777815) (lf 1062953976402378814) (lf 1777815) (lf 1777815)) (lf 3244331)) (node (node (lf 83418980840614172431630340) (lf 774702703086764056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532521) (lf 918834385984782390) (lf 532521) (lf 532521)) (node (lf 1892581) (lf 8781695112063214223410) (lf 1892581) (lf 1892581)) (lf 3178857)) (node (node (lf 10551960982613777399830) (lf 900818886352863260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 882796792000315430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224444023324234301610) (lf 102265520603164))) (node (node (node (lf 40134926016521) (lf 8322023459) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959775243) (lf 6715389554328785485864) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412361) (lf 1071944682177413140) (lf 53331750412361) (lf 53331750412361)) (lf 3187075)) (node (node (lf 87420906365067) (lf 819734305340571664) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816619585683) (lf 6863008549512073887796) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973286937) (lf 9002776810074652622884) (lf 5973286937) (lf 5973286937)) (lf 3375425)) (node (node (lf 1677910023) (lf 7527091320773662916632) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 900822188377571386) (lf 16845856947) (lf 16845856947)) (lf 7047258181) (lf 3506553)) (node (node (lf 352291) (lf 927843783054671900) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 7674584199774221926408) (lf 57729259970569) (lf 57729259970569)) (lf 1958095) (lf 107212987432990)))) (node (node (node (node (lf 1597575) (lf 94568939749420) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 6862945487022662680606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 765699906978791436) (lf 13893214411) (lf 13893214411)) (lf 8389566517)) (node (node (lf 7379454317793297612932) (lf 6862873421732043227152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 837761897989619752) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 882795697656070180) (lf 1745107) (lf 1745107)) (lf 3522833)) (node (node (lf 10035389090457605750796) (lf 837753097467166744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 900818889842688052) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056403) (lf 1071947978161651750) (lf 2056403) (lf 2056403)) (lf 3408207)) (node (node (lf 84122774184073) (lf 918817893310365720) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 113256140750912) (lf 4228309023) (lf 4228309023)) (lf 16577798375) (lf 107212048400400))) (node (node (node (lf 10000343173) (lf 954863182198366262) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 810734800788160542) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 855760899175481356) (lf 112713566560397) (lf 112713566560397)) (lf 16577880247)) (node (node (lf 24740957921293) (lf 7822131135164449013776) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600049) (lf 7527082324569524437036) (lf 7449600049) (lf 7449600049)) (node (lf 9002984002601856041108) (lf 104464342564912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3473695)) (node (node (lf 10403094675) (lf 711652310450946072) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 837769594571014198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369885) (lf 1098976173398310960) (lf 8389369885) (lf 8389369885)) (lf 3375457)) (node (node (lf 10671579275) (lf 92363272028188) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 90170691575844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638012073) (lf 89620398997528))) (node (node (node (lf 13355786375) (lf 102261024383034) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 927828389891932190) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 747675606690611214) (lf 114912858300559) (lf 114912858300559)) (lf 2056379)) (node (node (lf 918813498284261508) (lf 7379508356586416799760) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132547092496) (lf 900814488306450476) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1630359) (lf 1098992669026058320) (lf 1630359) (lf 1630359)) (lf 3244337)) (node (node (lf 117110136283283) (lf 774702705234247704) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 927841587118587958) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 9003056057440805912656) (lf 1925351) (lf 1925351)) (lf 3195245)) (node (node (lf 105014166282383) (lf 98962489376796) (lf 105014166282383) (lf 105014166282383)) (node (lf 6912794631) (lf 7674476113383164837896) (lf 6912794631) (lf 6912794631)) (lf 110016824868412175078228012) (lf 109964249595932))) (node (node (node (lf 79791760605869320014209030) (lf 918844288233209928) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498123) (lf 810740296198815784) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388905489) (lf 9002749779680795328532) (lf 44535388905489) (lf 44535388905489)) (lf 3285391)) (node (node (lf 113810124972175) (lf 837748701971038224) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061900174174208146) (lf 7600878312461798129716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564270233) (lf 1044925280483147812) (lf 14564270233) (lf 14564270233)) (lf 3506497)) (node (node (lf 3691241495) (lf 819738703387082776) (lf 3691241495) (lf 3691241495)) (node (lf 9224227823600260169882) (lf 7822347331036307374138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315693605) (lf 3391869)) (node (node (lf 1400995) (lf 109955995140124) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 8560036922513145774088) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1958097) (lf 89620801880094)))) (node (node (node (node (lf 7158066364012550996100) (lf 98966985769012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691307015) (lf 6641602572536254922782) (lf 3691307015) (lf 3691307015)) (node (lf 13893197963) (lf 1062937482385784844) (lf 13893197963) (lf 13893197963)) (lf 112434676543674628493180980)) (node (node (lf 9597722763) (lf 711647907975233552) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 954855485616947240) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 765703206855852070) (lf 1744981) (lf 1744981)) (lf 3326229)) (node (node (lf 88520417992845) (lf 954846689523630104) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322458773) (lf 918833288352202804) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056347) (lf 8560226090190170095654) (lf 2056347) (lf 2056347)) (lf 3375445)) (node (node (lf 119307817394313) (lf 954846692208443416) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 8322285632) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 878301993096364056))) (node (node (node (lf 11074117765) (lf 107214598307894) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 7527091324072197799966) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 8560090967907697573900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974953)) (node (node (lf 42334217805837) (lf 6862945479326081286160) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210703) (lf 819749694476828716) (lf 4228210703) (lf 4228210703)) (node (lf 679959) (lf 129753110380592) (lf 679959) (lf 679959)) (lf 3195173)) (node (node (lf 1220629) (lf 6715371531134182948888) (lf 1220629) (lf 1220629)) (node (lf 4362526761) (lf 954863182198341686) (lf 4362526761) (lf 4362526761)) (node (lf 778319) (lf 1099005860212703280) (lf 778319) (lf 778319)) (lf 3490145)) (node (node (lf 1279038238836817932) (lf 810742494416699420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 116011228725310) (lf 125908377215173) (lf 125908377215173)) (lf 7315742795) (lf 83571205759000))) (node (node (node (lf 11208417415) (lf 112163272884288) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 900806793335734302) (lf 128104447385737) (lf 128104447385737)) (node (lf 936862535504150670) (lf 9002947934765865107470) (lf 936862535504150670) (lf 936862535504150670)) (lf 1711436586065756252)) (node (node (lf 1171471) (lf 810727106085814288) (lf 1171471) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 94564442964012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288981) (lf 747687701318516772) (lf 6510288981) (lf 6510288981)) (lf 3326259)) (node (node (lf 117110136283269) (lf 810731500105793560) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 900822184887844922) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925315) (lf 3285391)) (node (node (lf 855771900802154638) (lf 900819985864507420) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893165191) (lf 765699906710355976) (lf 13893165191) (lf 13893165191)) (lf 15906676909) (lf 13087014940))) (node (node (node (lf 92919001325703) (lf 927853686511222860) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633913990596238000266) (lf 6863008542915004121128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858316945) (lf 801722100888240148) (lf 114912858316945) (lf 114912858316945)) (lf 3350935)) (node (node (lf 927820697673220230) (lf 927820693310537744) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557187605) (lf 837768491032854580) (lf 3557187605) (lf 3557187605)) (node (lf 761883) (lf 7010564478907416199204) (lf 761883) (lf 761883)) (lf 3195205)) (node (node (lf 10268893319) (lf 7822257240352062128152) (lf 10268893319) (lf 10268893319)) (node (lf 1523892) (lf 954865383906115642) (lf 1523892) (lf 1523892)) (lf 16443580645) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 6442975260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 7674647250169005228040) (lf 110514274869385) (lf 110514274869385)) (lf 130857723298000) (lf 878304193193394216))))))
set_option maxRecDepth 524288 in
private def p23661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6c60780a303e62ecc06384a104f1031e21180a3018e07cc5d9867305c609e660281ab887610dc0d585cb0a420dc413c4151850605445eb8373807e07cc10d831b079e303a171c3a50af212841dc4151850608545ed8bfb03e60a1c5fc85c302a2303c18d86cd04f908560f980430632086a0a8c28317f60a1c5fc81f30b8635cc0638bb302a2086c1878bff042a30142f182e3087210d429042e38b8607cc1b9827a842b0a0c1d285ba82a32fec1438bf90506031c0f9800b008e36e413f8c0517fe0d5c1d28579094207c4300813505c61b6c33786990dfa054405f83b88423031c5fd81f304220a0c6d38c05074a15ac10b8215004200fc0218bd717b60a1c14a8bf9181636e42e1831b17fe303c2ddc5e30af2128433b456b84220a0c6d38c05074a031c5fd856b0b1216346058c0f052a0a245eb8bf9007e16ec0518319061e2f6c5ff80db094200c433bc4230ce60ee22b0c7710db5112634e876285ef0bdc5fa43cf8c8217e4604437b87520f3a1acc06109b508461ac8c0f03e6084401f829f089108462b0830f17fe0c645ed8359181e031c5eb802906f6369c60283a50af2128433983b9084608442168c0b0b12170c2f14673826a18040f886fd0e0619bc33b86db0d360b841a3814e8ac3031c3478c050ac2162460585bb17ae110c216837b156d16ee0f9803f053e084a2b0c1f3042a0dee14c821086b307cc2c6821106360a6410a432d80b608ba195c7730da90bde5fd81f305660ac4179cc0d17b2029c6bb421197f22fec5f882ab0422016c5ec421197f22fec0f98bf1055a08bc2d08c0c818f0cac19682830422303c15080c684230bec19581f3042208640218bdb001a0cb417b856106ae0c145ff82f305323712108c32d0eb60cb4141832b0b121d54605858d181e16ec108856b0a9e0bec3478c05074a07cc016842d0baa1d64339870107722fc424f84a1045e2f6c0098164865b0cac17d8bfb03e608541098589007e302c6b8867a86570bec19582f70ac20d5c1bd432b865637045ff432b8602303c17f8bdb05ee0a642b08bf906b2300c10382fb17f607cc5d98bf104ba0aac1568bd9181a016c2d0823106560cb46cc862a8cff19fc3ae46c98ee21b2217bc1ef17f20a640f88bff03de0bdc5fc4755853219ea2b0c2fb17f607cc2b08755050608541098589007e302c6b8c29517ad1d5617d856103e61d542c482a104291d562b080c7181e19ec14c8bf90b76302c2b982fb0d1e30143aa875b853e2f5a3aac09b085a3684139468f83e6011c2c782188baf15cc1d2802d085a0ee430e85d68cf7031c60782fb03e6084c021830b17b516ee60582fb03e616ec2e08bf9053235c410940c798160bec0f9858d042a0864010803f008e010c5eb8c0517b6031c2e08754818f302c2ba842d074a17543ac875b0ce619ec380868f07720534063809b0eab0a645fc46cb8ce61b2a3a6c54d0cfe1d32366c28317f607cc00580a304362f5c2c48295181515862b08bff0d9a0a0c17d81f305fe0c045ed8da9181d1b362b08bff05f607cc6e38bf917e2097460482ff06022f6c60780430b1a086c14f82a117ae302c04d856d0b8209cc366866f0eaa1754211842d0b8e30126e3c2fb03e60bfc1808bdb181e0a646d4c0430b1a086a6ccc4ab095e136c205859f8756017422d859f07c1158617d8bfb03e636a45ed8043027237042b0821b0aa635846e2827d1b32029c60182b517b137066e3829917f237045fd4dc597f237145fd4dc785322fe46d48bdb02720bec5fd81f305e637165f882a90652300a6e1c18b066d36a66d48bf905320bde17d81f31b8615442a9836d05ee006413f4dc385f607cc10d800b001a0db417b855d04fd36e601f8bd700162fec0f9829518160db46dc4da99b52081c17d830b181e181c3134da98616303c17d8bfb03e6163410d800d1b5237061b38dbf8552300a16fc13505bd36f61d480470b1e0f2a6ddc3a9008e163c1e6437586ea35da6dcc5c304fd36de0a7869d8cf61a726dac7710d99112610b8583089100160f88243064a00126d9c539087d1046051827c800b104400282e08893190460444438892143c2214db18eb636be39a868e9b5b1d943804dab8eaa17526d4c60705ed369e0f980470b1e085a6d2c7590d831d9436046898d121bf4063814d07711d1e33987470a99368e2e4827c9b43175436687710ea91a4634881038f021ac2080c1010022040a6cfc34506a625aa6cec57f0c49366e054852097e32fd45fd82a717f1100e120823517e10ff620183fd09b536660fc837505ee157413d460989b6148430486550ad1365e32d86590ad136566b781e11b2706dc00f44118b2a0892205c4110996102a2e3c3a9095e162c1e745c58b8e17142904d9189ee069a6c7c4f70351363639c8d8b8ef21c82057c1b7015d362629581c10a86361e3538d858ef21ce26c1c415085d360620f84649aff16dc2074d7d82ba069a6bdc3d908c535e620b843e9aef172414046a18d621e043504d7583620d7a0d5cd7304fe0dcc29041a18356133c0d04d7386e202ac13f4d71801609f26b7c183036a07826b4c541035e35a26b6c1b903b535ae048840c9ad30e346b24d678a7a137c29285449acb05dc0e74d638a4e11e421740a58142029429045618ac21544021821a9ac304e417a4d5f83d607fa6aec03d01ad) (ReplayFast.packedGroup 6 0xf221e5c3a907950f861d583e0850307dc140427f83ee09fa13ec1f704f92ffe0a88bfe85eb07e417a4d6183f235826f3c3991bcd1b3631a86cc9c770734283844e89070f64241840e9b07119c24384811b062b6271cc5970b7138de1ec84da9c6b1b943594e33834a06a40aa8dc09c630e640c483329c5f0ebc716c5d1088519be30e866e9c5714dc3b14e258c3a3892389c77d0e821c4a337c4930a6e19ba714c7250ef919be32f814d0cdd1a7629e869c9c4f03bc079801e9bf737ec4a783531275375e27885371bad1ac63c086b11ac9389629b87349c4705f460745458a7a15126fdc93b1bf60e02710ca251c3f06bc6b24d839b062b6a70ec64d0b851a9e3bc86a703911dde3bc87770cbd386e3b486449c3305746ee4e178a8205b40e74e158a6205243b14e0788de381a709c3870745384609f8bee9c1f04fc0d2470b8eda1c2a357c6fb0d5d306e60d88ca97eb0f642418bf49c1b034400f44a589261292705c0b915b1254e07689529c1310f43784e0787a60fe22e3c5310b8d1cd60a685c6860b0c140e14679800e1cd433c4e058a5606bc602c5411809368e0fb8da28af315042bc4e03883614822bcc62d098e15e41994e01816204aa60dcad901b202e423c8c1a9ae7119c239847915b635cc56c4dff8e7237f63bc86a7038937ee1a58345156a37e66e88abe9bef02c40e04d658a8235926fac3d918051c963a087248d2f1bec34b47158f021c526f9c50909fa070a6f8c49309c6053430d8531094d12c624b84b09bdf02e42368116845b125c1164ded8b5e13b403783d308e20fe268bc3bd0885315e6888c570586345a6bdc4811af512d624b84b48af7150416880e30af60e8a6f5c67b0de1375e24981491bad37a631086230ad1055e0af8157003d379e0c48de5837207826f1c6170b8530260d88c0894e3135c26a833294df105c290493b94de29c41c0838307360b94537835107fa24ea198c14d0a62186c2e3432f865e13641984de18d5a1d043be4ddf8c9a185c32f4c0b981619126eec1811bb713d40d24dd98926375e30a84a69bab14dc27886150e41374e08583a29ba30b941cd83fc9b9f04fc0e14dcd89ea2fc26e5c0b903892f5e06f8bd69b930e6c35f4dc7811a363a6e2cd8b0ed13706041807b003d170e29e84e90a52170a372c7790dc936fe24983b1094536e61e987298f021ca42644da98c6a18e42b446f98df61be238dc7610e35366628381c494df29bc1a18a709b0b06bc2a084e90a56151439b87810d6235961cb8d649ae717bc1ec8d71882e11726b6c4e90a561512607c39d1ad912d60ae84b4981b126c2904463890a118a605c4c307f130260a381c28dc31b842a6875f0e911cfe273847b0a851a76295869c8e471bbc37b87810e821ac439f8723039d301634e816d0e86073c35dc6fb0d751a8e3b686a2980717bc22e46d58a7a06cc2a187370f0205b41ca86d48db71b6c3584bfb8caa194c2b446cd8936194c30546b98d721b341d14bf98cae0e743354bf581ee117a5f8c4970a7212d25f7c497096912c61dd84b08af71bdc2bd81d097b702c40e24bd78162049a5d9c49709612ade3a0873e8ec706c40e1475d835e05b417c81ce8eb70b441d147558a82038c0e94723897a1512390c1490b8f124c2e347098c9a197a380c5e70bd615a236dc7810e6d1b5635881ce836f06dc07781d88d9b1d0437b46bf85ca0cca2e5c14d0b951af61cc81891ad91a7627585448cf71de43bb46778a820e240d981ce8cdf1dec2f184a68cdb1c843bc87088bc71db439145cb8a62172624984df094e36346b345c7894e1c8c3b686a90385170e32f85450b7736143bb45a5830206922d1c2e507051626284865e8af71d0435c4579870a073a2b5cd87038510f63bc86a688731cfc3a0876e87fb06041b8c63b06650be60e182f78d621e0435242f3836e076a0ffc03303fd08b629c83bb096507f62d285a309b5028e2b086bc805f16041fe85b88043028c5f781eb03f607f40108033005e00ac2bb857b180a2f6c5eb8c0b181e10f42e3415185ee10e40fc80a305e6300c19482f906e215ac1408bd917f20b0c60685a102a208b22b5c05b01ba09a411542f397f60bcc1548bf886570cac35f42f388722fec0fc82b7056a0bca21cc0a317f607e41b38c03055e0adc15a8bf5181a2f642d0832d02a317d413440dd8b36054206cc0d90016037221bc58b0c4d10d6053827c88230e9421683b8879f04e401e816086eb0f6c00f4373874a12841db42f983f2155c2ae823100260be21b8c1f900220064118855905f10bde5fd81f917ea0ac45f882b3055e2f646068c03014e0dd213dc0990216030213cc4f309b508762ed8568842301142e340a381462fe45fd8dbf01462fe45fd82ad0cd230320d5c1bd0376007a0a8c05b0461031e336800681472fec05183a118060da417b8bfb01460e846018369053208440f9825d035609ea051c299018e2fec0a880a3014e2f5c0958bd90216232a0a8c15117ea084412e829903e609f40d5c5c30b9217fa0a8c211043a099c2fa8bfb05663032063cbfb03e60a0c06385510b12302c14a828917ae10445fc40c785062fec10a8bdb018e0084014803117ae30141b98c0b05122fe40f98bb3014606ac06d40c7850608545ed8bfb03e60544605829505122f5c5fc803f0146086c06d830f17fe)) (q (ReplayFast.packedGroup 6 0x306c06c80b90902360c60e8adb0ade17dc61085930b621d4437f83b701ce01a408a4e3b929e271456f877117fe2b743bc84f3045a04fc0c74a25944a38ce0b681af1af938461cf81da97ff27144a7814915be13ac5708bff1ae70084465847b1ae62b5a6fac70b07e937a60c4863b073e0cca277c4ef0c1a12e41d7864107f5368e31d839f0cd535f607181cc99ab1c6c35b4ca3807600d42214c6b8c6e0ba430547338b2616f42b685b10baa1ccc3a843e787ce191233ec493081e102c1e883af0cfa362c2514bf58ab21892336c66d094505ae0c2816a97cb029c6d147578d6a1c643ab4779804207a23aec60d1c211b2e1d887608d43106c220448387a6113a0cac4190a41036e04785b7026204bc2058041013e036a0a3c18b0eb9008601084671bf62b7c0a38ad908ea11ac56b8adb011e16dc241840b09e60654098804106f6161c2f785fe832b008456f814715b211d456b84671bf6023c2db840b08d62b6c0f28bf501ee107c095804101b5051e56f802108ce253c3bc8ad708de2b6c36589c50d420194295841709d6203440881950a8a04fc0a481470e6e2b7455a810317ca117c23084cb07ba17a46f48bf097cb037c07b8a2517af05b40d781cc8d4314ac275812f01be03dc512816d0d411b2e0108adf0ef22b5c2378adb082e119c0f280f70d951de66fd8adf0042119c4a7808f0b6e102c1d783bb15ba14942758d670e72362c6fa84a48ec3149430a8d670e93363425146d78a561a862a281af0e6e040c0e6419589d61b2c06f80f7144a05b40d781950d420732365c5ef08c11a8e252862b9b161ce42a2417181be11420a8c4a51b16028e39c8542804305444a78adf09d61de439b873b0e2a1a8c0108171032a0194051417182d213140b8816d157e28941cf863b03be076c06f80f70a3e2b6c112c1450cd5028e010894f15be1de439c843d0e6e040c2758151068e2afc4e2852b044a289435e80a2844b06bc3a4819197ae07320c7c94f068e2afc39c843d1c562b3435e8d7d144900864a7818f129e05440108a25068e0e0435e8abe8043253c56f80210ef21cdc38a81030ec1057e6f9865e828b179422940ef8ef6197a010c14500422b744a78adf09d605446fd8c6b068e0d3455f8ab5138a1dc439b873b02061a8c0778a2502da18ac032819481df057c406881101dd05164a78adf09d614f40a88dfb0326063c5f2808f15ae0d1c1a689c50ee2051439b81910dae041c11982d7197506465e082330d821b2c0fd8c9904be096c66a8ca30c7e08941ea872882d70b9c09e4021929e0d341a38e3315be14942758dfb0a861ce439d8d8b0e161a8c0c88195098a05ac010462b835e1d240e680b101be04a2314c62b0aa618a2719c94f1beb05244e2432b9abe0cac16b4dc38a0e113a5ffc5250c2a150c6c684a68e5b060c09e4151929e0d1c55f8151024607946f383808c7b0e140f043e98cf21cb2051c7631599008611984a70c2219041fc8ad7011e2ffc01080a305c1055e2c083ca81df06241cf863b1b12365407781568323253c4e28adf0ee21ce46c587370a5614f403284f11bf6124c0a484a5094e0ebc0c8863d0e520fa456b85b708150dc629b870882a3253c1a38abf06e237ec406881103ca06241cf863b1b120ccc0a88d9f824202146ca4d89844e370a6b6cd6d0c8935f60d785370ad50dc64a7834d156a0d1c55f819315c2271456f81e50ee2062439c843d1c562b341cc82e506e11d86246848515ae1d8456d4d6d89860fca3c0c1030e6e15223bcc4f10a911dce20a844c8ee314ac71f476d97661dae02283ca8ecb1d94061420b882e117a104c20b04120dea3b2c6710d151d861e980ed0ead101e1ec84068ebf062c02b84da8ebb061400f4689874a1a223abc53f1c751d4e27a8e328e6b14c439a474b8a821d72390c5310e411c8e29e87228ce70c0433947498a7a362236ac4eb0da9172629285c88e8b12046fa473f8a7a1cfa0ffc57d03fd1d0629e8d6c882315d42084403869e367a11fc23f08050b7e0f882de8df713d46be41d18a8207422a4c53d0a910b860f882e084e707bc13943b5874a0ed21dbc3a5076d0ee61d283b8840307ac100444f8a7e113a253c493094d128e24984a28a8f14f42a341d58a8207520e6c5410399074e2a081d288ab14fc22a44538a7e114a226c53f0899114629f845083f707ac0fd46eb8df61baa285c7410a1501463a080508d5b1d04356470d8e821c32338c7650ce11a163b286848dff1dcc37f47338ee61d5a388c7610e211a563b0869489931db426447318eda1daa340c7790d011c3e3bc870e8e571e0439546e38f021b8a376c6ed0ea51c1637687048d371d7c34d472f8ee21cba063c771018d15363a4854c8e5f1d142a6472d8e961532285c7330a151cae397850a8d031cc428544c98e5a132233ec72b099101463408050800f19f400346758cea001a338c671000d08962ca81ed83da0892721c57f0c4d39060bb81cf8a82073a71fc4eb0a8714f42a144b189e614e42584e3d82fa076a171c03105c503760fa80dc886b07dc21a432d83ea0cb26bbc1f71aed086e0f9821a843307cc10c43c787520f1a1e6c3a90799182e24d860a827b127409e421783e6085a109c1f3042508c60fa8230845f07d4117422b83ea08aa25cc497097112ce24b84b2896f125c25b43c98752) (q (ReplayFast.packedGroup 6 0x160c12f8039042d3a8e04581e49d430ca4190416b82a605aa115c05b04553a7e02a822e9d3b01541154e9b8b3608ba084c109009a01ca74cc22f002e15a274bc0ed03a107b602781ec9cb3014c08244af895e396274ac0a71aed07060d7852b038137e626f8df89d2716841964781872a06cc3c04da58aee3a446d285d49d2300ac6af43cb9b7a0f2c01d82688f030394239878103a13a3e1e9846f089d17b618382ff19e10f762f683dd08b93a3629c841708fa17741e0843e815f03e40574405880a160401d83cc9d17139c23785429a270ae41638d129cf7139c73d4dfd89ce15225f9c4850bfd2fae02d8e8284a312ec26285430db6073a122c4f50106056c0d142418076160420283ca847708ec125824104ae2fa211dc24504a208ec5f94245848a2faa694c827105236a2643c6970e85046e05c811a98eb37f435940a3887a028a122c24519bd30267238c08988314ac0d78dab0d631ac43524c31986231d4146828b188131d6683828f184d30c66948ce9052e30c206ac0a500820352198c3311a160c2c63a433186120c1c64341c989c60cc20dfc1bf09fe0722744c4511d0f13ec2a14e858a4e150a741c2310c7216843354e81810a099401f81309cff0eec71a4e7d8a52149c58f4e7b8a52150a280c6b70e361ad42a080e507a61324280844e9cf31614313410d821a113a713c6270b1612ca6bfc48d1afd364e00480d6994b35bc65281e11b2a14741ef845e994b135c0c3845f083e007a116c4f304590ac61588ca4808300f402084b28307060c713818303be07740c38d929cef021403e801e9ceb027c07f4e7389d61512738c08f025d39be0d78e491acd39b60dc81dc9cbb133c26b840c881712242054e35811e39720dace3506bd060e0da818303b5187630e85c88c5714943154e6b891a04c2396c1b50e5939a601a80d69ccf11ac6dcc41508a114fe29f8db89ccb185c70e4e638bc61dec3844e618bde03fa72fc5d30cc139762db848d08152c9e30b8615164d396e2c6821a8b3313a42cc4e59808a0dea2ccc4e309e226722cbc5990b2e136a252c3b10949395e13a85689cab06c429b81c49b1f14ac3a08d871b55363604881811b1d35c62f78d708eab05dc3aa41679b1a37c20b1c167001a058a729c59b0461394630a865e9c9f122c0954e4d86e219ec3594e4b807e0352724c6b10e6d391e6c3869c9c8b11f42304e41875a148221cc4391acd37ee0b483329bf314942a14df381c604623aac3970ea937162e680ad04f936660d98ae1872a074256fc03f043501b6072806d08a12b6e07281cc95b306cc1ca8e1695af1c143634acd835e073a55fc3e109b527162518dc50c89232e326872a8dd71a94081871509df13bc0e6459d81c607421d9c4a107f50e4e2ac8626822b0d7c375877e8043045401083b309ea2b7c570852911962b5c27389c50a8a1cdc39c8103087a0e4c2ce81a4956b36ac6c38544919737ec08a8021076602440d08d8f02ba060455a833d157d204655b8544901b18143134779813e035208ac3b315be008457085290ef22b5c27385450e6e1ce4081843d138a0e4c08a859d827e057455a8df31bc50e4e1c98020885f195c335411595c237ec3bc8ad715be139c29485450e7627143a186970e161ce433d870f087a00841d984f5034e0194045808700fe232c0f3847b085e0dc456681b9101a037c08a80b915b214e42ce83c10965203640688111bf1167656f84e700420ecc27a8497101a204429c84b3075e0fd41e883d309b62b6c23e841708ba14842ce8d96885f008427a860d17e212dc56c83af0172366421747799bf62b7c2948021076613d42db809109d2151439c843d138a1de437d8ab51bc637cc71fc13f034d38ee0db875282bf10f433d815e9adb14e45f884b30c1a0ebc6b64e218a0a10c2705c7310e1635b26d5c1af038535e626c81a4984314742224add8b160f323b9c3d30ee5203e045826882a3149426f847507620542315c62b094d161e1e685870889202e073844e8d4711f46bc43b395be1a8c56b8add1ace1cec39887390cf6362c29284df101e202c57086150d961d841d989c51be20dc455a8acd184219142d48daa9bf30e746ca4dab8b86198c324864b1b071cbc6d545bf8b7e1caa605c06f0b5e302a6b9c0df0415308601086331bf1307636d85429837022c0d0460b85e2182a5ffc4cb09ae069a353c16903991a8e56f8add0a4a137c4e28dfb0b6e1a9c5ff813f0d462b6460d8467091a150c46580d90e7202e460e8d8b0c82129a60dc9c501b6306a5ffc021144b02440d046a7938a37ec2db802101222b7c56e852509be1de4512813f0d462b645ff88cb017211e42a186a70e712ffe2db848d081609a4022858f06f51a8e2db80210122149426f848708160ebc3514a258042253e0488d908ef313dc26b817d081e12340f3473d8e361cf2277c4c5089d0ede2358772872706040be8e21157d063e1c981b31c8101b628381cc80d301541314021929e2b7c4e2877915c235cc3b8818f129e2b8456f89c50042232c6b987710e7601a456b806d068e2afc3858739087a1cdc0818bff15ba14ac09f83b7159a38740d884ef038a14e470543b7929e008446589c50ef21af4512406995be2b844a789c50042232c6b987710e861a5c39c870f17fe14ac3bc8dfb04660f8c2db8e3b15b2) (ReplayFast.packedGroup 6 0x122c53cc5e101a61114098812d0836105c03e810492c32c7458084e91cfa31d40d983890c9a235e39b872302061b8c7a146439e820742254c64d1bd6197a02bc349071e015c46b861506860d443218f3715f612a44ad48d78aca0d3c1a183511e6e29cc57d895b09c614bc6b387390e86362c34b84a7027e068460d806501222344579875f88f60b446f9456586860d4457d895b09d212a62948c7509ea1cdc39c8103087a272c1e3c1af039e070c0b48e0e80af0e3c1cd863b085e17d466680570c521904669405787360e3c31d842f0bea33342f88cb70bd617bc78c88d906923d5c32b82cd05a219046668ccb19a6015c1c183c7077608b4221813f01a623746c788a0878f29e446b896109ea3ae202bc3c70a722efc1f683f119922f8c254858b07861d7c02b862709b615940a381ab1c053d5e58e84e918ea1cdc08187151eae0d0c57a4f57873618ec21785e50bde2c6407681d103a6141c76e4df59bea1cea7aac34313d13d461a18b5c901b18a428d8511101a0f047a84f538a36144425883bb101a3d462c2843e9da714dc0e14c758a52151246cc8d906fd2766299872b13a710943304437896610dc5f748d9869223644e983431395274e1cd863b085e17bc2fb838f1996275c23589d291b30d244ec8533039606bc1a18c7509d2151439b873902061c5421e81c5016202e47698f5111a20e6c31d842f0bde040446c838f01da313a7a8c48d1ea204b40f880df12b605b40e64ed39ea63b4c79d88d09ea73d445798f5315ee12147a74f5381da2fda7a8cf191e9f04b406f8f4d871e074263ac1af15f60e6c31d842f0bde17c42fb8b23071e03b46658ccf03a210ac63a4f319bc20712375c0e5082a1bac0e249d99e7e13a429385450e6e040c1a48f311ad227627a5c59f09b53d260d7857a9e8f06cc7a2c3890c9a3d0e0e883a31e830aac1b04f3f86922caa79ec38f039d3cc67988afc9e770e6c78c838f19951cd6271861b0e693ce61a18afa8e6b06bc39a4f3786860d2457c4f3586860d241a8895a99b33c6466c4f3386860d444bb4f318c760e6c78c842f0bde0e3c592846b1995336630a876119ae109c66c863b07363cbe2f8842e9e5b0d3c1a48a7c9e5717bc1ff4f29869e0d0c5424f2787120e345774f1f87623c7a792cb39068a2a62791c8d51e430cf44714f1f89c614b42514f1d840609a21edc17f07b53c6e1a78343150d3c662fb83ff8c760e6c2174279830218ec13c83ff1b213c5e0c081a69e2b03b42274f1387ee01940d04f118302253a787c5331cbd3c36276852d0762128c32083f2938b138c4e24f0b9b2e1482784c4c70ced3c1e389843286eb0eac1ba4f05869a3c0e1a38af09e03040c56c4eff8d22045a778c2031de103d607a801e9d8f0ae47634efd85a232da07ac147044e01f407a83df00c5103e047840e9db717bc76d4efb8aca189a77cc98d0712260277bc38f072a2d9a77ac5510bbe0a0415243938a9e0e4a735cb1106a2259208ac1150e110f1e2aa85630c4d037613080dd04d10d9623285f708bd07c60468e6a80770f241e38dbd0076160413441ef83de07c41b24ef3813e03f2056c0ad05010f6e1ed82789de301f4113826082af10040ab4eef89c63762776c4cd099e0cca76ac4cf099a0cd47578ed48abb15442ae86269dd70394227409380a6024a774c5510aba1892773c2631d9a09a2772c16d15b53b8e303858c919715044654ba189c613b45d04ee19d5e3702742c46b1d093b7e6c58dd89dbb131422a4edb890a118276cc1030ea93b5e1ec82789dab089c00f406980d209a2769c47508f2235a768c6150c2e2be2034c0690129096612a825902311d2623a83b10e92150a2c6c58d0c4d3b3e2e9865c9d9b01541184ecb8b5e0fea764c26d06c13b1e28481d092c30d241a889609d8b06cc2bd4deb9bd60e8a710ccd5089d13f627e8e209d8716cc2da8bfa9d833b0430b8615161d3b06589861b17393afe10182609d7b0eac24c84da819f032c067801e841308241344d3d8bfa17ec69e42eb85d604f60bd813c9af313346bc4eaf83f207d419a4249811a09247574ebb8fb61f7400f47cb8f9a1f2c00f466d89da14cc1d8861500f319b41f9407782ba306a000c077000201e2465c1b311953ae60c0808b03511f9e3f287e7003d3a6631d863505e939c62468e709c2307d474c4da5852e3692694c63b1a51372e29a8dca8d97139c365457b871e15ea3b0c4df0ec136ae2958daa815f107c05741ff831238420f5c1eb03fd104601684109d6f0b641b1826b061e0a9275ac4e30cdd31de0a68c769d671ae40e84279892e09e2226c46f07a611326e4c63b1b910f8626b84cf0b6e17dc207405780ae0ffc1f0466f9c4a14243374eb18372076263bc52509be2ad25fbc4151d1d09262ad8555047616e211fc33105fa31da11dc48d1d5508e611d8239047e338c1248bf69d5f0ea41d584f708193ab626381ce9ad713dc1d483ab0b6e35aa43fc4990756120631d848090f321fc235847510f121fe43f846f10ed3aae1d483ab011a13dc2044df9890a0eb41d58c02847308ec5fe8cf704723452390c5251bfe37e2240c18109b5101e0c4833681e303c420f845e86bb1204203435b86ba14241ad466389ca1c8232ec65d09fa198a754c5470db60742753c4771711085e2c1803f042d385e0d98e169d4b)))) (q (q (ReplayFast.packedGroup 6 0xb4423d81d10d2204623decdd113e91e263c487410e861be439d870b0e72362c21e8737020614ac0d780b500ae0d443de89831b9205a479e47bd816a0d443df87bd069e25240d7805705f60e2433b876303a20e8c0e284c502e605d406f80b10052042c04c889d018e04b4093869908ce023c0a789931e1a122c4cc48a59dfe07423c4c0b50b8f0d4449143a58a5e04ce30a8708816b0e9409980b500ae1e240d78343114a04fc0ae8b5909c618542e348a58f120d0c1d28133016a0d3c0d08a870116229246ec48b088522967a488ec8f130e9409983c78686279a1d2c0b500ae38640998dd1078e14dc1d2813f11ba1aa45df85e31dde2df21d2c1af1ba20d3c1d286151dee1e2460d8b011e9223da3c4cef7035e2c0454a43c7816a015c6e88e1902660f1c09f8a0d13e614bc30a8e631ddd0f1e02b80b51ba204cc1a789bb183627cc76288aa874b374470c8b7d1556306c7628906826702d4099834309d231d43a186f90e7219ec21e8737020614a41d281af1b1e071409f8029078e1e2430a87610cbe19743258575085a0e3c7a481d10746026416480c31b6217523c4cf2918362caa1e3c4f5071e0f1a16fc2df0ebf04d459443a580ae0d0c2748c750e72362c29483a5027e057477789e4874b13a463a87430d2e0d3c0d080651366289460d89df0ebe228a099c0b500ae374405a88a500ae363c09f85a509ee14a40d784e918ea1ce421e81c5005204cc70c87430df21cec398867b0e6e040c1a7891b0c2a050c3b0865f0cba0e941d7842d0c9619242ba891d18360e3c59281cf03a21e2447984c702ea03a432289218b520fa248ec4e918ea1ce433d865d0ba214a40d7843d038a02c45478f490886122c45f491b95263d2460d88f4914b02d402b81331c3213a463a87430d2e1ce46c58529069e27c44da8eef1b1a04fc4f681a1183601943af88a48f570b4408c40b5816a0d0c3d588d386a225d23d5c7ab0a6e0d0c0d780b500ae13a463a81330e6e1ce4081843d038a234c4b4891b06f2252a48dc0b1035e02fc05b896f112a122c7a748d3871e38123dcc35112411eae1a880b50686245205ac35101691a0629b843d0cf60714330842508562f0434041fb878212e205ac8d3016a2f8a099c4e918ea1d0c37c87370dc6040c7a340b5835e14dc05a84e30c2a07ec63a87611c3a1ce41d78133087a19ec0e2865d016217447a484430916225a0fdc615035e260477c8b00816b06bc02b80b509d231d439b874302061b8c37c81fb1e8a14dc0d784e918ea1ce421e81c501621cdc081838f1e92074444b868d81be122c09641fb89d231d439b81030e720bec09983890c9a1eaa099c537035e13a463a8739087a07140588737020625ec05c8897071e074406f80ed025a12144be40b58a6e06bc02b82fb0a82260477c864d177e071446e80290266053c34d86c30d1a02d41a78381128e108c05882fb050617840fd8203176e324415282d104d6030c1b0809d0f6b142c37440b585f62efc46e8537035e0714014864d0266053c34d86c30d321ed43dc8541132e02fc05a8957069e251c10180c702ea07ec33b8bb70d6619ec4e98680826704cc09a8a78922338bc32e48d380ae072c78c8657073618ec33585ef0be2254c4a88921123a0e3c3b080ed199632dc1d78c4f08d60b24080891b11a624424a8c52f09c606bc6648c750ec21ce41d7843d038a02c4221895092a7015c0e589531242247c48e838f01da332c65b8c4f08d60b24080891b0aca24424a9c1af199213a463a873702060e3c65b81d105920de44a94ccd882611324a8c38f199632dc66782c908560de44a84cc9871e32dc164837912ad2f8e49084e918ea1cdc3a181030dc61be47a3891693b31cdc39c867b13b12efe21e86f10d4a1b8c08181af1e892cae7a488ea965336dc36e4b2785a60e8a592c1af0a6e07146e981d08f5719ec21e8541035e14dc0e288dd039e07443308099005212fc0b981750d02053c1d384250d321eac0634b1f8e3e040c2bc4b1d887a19ec0e2865d016238b258bc0b703892c1e2f283fe8083010406b4b018c9a0dc43ba877f02061b8c37c8f428d731ae40e74a7d816204b23b9c4690ee529e60da867692c313a463a48dd835e3b4a46cc52f1ddd102e1dd808d0815234e06984428acb122c29c85e101a6111409681310836105c72c437d8a5e1c2202bc34900ae0df41a18afc86fb23641a48057163e2cac1be8b0703660e242b28b291ace1cdc08181d101be038c07688d311bd159602b834911b22c7c1be8b07071206cc0e585390af6237c2b28eb301be03b4469cb25082e3b6a2b2c48b059a0b2453e8a7915750df6595863b07363c6421785ef1e760e3c5928cb708e611bc16682c911be2c5c53e8abb011e034c09840578692015c1be856511a619341a18afb1da2170a2b2cf270ac9234e1a18aee86fb015c1a488d912c2234c58081b307121934762837d163a2c9a1bec62919a6170c33488dd06fa122c2f080d3026217fc20284429603234c314834900ae2c145818615071e334c3348cdb09d231d43a186f90e6e040c2e18ec70745234e1a488d303660e243268ec516022c7627488d78a52235c63a4b019cd6237427a8eb9069e29ea559c13f1b1d234e46c834900ae258429c81cb160a13a463a87430df20e3c1d182d105920b344698ab314ea) (q (ReplayFast.packedGroup 6 0x37445b2420989d21a3406d8057130e24644c586150d9619bc70e898512be25e4104894313a60d144b5468d8d1a015c348897b032206a65a0833d162106460d780db00ae13a463a87370e72040c21e898314f213d40458c1b035204fc0b48191038125ee34880db00ae25ec4c68b1109ea0d2c75c8aa092f71a3406d84e918ea1ce421e897b1bba2aa609f8daa92f7015c4c389d312f529e653c8a7d867a0d2c5404a7994ee0d14578498392d60cf44af46918d1a036c02b8691130627664c68b4100ee265e1a28aa09307036c3468691035e015c2748c750e6e040c38a8983132e13d403b815d034a35e435381691e4a073c1c2842f0bca17bc6b28b3b0ee62cf24cbc68d01b61a442748c750e6e040c0d780571245260e2748c750e6e040c06d805712f601dc4c1818f068a2a2a4c1cb3b0d6a2cb24bdc9870d6a25e2348c0571c32261c4c686b50d2225e235ac4e918ea1ce40d7854113051a9e39c843d0e6e040c29b81af011a26640d180df0d4d1a4602b8e19130e274c4c6468d81b6015c48c84f507c2273419e89dd1d720d2c4db43e180ee38644db834513b9036e02b83e101b62e7a1f0c3e101b6015c340c347168110d629b86b4881f135426685b7081d0f861f0843501b6015c340834d06a62c445508537035e05b40e586570c760e6c6e4866b1b12134c2f78b9701da0734359843d1b161a446eb81051736106c0de85390a411a061f0848b086a14dc0d780db00ae072c5b3864d1baa2e6c29c835315421a34359843d0cf62f6c330812d0262174403e84450836105c08243e1886a06bc06d816d00ae2e44340834d06a62c4455086570c760e6c6e4866b0bca17bc5cb80ed039a1adc38d87731712023c1f046b58ba602d46f086608d0314dc0d784f10a822d9c326868d0d661ad421e867b0d021c2c72a8e2b06e21984233848d085a064c32083fb17111a3677b8e16886b036c0a3c05713fd036e02b843501b606bc34e8737020618fc02b843501b638140a3839516d118fe6b28b4288ff03b45cc420b88fe082a21ac0db086a06bc295869d0e7210f45ed816d0e6e040c34681cc886b063402b863f086a0d1c59d4435831a25ea0a3c0db035e05b434e87370206073406f8739087a14ac34840db80ae28044cb80570faa1f4c0c680db09160d1c1a6835313ba27344db82e50736195c31d8dc9085e36240a381850be2179c651801f035603341bb8379086a04b20a3c48b03960e6c31d842f0bde04c409780d3019a0344082814700b6168c19c499789e231d439b810300ae2b644f5463f81b625ec0d784e918ea1cdc081816d039a037c70280570a820d4c1a38a810c7e39c459c463f89d231d439b8475056a2eec65d84850bfa2cf465e83d30c7e1ca24bdc97b01b605b40d784e918ea1cdc08181cd01be1ce421e85290d233c64348497b81b6381402b899712f6036c02b81af09d231d439b810302da073406f8739087a14a42a0848d13320d4c0478a8b0c9a1a024bdc05701b606bc2748c750e6e040c0b681cd1c0a1ce42a0897b1307193470e89830d0219042fe8bc292f72d7c23a80ed056a2d8c2428cba81b7015c48c834d00ae24644e6897b13d627644fb8057091a0d4c4db808f0b6e3c7406d49d980ae14a448c8e730e6e1c544fc89d9144b0d1c4ee49d988ea015c78c8657073618ec65d866b19960adc2f7877313f5274e2748c750e6e1c541cd863b085e17942f78989134311ac0768db8933312345ed8128932f0e545b049938c1a12da4c1c739087a06bc2a0864d13b2395248dc63b0736246a4bdc52900ae24647398f010e6d254e4fe86cb13ed25460e680df0259248e6b2896a923b359459d491b8e0210ba485c08b026123e60c081a11af23b82479c475170d1efe30a8e1c8f7b12241dd84408413023c2db82091c691e563108c6a8f2714a46024789869e0d0c4d946a9874638240e2410b82160712348ca7d03890bae0dd82ea8b0f0d3c1a18a888af7161c22044a584d209840bf8e5281eb021c0ac81a0816b14d405f81c480af03d402b80b51ea1015e05a80f500ae1a445c081b307120d3c1a88aaf1342363470c8ba517422ec450885310af6242c60d808b027e070c35286a90206178c0e884a501be03b45d58baf08fa04ba348c0b500ae37441a889a081eb03d434880b500ae1e240d787410e6e1ce4081843d1ad20e3c0e781d102d2037c1a78a8901da038c5ab88ef00ee022c60d8dc716b604fc5a581c102a202c45a8847f02511e2605a8f548d2302d479940f58f120c8c05a805705f61a440d7852b0e821cdc39c874302061b8c21e86f901ea0e2433b876303a20e8c0e2834f02e605d409f80b10052042c04c87bd18361e4c3ca82ab0c9f19e41b0835b0dba193c17047bd81be2314076812d090a2aa207ac6910e821ce46c58737020614ac0d78057030218ec7578dd11c3213a405a885b16fe0e3c0e8834f152e36345b780ed01c62dec47c8c1b1d7204fc0ac81530996129407a8b7508fe03c2348c057030218ec7578e1909d202d41a787bd03660e24348813f02b2054c3f08a0f137a14946b38d8d0e6e1ce450181031b1612940e88a0901be03b40718a0b115a03d4045847f019a04a2348c057016a0d3c3de8389036638642d281a109ee01944de8c1b0d22359c39b810303a2038c4564691871206cc5d1890901c6) (ReplayFast.packedGroup 6 0xce2078cd6901b71b6c3a0403b80ae00ec5cf80570076036c5a18129173a39bc50040db80ae00ec06d898f02522e745cf8a011ace1cec38587391b1637c458981811b8e2e2c0a38b930e6210f439b8103035e1494271887509160644253813f183616940d08aa3099601942d78645098615e41fc82e708de23e40788b988323122c0c08dc7171606bc2718dab027e064460d85af1545064609f84a10b4a0684265806507f60fdc23784c5173235cc0e6414789c6054423a83b1027e306c0d08aa300ca3b2a097c13f01620702094c05700762e7c500852b09d2151439b8103035e18fc01d805701b6263c27a8e191d722c4c1a58aa2807704bc01d81a30252138c297849300ae122c0d48147032207545a0863303e21c7c1a28dd912f62a820f8c1770a820f820eac057007604a40978191091606bc0d1852f03aa2c440a68df10e4e1abc0e3834b0162242c55041d58346374401d8057025204bc0c8848b09c618542978b6706e21df439284a3075e075422185e10701075606983808323122c0d786150a5e06446b341a98076122c09781a30252138c30a852f00ae150404684f7035207545a081770c6619f42d3864503421da409f8ede83ab127c4cc8d66835307c40d14147825e068c09484e30c2a015c1f58b890cde38745848dd116bd04be01d81a3028e04a424f8057091606a44fb812f0c52273419e89dd03aa16bc4db808b0262034c1c141d58916138c30a81d513d608243168657073619ac2f785f513f611bc6ab412f89161f543e986150a5e150418a89dd02ee18cc1f285a70b5e26dc0458c1b026204bc13380f502a6033402d801e87cb138c2498645138a1d9c3b78729156e0f942a14315862a07546e889ea841310e432241d589c6185429782090d661da439c86451d1627ec20b81d4862b122c3ea85a70b5e26dc04580f518363ae4098826902a6033418a8ed483ab131c76d81b301be0e540ea42098c9a14bc3bb41a98076122c0d18057025202340d489dd03e306046e341a989ee138c30a852f0a8223ca0d1c1290076036c02b8919035e122c27186150a5e263463a81918ec21ce41d78b1c8253015c01d81a3032227f40d78b9b0a5213a463a8739087a2f6c39b8103091606a459f8177068a073454f80df011604a20d4c1a30322015c5cd89fd09d231d439c843d03522c3c1a58dab12f62a7a0d4c1a30322015c01d8b9b13fa13a463a81af035237445cd84e918ea1ce433d843d0e6e1b8c5b28e1d0c1a122c4fe8b9b0a522f6c5b2864d1c56198409f85d10342110c04183cd0b1e0c8475b838083531ce421e84f715521a9a0c8c057041207c40c881a887c31ca41e883d31ae22e5a0c8c1f1041206441f041f180ae00ec104848b03e20f841f5853909ea036c03b815d17de12cc1d789d90c1a13b40d7805718ea1cdc39d8103081616bc6b28a8088171c2c39884ed0c8a130c78943eb835e2ce45c483e789d2392463a43e18412015c4ee83e1067a27320f8c22d02b605740f842098076072c70c83ea83e312c420581f10afe3bea0f8c4f50a72125c11683bb011a3d4c0aa840906ea029420d87bc8347036c02b898b00ae036c48c81af131a068c4c284ed18ea1cdc08189230076122c02b80db123206bc4c68529034626142768c750e7210f45ed87370206072c0f882091c3a25e41f383eb8aca0e0a1f3c1af025a037c0e6831f82d23722104c98d0c1a2aa45f841f180ae036c4c681a3130a13b463a87370e2a133426781f11c3a25e41cd86bf12be378c28286470cd617942f7844d131107c601d805701b624640d7898d0a52068c4c284ed18ea1ce421e8bdb0e761c2c39b81030c1a185c4af82090c82133c24580db00ae261427681f1075e122c4c2806507ee13144a842098a722aa425c41f181b6015c09480df03a20e546e48978834700ec06d8057045a04fc4c6891909d231d439c843d1b5500ee346805704122e6c27186150926051c29b8b9101b626342a081a3168205dc319803b091a023427b867d0b4e19144e28767075e1ca41e88408807718cc5cd84e30c2a124c5c88b890762128c4e2833d068a1c7c2d38b1115421ca460d808b07d609a401d831f180d068e27181470a6e06bc02b80db131a06041f38b89011a13dc0d1813f1bb21c9c0f886af1bed0f9e2718615028e14dc0d7805701b626341d884a30e4e178c357877b06e22d9c6e88b11029a0d2c0e38aa10162022c78c8130841313a434680570a820824348895313f22cec5c781770c66124c30a876118ea1cdc39d89990e521cc41f38b8292a713a44a98c7513a6266639c8d8b087a1cdc08181af0a5213a404684f713321a9c06f813f039a37640bb8b3e93a713a463a87391b1614a44e986150e92376459c813f068a306c54c49d389d231d439b8103035e359459f49538a5213a42a089fd12a6277430a848d011a13dc479c1770c6619f42db86b5868a26da348c2090a5213a4346805703021a444fc8b8f035e18543378c751c3a2c2c39b87390e762d840818d8b0e620b946e38dd90af22e0c09f8645183616bc54d4691830214a427480570d2218a47608c75178a387439c8d8b0c761ad4246808d09ee335c0d18e3708d604fc6ec8b948d6b1ad478c8cd911e6335a4bdc13f18351a4602b81811b8e254c3488e1d1ba21ad65b286cb16bd1a4602b86150d6a))) (q (ReplayFast.packedGroup 6 0xc6c6318cb306e60c6c65984a1061e19cc654400180722f7c0268c8f0ba20a0c60f8ca7182e00fc00082171b4e084c6578cab06320fbc12b8c630342064c4a240018506013464785d1183e305c01f8cb11966000410a81fb8b0635e2000c2330506013464785d1183e305c01f8cb1196600e45ef8c63004a00046558dbd05d610ec24f81fb05f60c3c65481350326053c34c81ed05c7327c12e8d78800300941198283009a323c2e88c1f182e00fc6588cb309420b8c3828687032619cc0008ca907de0c3c657858315bd0b8e0128283009a323c2e88c1f182e00fc6588cb30ae60dcc17183ef0ba632bc2c1821b05f60c3c0c98449195100e60268c8f050600e46588cb31d4a35e2026c293051a329a000c075000201340838779189535f660f8c169af319046574cb18636396a60fcc1f052a0a3c6534c1f99620a1c65f4c179832307c1448c169aeb05f40f181b701ea306c09f81530386007c0d6861e9ae706bc2ce4d719b5e030a5abc1b116ad2b5e56b81ea83ff07fc28f8da29adb07a40f3817d1bc9355e1e9847108a5348629b8e5e9a2f14ac05b82d3196d33660f2803a8c57185431547138e26198266bc0b50a123c3a253c531094d03be2f1850901dd33560818e32999f040c6be448388e2120a665c1031599076e0dc817d03c6076a664c17d03c63ac2660c087034d32de2a585468a171d4408c437d8c9a124c30a850b0efa0df2375c1af017211b43754ca38c7e0bdc72a4c9b82d206923b2c1af0e821cdc08181d101d22b340ba8173098a167439d870b0e72362c21e852b0e46363c1d181c5029608241648764992f022c0d3459d871e1672197c1f903ea0cba5eccbd907de317221fc539077610fa629c387127931262c481c48143028406b4c0b85fa354a484cc0b121130560fc81f706ed303602b88b09213242451c4c0b8c2e186c5354be3871e0e2c1c38a3a9213185451a4907851e339a480c61506e238a446c445b88b6040247ac1e31c4522a6454890091b7193476448b78c9a35d20eac1d5074522a660588b7121222a460681e9120e23d41a188eb1ba2236a483c17d120e1d045f1864d03623052606c90711521d044848c0b116e303447a8be30c9a06c40c48c158c760e7c1c38b56981b1af45f148db8692236a605c1cb180f079c02b4c0586e204fc16c860d0641300e7a084fa832b06542b44beb80c208ba5f1c34311d504563268114978b2adc3a045dd8bba15a22b2c4e707a615922cdc59b065916062c083cc978717041394bc18bc2110a158cbc119820ac46294bc197820ae41638ca0978331341598c48964b00c464d8b25182a10b43814bbf9d4e240a5ddcb8908e22e5a5dbc135029d0c9630082e083db0c940f64ba38312234c28f81e086eb16042dc408189ee0dd400f808108112e8606f8eda84a303b41c781d104a2388230fc17f03c603cc0ec4217853e085a224c135094218040a784490c3d1c0e0a7870307710066009801901fd2e1629a85371755070629581c1087a1ce42a34b8189d21b5a5bfc1af1d512dee580854b990e045a0f6c6c90ac207b42a582e08113022400f4b75807208662c182188a67127424b8164814714cc05c80a31ca90ade0538280855f0abc15b8d2096df3a0c5f5818703c112d627a84b496af1cdc371835f05b20cca595c4f50a72389c5f84b298132030a592cc9d18c2128464b4b1d83fa2afa580c52708f2151a09bc13702c1234e31d866a8d1315d421686888edf0e340bb871b835e1ae235bc18f0db6258233ec52b0a8913ee0d9838903a112ee38a81030edd0bbe35b867d0e3612ec22941d383a61cdc27d41bb83760bba246c4df11a5103e246840e8c1718dc30545cd89d22e82056c5cd01592b862768d6c81ab125c06a4ab589da302a344c02d0d111406238850093b313b470544ff8832173a27dc0e508e627642a484ff09f612ec0e88cd51dd501b6072847313b2151c1c287370cd6040c38a85e500d929e623d8dfc93b311cc2a381d30e6d274e2fe85f90885272e2848eac83f7396c0fd821a92a7127424d82f48913122468b41d38e2a040c07281d303a213146e140918122254a4c1cf0513052666081863e92f702442db895389ee39740d342cf859e04624a8c4991c8124f616483a28d2317bc34849238332099a48ac47317090bbe177813c91f323e45cc490b8e161cc427a8d6c91f30f4433744618102364220bc41708c123ce1a889688b7716ec33047038d361c0a469c5250945204620b847d08890b5616982d512751dde3378b528ecf0fd43a8c065034d1a4620b8e4487bb125c20b847d07ba1a42277c7150206142428284ee87870f0c25946a3882e11f41ee86a30bba1764346406d8ece01b237fc5b1076a1bfc3a8406d88e601b23b7c0e500da1d9e26284528c7f06cc31f46bf8d6e040c38d87371d0e113a353ced90e6d1a467468f0a8d1b15a46cb8c0c8cfb1adc081871b0e6e3a22337c41708fa300a31fc0e315c1169620b87448aff14ac55a456588de37d4745416782ce359a253c149094d10e61ca8b2c8817102c4a1834b12bd102e1a6835314ed0fae1a188d287cb0d0c1f0c35112290c5639183a285d7163c1e6420988ea3c320f8c3d31bfa1cdc38a83b683ab204437b41a986920d3c1a8893c8347054c175419186860d244e541479b9e2fba094c1f903ea) (q (ReplayFast.packedGroup 6 0x4fc60d814986a21eea04bc23108d210541e98773058e113a038c4870bc210fa035c86d09d21584038878d08e6052440086870a861d0c34b809700d61ea204bc0710f1a0524400856110da13a423986870a861cec3858ded10ba12641d584f709020d14416407190da05242b083a90ab61554167824910ba16e4237807110ea14a473d87390cf6377c70e87bf0d422082038c80110ba16bc00780170f52025c0f2807117cd092616787ef04923362167c801059e217412483530f510b3e400846f0b5e21d42948e7b0e721cec33d870b1bbe0d142248821105a01c43d487d503c638641b8861510c905262b082cf0f1a05243d484f110d90b1e16382b905863442278c3a91c6a217423784e909e21a1c2a144f1875238d442e846f09e21fbc0be808b0e7219ec43a85290faa377c1b888210c2a1bec43244f189d2152439b810301da36620a4c14910da21d43208e1c82930b3c3c68561075238d442e886d09e2052423783d3075237f439c873b087a19ec38583f30faa21d429583710c9a38ac72a86610c1a04fc21684b90a72217a0a4c85d029221b2353c39f17451a8e32f867b1c350b3e436856108e61a1c1678d6b10ba21d473d87390cf6377c41087d507520dc43df86a18c1a10ec43242cf859e1a1e29587d4859f1ea42b08473020e0d1c41687a90036005c07f86d50fde0e7c0c481e903bd01ae03580e7059d19ce07f81e08c5702dc6ff460189be1d222b5cc7f18f60a9c63c433187a611bc35f423f847e0c04198414988de1f544328525036205242b587708b4730745664595836606c43e1458f956e1ab470a8d670fbd15862b087af06a221822c1c1e500ad1586444886109320eac2b0884f068620cc24084f5110e1efc445456190c20d0c4198dd10692208a2acc1b912a1152e274862a887713d421d423f86620bfc11f425f84be2dd2281c1891d7914062338eab10f111262738e0687f7152c2a1421d8bbe08721eec15d04590dce04f8d931ce907060ae8dda834b0984729826882af379c0dc83ff0cae0f72002c0050891046e7498336800b00840028343159500160028aed1ace1ce46c5811b145227246f88abb02fa37240028aed02ae233c0108d670e861be40d241bd85a2384a0b3c63705e20cca08dc00515da055c4678d670e6e040c1b9811b159627240028aed1ba2059c55d411b800a2bb40ab88cf0d4e359a002caed02ae233c0028ae516021ce421e811b1b96272208dc11b145206bc4e44005823628a4575800515c608b44e4813f037a140456a41bd823628a4575800515c62724576822d02aa056c09f85390776206c40b81bd07f607020dec157119e2bb440d881708ce11cc0408ae7037a1a8a280caed02ae233c6d589990d49095e12b8b0087f702c424386a101010b5605c8b011b0e06fa08dcaeb00420e0c5768157119e27240be800515c605741168d91129e2b9403282d508f22c04643811a800b055c4678aed14f200145658343004106961688e1315a900161fd893b034a28a45768157119e1d0c34b847b0a020194043807f004228a40be8157119e206c40b80051b2a037c3d5450182fa1bec55d84a1869200821fdcaed02ae233c39d870b0e6211ec27384f500de16bc1fd83af156a0d2c3068abb0877057425b41a582ae27240e581e703490dce31f8ad4834b1cdc081843b02ae233c27a8373034910ee5768739087a2aa20abc02108762722022c04502ad11264ac8351004110ee576844903c628a41a18acb08760d246e88aba889300ec51488f50e821ce421e852b15aa1d8c09f834f183624ea21dcad5089210ec565444995aa063c08187370e82272221dc9c90a5610ec1a7893a8877112457584f508763ae4352843d03c6040c39c8a290a8a12f433b44499032206c40a88171ace1ce421e843b09ee2b8c1c38349157627243b28d75145110ee0458f17027e1d8c4e443dd97ca168c1bb4373830205f4565875514510bde711838085d71404264850315b50b8e1ac8b1c80f313841d8846907a601e2147c1af1b560bdc0e742579b0e372a10bc5110b9d085604f8d5c842702e445241fb8bce173a0f6c08b03cd01d62098ba0809b073439b84bd0a85011e2cf81e0806314e41ee40278ab216e2012c5350dd500161cf8a28800301340008031000a00041448cb900020a24141858f008e369c10a821b196208cc17d830f1986319465a81350c8232f412f825d17c232840c9802503da013c341869900ea053c1f1849f05d500160008289009a32440028001051232f40fd8001051e0a242e88c170506160c10a80270aea00fc56f8cb105f60c3c6328cc3196a064c25081350892174c38141fb800a000414481fb17c20a0c7528cbc83f701340188000807313d45d9403185123242002c001051e0a2402682831922306401f8cb10c82330a000c04d191e0014655857500020f8c01885d10506307c60b803f196232cc0fd8ade806300e418c803118c5001600083e3009a323c141858f008e369c10d823305f6084c5ef8ea504b632bc64f856d0b2a16c43a78cb1061e1b242b08cb3195218040024213809a323c0238283042632c46594213809a323c1418da705c6013464780470506163c10d82fb1b4e08cc00083e3009e084c6318025032601d434181ed061e32a20f6c13503d9084e0268c8f0506163c10a40398632) (ReplayFast.packedGroup 6 0x2adc3b185450a8e3a2c09f84dd08e62d1c0d3808d11d501ae16882c9059a23ac5638a8503c6022c0938f3701e6080c0d2400f82ca007c0bf87528003003c2b0800102921d0439b8103035e01dc0bb806b047620b2035c5610002003c0d781490e821cdc081821b0e72362c21e852b00d6072c00d8017020a04ca11dc0ed1e9904ce0d781cb09320eac2408f190266015c0f3819f1c02071203bc5610002003c03b81488437072c0f2803b00ae1ea4772878c829300040a481cb0b0621b20a4c001001e01ac436834304fe20fa00ec3a90c1a185c30a87c908761f72007c7df00d600040e5800f0abe158c24c801d0756006c2ad8555002e05243ea834300ae1f2c0f2818107fe18ec1cd84811ba217d419b819f043609a4708414980d600040e585610752003c00e801b002e1f541a180570f96079c0f28249047614043ec8b07029109fe6e882c7104a1cd444641339ba20b1c4108df110c901de0768b8080d700040358561026600ec42481cb10b207943e887410e6e040c6b4882909320eac24084f700ed04ce0358849000215843c5885908e604ca03bc84b08de14ac076838f16fd000600080770f760d444364077856a1124000806b10b1000615a806b0586212400083510f41000615a817d00d60b0c424855f0aaa000442584f71d7a0d0c694400180d60b0c3e88849096e20242af801b04fe1d0439c867b0e6e1c54035834310520b1c03b885303c60004177885a896f0b0c035856110921f443a0873b0e161ce46c587370e2a0ea424c83ab068620a424082c709ee214c42583d304122134124807780d6158400d80170f1603fc07380770d4d11a66b68e6c867f1f541a187cc8587195c2ac852309d2151439b8715067e06246f38da30c7611a406f85e51d7a14ec27982c2867f0cfc1a38351105911a61ce83a90036005c6f38157049203fa19fc39d0372006c00b8469067e1ea2234c44906861e7a224c39d0372006c00b833f82fa23d433942ef8c2a1972161c56110f236e422983d310ed0ad600e800f002e006c161856100d61fac3fa82ef067e006c00b8f19073621fc6e882c7020a13dc48487f108de355462f82b51a750cfe2b18555058e1892177c79b06a21fba161c7e706861fba0e8c1af03a107c60008cbe83a702346c8414983e21f5a099c38f03a5025e09f875080ef17946ab404d8a5606bc23980e505de12ec026406b80ee01ac04b814908920cfc0d887410a561ce421e81c3068604fc2348133107208ec1614469875212dc3068e1d10810cfe007801d0036005c3e5833f06821e6219fcd6b067e1f12227c52f089d112604b8448889f138c32686150d45052627b84f307d604ce007801d0036005c099879906821f2a099c7410e7210f41a1879f1c2a20e204bc3a9012e052422784f302660d443d982c31c6a0d3c3ce4133801e007400d80170f323aec292858f0efa04cc3f0444f889e0d443cc444f8e821cdc08183510c763af428181690cee1e6a04bc4990756025a1fcc1e302fa371a167c25111510b0e24c83ab0e821ce421e8e15068609443c180970f0d09463a0810d8e861be40de409789ee120203bc06b0ac201dc3eb887b03621d0439b8103012e1fc41c48e96812f21ec3a08343105e18ec0c4839f10fa0256326838716ad01de0358561012a043404b84e71d0a11bc39b871517ee037c3b985e50e7210f40d88dcb06861cec3858d8b07a60944353878706923c341a78351103a20e43fd879f03c601da128c2c30a4e06c420a846f04a10b0e2738e8508de1ce41a1873b0e16362c1e9800f003a006c00b87e71e1a0d443f982c70f3505160f18c1a812f0254086856100d6149c20a846f012e165412887c2812f139c74287370e2a1dcc2f28bf701be0d5c2af801b0ab6005c3538281012d04362b0809500d604340a2878f14f21d0c37c806b037a1e3a0a2c56100d60254086846f028a14ac27385490e7210f43b1813f0e861be439d81bd0f2e38743df83510c8222a44858782828b15840358095021a11bc27383d3001e007400d801701fe1e143c080e70a920d0c3e187370f961c540a286a6821b11bc086888506ae0ea4161410d86ae0ea432685291cf61ce421e867b0cbe19842e8810d0fb20b0e1248380821b0ea472a80b111ba18541a1883111020b1c1a887ac812b01ac1d4809511060434245888f0fbe19340d8824910260b0c3ba86e3070e3b22161c5370c9a0ea41d683710cc218542e88db31119092624580d3178104362b0806b0f22039c08686ef0e2a355c2f2879106ae157c00d855b002e0a0407f82d11d8a1fd4353823118b20af462b410d837a1e4204ac56100d6108c23482490f22123c086809507de039c1d4801b002e03fc62e40958ac2108c2478469021a1e441d4800f0036005c161809501fe039c5ec42c388d20f4c16184ed0e321c2c1fa83b1111a0b1c22442c388d210541e9880a821b1e44234841509da0f4c08683f90e0e1c54405410d88d20f4c3c884150846003c00d87df01ae06c405c8dcb0d4a1c540868c3884930924401846907a60b0c44682cf08930d0c41f42cf82920b1e24c83ab09ea1202161c5af0cda223a124c469082a0f4c12487f51e2a1c7435d80ed09f509263ef824903c60522124c535049211a420a83d306ae1dcc227855f00360a0416182b9194d092638b843d0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0439b8739069e040c21e83c5152503c614380f105850ef62ec85dc85870ef42328dd105861af40f188a907fe3c642f785f505a218a41a48b2108e634ec3208d3888cb296435e8de703c6037c4548dd10a5613a42a287370e2a2e745878de30a0a0ffc2f285ef172a11cc22843bd877a11941a18a4316b605f471188f5073a25846b688a90e72037c21e834f150a0de456380b71a2e06fc23d813f129e2d1a232c3bd0a562cfc52c817d11ea0e7445484690e82037c39c843d08ca0de401082cb016e32dc0df847b027e253c5c34465868a2a7a1decf3708c90b0e1a48a3481e30a1c18280f1058637441de43c58b3a074445480df011606bc5ed8e4e877b0ffc2f787410e6e040c0d7823b06922c82161c1af0a56218c43287410e6e1ce438a843d07fe17946e88b0f0c522e7478c81c50586378c2f785f10162246c2828b95088611341de8b8681e30f140d781cb01e21d041a780570e6e2a146c781e70206022c09f823b17fe1dda232cb3f067a2c3a1e2cd85167d0d062328000850f0a1c19dc91f06a227f2143c341050e0d445b2428786820cec18284eb031206e435e8de7073207a407b8123023e372400086290586195c31d83ff182a17c438088dd077a0f1427c859f050e136a381c34d161d13ae0f2835102db13ac52c816d0dae00ec07188a88dd71a445bb44898e7219f21a0c33b060a25fc1a086bd073207a40ab837912c60ffc6f380f713361af408f80df133e1ecc3d8852b0be2166431485451bc60b0c39b85050e021c54747848913210d064c581e500ae24d219dc33b06820d1c1a88b3e819b0334706455389ae37921a0c91f12e625fc4c5838b06820e8c5e286f686830b241bc89548677154c19d834d15f10cee19d8341161d154e4b1833d12e5126605b81be860b12645318305171d06d60d98395036a2b6224ccba9174e2e3c50287410e7219ec21e87370dc612645b883430aa616e61c381348aa70d445c74499893226545c78343169a37441a48b1a89332e3c1a18b4d073a055c1a6837916350c165d38ba912c21ce433d843d0e6e1b8c5028351132a0d0c5a68181071e0d2409a8b1b1b922dc209ac1b1116e14dc1b88e2b1caa0c1409a403395ae00ca22fc5ef17e5009e2a98026850b0eb41d5828500010a5e23a849885170c2c64e4285890a117a01fc0130012059201ec03d007e08fa0ecc285051502ae05581d8851b0a3463e82ff1a550a36185830118f50a2e145828d052e241a146cc25051a30ba2cbc5970b711b6e0fe8597046d17b62f6830705fa31fa2f6c5ed18e51b561808bc88d9300dc0b046bf8a9e2fd235dc63b03120cdc356c1ff1d26077a329c6530c0619aa350c0f91b011a1e64c82fd198904560d8811488c305fc230424d849a094c67b43e78eb2175218ac315142a0d0c50c4315862a1a1c54a89b5035e0f9a343c3150d0e0d0c55046878d6e0c564d98a8714fe06bc32689610e6e040c3718a810712300c18a46778baa19fc34f463d8a562c5c5938d17035a18f21f7c73b0e621ce46c584e7091a0fbc32243b38b5e0ecc55a45bf8c9616fc330463d81be18f2339c1190746037c1c28d948c5b195c1bb428b850a33e4691828b187510e65f1843907220e5c5244439887228f2261c4c31a6e0bf467e44c386120c0467842258c5a130c112415f8a6e057a1dac575005a0ed2336c0a701fd189629c8a6e8863141c28487130861182e3118bee8c0306c429b8f3106e10be60d882f90c7d137e26f8e2486cb06041718338802f0eac000840b002e0d922d1cccf0d4916562958c088b1f0d444b345618cae0dfa09ac13500521d7c192455f86a224a21acc1fd06b115664f88389135515260c0863b070a0cca2a1c5370c8e144421e867b03861d7432f45158c9a06c43da83608a1b075c09181e68937126c24b862487930d0c4a542938aea16f421685d48503002c14042918936125c6ce4289843a0a92143c515092e14342bd83c8850b0a141488295050e33aa142c28918520a1461a428985120a4c6114535849e369207ec3091815006e1a783431429005e00b801b01f913862708dbe8a5b1b6c31f4523835e3aca280c6151e3d028e23c80a28213008c08444f38396079203cc52d00f107ee32a81fa89cb149c30040338afa00ca253c4e5094d13c63018e4289bb14ac5c2440b9bf20002165c2d10596008213cc15d04f1023e0478d7e835306a420544bb8a721ef21dcc31900860582019c033077112de726818e86b308c402f8358893314ac2d1444988f22dea1e1c1af162d0c560d98529062909160be824503050ea601a87788587196430542558aee357a121c539078508de12a8237047a090c67b425584aa091c1278d1484ab337c12a8ce2856b353417f8c8a84ff2f7417f8c008437304c1808c10829329a430a8a6c8267297430a8a588217303c26c8bf880ef0e3c521406b8a5606c41a8806b11d601dc52183890e461d041d187370e72040c21e810b09f501de1a8806b11d625cc0d8852b070e06f416886f70d522adc05880b90e7e01dc5a68b470b4a2d4a035c973036214ac41a883700d6290c3a087370e72040c21e867709f61d8c0e2817302ea026401486750d360d240a7406b836214ac0be81e3070e371c5a384e70a8a1ce43a1843d0df207141d180b100d501de0be852b00d6384c37886f7087a) (q (ReplayFast.packedGroup 6 0x6e460a863b1c621d7613482f1040e246a3a9c37903d23cd43a8c6bd069224a23a7c34311e51d261d285a70eea113c0818f088af719ec1d2441b883615ea38cc413090509160f182448d771c647914585873e1aea198c65706610ed621683b4875304741d4449b8b0a126a18bc3171dc5056e27a815a8e7f17ac2f385ef000215a239ec3af1649055e1cc8156878714dc1e1473580ae22422afc3490abd0c76116831d09611c8e16888948cb319643ca458f8692163a390c343069228aa38ec38f11611c661a1834911a106ee0aa81ba8e2702c440847078c1615a22b2c3af0ac910fe2438081087d112e083844b01ce040462645e98bd209d41364081883608b41dd848702aa0202381c3d10bca115219ac15d09ea0cd2252c4a5192d1c061018ef106660b9c3808d9f036e39da380c2690bea3b0c6d143ab8bbe1c021a0c3ab075a0d0219acc970406022c252418b8316089c19a41158a6e04522e7c8a904ae02b2283c5cf09fe143c3b68bee851f174c05f84351a42141c78342439b5610f439c867d071e12f4147415b82b6090a244cdab051e10f425e84888e03083c1524019803235ba2c4c43d0cf616246e542d596020b5412b86eb0e7204fc28483af0cf6264c32f46eb81722c0412b87390a0e1c3c6b141959b2e065235cc46b0d72399a374c4970a0e104c2a185208dcb0b4408641478a2606b40a343f7875e0fda35cc73d0a8d04f60aa813c8aa702b45d8420b81ee154c1054097812e044a33bc473101518761c7861c83db07b478b44e194961384526466386d20db41994661894e0cda30ec2c903a9177605888dc8bb319c43a3817907ae13222ccc0f7199115662538334893304fc24c44a789b607f45f540ef8a62198c07784a683e707d40f982608a930ebc124452d861e0762031c1810c763abc1cf83d503c6077c35680f70002018a27dc5ef1af501d608188cb00ea13ea070c43d0dca038228cc4cd09b2325a19dc1af05920cea234c47901721c82232c407003d10762a785b51dcd0b1661b8c3d058a30b2203c159198110160c48dc881a304a419980d104d10f5631d839f080d0e365fc839d09b23792198c39d03720dda055cd771d2a02aa0bdc01302f62afa0b6c0ed066208ea00bc3ad002d019e0be8067066d038633d816c80cf019c6d186a70a2e07f41964067873e05f42d08e93045e07840308519090101460bc821f01c2019c1ea805086770e340bb86b8829b053430e4287912a35a4448420b81ee082a109c77502061b8c7a081d082db22dc6028e2a81070a1c0b6833b126a0e3c0d781e5133a00ec04188a901c60b4423c821280ef0e2c03b4287850e05b419d899d01061d0439b8715080a0d0c4b944059bce0ffc06f85e50bde399c4cd428782da0cec4bf8387133a0a1c232874086770d440b6c98b06762e6c0f2816c86772e6c041833b13162e7438189610e7203c41bc80208677262c5b281b10a562e7438189610c9a10d439b873900421b8c21e867b1caa198405885d11d6e0d1c6f48b3e80c7078c75c84cb1836022c0c081b701ea054c0c18ed5003e0ca40798062859f06c40e24281873a11a2035cb3300d62d62136c41d0b9d094666a86a4821b02e422440f18cf610f466b40d185ce39da041c30501a202b43ed89fd01e20cec2748251073e283c04188a9021a31d2128c4e913fa283c4d581b306ae156432688d6815b0a0413680ad02fa03441828251080a0e7c31d8129059e020e2058082880b14ac431886500422e741cf8083115225846c384f884a30344128830506ae09b40568131059d094618280d104da0a042f08b9d04a2258439c843d1caa02c42ec428181a201ac1408343036201ac5ce80210722236c5e286e885030344035834301a209b4141806b031a06c42958b9d0c9a0cf43a08e1d0e6e1ce430986e3087a19ec71581c50cc200a41c8836106be170433b8bb6826317840be848b0492034c0f18130815b0c14068826d06ae02b41c04251961e39945ce40ad880a0d5c1bf80ad115209442968a58815b1784191818d0362034c2ec80ad0a9229aa056c181015a2acc0e940ad8492122c2f080d31b760a941ab80ad088a144414085990116098409582691d2a160446981591d4116660d887411b1e0d3c39b813f155a1b8c190864d1d6d0a06774828115b904c66e381310b311766191818d03622e742a4c64d0e821cdc39c86e3087a19ec75b854902691016035834314b21adc5ce4131826204b42028e950bfd14b6296874081b7036c0c745999b760a922caceb7064113e60d88b1689d70e54161c7370e721b8c21e867b026909b616180d109d60d4427c869d0e6e040c56c87390cf610f4371863b036214ac52c8189073e2e740e2864d0cc202c42e8833305b20d8c1368eb7004113e62ca8351161d13ae191852b13160e1c2cc854508cb1cdc39c86e3087a19ec09a899e858703440358347050f0d0c4c5406b80d62cfa068c28701a20b0c4f843c583c61af2161c0f113fa37441a489d481e327f41a189e481a303c4143830516ca0b0c527817d10a621443a087390e8610f437c869706862ccc1cf808311520d3c1a48a9316060ff417480d1078a18f43d58ad100ca080c13485b51d861c0446943c588f611cc5b585a516ed034606f80e70dd5020e0f1848b0306020c068813085872d941c781af0a56) (ReplayFast.packedGroup 6 0xa0400582c90506035406c80b7013e30dc61682c505762f94617409f8752027c725826081b30d0c47640d5880a3c6a050c00b00ff0a0c1c1406781b214e406a400b8016067c09387410e7210f4295808f00fe1d8c09f834300ce19ec39b86e3069e16e41a481ad11be001405088c4835b078c0a28584824f1d0439c843d0a56023c03f8763027e0d0c033867b0e6e1b8c2dc88ef028a161a03fc06700fe0dfc03188c9069e028445f407f80ce1d0439c843d0a560a1c03f81e30512306c07a813f02a6022c0be81e3036e102c0f9801f0c3e03cc0d68df7024d0a261a1834f14fd01fe1a188e080cf1d043a186f9037a0dfc03f810700ce0e04050c203073e05f431d8337045236241fe82e902520282033c39f0c761d0439c867b087a14ac03384f509ee0d3c54b8a93151a1d8472882ef0d960ebc28486470ba22a3c0e28da3016217dc221407f86862af41a182d106fe1d043a186970df21ce433d843d0a562cdc1a78a7f040601fc03587610c2a394417783af0b1214243258b31038a02c46d28cfd13a61afc773407f904e20a40be84f502ba1bec203894f00ca01fc597847b0ce50a1e1a1834915dd09c63068dcc841f1d0c37c875a833f023c0c3800b011e067c10788f506860de4463420f833e05f447a828101be0d0c1a782d10dca0de4002893b1586083c3068615158e096e29c84b4841f1d043a186970e6e1c5439c85c302be141409f894f158211ec747850b158a0836265866e833f23d414080df0372195c1ce8c1516de1aec1a1819f06922ac20cfc1b906860b4406682330e821ce421e87370e2a14ac27481d506922bf43728af50bc2067c76886290b86350468c85090c960aec0e28da51a4a0a6467e419f903a125c27a803102b614e457b85210dd202042418af2819b0d3c1a48a728017023c066818704e2023c031832304b60e7c1fe82e9065e0f5431d806302fa002c1018d89045202860cf85f50bde09a400080871b2a3a54050419f87aa08a41cf863b1b12080c1fe82e905ce0cbc0318da303fe1a9c28d8655056e028407c820d0996067c22e85fd04d108360be850308c903fe32a8511058e13d40ae87068143000473a828880170e7c1fe82e905ce0b6419783d50c76018c0be809500ce132c27a84f705ca1bc421e800b0bd61cfc749822f041e078400480111dea06b405880a1038a108c29885370aa5002e37a86950de210f404a8da30d4e1444323851b0caa037c15b832d00b6153c2ad833b08ce17ec005866f0d42137400f820d054a02c4167811711ed002e06f80ff1cea0a1c00583cd088d0cee06f845d01fe39d4143800b08350b961d1834f070e2a52143c6ef0dea1b8c34a828703620e1c1af428791ee2de46f78b7284e3023c066818706fd096e56988cd000a1db40de418782ae0e641e28de71e5618ec1ff80010bea17c40c383d50ebe362412d866d1cea0a920c3c3ff1bce3a4c1ea40cd811e061c0f180cd02fa0d0c59a820b16ba023c78d8c1b038204fc4808b58830f03340c342678ca209c41b041878686061a105c3491e71061e59a88ed037a1db45ae40cd86920d0c57d83791591025616882cd1185023e066828703ca061c01d8095124e0d3c49287410e861be41648343127a314c4958385125a157c1728f1914e23bb4795808f197624cc2378930830f03340f28287007624da066c095070202540ab833b019a0fac3a087430df20d0c6298968819b0cec1f5839d0372195c60a8b6f0e821cec38587310e720d3c2958287012a102c1a1893f0692256c4bb80f112de122c066810b030617d474040cd873a06e432b8b6f077a03340908be501ba0c3c31640cd873a082c4b8840b0372195c60a8de51ade17d42f884cf09ae061c0668267011e2374032856512d90ef61ce820b12e2102c0dc8657182a2dbc5fc838d099a18e431a840f023e04841de896d11ba0374133846f063236ec2d38ae086770cec191809512ae1d0439c867b087a1cdc3718157000a1dc44a6433b812a0f22143c33b0b060a1c3a087430df2025427c889718a6224a27cc7410e7210f439b81030a561c0427c8f4912590a1e19d81e90e6a160c3a08739087a1cdc081852b06760a1c0f4870105a62c5c0d78f2b089624ca380c0951ae6249a2c1c33b0b0624da19dc28703d21af404a8380850f1c0419d87010e821cdc0818343050e24aa19dc09512ae25d419d89368e030fac295876503d20254140810b17ca0d0c391894b03e317c40f840958b060252143c1af0396167414345838396160a2c7c5f7025502563a8874f0646163c3a987410e6e1ce4371843d0cf6025449c8771125902561cf863b031204a43a087430df21dcc04a87c1037a0d3c44e87011291025604a87408ee70e7c31d818902521e843b9834f0e0225023b9c1e9112e07fc16885f70bde32ec239897c8ea718ec3db87bb126e26041cf8189070e1d4c1a78701128d03466c4818901a209a46cf81b68edb1bbc37886e3087a19ec2dcc3a50b711d4e0f48efd1135163e19187530b1e1d0439c867b087a1cdc371876d0ee31efc2dc476d869225723a9c34912c91d3e3a883eb0ea61d0439c867b087a1cdc37183430e9e25dc3df81348ecb1d4c27481d506861c8a3a9c387068625a23a8c3790ea63cd43a886570736234c2fa863b081607940c48de70242046c3afc6570736))) (q (ReplayFast.packedGroup 6 0x4a204cc48d09ca0ebc1248a6480ef01d400d83430e821cdc1ab87390cf610f4371800b17c60354523401b8036002c03b87eb0fd2026431d809f070a005c04783fd05d204a45298381040609a404581e701e904a676185b50e7e19aa07ac3a11c32293c18986151985027e0478181001601d43a087430df224f451180170406023c39c8d8b0a56294c3ad88b301161bec1348a4f0b6e18543b0854909c10266005801b00ee0d0c51d4077802e023c6e88099070a005c03a87410e7219ec21e852b0016023c1a183a10fca291c1bc8a2119ae28fc04f80f500ee39441778761024f14242e883af0bba071207ac4f502ba14e45f885190c16188439f842e813f002c5108017011e079c38e80f5089602dc5208c190ef21a4204cc01700ea1d043a186f900160d0c49e83791441006e005801b069e285a03cc34f1439006e00b808f1ba2002c00d4017811e002c03c809f00ea005c121813f019a3c443a08739087a14ac0d781c501620d2439d870b1b161cdc081838f0476073c0e884c501be301c045812b1c9e121404c40178692005c03c832300ea1d0439c867b087a1cdc371800b145a16e451c409f802e01e419180750e821ce433d843d0e6e1b8c04f8349069e29d41c480d51e59027e0058349069e284a04ec48508c604ac0978bfe81332c5458c82091641005e03c800b011e02741cd83ff002e0ff419785eb0bce17d41788569013e026406cc00b180d027604c81af011e01e403a87410e7210f4295800b07360ffc31d8f190bd6090c0e2813f01620272066c4f503da377204ec181066e3a7c19681a10256079a04cc0790016023c1a487e307360ffc1a78f2b0bea284c51983fd05e21cfc04c809d013f022c1348207070502760f3844b115d026616482d1143e22bc103880e80f301d403c8243027e1d0439b81031ad206bc04c800b011e0d2402b838f0476079c0e88af70116037c06c409980f201d43a08737020635a4066409783ce303203cc00b0e4101d604f80970016023c03c83230302374431d8eaf013202740d78c0700ea223c16482cd000a2abc1018ef10116098413486fb0452169c76185b50b6e2ec45d285cd0a6217d42fc88d30652049c094860d1d4231ac0ac81530ad2007c210827703f504a62518b1f1389049e1d783b104922eaa03ac08f1ba2060403a808b0df60e3c16481af0252193409382130749049e1648537035e1504574820301c21acc0e781d1047612fc06f82ab024e2eb2094c53716fa2b4c2718615040609a42d385b716da04a425189c50e3e131c6654129875e0ec41248b7280eb14dc0478dd1071e06bc1668a9502522aac24983a50eea040c03a823b154d04a66e88a950c76060424b84f502ba12042ac81d31e2e0f4416c8aa500ca22dc08a84ed0dce1834320870b014f0fdc21d409d85f6002c04788b914da294429b82c9059a06c41c38a271436080c04582690df6169c2db8a690292113c52f83a512020454260862f0efa050c0a582e106fa1c9430086dd013a3c7c6b84099811e06046e8832305f6002c0538c07071e02641a78aaf01161bec5d88531011e2abc04581af1d660e8c06f80ed0de22ebc21e81c3027e03665ff85ef08c502661c781af011e14dc38d86a91d660e8c0b9817501be026437786f10dc610f46c5867b038604fc01481d301aa215442b8b6d018e03b434c8b79029e14043488b7281ab0e9409a40a7801629b4528838707460c8c3b64079813e025c005808f014e03546038f510a6e0d0c16482cd15922a1c101808b066a10740d2826916b200242d385b7092618541e68b4904922d3c280807906f21c7c5aa807516690356005808f117229b452282c9059a18cc5138a1b0406022c19a826914d2169c227837914a1029e04f82fb014e15040d7838f0ede20ec41e8b5d0a6e148c38d86a9074603a407584bd097e131c0b986ef0de21bcc21e8d8b0cf61cc40e185bf005219d4063869b0dfa053c30a8e5105de191425186490ada24841da40a78016035204fc00b0416027c60380a70016023c00b80d906fd049e28a84131db503661ff85f50c7606041cd812906920b241668ab914f6022c3ae83fc814f3cfc191838f06920e8c291876d01da2c147958b22812f3d2405380970016294406a800b070e0b44047810703ce3864534853114da052425440d58686291204fc00b013d029e005810703ce015c04fc349146d025e005810703ce0b4404f8343012d027e08381e71e92041c1ff85ef0202299c0738c4c812f015c522407f82a60b9c396400b811e002c04f80a10e821d0c37c807f03b60e1449e407f81aa06e43a087390cf6362c39b87150a560a0c0be807f0346061c1ce86570502305406f809706861e1c47780f111ce03645f28dc5014e09f45fc85510aae133426884d50c12101c29c801f1152014c71f88d881b30e740dc8657182a05f431682ed06220c4c187894f11ca03645fc841d0e7d036626684d517e219bc45488e91ca2141474740978e821d0c34b86f90e7210f40be863d05a6025c239847b099a13dc1a18bf90bde2d1204bc0b7012e06fa06ac741069e0d0c39c843d030e0a0406f88bd09321d043a186970df21ce421e834f02fa22f405b863d05a6044c23d80651b222a0a04fc00b011e027c47a80a0813f002c04f80a185060e0204fc39d0142101432b81b916de) (q (ReplayFast.packedGroup 6 0x362c21e87370e2a14dc0058e510a12141416981c5016202d4243847d11f63a3c47f409792c21ce4078867b087a037c47a853700160a0c04b88fd038a14242e181870c1a0c1425a850f059632dc239847b171a1d145c1408985060e0432b808303720e7460a803b11ea0a040d1800b120602dc0448b91013a2e6c04fc49702ba13d429c8bf10a420c4c6e28330813b0e0447a82810a6e002c2718615013e04fc04e843d0cf6312204ecdd1168218cc47a890301be05f43b48693068a1914550894f17120b2c08983f1022d022605b800b10da14dc2e9809d0a1210c4147846708da11dc1d78b97171203ec07c84f707b20224204408385060e0401d8dd10016020c05f80bd147a18cc274800b12c21ce439d80f10e622954245812702ba13d45f8860d06360d143228a190b4e203a093c9610e7219ec6c5843d0a6e002c09982770b8602d42848bda817b02fc04184e905060e0401d8dd1031a0d5c29b800b05f606bc33e87370e72040c21e8d8b0cf603c46d581c5027e02c405e891d091602d405684f517e214e43068313063619742e880c9088a37143168c31070a0b7c1938acc817f020c01d800b12c21ce421e80f1017e094452a80b705a606fc284813f0b8618346e68132817f258439c843d0e6e040c141838100763744105408385060e0401d8dd10a6e002c5a08a5b035e020c04e8b910916387c359843d1b1619ec0e181c5068a04fc0588aa1011604ac06e831b016a37345cd40b589c6185448884a2813b14dc00580bf0ba602d421a86ab0d5e1414388877f086619741d7860d0c2a10ec5cd40838016296c0d782cf120500ee141838104760aec164803b073a195c0dc8b6f182a102c00587410e6e1ce438a80f105ce0d1c4c3848b0106125c0f9853900621484172898881071d0439c867b087a14dc0058083013a39443b081270cb90b9e3a087370e2a002c59d896b091601dc0cf84970a720c74018852116722cf4172c41308de11346898e8e80770b8400581e505d600ea164c23b05760b8420582830702002c1cd840503ca00ec3f6874100ee1ce40cf80f10cb22954164891a857708ec1418381001607a417282e705da0a040858c0f00b22f942f785f11cea0aea176c00b125e0bae1a38a3c85cf1af4795825114ae0b2c22542e589d20a0c1c0800b039606bc33e82e505a61cdc79588990206039c5eb42e58e821ce421e87370206082e00583c3041508ee1418381001608ec1708a5b02ae002c0ac423b8016263414181e9120608ec52d82810216303c02c85ef0be22f9473a8d7c85c3072c66c42d38a6e18ac4b042cf878605dc2d142cd8b762582164c5390782188c5d984b906223bb2163ce4703890b163588dca857714b4198428781da0a1a15bc9db074a279214bc64d03621caa144c5b704d10a1e1e984ed0a8205dc31982eb0ead0a16505800b173109f652e800b135d09de52c800b1355094645a800b113d07460d781d1039a0e146fd403b807624ba121cb0b067a2cea11dc2510785084e454861b11a9082e70f88e283e7261c18e898482e30ffc6f385e502e107b64ef831d13c9071e2bd86f08323002c0c841b786220cca0d6c3791381069600588a305a627020cfc08313f9061e2978e5082eb27ec453846d13f105ae2368479172d0566340898c8293047c0a441538c0616320a4c05b03ae3bca092c1251cd104be273829680df24140378b8a8193144c61040c5818a000c0644093880236f201ac035012503d607a89eb0722277207ac3870716276a073c0e701c603b447f40e7916a039c52b40ef8c2a27f206cc03b1491035601d8a5c813f14c446c87270bc61abc3bd81c70a12394204ec615131502665b2861516d1025e00580b7017e23f2047c15b087d01e6306860080ef185407740758c6e0bc4718406b8b5e1a8a00dc2030641005e2c7866a80170d440358017011e01dc03a87410e6e040c00d838f03a2037c0d781cf02d21d0c37c893d047635a439c867b087a1b8c295800b00f2001402b80d5038a079c058808b025612146e48ace80f301ac00b808f00ee01d43a087370206006c1c781d101be06bc0e784c70e761cc439c843d09d2080c03c808b050a07cc75f82690b4e191430680970c763b0c6358128812f2aa4750407981b2006a035c07700ea1d0439b810300360e3c0e880df035e073c3a186f9127a167411d8d690e7210f4295800b011e025c045806b158a07142428e0080d7023c0b4801701161bec26384c500ea1d0439b8103003635a439d870b0e621ce46c584e90406069413480090b4e16dc2c0864504920de40358615169608245a84077803601dc03a87410e6e040c1c781d101d206bc0e7817502e61d0c37c834f1ad2005c17d87390cf610f4371852b00f20b3c3b18e130b7200a41558805100e193a03cc079011e005c03a8741071e0d3c39b810303a2037c0d7859d04761ce421e88bf0ffe2a443fe8edb0bde147420f809d02d6370203cc01700ea1d041c78737020606bc18f81ce80ef01d43a0801b069e1cdc0818d69151201d43a087430df20d3c1c7893d1276005c00583790629006e00d838700ea1d043a186f900360d0c39c843d0cf61cdc37180d5011e005c03b852b0ec604fc6c5800b037a314c03c80cd1e221fe43fb800511762984535863b0406022c75f82691d8602643068c6b1d42) (ReplayFast.packedGroup 6 0x1a64287872f03f60eac2c88568808f258439c843d0e6e1b8c081802106f214a40f280470146193470e87bf1c56395416680b10ba2034405f8ad901750346275892e817f080c09f860d0362165205dc3531431028e52480d912f238cc478404792c21cdc081802f0d6e0d1c497402f9c3e292200bc03b00420de400b89eb0c9a170c30680ef092e00bc0be84b5087613d428885130a72028c4ee839f04f2120402388d281470c8c35a807782ba080c37d894f083a09041e5402f802e00bc48c81e9068e277402dc39f03120f54025c1ff00b6077a017c017007600841bc89eb0c9a170c07787d50fa6020c48c834713ba02741a989b6802f00ec01083790a52005c4228849005e25e403b869d16ca1ce421e804b165a0e7c1ea80bb013a37a418980a281770d4c545409d8c760e7c10180d11bd20ba4094404b807600841bc802f068e25e2017c03b00420de429489610e7210f46c5867b00962cb41cf806307fa23c4189802f01322d942e185090c8e07146e588d3016202745b0404b82fa00ec0108379009623c40f1808301322d942e48345027e306c545408383c605f40e0404b8c66258439d87310e7219ec21e8843108e14a4274853d009602645b285c30b92197432284930a121924325814b028615b40e28dcb016617641f3404b8c66258439d87310e7219ec21e8843108e13a40ae83451516253c5af802f0c1a170c32e86450a121924325856d0b52372c6c1402f82ba13d421d8bf1075e1bac5b04017836213a401d89611c3a1efc39b87390c1a1b8c21e867b002e06340178135070a012c59f80630b9d012e0be843d036214a424b84f50876150c0a38e3d03c2078c041848104f2167c469402f82fa063429e852912c21cdc05e8739087a38ac0d881c500521b8c70e86130c1e183432682cd0f7e008427482fb064618cc05d838503de22dc1b082db176e170404d86990d3e1a6c39780c70e0a1b0c2c8822107ae012c0bc8411040208c4394864109222f3c5e38bd10cce080c01740bb8a5206c421e81c50a7a02ec05685cf084a078c1c88bbd052d02ee191818d0a7a14a405e843d1c5606c40e280290dc6193427a8543028e2dbc1c8826703de22dc1b082db176e026c34d86750a9a087c0bc83d7179a1ca200bc53d0a52258439b80bd0e7210f471581b1038a00a433d86e31c3a184c307864d059a1efc27482fb0176005c1c2839f03de04d445b836102820c9413585c101361b7436f86790e9a012c0b785910c62088c1eb82310e522ee40eb8669176a2f4c15c8c56802f02ec3df819f0a5206c44b08739087a07140588e2b027e1cdc371864d059a174470e860d0076008406a818907aa028c05f86ad01e21a9c0f085a11d3e005a051c18903d2028c0ff805b85e6016c73040f181e6048c7498e9b0bfd035601d802101aa100c54040d58a5206c44b08739087a07140588e2b027e1cdc371864d059a174470e860d017f080c2ca40bb8a7a14a44b08737017a1ce421e8e2b0362071401486e31c3a184c307864d059a1efc01d802109d20bec191863301760e140f788b706c20b6c2e0809b068e2edc34c869b0e5e031c361859104420f5c0258179068a080411887291286080c5e340bd874e125414b40bb8c661efc4b08739087a38ac29481b1038a00a470e86130c1e1cdc274853d05f60d1c37181b10c9a1e9c3d1839104ce22dc1b082db176e09bc34c872f018e164411083d7009605e439482311799005e28f8147099a005a05bc15d09ea14e41168bf109662e2430683af09da11c41e9865f034e1df4032870d07e902d627a8539045a12cc5c583af07a61d9a051c1dd03be133c0a3408393ba238c59f80a302ba13d45f88b3a8077020c01d80b50506002c1c08dd11ea902d6041803b013f002c2e3408380760a0c1c0808302ae2d0c04f88f5068e263a04fc283173e280429584e90502241406f80b705960fec224847b08e62e4c5c585a50509020e01d8b9f14020a0c1c08a5d010637446c28b42810729744c784f301060354482408394022e7c0d7852b016e0b1a01dc283010600ec17b80b4811311ec23c8b828077027c041803b050602d40be81e307020a046e880df01761e2405e834312c21d0c34b8283114606944f2808902ba13d44f0850b08f607b205ec9610e861a5c39c867b0e6e1c5414186150a96061c1a18ecf027e141445189e1034a253c4ef847b0906142c10689e28177020c05a82830702078c14080df0372374432b809f12c21cdc38a803b114e277404489f9059602ec4fe84970a720c74537852113ee1c644fd40bb8c6625843a186970c2a152c3b08345027e0ebc4db897b13ee11ec1f78118816b027c2748529010600ec14183811ba202d41a1861d134902d64b08737020614a44d489dd1aca142416685c30ba61834077825b13f1027e041803b05060e044ff8dd1078d020e041803b05060e0404f840507c9027e041803b012f079402b83511219020e041803b05060e0448c82e11352055c5124083810600ec04b409d8bee02d204bc52905060e040f488a70596258439b8103012e26a4140810b17ca07c204bc6570eaa277431d83ff00da17bc4fd408992c21ce438785290ba602ec23c84fd0599020e4ff803b85060e0401d8657010623d40dc828101be02244b0873901e2025c04e809f015902764b087390cf6)))) (q (q (ReplayFast.packedGroup 6 0x2d044cb837916ce2d041c8863313fe06c4326886710d6080c070876900362e6c30a84e31202061c30081150c8a04fc0a581430eea1df405982dd129e1b8c5c482670b5a16a402883e88037057427a837916ce19344ff8537003614e42f08bf1016e18345cb87130c01006e5c88077017201e421d4017800e001401d8021173e27fc1bc8b670362193429b801714b60e5400d8b410c76060400e8aa1005e2e6c30a84e31202061c08a813f0eea0b640e981030af201ac5c4402f8302125c27a815d094e15640e98313061e10ec36d8375046d00761bc8b6714b60e544ff81b10c9a14dc101808b012e03841348b9b0d66169c30a84e3039e131c351401b94b627fc25b861517360d1404b8aa0802f018c0f1808316822e6c480813f068a306c5504007800a00ec0108b9f000e296c1bc8b67131a2b64359867b0c9a06d416c89ff072a14dc3a5813f06e218341a9801b1541001e002800703d2016c0ac4007800a00ec010898d10da21a4003809d06a62a82003c159000b001c00b800b007600141bc89f5070e13a400e8065115a00bc13e81b300de280c0b68a0b069e26f404b8a0f1ace1cdc39c873b0206362c38585ef090a36640e780df098a105c1048a0880df002c1a189e9030202340e98319069e0a244de4065870e002c0de82d10dee075455b85250a4e29e45078a09063a280a017c01d000e005c00580631ea900760038017013d001e17d803b002e2804002837916d2007413e802f00ca2d0c0c0818d072a06c4295886f10e613a42a284890e6e1ce439d813f02061b8c21e870b0c7e36640e78267038a241407480eb098a05cc01481d30ce2031c0038b8b0d161a0c34c8b29029e13941d884750c2218641fa83f30e9a16ac084406581b62da2017c017007600141bc8b69003a09f41ca8a011c0a263a00ec017140200740178b4300c624141ea817d0c760e7c0db804b171611ec01d800506f22da40d8887507fa0c4c0518b9d08d22e4c187852b10e213a42a287370e721cec371843d0e621c2c0e181c5016217840328aa300de0eca032c39f0c7636241fe82e902fa04a413482a51d6e021c3238d951d2a368a025c63b02fa13dc7888461094e08bc28b85a11b4500be00b804b120a00ec002837916d200740be8a01036214ac274854504ae1cdc39c873b172610f438581c3038a04fc0588065173a00bc249813f072218cc274853d0406253c5c586e30bc20a94135835b064e132429f88f880cb13a429c831d171611ec05a8b990bc22042025c01d002e280401d800506f22da40d881e30a5613a42a28739087a070c09f8c1b005f0d14551401d802e263c500803b000a0de45b481b10a5613a42a28739087a0714058801d120a07a46e58b9306a60d1c5518b43040606240ff85e101560a9200ec03b000a21c443a8347168602741a98aa2802f007400b852909d200ec4b087370e721cec3a181030cf61cc437c802f00960d5c1c081bd00ca079c02b825080cb14a44b087390cf61c2430683a50c9a0d5c39d870b0e6e1b8c081800b09d20e1c1a7864103aa01944d581b30c8501960ae843b012e0c5403282791371025e0ae84f50406022c06684a48097002c1a1804b138637444e0404b8686002c1bc89a713b60d3c02b838f030226d40f38203011609a437d85a713e2185472889cb0c8900be0058096803b005c005852912c21ce43a1867b0df200bc025835706860e94384860d003a026403183d5014606f445440a3873e0cbc31d817d092e13d421d84a704f2011a04cc00b056e03d4041875b1145012e0178017001600ec1a1804b1ba206b2025c961002e002c1a1802f02fa1ce433d87370e2a1f443e789db073e0f5431d81b7069e26d478889ed008e27c40c385050c8e368c2f2844d0bde27ba023c229073e0ff4174863b02fa125c27a80ff09020b8c2038da30b3e1164652402f802e00bc1ab83430702011c1cf818907aa02640f4804a8133102c0fa800b013a0d441a7890e808f002c1f0402f801600ec1a1802f138610144e0402f80160de41a88916802f00ec0108379002e00bc4f589a90c9a06cc1ca85c312c21e4c07787371232125c27a815d02061b8c0c781cf06be27740b482d90c7603342ac402f802e00ec01083790a52258439b87390dc610f4023818d005e026432681b10f7e395416182cd01620e1421c85d11d6e0ff204cc03b00420de400b8047005e06344b0873b0e621ce433d8d8b087a1cdc081852909d20bec5248b2d035e36ac31d8181038a04fc05880a303ce23c40e080e31b9602645b28b8103a2170c32e848d0286131c189830f0c9617442ba873d0a6a1912051c9610e7210f400b803b00420de45248dab0a5206bc0e28029027e011c0178b2d0302210c423873b0e161cc433d8d8b09d2041c0e98b5f01462a2c2d7806501322d942e1865d091a139432286490c9615d4263863117021d1c3458b2880cb060431d849709ea120478b855907a2019418980a681470de45968843108e06344b0873b0e621ce433d8d8b09d20bec119808b04060334134809916ca169c2e1865d091a1914324864b0aea0d5431886e0805f06344b08739087a1cdc37181030a5214f417d8323005e10e432681b10d6e38743df80bd1c56395445b81ef06c20b3452c87ed0fde18343078613016200a416c8bb704d617042e884b50d9a) (q (ReplayFast.packedGroup 6 0x22c0c08005005e019403583ff0736059c2fa812181c203bc134411d8016001408381e71b1a273c1078a7882370014517800b1345020e3aa8af10c760ffc03680828233002c0038b9e80bb15bc1f685930dfd00860968ea30255007e02e801e800300040104087810e008201dc03b004101e603c8020822f04c401040e981d2008208ac2490041033e067802082270a84010410d840a0082085c2a30041042614f802081ff0a6c01040fb853a008207cc299004103de13a802081eb176c01040f38bc20082078c2a5004103be103802081a7177c010406b850601aa065c0cb004102760698020812f0274674830119dd00060008096813f000404f40878002021a047c001011d03ae000819480b7000402d40e980020872071c0010d1900c6000803081c3000448d40cf8002033a06dc00103550366000818281ab00046e040d1800236a2064c00117f5031e0008d96817f00042b4401f8002007a05ec9d1000e28c202cc00109a601640d58d9b003d003e0078307051501c605e830700e102f663382fd18c1003e0078c708177091c1298be8816f02dc36a8bca816f0bf41848bd4815f0bf41848c42813b0c2417e8d2a80ff01fc18582ff1aa501fe6468301190901ee68183011a1900be017881f00f60d343d2407b805e207c19e80af1055015e1988064805f0d2404e40158b8a018a004c01500f600240d040119622002c4eb400980020044004400180ca00bc20580010ac6159c2aa873f1e560d0406f80b703ce015c3f787d500fe20b205bc0011e5600bc003833e80af002c02b87c2816b05dc09740b380160e3c4d14021800a008425089be8043002c01040af8c76060475740ab9722002c50340a796220d2c550409d903e002c3e3409783ee395a048c139077101fe0bb8b8080e30bfc649400f86123182003c00b000a01fc0038f2b00e2003a043c21d00f20272038c07f000e021c002856103723cac03880970016024427a80b28123166446a8f2b1e41001e03f80050a56002c04880a708e6151c39b8715015e05c4003800f96860cf45894007810e01c427a852b0122029c23985470e6e1c5403f81070502037c057800f0016001c00280ab00ce05c4059c0a3048502be053807f00e200142b081b9092e002c2828413082a148429c8b0b1bc62e4a055c1711d1e2c2419e8b38814f01fc0488107050201c4007800b000e001404384f5092e2c345cc833d01462cf45c683ff0902019c2cf409180fe0014043807109ea125c00588f50502241446a88ff01be258419e8de30e6e238c282871507fe1c0c240407f800a003c0058aff0ac202445b185ef1b4601fa048c005001e002c57f8845010e01c427a8091020e029c5af806716c2028c5b440a7801e002c0438071000a2bfc04887410e6e1c541e98b69001e002c57f8de30a0a19da048c849108a23c4122839f00ff0cf45964071810e002c05581b9073a23d4140865701be029c0028ec10c5201c42f78f2b17f22dbc26884d50cde14ec121852108f2043422b82af1aa901c605580870e821cdc38a800b000a3b0405388f50502037c32b839d00e202b45878b9508f2105419e8171167d01c63a087430d2e1cec39887391b161cdc38a84e9010e002c2e48df1091a01c409f8b13075e11cc11286450b4e096453b809100fe2c22053c0ab010e23d400280a68157003c0058b6916ca05340028afe80ff120c282807e80e3002c03840a7801622a446a82130b9501fe295807f0a89019e1ee8066814714ac16a4071961a05345cc406789ee121c29c83bb09620144220880d00e2019a04fc17d1c75003e1ab806480130024009800e810f001403e808703d21af4032409d840e15a204cc5c11b4209ca04bc4970c49021e002807d010e00142b08189073e18ec6d185e5012e06e46f380df01ee046c1a6800b13121d0402487370e72261c38a8d8b1be2262c24b85390a42104c2268e7f1309025e043834d001625e400580871cca263a043c0050016257c7818065073a06e4005800512be1a7439c8d8b0e6e1c542b081890c76368c6f385e501be03dc08d8b0d00922c2c5898dd7161e125c29c8e7f0a42333458440838bde2c32040c12103d101fe39c867b030d01461d6805080fb3cd44c140798cb617a203bc295052500d608e803480df0014721406b800a0e0a032c00506fd003e007816080c71544283405b80fa367a028c15b0101012e24e817a8093149c35c404788ea23ea01dc5e101a6122c064402f8fbe002c436401d9682002c4f3401b8bf208da00bca5b001626b2003c1f903ee0cc44224005802e001c0058005069e26ea00bc03b000e002c00289c7000a001c00b801b0c7606047578dd1001628443ef89f3070e00744558ec505a226b41cf83d5036e012c02383a3038e283200ec00b1ba227cc1018063011626b404b82690e92283200dc00b078d005e003800b000a1ee2003c005173e00ec0108007002e240c1bc8b670c9a27fc29b801b14b618fc65182f90d6602e409f867b172239441b882711735006e4ff837916ce06c4326853710da21a40be801b073e0f5403f863b07fa06dc16c8313061e012c0518b890b9a2e6c30a81870c0204543ba877d0ef602c405c86e30e2a1c34392873117220d8c251826b057e0b041d78d57172e02bc00e8aa1156a119c5e0401d9b12007c04380488037) (ReplayFast.packedGroup 6 0x229a022c2fb0351006e035801b009a00ac07f809709860a9c67082ab05523154649814919fd006e015801b1a0e342c11f84c300aa34243208d050692011433f86d900ae041c0878c9300ba2fb2022c5bd1a1615cc11f85d500ee108c2158d01008a01ea02bc2d7046608f415c8ce10b36315202ac02b1a1617d43208d0480570154026806b003603f417e8309047e34dc0158577048e3a443628daf00ae01a41958061001609ec62d4069821e331c02e8c0080c315dc1238e910d8a36bc015832b00160e840628cc71a8610ac2868d4c80af15dc1238e910d8a36bc01581070656002c062827b198e10ac62d81231a99015603582fd061208fc07f84c3012e015402b82ab18b6047c6634057842a0aac62d405580d60194211801b01fa03fc04b85c10986091c2bb83570007175404c875900061b0412a404d815e023201dc0650022015402b83ff0736179401d80071bce27ec06f89610c2e1cdc2e187150a0a1144239834d114e076c48c403b80ca015c1ff85e50022258430b87370b86040c38a85090a0a00ec05089a901da3b740e6403b8022185c2e1850900ca015c1ff85e50a520d3475a803b125e0b8444c804d1311015e02f89dd00ae2cf202ac06500be14a401680111e5617bc4ee8055069a1d046f186171d6a037c4b587390e76142459f869109f613d421e867b16762ce40e2865d08ea028c21689d911c6169c5f9405580220cf4008800700aa06bc26f834d167e1d0430b8b8112d61ce40af816909ea04fc64d834b03ce069c0458a8080af0044003805500ae13a43a08de30c2e2e0439b87390e76141427784c5098e1c5433d87311d1e11ac22a86450cba0d2c399405f867a004202bc011000e03b402ac33d147900ee003806507fe17942f7803b015a09dc5ca80ed009100ee1ff839b000e125c27a848107fa0db401d81e701ce116c6268c4b0552313a01dc39b07fa125c27a848103760ffc2f585f50bca18ec01d80570c760e6c1ff802d000a00bc178836d00aa1cfa02bc3d1000a00bc05881090196033c0e280d500c21a9411c82650e2a2a741db8a9a80ab13d424b818101e203bc330403b89ea125c0168005005e00ec04781150a720f041b282f101d50006063800106ed00b60328005005e03d4069802d01a23cba01cc4f500721dac5f7402d80360d9c032401b8bf2044c02f801b000a17c4016849b00a900b608980fb00ae00b42f88011012e0ab4034408d984e0c0461540699a120c04687405d833207a2016c011022603cc00d8057021630942fd8cf50bf233dc2f88cfb09860844679802d08520d2c02e405f8be2015c07d811300be01a467282a719d901a615982ad19b9017e6738cdf057a33ea02bc08d00be15c407d81130216004426180af012e092c0158e9101361b146d78057020e0cac00580c080af0234002802f00ae164404f40578036044c02f85a700ae09a401b82630216023400884c3015e15c41258e910d8e1bb42d883e300d2065c0ce8113002202dc002802f03fa027e36680e880af0014085811300be023400884c3015e03ec04b857104963a4415686c70dda03cc01780570bf617c436680e90b2216c404f8d590602352a04fc11108ea2302046c5f1011a001400d849b00be169c08980558726015413480951d99015602a822e811b044c02f85a704c6023400d813f01f617c403283ff0662045a04ac3ff00c90236127805f8226001404685f900be08cc04a809f049a091c5fe409f87263a7a04ac0950021017e2fc805f0022027c1818d3f01f634cc15685f11ab5027e2fc80fb1a6a349c15685f11a9d025617e83091aa1017e2fc801b01e603ec085801104220bf469a8d2700be17cc1568d4e80bf352461f8d45013e34d202ac02f00be0154134809503fa129c30180e8812b12ac314408d8bf2004404682fd1a690236008808d05fa346a046c08d0036034c07980fb002208d404a809f054e349c18180b2813f0444015857d085207ac19586c5001636bc062409581f6042c61982bd0be2311a046c5f90ba2023469e8d38811b02342fd8d1e811b03ec15382b31a5e17cc6984057812a2a8200dc01b01f6015a00dc5fb00ca044c008801b03ca01c200dc0b50036060424d80051cf218a430180cd09ea129c1cd83388037044c08d80dd01e6044c08580bb011a3a7400d809e817700442f6812b045602ec070800b067a2a0205dc23d01750376089810b0236008404580dc823700440f38070816b044c11f8010813f027c070800b14322a0454d8a99072e02d208bc09f01c2002c50c8c411501038603a89b6817b031c1bb40b39a5a12bc6994047977e11e402340a180ea27ea04fc0751541020e5cb8075869200460028011000a01d404f88d500ca195c050811b162614a44b087370206020a04fc09f000e046c0d7852b000a01d458989610e7210f40e280b100d601944b087370e2a040c2748e1f15e20ffc79585e5161a26840768b0b0dae045426283af08a611543b0846f08262c3c25d8b088143001c04fc075000a273203ac0b3069e002c002802f032226c404f85611bd20f546d182270bde17c4032806b050201d41b68e7501c203bc078409f869e002c00289b106a2244c0c880b3039600bc1e281e307f20514050809f139e04fc4ea8151022e02f2059c34f06a2002c0028191122626c4059811d1142))) (q (ReplayFast.packedGroup 6 0x14032800b000a003403283930006054c18b80f9021a03bc000802f001e062c03e4009800600040488008801f036c05e40098006002403280030086000400281370c5a0004002800b873601f2004c06b01f1000e000800500fa000c004800d04d200dc03580010c76002c03280050cc60614364400b805a001407883cf00ca04dc1cd862c80070044032800306da01c2001c00f00d60044038802d0006005c636400380ca0d5c00a800d0466004400280130006002c30386270c52162c24f80331955000e2bb85c100050056008830718c9004e032836700320054009401980ca0d9c00b82a918d1005e1838010802b0044002800b0c0e189c2fb858b195a109c65540138022004c1838c6280270aa41568cd0801f3244007806506ce0db464a82a9191d003e0388010801b0004011400b99660c34631400780020014004807d035206241cf8005005e0194035807902ce0482000c00d000a003c03288f5050205f4607800b000e0e742b08119037201ac016802f0012004475a8b9b092e13d40008013012a025c5fc80550c6a18e400a834500ae021c131401589ea0d2c02b85ff04c6248c247815317e1004e3328f4a80030014004800f00ca01ac0068007001604640be80111d6a2e6c27a861711ea0a04481802f00ce004c055804d01720024002802f00ca05f427a801311ea019c1ce802d00320dcc0008bf907b617dc33680f1188a0c5c1984001873a06e401784d50c6a18e474c800106620efc33680530819004e76b806906ba0efc068400d801e01ac032800b0022001400680950c760e6c78c8f2b0bca004c00a803b09d229745cc857f18ee03b409f8b9d00920ff45c982f1165500562f28f2b0736002c0178b9f002e2e5c75a861701da2e6c24b84f507fa120417883d10e7e0054055841508aa1c5c0af813f019a029a00ac3c10229004e0058005005e00440f380e7020231440098b9f002e240c5cb8eb5004a01ec00f8b9a802700142b0806b001614ac01d8a5d00262412006c01b001e01ac005801500d6002c0068065000a00bc00881af0392007401d8b411736009c0418029013202aa014c15b0cde00c41ef80da804f00440d781c900162e6c002802f00ee00945c4801f80ce02aa00ec1af00162e7c5a184e904ae05dc36b8b9301be03943488b988037003c035800b003600745cf8b4302ee007c23f8b80803b003c005801d00be2d0200fc02d0012117a00ec00f00d6002c01d401b801e01ac005801584fa00ec52d400f80ea003a009c06d1731003e0358028801b007c008400980120034303806e801b002400e80a1000a00bc032806b06de0db41b3802d0bfa17d407883ff0cd6254c26684d90c6a18e40688e991ac207ec04284190842004c006843706f6035c118800f0b2e022401c81d3006a0e32007c005005e0984045805b001d00260508005005e019403585f50ac2002407b836901a219aa004c0650bea0ffc00285610bfa01ac016801d014200bc1988061007e10bc1b5801500de0a4403e80050c521584035802f09ea04f400d80cb013a033c004812502fe0f6c1ac8261004d006e002862909ea019401780110236027c03a84ad1e421484052804100a2011a004c02f0012033a00ac0650662004411f803d002a00ac0cd801a805700ac0084015802201941ff80150b6e020201fc66701a20ddc28e81fa802b004411f86cd00ca0ffc002856100d600b400a85b3010100560178015017d00e600282f51ac204ec0e9800e80470114008402198d231941548c62803f01d4790401d8bea001400e825f00ca02541b3842f099a136431a8d61034e01f200ec06b021203e400280a1005e007402182190a66097403285fd0bea16dc2d980c90662025401f802300de13c4314855d0ca613d4256815506d6038c01080590152007c26d40218042079c158402381f20cc4002802f0192010c01686cd00ba021c0fd84ff010a1474210803906ee05943338023009500fe002807c8047001401c819b007e04141584015810a0054031826d0096059200ac533026e00540b1401d80ca01ac07c8357004601bc14886050bfa17d41988653012a0e141b5801c805327fc01d8a00803b0d5c01180050c5213c4084825f005e004403e8081069206845ff84f5027a04342db81e709b600840b480590a720cf44ee8011000a0cf41218a3d003a04bc59c4023821200b407c8011011a01fc146809b17861b3c36886d31b6a36b43428daf0cfe00a4008802d00fe03e414685c10212023404d800504be023c01183010bae320c347825d0ad5008e13f8023021e030c211842b085a0ad40498c888053004407c828d0212023404d802d00fe001412f86890052023c18582ff1802351c129810f03261a3c039825d009e3472046c08d043500ae0f2801b803600ac64e400f8022079400740a1814217d404a40a18b6a0204008409f8022079c3434099835e0b1204bc8d316dd006e180801a811f023c18582ff1a6d023e640830118fd023618582ff188501360ba804d000e05ac0554089899a13542048e38810b143c10b4081869229f202bc0571541011e002802f008e01ec0188089015501ee5dd847b1229016e042805b01b101e66f380810d7901de238828680d303d403c406183b203c202ec0e9017e16d42ff4057800e26da02acb41000e2772026c903000e) (q (ReplayFast.packedGroup 1 0x3e4002800b00420c2c6618cb30552334a005c01100160c2c004800301f231946318669055a31ba005c005000603e46618cb30cd20ab466d40058002) (ReplayFast.packedGroup 0 0x800703ca01ac00480030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23661 : (runProg 6 (evenMask 217) (s23661,get4 s23661 0) p23661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 18] [40] 0 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6373 := (m.poolC false [18, 33] [40] 0 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6389 := (m.poolC false [18, 54] [40] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s23661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R (R (R Z5155 u78 78) u96 96) u126 126),Z908,Z908⟩,⟨Z1875,Z6837,Z1875,Z1875⟩,(R u49 Z2902 49)⟩,⟨⟨Z176,Z4628,Z176,Z176⟩,⟨(R Z1094 u87 87),(R Z5353 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u120 Z2081 120),(R Z7236 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3347⟩,⟨⟨(R Z350 u87 87),(R Z4862 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u28 Z1311 28),Z5600,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 Z2306 45),Z7437,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3635⟩,⟨⟨(R u107 Z548 107),(R Z5007 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R Z5745 u112 112) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2551 113),Z3881⟩⟩,⟨⟨⟨Z35,(R Z4432 u96 96),Z35,Z35⟩,⟨(R u23 Z954 23),Z5210,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u109 Z1936 109),(R Z6929 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2982⟩,⟨⟨(R u65 Z225 65),(R Z4755 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1139 94),(R (R Z5377 u96 96) u112 112),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2175,(R (R Z7308 u16 16) u88 88),Z2175,Z2175⟩,Z3432⟩,⟨⟨Z384,(R (R Z4916 u78 78) u112 112),Z384,Z384⟩,⟨(R Z1357 u92 92),Z5632,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7554,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3708⟩,⟨⟨(R Z612 u92 92),(R (R Z5049 u112 112) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1630 28),(R Z5802 u112 112),(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u113 Z2614 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4508 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5251,Z996,Z996⟩,⟨Z1991,Z6988,Z1991,Z1991⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z268,Z4791,Z268,Z268⟩,⟨(R u23 Z1163 23),Z5445,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2220 43),(R (R Z7340 u16 16) u88 88),(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z3491⟩,⟨⟨Z460,Z4941,Z460,Z460⟩,⟨(R u28 Z1419 28),(R (R Z5667 u96 96) u112 112),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7683 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3763⟩,⟨⟨(R Z693 u16 16),(R Z5090 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R Z6269 u16 16),Z1774,Z1774⟩,(R u49 Z2688 49),(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4564 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5283 u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2046 u111 111),(R Z7173 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u23 Z306 23),Z4838,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1278,(R (R Z5471 u96 96) u126 126),Z1278,Z1278⟩,⟨(R u43 Z2244 43),Z7400,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3585⟩,⟨⟨(R Z506 u78 78),Z4982,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5709 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2517 113),Z3830⟩,⟨⟨(R Z776 u111 111),(R Z5130 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1833,(R (R Z6767 u16 16) u88 88),Z1833,Z1833⟩,(R u120 Z2776 120),(R (R Z4184 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R (R Z5170 u78 78) u126 126),Z923,Z923⟩,⟨Z1885,Z6869,Z1885,Z1885⟩,(R u113 Z2930 113)⟩,⟨⟨Z182,(R Z4656 u112 112),Z182,Z182⟩,⟨Z1099,(R Z5361 u126 126),Z1099,Z1099⟩,⟨Z2088,Z7276,Z2088,Z2088⟩,Z3372⟩,⟨⟨Z354,(R Z4892 u126 126),Z354,Z354⟩,⟨(R u28 Z1322 28),(R Z5608 u96 96),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2311 45),Z7441,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3653⟩,⟨⟨(R u107 Z557 107),(R Z5014 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,(R (R Z5756 u96 96) u112 112),Z1575,Z1575⟩,(R u113 Z2555 113),Z4005⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z5220 u126 126),Z971,Z971⟩,⟨Z1956,Z6942,Z1956,Z1956⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z4762 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1150 23),(R Z5401 u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2195,(R Z7321 u16 16),Z2195,Z2195⟩,Z3454⟩,⟨⟨Z401,Z4924,Z401,Z401⟩,⟨Z1397,(R Z5641 u126 126),Z1397,Z1397⟩,⟨(R u45 Z2332 45),Z7584,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3716⟩,⟨⟨(R Z616 u92 92),(R (R Z5063 u78 78) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5826 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u60 Z2636 60),(R Z4084 u96 96)⟩⟩,⟨⟨⟨Z87,(R Z4516 u96 96),Z87,Z87⟩,⟨Z1001,(R Z5258 u96 96),Z1001,Z1001⟩,⟨Z1995,(R Z7054 u16 16),Z1995,Z1995⟩,(R u45 Z3111 45)⟩,⟨⟨Z273,Z4802,Z273,Z273⟩,⟨(R u23 Z1203 23),(R Z5449 u112 112),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2225 43),(R Z7370 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3498⟩,⟨⟨Z472,(R Z4950 u126 126),Z472,Z472⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5675 u112 112),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7718,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3771⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5100 u78 78) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1779,Z6306,Z1779,Z1779⟩,(R u113 Z2720 113),(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z152,(R (R Z4570 u96 96) u112 112),Z152,Z152⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5298 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2050,(R Z7180 u16 16),Z2050,Z2050⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u23 Z314 23),Z4842,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1284,(R Z5494 u112 112),Z1284,Z1284⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7412,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3595⟩,⟨⟨Z512,Z4991,Z512,Z512⟩,⟨(R u94 Z1494 94),(R (R Z5715 u96 96) u126 126),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u113 Z2521 113),Z3859⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5136 u78 78) u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1841,Z6779,Z1841,Z1841⟩,(R u120 Z2816 120),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R (R (R Z5185 u78 78) u112 112) u126 126),Z928,Z928⟩,⟨Z1889,Z6906,Z1889,Z1889⟩,(R u60 Z2949 60)⟩,⟨⟨Z187,Z4734,Z187,Z187⟩,⟨Z1107,Z5366,Z1107,Z1107⟩,⟨Z2102,(R (R Z7295 u16 16) u88 88),Z2102,Z2102⟩,Z3392⟩,⟨⟨Z369,(R Z4906 u78 78),Z369,Z369⟩,⟨(R u94 Z1339 94),(R (R Z5612 u96 96) u112 112),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u109 Z2316 109),(R Z7489 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3675⟩,⟨⟨(R u28 Z573 28),Z5023,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u23 Z1583 23),(R (R Z5763 u96 96) u112 112),(R u23 Z1583 23),(R u23 Z1583 23)⟩,Z2575,(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u87 87),Z5239,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1967,Z6960,Z1967,Z1967⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z247,Z4772,Z247,Z247⟩,⟨(R u23 Z1154 23),Z5431,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2202,(R Z7328 u16 16),Z2202,Z2202⟩,Z3460⟩,⟨⟨(R Z405 u88 88),Z4928,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1408 u92 92),Z5655,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2336 45),Z7624,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3735⟩,⟨⟨(R u45 Z628 45),(R Z5075 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1742,(R (R Z5855 u112 112) u126 126),Z1742,Z1742⟩,(R Z2651 u56 56),Z4098⟩⟩,⟨⟨⟨Z113,Z4530,Z113,Z113⟩,⟨Z1005,(R Z5263 u112 112),Z1005,Z1005⟩,⟨Z2020,(R Z7062 u16 16),Z2020,Z2020⟩,(R u45 Z3125 45)⟩,⟨⟨Z286,Z4826,Z286,Z286⟩,⟨(R u23 Z1209 23),Z5458,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2233 107),(R Z7374 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3524⟩,⟨⟨Z484,Z4958,Z484,Z484⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5685 u126 126),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u113 Z2507 113),Z7725,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3794⟩,⟨⟨(R Z748 u16 16),(R Z5119 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,Z6381,Z1784,Z1784⟩,Z2734,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4582 u96 96) u126 126),Z161,Z161⟩,⟨(R u23 Z1057 23),(R Z5317 u96 96),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z2056,(R Z7186 u16 16),Z2056,Z2056⟩,Z3321⟩,⟨⟨Z330,(R Z4849 u96 96),Z330,Z330⟩,⟨Z1293,(R Z5588 u96 96),Z1293,Z1293⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7423 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3615⟩,⟨⟨(R u43 Z522 43),Z4995,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1500 94),Z5726,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u49 Z2526 49),Z3866⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5142 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,Z6788,Z1856,Z1856⟩,(R u128 (R u120 Z2868 120) 128),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4363 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,(R Z5198 u96 96),Z933,Z933⟩,⟨(R u109 Z1924 109),(R (R Z6920 u16 16) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u1 Z195 1),(R Z4741 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1126 94),(R Z5373 u96 96),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3412⟩,⟨⟨(R Z378 u16 16),(R (R Z4911 u78 78) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u94 Z1350 94),Z5625,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 Z2324 109),(R Z7510 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3683⟩,⟨⟨Z602,(R Z5034 u126 126),Z602,Z602⟩,⟨Z1610,(R (R Z5772 u96 96) u126 126),Z1610,Z1610⟩,(R u113 Z2604 113),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z5245 u126 126),Z992,Z992⟩,⟨Z1986,(R Z6976 u88 88),Z1986,Z1986⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z262,(R Z4779 u112 112),Z262,Z262⟩,⟨(R u23 Z1158 23),(R Z5438 u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2206,(R (R Z7336 u16 16) u88 88),Z2206,Z2206⟩,Z3465⟩,⟨⟨(R u65 Z440 65),(R Z4935 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5663 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z7673 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3759⟩,⟨⟨(R u109 Z660 109),(R Z5079 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,(R Z6237 u16 16),Z1756,Z1756⟩,(R Z2678 u124 124),(R Z4103 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4536 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1009 28),(R Z5271 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2028,(R Z7095 u88 88),Z2028,Z2028⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z297 u78 78),Z4831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,(R Z5465 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z7393 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3551⟩,⟨⟨Z499,(R Z4964 u126 126),Z499,Z499⟩,⟨Z1477,(R Z5693 u112 112),Z1477,Z1477⟩,⟨(R u113 Z2512 113),Z7840,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3813⟩,⟨⟨(R Z772 u111 111),(R (R Z5125 u78 78) u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u107 Z1815 107),Z6742,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2763 120),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z167,Z4596,Z167,Z167⟩,⟨(R Z1089 u87 87),Z5343,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2064,Z7204,Z2064,Z2064⟩,Z3325⟩,⟨⟨Z341,(R Z4857 u126 126),Z341,Z341⟩,⟨Z1306,Z5592,Z1306,Z1306⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7430 u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3619⟩,⟨⟨(R u43 Z532 43),(R Z5002 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u94 Z1550 94),(R Z5733 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u49 Z2530 49),Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5149 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,Z6812,Z1862,Z1862⟩,(R u128 (R u120 Z2877 120) 128),(R Z4248 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4296 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z920,(R (R Z5163 u78 78) u126 126),Z920,Z920⟩,⟨Z1877,Z6857,Z1877,Z1877⟩,(R u113 Z2921 113)⟩,⟨⟨Z178,(R Z4632 u112 112),Z178,Z178⟩,⟨Z1095,Z5354,Z1095,Z1095⟩,⟨Z2082,Z7241,Z2082,Z2082⟩,Z3351⟩,⟨⟨(R Z351 u87 87),(R (R Z4863 u96 96) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1316,Z5602,Z1316,Z1316⟩,⟨(R u45 Z2308 45),Z7438,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3637⟩,⟨⟨(R u107 Z551 107),(R Z5010 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R Z5753 u96 96),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2552 113),Z3976⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4444,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z955 23),Z5211,(R u23 Z955 23),(R u23 Z955 23)⟩,⟨Z1943,Z6933,Z1943,Z1943⟩,Z2992⟩,⟨⟨(R u65 Z226 65),(R Z4756 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1141 94),(R (R Z5380 u96 96) u126 126),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2176,(R Z7314 u16 16),Z2176,Z2176⟩,Z3434⟩,⟨⟨Z388,(R (R Z4919 u78 78) u126 126),Z388,Z388⟩,⟨Z1360,(R Z5633 u112 112),Z1360,Z1360⟩,⟨Z2329,(R Z7574 u88 88),Z2329,Z2329⟩,Z3710⟩,⟨⟨Z613,(R Z5060 u78 78),Z613,Z613⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5805 u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2616 113),(R Z4081 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4513 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z998 28),Z5252,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1992,Z6990,Z1992,Z1992⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z270,(R Z4794 u112 112),Z270,Z270⟩,⟨(R u23 Z1164 23),Z5446,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2222 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3493⟩,⟨⟨Z466,(R Z4942 u96 96),Z466,Z466⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z5670 u96 96) u126 126),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R Z2457 u16 16),Z7710,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3764⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5091 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1775,(R Z6273 u16 16),Z1775,Z1775⟩,(R u113 Z2714 113),(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4566 u96 96),Z139,Z139⟩,⟨(R (R Z1037 u88 88) u92 92),Z5286,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2047 u111 111),(R Z7175 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u23 Z308 23),(R Z4839 u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1279,(R Z5479 u126 126),Z1279,Z1279⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7406,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3589⟩,⟨⟨(R Z508 u78 78),Z4985,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1491 u30 30),(R Z5710 u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2518 113),Z3848⟩,⟨⟨Z808,(R Z5131 u78 78),Z808,Z808⟩,⟨Z1837,(R Z6771 u16 16),Z1837,Z1837⟩,(R Z2785 u126 126),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4329 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R Z5176 u78 78) u126 126),Z924,Z924⟩,⟨Z1886,Z6870,Z1886,Z1886⟩,Z2942⟩,⟨⟨Z184,(R Z4668 u126 126),Z184,Z184⟩,⟨Z1101,(R Z5363 u96 96),Z1101,Z1101⟩,⟨(R u120 Z2091 120),Z7281,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3375⟩,⟨⟨Z356,(R (R Z4896 u112 112) u126 126),Z356,Z356⟩,⟨(R u28 Z1323 28),(R Z5609 u96 96),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2312 45),Z7442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3654⟩,⟨⟨(R u107 Z558 107),(R Z5015 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1577 23),(R (R Z5759 u96 96) u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2556 113),Z4008⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4474 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),Z5235,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1959,Z6944,Z1959,Z1959⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z4763 u78 78) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1151 23),(R Z5403 u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2197,(R Z7325 u16 16),Z2197,Z2197⟩,Z3455⟩,⟨⟨(R Z402 u88 88),Z4925,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1403,(R (R Z5645 u112 112) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2333 45),Z7586,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3718⟩,⟨⟨(R Z617 u92 92),(R Z5067 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5830 u112 112) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u60 Z2637 60),Z4089⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨Z1002,Z5259,Z1002,Z1002⟩,⟨Z1996,(R Z7055 u16 16),Z1996,Z1996⟩,(R u45 Z3113 45)⟩,⟨⟨Z276,(R Z4803 u96 96),Z276,Z276⟩,⟨(R u23 Z1204 23),(R Z5452 u126 126),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2228 107),(R Z7371 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3501⟩,⟨⟨Z477,Z4954,Z477,Z477⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5678 u126 126),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u49 Z2496 49),Z7720,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3773⟩,⟨⟨Z724,(R Z5115 u78 78),Z724,Z724⟩,⟨Z1780,Z6342,Z1780,Z1780⟩,(R u113 Z2725 113),(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z4571 u96 96) u112 112),Z158,Z158⟩,⟨Z1042,(R Z5301 u126 126),Z1042,Z1042⟩,⟨Z2051,(R Z7182 u16 16),Z2051,Z2051⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u23 Z317 23),Z4843,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1286,(R Z5497 u126 126),Z1286,Z1286⟩,⟨(R u43 Z2249 43),Z7419,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3596⟩,⟨⟨(R u43 Z516 43),(R Z4992 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1495 94),Z5719,(R u94 Z1495 94),(R u94 Z1495 94)⟩,Z2522,Z3860⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5138 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R Z6781 u88 88),Z1847,Z1847⟩,(R u127 (R u120 Z2818 120) 127),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4352 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z5195,Z930,Z930⟩,⟨Z1890,Z6915,Z1890,Z1890⟩,(R u60 Z2957 60)⟩,⟨⟨Z188,Z4736,Z188,Z188⟩,⟨Z1108,Z5367,Z1108,Z1108⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3393⟩,⟨⟨(R Z374 u16 16),(R Z4908 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u94 Z1340 94),(R (R Z5615 u96 96) u126 126),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u109 Z2317 109),(R Z7506 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3677⟩,⟨⟨(R u28 Z579 28),(R Z5027 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1584,(R (R Z5766 u96 96) u126 126),Z1584,Z1584⟩,(R u49 Z2576 49),(R Z4041 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z5240,Z989,Z989⟩,⟨Z1968,Z6966,Z1968,Z1968⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z249,Z4773,Z249,Z249⟩,⟨(R u23 Z1155 23),Z5432,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2203,(R Z7330 u16 16),Z2203,Z2203⟩,Z3462⟩,⟨⟨(R u1 Z408 1),Z4930,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),Z5657,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2337 45),Z7625,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3739⟩,⟨⟨(R u45 Z634 45),(R Z5076 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1745,Z6006,Z1745,Z1745⟩,(R u120 Z2661 120),Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4532,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1006 28),(R Z5266 u126 126),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2021,(R Z7065 u16 16),Z2021,Z2021⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z289,Z4827,Z289,Z289⟩,⟨Z1215,(R Z5459 u112 112),Z1215,Z1215⟩,⟨(R u107 Z2234 107),(R Z7375 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3525⟩,⟨⟨Z488,Z4959,Z488,Z488⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5687,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u113 Z2508 113),Z7728,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨(R Z749 u16 16),(R Z5120 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),Z6389,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2754,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z4583 u96 96) u126 126),Z162,Z162⟩,⟨Z1067,Z5340,Z1067,Z1067⟩,⟨Z2058,(R Z7190 u88 88),Z2058,Z2058⟩,Z3322⟩,⟨⟨Z331,Z4850,Z331,Z331⟩,⟨Z1301,Z5589,Z1301,Z1301⟩,⟨(R u107 Z2270 107),(R Z7427 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3616⟩,⟨⟨(R u43 Z525 43),Z4996,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 Z1501 94),(R Z5727 u112 112),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u49 Z2527 49),Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5143 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R Z6794 u88 88),Z1858,Z1858⟩,(R u120 Z2869 120),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4364 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5203 u112 112),Z934,Z934⟩,⟨(R u109 Z1925 109),(R Z6926 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z200 1),(R Z4746 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1129 94),(R Z5374 u96 96),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3417⟩,⟨⟨(R Z379 u16 16),(R Z4913 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1351 94),Z5626,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 Z2325 109),Z7517,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3684⟩,⟨⟨Z604,Z5036,Z604,Z604⟩,⟨(R u127 Z1611 127),(R (R Z5774 u96 96) u112 112),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2605 113),Z4056⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4493 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5247,Z993,Z993⟩,⟨Z1987,(R Z6978 u88 88),Z1987,Z1987⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z263,(R Z4782 u126 126),Z263,Z263⟩,⟨(R u23 Z1159 23),(R Z5441 u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2212 43),(R (R Z7337 u16 16) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3467⟩,⟨⟨(R u65 Z446 65),Z4937,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1416 28),(R Z5664 u96 96),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7676 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3760⟩,⟨⟨(R u109 Z663 109),(R (R Z5083 u78 78) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,(R (R Z6245 u16 16) u88 88),Z1768,Z1768⟩,Z2681,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4548 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R (R Z5272 u96 96) u112 112),Z1018,Z1018⟩,⟨Z2041,Z7126,Z2041,Z2041⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z298 u78 78),Z4832,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1266,(R Z5466 u96 96),Z1266,Z1266⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7395 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3553⟩,⟨⟨Z500,Z4979,Z500,Z500⟩,⟨(R Z1487 u30 30),(R Z5696 u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2513 113),Z7846,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3816⟩,⟨⟨(R Z773 u111 111),(R Z5127 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u107 Z1819 107),Z6758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2764 120),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4604 u112 112),Z172,Z172⟩,⟨(R Z1090 u87 87),(R Z5347 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2067,Z7216,Z2067,Z2067⟩,Z3326⟩,⟨⟨Z344,(R Z4859 u96 96),Z344,Z344⟩,⟨Z1307,(R Z5593 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z7431 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620⟩,⟨⟨(R u107 Z542 107),Z5004,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z5736 u126 126),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R u49 Z2531 49),Z3876⟩,⟨⟨Z904,(R (R Z5150 u78 78) u96 96),Z904,Z904⟩,⟨Z1863,(R Z6823 u88 88),Z1863,Z1863⟩,(R u128 (R u120 Z2880 120) 128),Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4305 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,(R Z5166 u78 78),Z921,Z921⟩,⟨Z1879,Z6863,Z1879,Z1879⟩,(R u113 Z2924 113)⟩,⟨⟨Z179,(R Z4644 u126 126),Z179,Z179⟩,⟨Z1096,Z5357,Z1096,Z1096⟩,⟨(R u120 Z2085 120),Z7244,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3353⟩,⟨⟨(R Z352 u87 87),(R (R Z4866 u96 96) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1317,(R Z5603 u112 112),Z1317,Z1317⟩,⟨(R u45 Z2309 45),Z7439,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3641⟩,⟨⟨(R u107 Z554 107),(R Z5012 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R Z5754 u96 96),Z1572,Z1572⟩,(R u113 Z2553 113),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4452 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5212 u96 96),Z960,Z960⟩,⟨Z1953,(R Z6934 u88 88),Z1953,Z1953⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z4757 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R Z5385 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2177,(R Z7317 u16 16),Z2177,Z2177⟩,Z3451⟩,⟨⟨Z390,Z4921,Z390,Z390⟩,⟨(R u28 Z1362 28),(R Z5636 u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2330 45),(R Z7576 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3713⟩,⟨⟨(R Z614 u92 92),(R Z5061 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5809 u112 112) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2617 113),(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4514 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5253 u112 112),Z999,Z999⟩,⟨Z1993,Z7025,Z1993,Z1993⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z271,(R Z4797 u126 126),Z271,Z271⟩,⟨(R u23 Z1166 23),Z5447,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2223 43),(R Z7347 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3495⟩,⟨⟨Z470,Z4943,Z470,Z470⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5673,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7713,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3765⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5092 u78 78) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1776,(R Z6286 u16 16),Z1776,Z1776⟩,(R u113 Z2718 113),(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4568 u96 96),Z141,Z141⟩,⟨(R Z1038 u88 88),(R Z5290 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2048 u111 111),(R (R Z7176 u16 16) u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z309,Z4840,Z309,Z309⟩,⟨Z1281,(R Z5486 u126 126),Z1281,Z1281⟩,⟨(R u43 Z2246 43),Z7408,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3591⟩,⟨⟨(R Z510 u78 78),(R Z4986 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,(R Z5711 u96 96),Z1492,Z1492⟩,(R u113 Z2519 113),Z3854⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5132 u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1838,(R Z6773 u16 16),Z1838,Z1838⟩,Z2787,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4330 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5178 u78 78) u112 112),Z926,Z926⟩,⟨Z1887,Z6871,Z1887,Z1887⟩,Z2946⟩,⟨⟨Z185,(R Z4676 u112 112),Z185,Z185⟩,⟨Z1102,Z5364,Z1102,Z1102⟩,⟨(R u120 Z2094 120),Z7288,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3376⟩,⟨⟨Z359,(R Z4904 u78 78),Z359,Z359⟩,⟨Z1327,(R Z5610 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7477,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3658⟩,⟨⟨Z565,(R (R Z5016 u96 96) u112 112),Z565,Z565⟩,⟨Z1578,(R Z5761 u96 96),Z1578,Z1578⟩,(R u113 Z2557 113),(R Z4012 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4476 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u87 87),Z5236,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1962,(R Z6947 u88 88),Z1962,Z1962⟩,Z2999⟩,⟨⟨(R u65 Z239 65),(R (R Z4766 u78 78) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1152 23),(R Z5406 u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2200,(R Z7326 u16 16),Z2200,Z2200⟩,Z3456⟩,⟨⟨(R Z403 u88 88),Z4926,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1404,(R Z5653 u96 96),Z1404,Z1404⟩,⟨(R u45 Z2334 45),Z7613,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3719⟩,⟨⟨Z618,(R (R Z5068 u78 78) u112 112),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u60 Z2642 60),Z4092⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1003 28),Z5260,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2017,(R (R Z7056 u16 16) u88 88),Z2017,Z2017⟩,(R u45 Z3115 45)⟩,⟨⟨Z277,(R Z4808 u112 112),Z277,Z277⟩,⟨(R u23 Z1206 23),(R Z5454 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2229 107),(R Z7372 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3517⟩,⟨⟨Z478,Z4955,Z478,Z478⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5681,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u49 Z2505 49),Z7721,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3774⟩,⟨⟨(R Z746 u16 16),(R (R Z5117 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,Z6369,Z1781,Z1781⟩,(R u113 Z2726 113),(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z4572 u96 96) u112 112),Z159,Z159⟩,⟨(R u23 Z1044 23),(R (R Z5305 u112 112) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2053,(R Z7184 u16 16),Z2053,Z2053⟩,Z3317⟩,⟨⟨(R u23 Z320 23),(R Z4844 u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1287,(R (R Z5501 u112 112) u126 126),Z1287,Z1287⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7420,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3613⟩,⟨⟨(R u43 Z519 43),Z4993,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1497 94),(R Z5720 u112 112),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u49 Z2523 49),Z3861⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5139 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z6782,Z1849,Z1849⟩,(R u120 Z2819 120),(R Z4214 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4361 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z5196,Z931,Z931⟩,⟨(R u45 Z1892 45),(R Z6917 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2958 60)⟩,⟨⟨Z189,Z4739,Z189,Z189⟩,⟨Z1111,(R Z5368 u112 112),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7299 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3395⟩,⟨⟨(R Z375 u16 16),(R Z4909 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,Z5618,Z1341,Z1341⟩,⟨(R u109 Z2322 109),(R Z7507 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3680⟩,⟨⟨(R Z587 u16 16),Z5030,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1586 23),(R Z5768 u96 96),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2579 49),(R Z4043 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z5241,Z990,Z990⟩,⟨Z1975,Z6967,Z1975,Z1975⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z256,(R Z4774 u96 96),Z256,Z256⟩,⟨(R u23 Z1156 23),(R Z5433 u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2204,(R (R Z7332 u16 16) u88 88),Z2204,Z2204⟩,Z3463⟩,⟨⟨(R u1 Z414 1),Z4931,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),(R Z5658 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7638 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3756⟩,⟨⟨(R u109 Z657 109),(R Z5077 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z6113,Z1754,Z1754⟩,(R u120 Z2667 120),(R Z4101 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4533 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1007 28),(R Z5269 u96 96),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2022,Z7071,Z2022,Z2022⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R Z294 u78 78),(R Z4828 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(R Z5462 u126 126),Z1218,Z1218⟩,⟨(R u107 Z2238 107),(R Z7383 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3546⟩,⟨⟨Z489,Z4960,Z489,Z489⟩,⟨(R u28 Z1434 28),(R Z5688 u112 112),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u113 Z2509 113),Z7806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3810⟩,⟨⟨Z750,(R Z5121 u78 78),Z750,Z750⟩,⟨(R u43 Z1793 43),Z6526,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2757 u56 56),(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R Z4584 u96 96) u126 126),Z165,Z165⟩,⟨Z1077,Z5341,Z1077,Z1077⟩,⟨Z2060,Z7191,Z2060,Z2060⟩,Z3323⟩,⟨⟨Z333,Z4853,Z333,Z333⟩,⟨Z1304,Z5590,Z1304,Z1304⟩,⟨(R u107 Z2272 107),(R Z7428 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3617⟩,⟨⟨(R u43 Z530 43),(R Z4997 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1503,(R Z5730 u126 126),Z1503,Z1503⟩,(R u49 Z2528 49),Z3873⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5146 u78 78) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,Z6800,Z1859,Z1859⟩,(R u128 (R u120 Z2871 120) 128),(R Z4236 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z5206 u126 126),Z936,Z936⟩,⟨(R u109 Z1930 109),(R Z6927 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2965⟩,⟨⟨(R u1 Z201 1),(R Z4749 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1130 94),(R Z5375 u96 96),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3418⟩,⟨⟨Z380,(R Z4914 u78 78),Z380,Z380⟩,⟨(R u94 Z1352 94),(R Z5627 u112 112),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 Z2326 109),Z7520,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3688⟩,⟨⟨Z606,(R Z5042 u112 112),Z606,Z606⟩,⟨(R u127 Z1614 127),(R (R Z5777 u96 96) u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2612 113),Z4060⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4495 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z994 28),(R Z5248 u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1988,(R Z6979 u88 88),Z1988,Z1988⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z264,Z4787,Z264,Z264⟩,⟨(R u23 Z1161 23),Z5443,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2214 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3488⟩,⟨⟨Z455,Z4939,Z455,Z455⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5665 u96 96),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7678 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3761⟩,⟨⟨(R u109 Z664 109),(R (R Z5086 u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,(R Z6261 u16 16),Z1769,Z1769⟩,(R u49 Z2682 49),(R Z4113 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4556 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R (R Z5275 u96 96) u126 126),Z1019,Z1019⟩,⟨(R Z2043 u111 111),Z7152,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z4833 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,(R Z5467 u96 96),Z1267,Z1267⟩,⟨Z2242,Z7398,Z2242,Z2242⟩,Z3560⟩,⟨⟨Z501,Z4980,Z501,Z501⟩,⟨(R Z1488 u30 30),(R (R Z5700 u112 112) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2515 113),Z3817⟩,⟨⟨(R Z774 u111 111),(R (R Z5128 u78 78) u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u107 Z1827 107),Z6762,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 Z2772 120),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z4616 u126 126),Z173,Z173⟩,⟨(R Z1091 u87 87),(R Z5350 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u120 Z2078 120),Z7225,(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3327⟩,⟨⟨(R Z347 u87 87),(R Z4860 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 Z1309 28),(R Z5596 u126 126),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u45 Z2300 45),(R Z7432 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3632⟩,⟨⟨(R u107 Z545 107),Z5005,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R u94 Z1567 94) u96 96) u126 126),(R Z5738 u112 112),(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (R u94 Z1567 94) u96 96) u126 126)⟩,(R u49 Z2532 49),Z3878⟩,⟨⟨Z905,(R (R Z5151 u78 78) u96 96),Z905,Z905⟩,⟨Z1866,(R Z6824 u88 88),Z1866,Z1866⟩,(R u128 (R u120 Z2883 120) 128),Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4307 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5167 u78 78) u112 112),Z922,Z922⟩,⟨Z1884,Z6867,Z1884,Z1884⟩,(R u113 Z2928 113)⟩,⟨⟨Z181,Z4652,Z181,Z181⟩,⟨Z1098,(R Z5358 u112 112),Z1098,Z1098⟩,⟨(R u120 Z2087 120),Z7246,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3359⟩,⟨⟨Z353,(R Z4889 u112 112),Z353,Z353⟩,⟨(R u28 Z1321 28),(R Z5606 u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2310 45),Z7440,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3652⟩,⟨⟨(R u107 Z556 107),(R Z5013 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1574 23),(R Z5755 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2554 113),Z4004⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,(R Z5217 u112 112),Z970,Z970⟩,⟨Z1955,Z6935,Z1955,Z1955⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4758 u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1149 23),(R Z5398 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2178,(R (R Z7320 u16 16) u88 88),Z2178,Z2178⟩,Z3452⟩,⟨⟨(R Z400 u88 88),Z4922,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1363 28),(R Z5638 u112 112),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u45 Z2331 45),Z7583,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3715⟩,⟨⟨(R Z615 u92 92),(R Z5062 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5823 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2628,(R Z4083 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4515 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1000 28),(R Z5256 u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1994,Z7028,Z1994,Z1994⟩,Z3105⟩,⟨⟨Z272,Z4801,Z272,Z272⟩,⟨(R u23 Z1167 23),Z5448,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2224 43),(R Z7351 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3496⟩,⟨⟨Z471,(R Z4947 u112 112),Z471,Z471⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5674,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7716,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3769⟩,⟨⟨(R Z696 u30 30),(R (R Z5097 u78 78) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1778,Z6293,Z1778,Z1778⟩,(R u113 Z2719 113),(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z148,(R (R Z4569 u96 96) u112 112),Z148,Z148⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5293 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2049,(R Z7177 u16 16),Z2049,Z2049⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u23 Z310 23),Z4841,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1283,(R Z5492 u126 126),Z1283,Z1283⟩,⟨(R u43 Z2247 43),(R Z7411 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3593⟩,⟨⟨(R Z511 u78 78),(R Z4989 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1493 94),(R (R Z5712 u96 96) u112 112),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u113 Z2520 113),Z3858⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5133 u78 78) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1840,(R Z6774 u16 16),Z1840,Z1840⟩,(R u127 (R u120 Z2815 120) 127),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4331 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R (R Z5181 u78 78) u126 126),Z927,Z927⟩,⟨Z1888,Z6872,Z1888,Z1888⟩,(R u60 Z2947 60)⟩,⟨⟨Z186,(R (R Z4704 u112 112) u126 126),Z186,Z186⟩,⟨Z1105,Z5365,Z1105,Z1105⟩,⟨(R Z2097 u112 112),(R Z7294 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3378⟩,⟨⟨Z365,(R Z4905 u78 78),Z365,Z365⟩,⟨(R u94 Z1338 94),(R Z5611 u96 96),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 Z2315 109),Z7486,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3672⟩,⟨⟨(R u28 Z568 28),(R (R Z5019 u96 96) u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u23 Z1580 23),(R Z5762 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2558 113),Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4480,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),(R Z5237 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1965,(R Z6959 u88 88),Z1965,Z1965⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z244,Z4771,Z244,Z244⟩,⟨(R u23 Z1153 23),(R (R Z5410 u112 112) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2201,(R Z7327 u16 16),Z2201,Z2201⟩,Z3458⟩,⟨⟨(R Z404 u88 88),(R Z4927 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1407 u92 92),Z5654,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2335 45),Z7618,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3733⟩,⟨⟨(R u45 Z622 45),(R (R Z5071 u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,(R (R Z5845 u112 112) u126 126),Z1731,Z1731⟩,(R u60 Z2648 60),Z4096⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4528,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1004 28),Z5262,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2018,(R Z7060 u16 16),Z2018,Z2018⟩,(R u45 Z3124 45)⟩,⟨⟨Z285,(R Z4811 u126 126),Z285,Z285⟩,⟨(R u23 Z1207 23),Z5457,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2230 107),(R Z7373 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3521⟩,⟨⟨Z483,(R Z4956 u96 96),Z483,Z483⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5682 u112 112),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u113 Z2506 113),Z7724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3793⟩,⟨⟨(R Z747 u16 16),(R Z5118 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,Z6373,Z1782,Z1782⟩,Z2731,(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4581 u96 96) u126 126),Z160,Z160⟩,⟨(R u23 Z1056 23),Z5315,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2054,(R Z7185 u16 16),Z2054,Z2054⟩,Z3318⟩,⟨⟨Z328,(R Z4847 u126 126),Z328,Z328⟩,⟨Z1292,Z5587,Z1292,Z1292⟩,⟨(R u43 Z2251 43),Z7421,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3614⟩,⟨⟨(R u43 Z521 43),Z4994,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1499 94),(R Z5723 u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u49 Z2525 49),Z3863⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5141 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z6787,Z1853,Z1853⟩,(R u127 (R u120 Z2821 120) 127),(R Z4216 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4362 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z5197,Z932,Z932⟩,⟨(R u109 Z1918 109),(R Z6919 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z191,Z4740,Z191,Z191⟩,⟨Z1114,(R Z5371 u126 126),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3399⟩,⟨⟨(R Z377 u16 16),(R Z4910 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R Z5623 u126 126),Z1342,Z1342⟩,⟨(R u109 Z2323 109),(R Z7509 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3682⟩,⟨⟨Z593,(R Z5031 u112 112),Z593,Z593⟩,⟨(R u23 Z1589 23),(R (R Z5769 u96 96) u112 112),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2603 113),(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z991 28),(R Z5242 u112 112),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1976,(R Z6974 u88 88),Z1976,Z1976⟩,(R u107 Z3041 107)⟩,⟨⟨Z261,Z4778,Z261,Z261⟩,⟨(R u23 Z1157 23),Z5435,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2205,(R (R Z7335 u16 16) u88 88),Z2205,Z2205⟩,Z3464⟩,⟨⟨(R u65 Z437 65),(R Z4932 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),(R Z5661 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2339 45),(R Z7641 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3758⟩,⟨⟨(R u109 Z659 109),(R (R Z5078 u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R Z6233 u16 16),Z1755,Z1755⟩,(R u120 Z2673 120),(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4535 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,(R Z5270 u96 96),Z1008,Z1008⟩,⟨Z2026,(R Z7083 u88 88),Z2026,Z2026⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z295 u78 78),Z4829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1227 u56 56),(R Z5464 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2239 107),(R Z7386 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3547⟩,⟨⟨Z495,(R Z4961 u112 112),Z495,Z495⟩,⟨Z1466,(R Z5691 u126 126),Z1466,Z1466⟩,⟨(R u113 Z2511 113),Z7835,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3811⟩,⟨⟨Z758,(R (R Z5122 u78 78) u112 112),Z758,Z758⟩,⟨(R u43 Z1804 43),Z6725,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2759,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z166,Z4592,Z166,Z166⟩,⟨Z1078,(R Z5342 u96 96),Z1078,Z1078⟩,⟨Z2062,Z7200,Z2062,Z2062⟩,Z3324⟩,⟨⟨Z335,(R Z4854 u112 112),Z335,Z335⟩,⟨Z1305,Z5591,Z1305,Z1305⟩,⟨(R u107 Z2277 107),(R Z7429 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3618⟩,⟨⟨(R u43 Z531 43),(R Z5000 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1518,Z5732,Z1518,Z1518⟩,(R u49 Z2529 49),Z3874⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5148 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,Z6801,Z1861,Z1861⟩,(R u128 (R u120 Z2874 120) 128),(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4430 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z953 23),Z5209,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u109 Z1931 109),(R Z6928 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2971⟩,⟨⟨(R u65 Z221 65),(R Z4751 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1138 94),(R Z5376 u96 96),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2155,(R Z7307 u16 16),Z2155,Z2155⟩,Z3420⟩,⟨⟨Z381,(R Z4915 u78 78),Z381,Z381⟩,⟨Z1353,(R Z5630 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2327 109),Z7552,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3707⟩,⟨⟨Z609,(R Z5045 u126 126),Z609,Z609⟩,⟨(R u127 Z1617 127),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2613 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4496 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,Z5250,Z995,Z995⟩,⟨Z1990,Z6987,Z1990,Z1990⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z267,Z4788,Z267,Z267⟩,⟨(R u23 Z1162 23),(R Z5444 u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2218 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3489⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨(R u28 Z1418 28),(R Z5666 u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7680 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3762⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5089 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1771,(R Z6262 u16 16),Z1771,Z1771⟩,(R u49 Z2687 49),(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4560 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,(R Z5280 u112 112),Z1031,Z1031⟩,⟨(R Z2044 u111 111),Z7161,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z300,(R Z4836 u126 126),Z300,Z300⟩,⟨Z1275,(R (R Z5468 u96 96) u112 112),Z1275,Z1275⟩,⟨(R u43 Z2243 43),(R Z7399 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3561⟩,⟨⟨Z505,(R Z4981 u96 96),Z505,Z505⟩,⟨(R Z1489 u30 30),(R Z5708 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2516 113),Z3823⟩,⟨⟨(R Z775 u111 111),(R Z5129 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u107 Z1828 107),(R Z6766 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2773 120),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨Z175,Z4624,Z175,Z175⟩,⟨Z1093,Z5352,Z1093,Z1093⟩,⟨Z2079,(R Z7227 u88 88),Z2079,Z2079⟩,Z3328⟩,⟨⟨(R Z349 u87 87),(R Z4861 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u28 Z1310 28),(R Z5598 u96 96),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 Z2301 45),Z7436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3633⟩,⟨⟨(R u107 Z547 107),Z5006,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R Z5741 u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2550 113),Z3879⟩,⟨⟨Z906,(R (R (R Z5152 u78 78) u96 96) u112 112),Z906,Z906⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,(R u120 (R Z2889 u88 88) 120),Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23661 ok23661)
