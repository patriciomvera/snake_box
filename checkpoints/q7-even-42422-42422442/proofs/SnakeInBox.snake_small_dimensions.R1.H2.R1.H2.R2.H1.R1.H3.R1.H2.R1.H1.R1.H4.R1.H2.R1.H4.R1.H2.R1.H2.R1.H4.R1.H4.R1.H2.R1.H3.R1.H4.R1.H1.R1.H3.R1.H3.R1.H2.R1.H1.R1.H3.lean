import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 6789203550022498926628) (lf 57349)) (node (lf 128104447402121) (lf 7600815242275805528080) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 100059182432302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 1099000917242314812) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499207) (lf 89619862355984) (lf 9002866883166711824422) (lf 110510650499207)) (node (lf 16174653585) (lf 7600977371862391160848) (lf 16174653585) (lf 16174653585)) (node (lf 8781650092566125297862) (lf 954873077803057204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 7674647250169005228040) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956873) (lf 100066497314862) (lf 9002947954557074407474) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 954849988058759198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 7600959383852160712768) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 1044928579017981964) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 900825489529700416) (lf 1153051260133146692) (lf 105014031999119)) (node (lf 69823216672799) (lf 864783495753891880) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 1004417076045676564) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 1153024868229808142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3342701) (lf 7010609514903689986084) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 9371720687753653223440) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1044949476249747592) (lf 116553870164014) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792233005) (lf 140753864745076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033287691) (lf 878307491057238046) (lf 7231952432688632627242) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 6715371534432717832222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965261) (lf 131949717749812) (lf 7583965261) (lf 7583965261)) (node (lf 68727329415253) (lf 7674701293364533772296) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220755) (lf 13086703668) (lf 9002866893062316474424) (lf 1220755)) (node (lf 12416639145) (lf 9371846796239801221150) (lf 12416639145) (lf 12416639145)) (node (lf 614427) (lf 9371900858127027437632) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 140749836845068) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 927851485340483656) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 918828887084269612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1098994318561935396) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 8707601874500905631764) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 1153035864822644772) (lf 10000343173)) (node (lf 59926403964941) (lf 1080943082922737680) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 113258019799086) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 6272532570977943535624) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 92369915904040) (lf 8781505956480817807402) (lf 25840603766799)) (node (lf 33538930286629) (lf 7822194193255813709854) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579089) (lf 7822320307239519846454) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 747675606019325964) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 139648916504628) (lf 8781505966376422457404) (lf 12282159251)) (node (lf 35738222026805) (lf 774711498777133096) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056347) (lf 1080976069077368908) (lf 2056347) (lf 2056347)) (node (lf 3211529) (lf 1071971067906097164) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 113262784905294) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 918828887084318764) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1004417077522071594) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 1153022669609173012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 774698305241579536) (lf 1153019372282200102) (lf 13355835527)) (node (lf 25841409253391) (lf 1080943082922786832) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 105557411708980) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 9002749773083725561864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600770206283894702214) (lf 864785697394393132) (lf 9002839868166017318962) (lf 7600770206283894702214)) (node (lf 93694038668630720082395158) (lf 927828389891833886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 954868679756480570) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753999036600) (lf 882795691481792524) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1269907) (lf 105564055535674) (lf 8781713131959281877052) (lf 1269907)) (node (lf 35738356244511) (lf 1144006672784932904) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 116009885581324) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 6936723447322287325198) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241189) (lf 6715326490739862650896) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 900814491796176940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 140751649783858) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 7674593222366639472676) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 7674647265562168016932) (lf 155655)) (node (lf 101716168319113) (lf 9371702673355143708688) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 116553870114862) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 140751649882174) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 756694358199435294) (lf 1153035864956862502) (lf 9731907717)) (node (lf 16174817425) (lf 7822347307946563190800) (lf 16174817425) (lf 16174817425)) (node (lf 8781650092016033906830) (lf 927853678659469364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175145169) (lf 7674674271766769500168) (lf 16175145169) (lf 16175145169))) (node (node (lf 114358941237384) (lf 105564055535662) (lf 9003074055346641010738) (lf 114358941237384)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 9371846814931498893376) (lf 2023647) (lf 2023647)) (node (lf 1720444884563640382) (lf 828760191729549324) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 999903581552427150) (lf 927847087293972544) (lf 9003074071839315427408) (lf 999903581552427150)) (node (lf 140200686117023) (lf 7600977385056530694184) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 950357388916310052) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 8560226076996030562318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 8707709969688055742500) (lf 7158066364012550996100)) (node (lf 129204227498123) (lf 864770297587679248) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302214667) (lf 900825483422728238) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873101) (lf 765686706262343688) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 927848736225869854) (lf 9002839863767970807850) (lf 11476885643)) (node (lf 133052920774802) (lf 7822176178857304195102) (lf 133052920774802) (lf 133052920774802)) (node (lf 5436416017) (lf 900819985864540214) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101521842143284) (lf 7674728314962298044424) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1745045) (lf 109962102112308) (lf 8560226100085774745656) (lf 1745045)) (node (lf 1581241) (lf 7822347315643144585246) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 7822338331533634011208) (lf 1810643) (lf 1810643)) (node (lf 17248952513) (lf 1044938474622779404) (lf 17248952513) (lf 17248952513))) (node (node (lf 29139809902597) (lf 1080973874818842696) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575609) (lf 94566321913900) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 950352991003951142) (lf 15906676933) (lf 15906676933)) (node (lf 3211577) (lf 6936741465019331723284) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 1153049058962374692) (lf 13221666949)) (node (lf 59927477723149) (lf 7084369458605781860368) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 131949717749806) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 8559928836122088685576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863667727) (lf 918841537642201128) (lf 8560226092389193351210) (lf 43433863667727)) (node (lf 64325255864357) (lf 86864908632094) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080978823360118928) (lf 8855355989767643299894) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577896681) (lf 855761998686830604) (lf 16577896681) (lf 16577896681))) (node (node (lf 10134659209) (lf 864791194952532022) (lf 8560172059089269456956) (lf 10134659209)) (node (lf 68723570860085) (lf 7600833269868454576168) (lf 68723570860085) (lf 68723570860085)) (node (lf 761933) (lf 1144027563506499662) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 140753058463756) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 116559172304980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 94566321963052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1071972721200316458) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 1153024868632461332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 89619861766160) (lf 1153022670817132582) (lf 1122313)) (node (lf 61026049810447) (lf 7527136352371890192400) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 131948912001076) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792662171752) (lf 7010510420318724866056) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 927828394254614662) (lf 918828892922937388) (lf 8707709977384637136946) (lf 927828394254614662)) (node (lf 105015777091763) (lf 1144001175226843166) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269653364932) (lf 918844280247222330) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 1071946878649925644) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684845205) (lf 109964249595962) (lf 1153055657642852412) (lf 12684845205)) (node (lf 69823350956087) (lf 918826688061014056) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 116011227922444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244321) (lf 6789167509130851991566) (lf 3244321) (lf 3244321))) (node (node (lf 31338833158153) (lf 7526983229984559317008) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 918828890305691692) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 950363987328352312) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539285) (lf 9002758795676143108132) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 9002812838871671652388) (lf 1204357)) (node (lf 15637881001) (lf 774698304637599760) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147913) (lf 100059450884142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 140751649931332) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 107212987285534) (lf 1153052357631524902) (lf 13490069641)) (node (lf 131954281644176) (lf 954842294161932304) (lf 131954281644176) (lf 131954281644176)) (node (lf 44535523155985) (lf 1144026463994478644) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 7231970428395444469768) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 116561319460910) (lf 7674692312553558081592) (lf 12013707411)) (node (lf 31339772813353) (lf 8855301933377975222302) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023575) (lf 918839885421969472) (lf 2023575) (lf 2023575)) (node (lf 141304358953199) (lf 1098976173398310924) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 532497) (lf 1080969474624847936) (lf 1153052362060709992) (lf 532497)) (node (lf 1144019871287656606) (lf 819749693805674540) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 1004406082002976804) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 8781695092272004923406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 8560145024297365651492) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1143993478645399568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 105561438289966) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 882780298318807048) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217707533) (lf 1080971123556745246) (lf 7674692304856976687146) (lf 42334217707533)) (node (lf 31339638579221) (lf 774706000413687838) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 1144014369366425654) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 8781587002582412951560) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 113260637044788) (lf 1153049060304551992) (lf 3691175955)) (node (lf 33539064487979) (lf 954849990743326750) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 8855392028460266979400) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 140750105313292) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 954875282128011340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559293) (lf 7527091331768779194412) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 140751649685542) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 7010564470111323176980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 6789167522324991524902) (lf 1006706695)) (node (lf 15906218155) (lf 7822239221555506102288) (lf 15906218155) (lf 15906218155)) (node (lf 130306960662733) (lf 864791188308672564) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773452495) (lf 6272631650169745866760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 1144006675268616232) (lf 8707908131370195288106) (lf 87420906365067)) (node (lf 64325524299797) (lf 1080950779504082974) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 8855392018564662329398) (lf 1745107) (lf 1745107)) (node (lf 16577798329) (lf 140747017928716) (lf 16577798329) (lf 16577798329))) (node (node (lf 10067542152) (lf 927841589735833654) (lf 8560226102284798001212) (lf 10067542152)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 1004393985495842824) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 6125057700878335901710) (lf 3293453) (lf 3293453))) (node (node (lf 819747502366670982) (lf 131952335093872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111478853765) (lf 7600923344060025405484) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 950360688390766642) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 9003074038853966594068) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926016521) (lf 89619861815312) (lf 8560136018197622521894) (lf 40134926016521)) (node (lf 61027123585039) (lf 864770301614358544) (lf 61027123585039) (lf 61027123585039)) (node (lf 12322920481182758518798) (lf 918839882200645684) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192107241) (lf 1153012773199069192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 1080958479508570156) (lf 7674701316454277955634) (lf 44531361898509)) (node (lf 105015777091751) (lf 7822239229252087496734) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 954875276826345530) (lf 729159) (lf 729159)) (node (lf 139654823035114) (lf 846767993437601804) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 120958896783508) (lf 116559171977274) (lf 8707908142365311565886) (lf 120958896783508)) (node (lf 34638576148527) (lf 1144006672784982056) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876163) (lf 129756532932620) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 8781415869095107444750) (lf 3227941) (lf 3227941))) (node (node (lf 11342766245) (lf 711647914283483152) (lf 11342766245) (lf 11342766245)) (node (lf 13893165191) (lf 927836089560449068) (lf 13893165191) (lf 13893165191)) (node (lf 16175145161) (lf 1044951124375568440) (lf 16175145161) (lf 16175145161)) (node (lf 3359067) (lf 6936741473815424745508) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 7674674287159932289060) (lf 1204359)) (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 100063880069166) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 140753059438696) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 878301993499017246) (lf 8707664936990316838954) (lf 1138699)) (node (lf 30240126951443) (lf 1143993478646038544) (lf 30240126951443) (lf 30240126951443)) (node (lf 7583965263) (lf 1144027563506122804) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 8781496930589865377800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 139651063988270) (lf 1153024871048380472) (lf 1220629)) (node (lf 1405154423445291048) (lf 7600959365160463040542) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 729161) (lf 927847084676726848) (lf 729161) (lf 729161)) (node (lf 9445881521099734106334) (lf 882806686598234124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 107215269625920) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 94566321864748) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1004417077119418404) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 6567779561946705330196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1153029267752779812) (lf 4630618117)) (node (lf 24741897609229) (lf 900799095143563280) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 954875276826345518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218401956012) (lf 1071931485486940168) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9887797121270329483274) (lf 1144021518340046878) (lf 9002857878166480322602) (lf 9887797121270329483274)) (node (lf 64325524299827) (lf 7084324430306089467934) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 8855301946572114755638) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023655) (lf 1153049057083326472) (lf 2023655) (lf 2023655))) (node (node (lf 1302679) (lf 131952334995508) (lf 7231979464182001549372) (lf 1302679)) (node (lf 94905178124558541550665770) (lf 1144001175227432990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056403) (lf 8855365009061525962828) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 936856480001851404) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284316102818) (lf 1144026466477916236) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 614467) (lf 819749698503360556) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1004406082405629994) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 6936804515414115024916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 734173610343907344) (lf 6936777503711955402790) (lf 11208302727)) (node (lf 15906349229) (lf 864770297587777552) (lf 15906349229) (lf 15906349229)) (node (lf 1062963875027697860) (lf 954863182198259764) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144046262788374734) (lf 7231862342004387381256) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124972175) (lf 819749701120606252) (lf 6936804531906789441586) (lf 113810124972175)) (node (lf 34638441930803) (lf 86865311334430) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 1144014369366966326) (lf 1744981) (lf 1744981)) (node (lf 17248886969) (lf 801730896981164044) (lf 17248886969) (lf 17248886969))) (node (node (lf 12349243528) (lf 1080971125167358006) (lf 1153035866433257532) (lf 12349243528)) (node (lf 12886450348) (lf 864783491727212584) (lf 12886450348) (lf 12886450348)) (node (lf 1827023) (lf 140751649439752) (lf 1827023) (lf 1827023)) (node (lf 3244303) (lf 8560027918612425900046) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981061849222) (lf 6198817656675055681552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 7527172396562072010796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 950373882530496562) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 6567788577942053109796) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152082650513412) (lf 927848735286345744) (lf 1153024869840420902) (lf 9740205152082650513412)) (node (lf 11611218065) (lf 7822320286348798918672) (lf 11611218065) (lf 11611218065)) (node (lf 131405666967695) (lf 105561438289972) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194345) (lf 7674611221371986198536) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140957193) (lf 1144008874291871788) (lf 9002866889763781591090) (lf 1140957193)) (node (lf 135802102669479) (lf 864777994169171998) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 131949717749818) (lf 974919) (lf 974919)) (node (lf 14020088513050675216444) (lf 828755793682972684) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302559) (lf 10939760698) (lf 1153052359242137662) (lf 1302559)) (node (lf 69823216705583) (lf 864783491727310888) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892547) (lf 950352989393338382) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7674692289463813898254) (lf 3162407) (lf 3162407))) (node (node (lf 12416524455) (lf 756683905725431824) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 950373883201585212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375457) (lf 8707628904894762926116) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 6936777502612443775012) (lf 90117)) (node (lf 12416524453) (lf 7822176171160722800656) (lf 12416524453) (lf 12416524453)) (node (lf 99135754527527676485877768) (lf 3892740142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7181262891) (lf 140751649865788) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342520455) (lf 107212048400400) (lf 1153025969352065062) (lf 11342520455)) (node (lf 12953395345) (lf 8855355968876922372112) (lf 12953395345) (lf 12953395345)) (node (lf 8191291231262545068174) (lf 1080973869248479284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952557) (lf 8560090965708674318344) (lf 17248952557) (lf 17248952557))) (node (node (lf 114908697059465) (lf 10939220014) (lf 1153035865762168882) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 1080950779504181278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 7822320312737077985344) (lf 2023635) (lf 2023635)) (node (lf 1720444884832141422) (lf 1062942977795899404) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 999886538786652302) (lf 900827140743299136) (lf 8707908152260916215888) (lf 999886538786652302)) (node (lf 69823216607263) (lf 7527172394363048755240) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 7674701296663068655630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7231970443788607258660) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 79168327237648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 131948912001070) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110016824881924623630630956) (lf 639585914816921608) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403045515) (lf 900809546275553310) (lf 7674674290458467172394) (lf 10403045515)) (node (lf 100067571941522) (lf 756691602709479454) (lf 100067571941522) (lf 100067571941522)) (node (lf 5436448785) (lf 1144046255204073524) (lf 5436448785) (lf 5436448785)) (node (lf 68727329415221) (lf 8560145008904202862600) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295408787) (lf 105557411659811) (lf 1153025970560024632) (lf 14295408787)) (node (lf 1515703) (lf 7822338308443889827870) (lf 1515703) (lf 1515703)) (node (lf 1007643) (lf 1080969472007602240) (lf 1007643) (lf 1007643)) (node (lf 17249067249) (lf 855787287454646284) (lf 17249067249) (lf 17249067249))) (node (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 927836086473228332) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 1099000915631702052) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 9002749779680795328532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 33538124849165) (lf 79173159125008) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 1080980466318344238) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 6936615357632695353352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 107213658423336) (lf 1153025969620500522) (lf 43432789811215)) (node (lf 33538930286613) (lf 8855211861385427648542) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178546321) (lf 8855337975369133785142) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114783927) (lf 765690004797243404) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 139651063988276) (lf 9002866895261339729980) (lf 10671546503)) (node (lf 35738222026797) (lf 7084324435803647606824) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956932425629850) (lf 1144026463994871884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 140751447654412) (lf 3227913) (lf 3227913))) (node (node (lf 30239724216359) (lf 1144027568137027662) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 927836086473277484) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1044951123436044330) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 7010609506107596963860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 878296495001272336) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 61026049810471) (lf 79173159174160) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 112155286782004) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 1153011673687425032) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927820697673220230) (lf 878307491996762156) (lf 1153022671622438962) (lf 927820697673220230)) (node (lf 93696104730989123407855654) (lf 954849988058710046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1080969471201902650) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753864818872) (lf 936838887815544844) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1269899) (lf 105557613084730) (lf 9003074060844199149628) (lf 1269899)) (node (lf 69823350956091) (lf 819747494782468136) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 122606955347980) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 7010510423617259749390) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 711647909854298128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 140752455090226) (lf 15638257865) (lf 15638257865)) (node (lf 3391829) (lf 8560036937906308562980) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 8560090981101837107236) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 774698303832293392) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 131948911951918) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 140752455188542) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 878294296917508126) (lf 8781695105466144456742) (lf 11342520453)) (node (lf 105564660367504) (lf 8855364976076177129488) (lf 105564660367504) (lf 105564660367504)) (node (lf 1712209) (lf 954875276826345524) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 8707691939896383438856) (lf 17248952529) (lf 17248952529))) (node (node (lf 1204243) (lf 107215269134382) (lf 9003083062545895768114) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 7600977398250670227520) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529086) (lf 846774590507466764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191210140077751713934) (lf 927848738507571264) (lf 1153051260938453072) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 8855355982071061905448) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315726437) (lf 1004400584444756004) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 8781587005880947834894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8781496945983028166692) (lf 1089541)) (node (lf 94569476931722) (lf 954842291477266448) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291179273090748661770) (lf 927847081589604398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 828737101985054728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 954852741804097566) (lf 1153022671085568042) (lf 13624500363)) (node (lf 1089971177395601554) (lf 8855193846986918133790) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843385361) (lf 918834384642457654) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662549) (lf 8707745983091911983112) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408773) (lf 109964249595956) (lf 9002947957855609290808) (lf 14295408773)) (node (lf 1515689) (lf 8855364983772758523934) (lf 1515689) (lf 1515689)) (node (lf 1810635) (lf 8855355999663247949896) (lf 1810635) (lf 1810635)) (node (lf 141304291786944) (lf 1062952873400696844) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 55528894341157) (lf 109964250021960) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559295) (lf 1144008871808237612) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 950363986120392742) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 1153014973027663892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 7379517363785671557136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 1144046255204073518) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 8707502788712033533960) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81604190059559036492267526) (lf 954855490918711336) (lf 8707800044979138199594) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 819741997224280094) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080978823360086160) (lf 918834387863830582) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577896633) (lf 1044913185854963724) (lf 16577896633) (lf 16577896633))) (node (node (lf 12416376981) (lf 878307492667850806) (lf 8707746011679214305340) (lf 12416376981)) (node (lf 68723570860077) (lf 7822194198753371848744) (lf 68723570860077) (lf 68723570860077)) (node (lf 1024093) (lf 1080980467123880020) (lf 1024093) (lf 1024093)) (node (lf 3178765) (lf 140753326931980) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 116561319788628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 1144008871808286764) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 1098994318964588586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 1153025968144105492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541129293831) (lf 107212047810576) (lf 7010609516003201613862) (lf 22541129293831)) (node (lf 34637770711055) (lf 7600923328666862616592) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551622) (lf 8321974324) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1657386792662171728) (lf 7674593206973476683784) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 918841537910636588) (lf 9002857882564526833714) (lf 1187857)) (node (lf 101717107957927) (lf 819741997492781086) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 954873077803057210) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523833403) (lf 1098968476816801804) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832607381) (lf 112161125400634) (lf 7674728344649111994430) (lf 14832607381)) (node (lf 35738356146207) (lf 954855485616848936) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892581) (lf 122608297689100) (lf 1892581) (lf 1892581)) (node (lf 3277089) (lf 6936741461720796839950) (lf 3277089) (lf 3277089))) (node (node (lf 57728185999397) (lf 7600770206279531741200) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 9371864818334892130348) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 1004407182856798264) (lf 15638241481) (lf 15638241481)) (node (lf 3359063) (lf 1153012775078117412) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1153019372147982372) (lf 1335429)) (node (lf 15637749897) (lf 7084324422609508073488) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035269) (lf 864791188308672558) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 1062965524495695952) (lf 16846250155) (lf 16846250155))) (node (node (lf 110512261177481) (lf 89620801290270) (lf 1153055656166457382) (lf 110512261177481)) (node (lf 131954281611408) (lf 9371900831738748370960) (lf 131954281611408) (lf 131954281611408)) (node (lf 5436465225) (lf 954876376337989684) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 7674692286165279014920) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 131952334995502) (lf 8560136028093227171896) (lf 12013723795)) (node (lf 35737953558569) (lf 864777998195752990) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568218308758) (lf 9371864829330008408128) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304358887615) (lf 140749434142732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158333969612816) (lf 1080969471201927232) (lf 1153055660595642472) (lf 158333969612816)) (node (lf 139650863194270) (lf 94561892679724) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852630117) (lf 950363985986175012) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 1153049057485979662) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 8707718976887310499876) (lf 4630585349)) (node (lf 128654337392778) (lf 819734300642934800) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772278987) (lf 1144019866924613678) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152652) (lf 936823494652559368) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887652990688889487364) (lf 89620801880094) (lf 8560136020396645777450) (lf 9887652990688889487364)) (node (lf 64325255864371) (lf 774706000816341022) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595533) (lf 7379562420672666271798) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 9002947931467330224136) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 113262784528436) (lf 9003074058645175894072) (lf 3691241495)) (node (lf 34638576115755) (lf 9371900839435329765406) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 1080973870054113352) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 936853181466918924) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 954875284275494988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559289) (lf 7600878308063751618604) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 950357389318963242) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 8707664924895688933396) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 130303739125925) (lf 8855256889685120040976) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 900819985864507444) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017742) (lf 6567779555349635563528) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431691) (lf 1144021519011135528) (lf 1153049059365027882) (lf 113809185431691)) (node (lf 64324987297813) (lf 86869740470302) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 9371900852629469298742) (lf 1728707) (lf 1728707)) (node (lf 17248985321) (lf 140747420631052) (lf 17248985321) (lf 17248985321))) (node (node (lf 12349259924) (lf 927848737836482614) (lf 8707800054874742849596) (lf 12349259924)) (node (lf 68723570810925) (lf 92362466770984) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832804045) (lf 950352988990685192) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 6567779558648170446862) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981128999074) (lf 131954482577520) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907571875973) (lf 7822284272944942678060) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 1004406082942500914) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244363) (lf 1153051256911921172) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 107212047859728) (lf 8707709970787567370278) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 9371810759746200797200) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920480632667160590) (lf 927847081589604404) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192107217) (lf 6789167505832317108232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140973577) (lf 1080971124496269356) (lf 8560145031993947045938) (lf 1140973577)) (node (lf 105015777091735) (lf 8855256897381701435422) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 112158508154938) (lf 974937) (lf 974937)) (node (lf 68727329366077) (lf 1044926379994693644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14765490330) (lf 116561319460922) (lf 9003056047545201262654) (lf 14765490330)) (node (lf 34638576148511) (lf 819747495050919976) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 129757338238988) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 9002812826777043746830) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335525) (lf 9371657637358869921808) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503777927) (lf 9371873825534146887724) (lf 15503777927) (lf 15503777927)) (node (lf 16175145129) (lf 1062965522885083192) (lf 16175145129) (lf 16175145129)) (node (lf 3391835) (lf 7010528450110397169700) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 8707691955289546227748) (lf 1335431)) (node (lf 25841543503883) (lf 7822194185559232315408) (lf 25841543503883) (lf 25841543503883)) (node (lf 1044949476249747652) (lf 1144014369366392878) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930637) (lf 1099008066416705644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 89620801339422) (lf 9002812842170206535722) (lf 1006739467)) (node (lf 63225610018867) (lf 6346436652957855711262) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436465169) (lf 1080980466318344244) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 9002857859474782650376) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801122323) (lf 100066497314868) (lf 8560145035292481929272) (lf 46732801122323)) (node (lf 12953526455) (lf 7822320294045380313118) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 9371873836529263165504) (lf 1007709) (lf 1007709)) (node (lf 9445881521099733975230) (lf 1044936275599491084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 1144019869408149568) (lf 417827) (lf 417827)) (node (lf 35738356260921) (lf 819749693805723692) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 1044957720103157796) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 6789140490831622602772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 8560226089090658467876) (lf 2483200005)) (node (lf 59926403964965) (lf 918813493921480720) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1080976068271767598) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 140746615259144) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270128132100) (lf 774711505823563816) (lf 1153024870108856362) (lf 9887797121270128132100)) (node (lf 29140480991253) (lf 7379472335485979164702) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 864791192335286326) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023607) (lf 1153051256106614792) (lf 2023607) (lf 2023607))) (node (node (lf 1237127) (lf 131954482479156) (lf 7674701321951836094524) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 774711497971826728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 8855392030659290234956) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 140750642249740) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 954876381639639118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9371765739143089799212) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 950363986388828202) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 7010591491709087449108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 7010564480006927826982) (lf 13355786375)) (node (lf 130304812884133) (lf 900799095143612432) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815690) (lf 1080963973643681844) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144046262788341966) (lf 7674584199774221926408) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124955787) (lf 878301994438541356) (lf 7010591508201761865778) (lf 113810124955787)) (node (lf 31339772796967) (lf 864777994169122846) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 900825483422728250) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999134952) (lf 828752495148040204) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1269787) (lf 100066497888310) (lf 8707908141265799938108) (lf 1269787)) (node (lf 1564735) (lf 927833887449923624) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 140752454746120) (lf 2089183) (lf 2089183)) (node (lf 3260687) (lf 8707601871202370748430) (lf 3260687) (lf 3260687))) (node (node (lf 1384489) (lf 6346391609265000529936) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7600959372857044434988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960348811304) (lf 1062972119552196658) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490127) (lf 6936723459416915230756) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740205152083120300038) (lf 954852740864573456) (lf 8560145025396877279270) (lf 9740205152083120300038)) (node (lf 16174653609) (lf 8855337954478412857360) (lf 16174653609) (lf 16174653609)) (node (lf 113813078204559) (lf 1144019866924613684) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952559) (lf 1153014972222357512) (lf 17248952559) (lf 17248952559))) (node (node (lf 44531361882121) (lf 1144021519279570988) (lf 1153025970157371442) (lf 44531361882121)) (node (lf 105015642841255) (lf 900806791725006878) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 1144046255204073530) (lf 581655) (lf 581655)) (node (lf 14020088513050138345532) (lf 846770192460890124) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228112399) (lf 13087244346) (lf 1153055657777070142) (lf 4228112399)) (node (lf 69823216705567) (lf 92367298707496) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892515) (lf 1004417075643023374) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8560136005003482988558) (lf 3211559) (lf 3211559))) (node (node (lf 11342766217) (lf 6715371526736136437776) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 1080958476891324460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1004417078730031164) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 8781415881189735350308) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 7010564478907416199204) (lf 155653)) (node (lf 11342749833) (lf 8855193839290336739344) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485861384) (lf 105557411659822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 140752455172156) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 1144003925214478352) (lf 7674728331454972461094) (lf 13490004103)) (node (lf 16174817449) (lf 918813497142902800) (lf 16174817449) (lf 16174817449)) (node (lf 8781650092566125297806) (lf 109959484866612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177937) (lf 9002812823478508863496) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940559) (lf 4496769070) (lf 9003056040948131495986) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 86869740568606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 8855337980866691924032) (lf 1728663) (lf 1728663)) (node (lf 1720444884832141374) (lf 1071950177184858124) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 999903581552459926) (lf 918839888039215168) (lf 9003056057440805912656) (lf 999903581552459926)) (node (lf 106115691372703) (lf 7600959370658021179432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 950352990869733412) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 1153025967741452302) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7674692301558441803812) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 819734300642885648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 8321974318) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 738665108095467528) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 8560118005998136262698) (lf 11476787339)) (node (lf 133053122240674) (lf 7084306415907579953182) (lf 133053122240674) (lf 133053122240674)) (node (lf 62127843418129) (lf 139646433460276) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329300565) (lf 9002866866674037407752) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295408787) (lf 105564055535668) (lf 7674728341350577111096) (lf 14295408787)) (node (lf 12953526441) (lf 8855355976573503766558) (lf 12953526441) (lf 12953526441)) (node (lf 12765696388744587329562) (lf 1144019866925105216) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 17249067201) (lf 882808885621522444) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 954873085252239432) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 954857684640104492) (lf 12953575613) (lf 12953575613)) (node (lf 15638241445) (lf 140751649669156) (lf 15638241445) (lf 15638241445)) (node (lf 3522871) (lf 1153011674492731412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 8781695104366632828964) (lf 13221568645)) (node (lf 59927477723173) (lf 1143993478645448720) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 116556554731566) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 7010402333927667777544) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 819747502097350696) (lf 7674728333653995716650) (lf 43433863553039)) (node (lf 64325524332597) (lf 774706005648179230) (lf 64325524332597) (lf 64325524332597)) (node (lf 1080978823360118984) (lf 900819989354315830) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577781943) (lf 828740400519954444) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 100066497347638) (lf 1153025970828460092) (lf 12282224791)) (node (lf 68723839311931) (lf 7379472340983537303592) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 8855392031758801862734) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 1062977062656868364) (lf 3260681) (lf 3260681))) (node (node (lf 88858040197222780681601030) (lf 1080980469741125716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 954857684640153644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1062965521945559082) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 8707709960891962720276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 89619861717008) (lf 7010591501604692099110) (lf 13356032135)) (node (lf 34637770743823) (lf 1143993478645497872) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806791) (lf 113254932627508) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 6567788562548890320904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927828394321764490) (lf 900814494413422636) (lf 7010609522600271380530) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 1080950779504132126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 105561438289978) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 1044925280483049484) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 107215269134394) (lf 1153051259596275772) (lf 10671579283)) (node (lf 35738356211759) (lf 92362869473320) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 116011093688332) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 7674593210272011567118) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 7600977387255553949740) (lf 5302198343) (lf 5302198343)) (node (lf 15638257833) (lf 950362887816708152) (lf 15638257833) (lf 15638257833)) (node (lf 3424597) (lf 8707610890496253411364) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 8707664933691781955620) (lf 1106053)) (node (lf 128104447385737) (lf 774698304234946576) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 8321925166) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 950373883738456132) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490004101) (lf 774708756708950046) (lf 1153049059096592422) (lf 13490004101)) (node (lf 131954281644200) (lf 927820696397660176) (lf 131954281644200) (lf 131954281644200)) (node (lf 5436465229) (lf 1080976068271767604) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107210014928) (lf 1153022668803866632) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3422724115) (lf 113260637044782) (lf 1153055656971763762) (lf 3422724115)) (node (lf 1515577) (lf 7600923336363444011038) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 7822338327135587500096) (lf 2023623) (lf 2023623)) (node (lf 141304358985967) (lf 855781789896425484) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 253969) (lf 954868685058244672) (lf 1153052360450097232) (lf 253969)) (node (lf 105565935550622) (lf 8855364989270316662824) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852597349) (lf 950360687451242532) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 1153035863346249742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3482023) (lf 9002857874867945439268) (lf 872488965)) (node (lf 128654404575394) (lf 1080943082922688528) (lf 128654404575394) (lf 128654404575394)) (node (lf 13893214411) (lf 954868679756480558) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823949) (lf 846751500762972168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 909820593553129611) (lf 954870333990141982) (lf 7010609518202224869418) (lf 909820593553129611)) (node (lf 33538930286643) (lf 756691607138664478) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583965201) (lf 1080963973643714614) (lf 7583965201) (lf 7583965201)) (node (lf 16443547861) (lf 8560226073697495678984) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408773) (lf 112161125400628) (lf 1153035866164822072) (lf 14295408773)) (node (lf 34638710399027) (lf 927828392979054622) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 7822347338732888768584) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1071960072789655564) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 1144024267454660680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 819749694074175532) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 1004407181648838694) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 6789203541226405904404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882795696851320965) (lf 3383707) (lf 1153051257985663012) (lf 882795696851320965)) (node (lf 11611234469) (lf 7527091316375616405520) (lf 11611234469) (lf 11611234469)) (node (lf 121510062301381) (lf 139646433460270) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735783) (lf 8781289765007005958152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81605370651179753903570950) (lf 92369916493864) (lf 8781587021274110623786) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 86865311285278) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823225868432) (lf 8855364996966898057270) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17249001705) (lf 1062927584632881164) (lf 17249001705) (lf 17249001705))) (node (node (lf 12416376969) (lf 900819991971561526) (lf 8781532987974186729532) (lf 12416376969)) (node (lf 35738221977645) (lf 8855211866882985787432) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820749) (lf 1144046255204171888) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 140753461166092) (lf 3195149) (lf 3195149))) (node (node (lf 127005875314855) (lf 1144030864524427348) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 7379562415175108132908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 140751649718314) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 1153035863748902932) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134925950983) (lf 819744752043212816) (lf 7231970444888118886438) (lf 40134925950983)) (node (lf 61027123585063) (lf 7822284257551779889168) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322785372643846045710) (lf 139646432919604) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1657386792662138960) (lf 8707610875103090622472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 1153024870645727282) (lf 9346855575561)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 109959484866618) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816755) (lf 140748494503948) (lf 17114816755) (lf 17114816755))) (node (node (lf 12617728148) (lf 112163272884282) (lf 8560172060188781084734) (lf 12617728148)) (node (lf 69823350956079) (lf 1080956277062271016) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925349) (lf 116011630624780) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 7674611224670521081870) (lf 3178789) (lf 3178789))) (node (node (lf 57727112224777) (lf 7822131135164449013776) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 7822347323339725979692) (lf 13490512007) (lf 13490512007)) (node (lf 15638241449) (lf 950373882933149752) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 6567806592340562624548) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 6936804524210208047140) (lf 1597573)) (node (lf 128105521160329) (lf 7379472327789397770256) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 954863182198259758) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 1071979320820219984) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490266249) (lf 107212987334686) (lf 6789203553321033809962) (lf 13490266249)) (node (lf 1466419) (lf 1080943083728535568) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1080977167783411764) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 10939760686) (lf 8707709980683172020280) (lf 12013756563)) (node (lf 35737953542185) (lf 9371810767442782191646) (lf 35737953542185) (lf 35737953542185)) (node (lf 729173) (lf 7822347334334842257472) (lf 729173) (lf 729173)) (node (lf 140204578824383) (lf 846777889042399244) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 303139) (lf 1080971125838446656) (lf 1153052362329145452) (lf 303139)) (node (lf 1144019871287656606) (lf 927836086473179180) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 1004407181514620964) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 8781713106670514438158) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 9002866882067200196644) (lf 1409392645)) (node (lf 1417261) (lf 79168729939984) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 927851479636181038) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152620) (lf 1044909887320064008) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887797105876965343236) (lf 107212987924510) (lf 8707709972986590625834) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 6715389548831227346974) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 7527136373262611120182) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023667) (lf 1153035862943596552) (lf 2023667) (lf 2023667))) (node (node (lf 3691175943) (lf 116559171977268) (lf 1153051259327840312) (lf 3691175943)) (node (lf 32439015923739) (lf 1080950780309930014) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826971) (lf 1144024264971616328) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 1062953972912341004) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414894044026257412) (lf 1080976073842098252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 7822239236948668891180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 950360687853895722) (lf 7449944167) (lf 7449944167)) (node (lf 3309885) (lf 9002812830075578630164) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 1153014974235623462) (lf 2617368583)) (node (lf 12684992677) (lf 819734305340571664) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 918834384642424884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374758) (lf 6936714436824497684488) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87420906365063) (lf 94568939159596) (lf 1153051258388316202) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 1144001175226794014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 1080963974449463350) (lf 1990867) (lf 1990867)) (node (lf 17248985273) (lf 747687700647411724) (lf 17248985273) (lf 17248985273))) (node (node (lf 101165137297544) (lf 954863187500105782) (lf 8781587031169715273788) (lf 101165137297544)) (node (lf 11658900736126696718380) (lf 819747494782418984) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810645) (lf 950373879711924232) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 6936714440123032567822) (lf 3162383) (lf 3162383))) (node (node (lf 1035920284480454790) (lf 139648916504700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 8855301941074556616748) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040680) (lf 950363986925699122) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391821) (lf 1153055654958497812) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 864780748316999696) (lf 8781496947082539794470) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 7527172381168909221904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405666967751) (lf 954868679756480564) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194349) (lf 6936741458422261956616) (lf 16175194349) (lf 16175194349))) (node (node (lf 44531361898505) (lf 94568939749420) (lf 8707718984583891894322) (lf 44531361898505)) (node (lf 135802505339063) (lf 819742001921966110) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 116556554731578) (lf 729111) (lf 729111)) (node (lf 14020088513050675347548) (lf 140748628738060) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120958896783508) (lf 131952334995514) (lf 1153049060707205182) (lf 120958896783508)) (node (lf 69823216705591) (lf 7084369471799921393704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 17181597708) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7010591488410552565774) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 6346436645261274316816) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 8855392013067104190508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 1071972722139840568) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473755) (lf 7674611236765148987428) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 9002839860469435924516) (lf 1597575)) (node (lf 58827026571307) (lf 8855211853688846254096) (lf 58827026571307) (lf 58827026571307)) (node (lf 936859236700815496) (lf 105557411708974) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 140753327775852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885787659) (lf 107212987383838) (lf 1153019372550635562) (lf 2885787659)) (node (lf 92484965266054652776169490) (lf 756691601904173086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436448841) (lf 116556554731572) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1153024867827154952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243022085866012676) (lf 107214597963828) (lf 8707718987882426777656) (lf 1243022085866012676)) (node (lf 12953526455) (lf 8855337962174994251806) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 8855392024062220468288) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 1062950674377408524) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 1144021520621748288) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 864785690750517292) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 1062965521542905892) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 6936714443421567451156) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 8707800041680603316260) (lf 4630683653)) (node (lf 33538124898317) (lf 927820693310439440) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 954876376337989678) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994217999302828) (lf 6051171642093026263048) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797121270329483268) (lf 878296496611885096) (lf 7674701312056231444522) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 7527046288075924013086) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 9371810780636921724982) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783987) (lf 1153055654153191432) (lf 17114783987) (lf 17114783987))) (node (node (lf 1499287) (lf 10939760692) (lf 8560145037491505184828) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 774711498374479912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 954875279510765644) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1044949469739221004) (lf 3514795) (lf 3514795))) (node (node (lf 1026913085091496068) (lf 954876383787122766) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 864785690750566444) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 950367284923760682) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 8707691946493453205524) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134610055) (lf 774698303698001936) (lf 8560090982201348735014) (lf 10134610055)) (node (lf 1062952877763674276) (lf 927820693310488592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 100063880069172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144045712696983758) (lf 8707601867903835865096) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955783) (lf 94568939208748) (lf 7674674294856513683506) (lf 113810124955783)) (node (lf 34638441930791) (lf 900806791724957726) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 918839882200645690) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753999134904) (lf 846766893925957644) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3959676955) (lf 107214598537270) (lf 8781695117560772362300) (lf 3959676955)) (node (lf 35738356244535) (lf 1080956277062221864) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 116009482878988) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 8781388847497343172622) (lf 3293455) (lf 3293455))) (node (node (lf 31338833174565) (lf 711647909048991760) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960214593576) (lf 1098994319501459506) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211601) (lf 7010510435711887654948) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205152083120300036) (lf 954870333050617872) (lf 8707718977986822127654) (lf 9740205152083120300036)) (node (lf 12953428113) (lf 900799098633388048) (lf 12953428113) (lf 12953428113)) (node (lf 131405532717199) (lf 918844280247222324) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194321) (lf 6936777487219280986120) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 10939170862) (lf 9002893911361545863218) (lf 5435957261)) (node (lf 105015642742935) (lf 918821190502924318) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 139646433460282) (lf 974871) (lf 974871)) (node (lf 114852565098911132447113276) (lf 855777391849848844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551816850382935736334) (lf 139648916504634) (lf 8560226106682844512324) (lf 10551816850382935736334)) (node (lf 34638307647519) (lf 1144006672785031208) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 140751649488910) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707709957593427836942) (lf 3227943) (lf 3227943))) (node (node (lf 15637749927) (lf 756683906128085008) (lf 15637749927) (lf 15637749927)) (node (lf 57729259970569) (lf 9372026947921477763116) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1062965523153518652) (lf 7449976939) (lf 7449976939)) (node (lf 3440993) (lf 9002776810074652622884) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 7231925407792333471780) (lf 90119)) (node (lf 15637749925) (lf 756683910557270032) (lf 15637749925) (lf 15637749925)) (node (lf 114912455614661) (lf 109955995041838) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 1062972120357503038) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261111943) (lf 1144021517400522768) (lf 8560226090190170095654) (lf 110512261111943)) (node (lf 16174620817) (lf 9371864802941729341456) (lf 16174620817) (lf 16174620817)) (node (lf 8781650092566125265038) (lf 1144024264971190324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952553) (lf 6936804508817045258248) (lf 17248952553) (lf 17248952553))) (node (node (lf 14026940553) (lf 13086703662) (lf 1153049059901898802) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1144001175226892318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 900825486912454720) (lf 1827015) (lf 1827015)) (node (lf 1720444884832075838) (lf 140748897206284) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 999903581552459918) (lf 918841539252813888) (lf 1153049061915164752) (lf 999903581552459918)) (node (lf 140200686117047) (lf 8855337967672552390696) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 7674728318260832927758) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3375473) (lf 8560136017098110894116) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 79168729890832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 139646432919598) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 747672307484426248) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 918841536971112478) (lf 8707691958588081111082) (lf 13624270987)) (node (lf 1089971177395601554) (lf 7527028273677414498334) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965257) (lf 864791188308705334) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 1153025967338799112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220741) (lf 107215269134388) (lf 8707746009480191049784) (lf 1220741)) (node (lf 12953526441) (lf 918821193724297246) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 7600977402648716738632) (lf 1827037) (lf 1827037)) (node (lf 141304358904001) (lf 936852081955274764) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 29140078370853) (lf 1080973872671359048) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 1080958476085526572) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443613413) (lf 140752454975524) (lf 16443613413) (lf 16443613413)) (node (lf 3178809) (lf 1153012774004375572) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 59926403915789) (lf 819734300911386640) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1144030862041055278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 7674485120582419595272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 1153029268155433002) (lf 43432789794827)) (node (lf 31339638464533) (lf 9371720695450234617886) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 7822338321638029361206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249001717) (lf 846754799297871884) (lf 17249001717) (lf 17249001717))) (node (node (lf 12282159239) (lf 107214597996598) (lf 7674728343549600366652) (lf 12282159239)) (node (lf 33539064504365) (lf 7527046293573482151976) (lf 33539064504365) (lf 33539064504365)) (node (lf 761941) (lf 954876379022393422) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 1099005860212703244) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952419553314) (lf 1080980471888609364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1080958476085575724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1062972119015325738) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 9002857866071852417044) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 107212047761424) (lf 8707691956389057855526) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 7379562399781945344016) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523106831) (lf 116553870164020) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 6936723444023752441864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394321764486) (lf 900827139401121836) (lf 8560136024794692288562) (lf 927828394321764486)) (node (lf 93696104730989123407757334) (lf 86869740519454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1144019866924613690) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 1062939679260966924) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579275) (lf 109962102112314) (lf 1153052359107919932) (lf 10671579275)) (node (lf 35738356211743) (lf 864783491727261736) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 122608163454988) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 8560036925811680657422) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 7379409277394614468624) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912811079) (lf 8855355984270085161004) (lf 6912811079) (lf 6912811079)) (node (lf 16175145189) (lf 1004406083345154104) (lf 16175145189) (lf 16175145189)) (node (lf 3490133) (lf 8781397866791225835556) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 8781451909986754379812) (lf 1138821)) (node (lf 12416524425) (lf 6715389541134645952528) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 139646432870446) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1062965523690389572) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 878296495940796446) (lf 1153051258119880742) (lf 11342585993)) (node (lf 131952939434128) (lf 8855391997673941401616) (lf 131952939434128) (lf 131952939434128)) (node (lf 62127843434573) (lf 112158508154932) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 7010609499510527197192) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 116559171977262) (lf 7010609525898806263864) (lf 10403094675)) (node (lf 35737953558581) (lf 7822284265248361283614) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630359) (lf 8855355995265201438784) (lf 1630359) (lf 1630359)) (node (lf 141304358985919) (lf 1062947375842476044) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 532511) (lf 954870336271843392) (lf 1153051262549065832) (lf 532511)) (node (lf 139650863194294) (lf 94561490026540) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047258181) (lf 950362886474530852) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 8707908115977032499214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1153024869706203172) (lf 1409359877)) (node (lf 1053936882281627786) (lf 79173159075856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 1080969471201902638) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 855758700151930888) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42332338626571) (lf 1080953531370700830) (lf 7231970447087142141994) (lf 42332338626571)) (node (lf 31339638579237) (lf 9371702681051725103134) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901283135817486237712) (lf 100063880101942) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 134706416615636) (lf 8707800026287440527368) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237015) (lf 112163272884276) (lf 8707908139066776682552) (lf 1237015)) (node (lf 34638710399019) (lf 8855392005370522796062) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 8855365006862502707272) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 1098981670956531724) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044227608610) (lf 927853686511222860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 7379517379178834346028) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1044957720237375526) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 6936777493816350752788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1153055656032239652) (lf 1105927)) (node (lf 12684992683) (lf 7600878292670588829712) (lf 12684992683) (lf 12684992683)) (node (lf 130306155323589) (lf 100059450884148) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735759) (lf 7674512142180183867400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370723237347941498886) (lf 107213659013160) (lf 1153035865225297962) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 864777994169073694) (lf 64325524299813) (lf 64325524299813)) (node (lf 696403) (lf 927841587118587958) (lf 696403) (lf 696403)) (node (lf 17249001657) (lf 1071934784021839884) (lf 17249001657) (lf 17249001657))) (node (node (lf 12416360585) (lf 918834390481076278) (lf 1153029269363392572) (lf 12416360585)) (node (lf 68723839311925) (lf 774711503206318120) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 1004392885984198664) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 140753863868428) (lf 3244301) (lf 3244301))) (node (node (lf 127005875298439) (lf 1144030866671910996) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7527136367765052981292) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454227529) (lf 140752455024682) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375433) (lf 1153049057888632852) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40134925950981) (lf 878301992559493136) (lf 7674692302657953431590) (lf 40134925950981)) (node (lf 61026049777679) (lf 8855301925681393827856) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920481182758551566) (lf 900825483422728244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657386792527921232) (lf 8781397851398063046664) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1140973581) (lf 954870334929666092) (lf 7231979458684443410482) (lf 1140973581)) (node (lf 135802102669491) (lf 7379517371482252951582) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 1144024264971190330) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816747) (lf 828753594659684364) (lf 17114816747) (lf 17114816747))) (node (node (lf 14765211796) (lf 113260637044794) (lf 8560226103384309628990) (lf 14765211796)) (node (lf 69823350956063) (lf 92367298658344) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 116012436029452) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8560054940210190172174) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 8855148803294062952464) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 8855364991469339918380) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 1004417078461595704) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490135) (lf 6789167521225479897124) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 7010591500505180471332) (lf 1138823)) (node (lf 8560118005452542083208) (lf 7527046280379342618640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 1080963973643681838) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 140753059340392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454313395251101828) (lf 819744752982736926) (lf 6936777505910978658346) (lf 7379454313395251101828)) (node (lf 32439284441139) (lf 9372026932528314974224) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 113258019799092) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 8707709954294892953608) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 13087244334) (lf 9002857885863061717048) (lf 7748434236364146507923)) (node (lf 11511056563710617616424) (lf 7527172388865490616350) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 5973385289) (lf 8855365002464456196160) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388927) (lf 855785088431357964) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 319523) (lf 105564056027200) (lf 1153055660864077932) (lf 319523)) (node (lf 139650796011678) (lf 954857684640055340) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315693605) (lf 950373881590972452) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 1153051256509267982) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1153025969217847332) (lf 2483134469)) (node (lf 33538124898341) (lf 864770297587728400) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772246155) (lf 1080973869248479278) (lf 15772246155) (lf 15772246155)) (node (lf 8855504637150434525356) (lf 1062924286097981448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000834017446539126980612) (lf 1144003926154002462) (lf 8781496949281563050026) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 774706001218994206) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595529) (lf 7822284278442500816950) (lf 132505178595529) (lf 132505178595529)) (node (lf 2089207) (lf 8781695088973470040072) (lf 2089207) (lf 2089207))) (node (node (lf 1237139) (lf 116561319460916) (lf 1153055657374416952) (lf 1237139)) (node (lf 94902964506261946789871642) (lf 9372026940224896368670) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728715) (lf 7822347340931912024140) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 140750239547404) (lf 3293443) (lf 3293443))) (node (node (lf 774711505958748292) (lf 112163273277516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 950362886877184042) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1153019371074240532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 6789203551122010554406) (lf 9597689991)) (node (lf 15906218149) (lf 9371765723749927010320) (lf 15906218149) (lf 15906218149)) (node (lf 990906280989769924) (lf 927841584031383604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080995317913796814) (lf 7010501413119470108680) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113809185431687) (lf 107213926858796) (lf 1153055656434892842) (lf 113809185431687)) (node (lf 1499191) (lf 819741997224329246) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 9372026953419035902006) (lf 1728659) (lf 1728659)) (node (lf 16443580601) (lf 765702099425329164) (lf 16443580601) (lf 16443580601))) (node (node (lf 12349259912) (lf 1080963977066709046) (lf 9002947960054632546364) (lf 12349259912)) (node (lf 12953559213) (lf 92362869424168) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 1044957718224109576) (lf 1810637) (lf 1810637)) (node (lf 3211535) (lf 7010501416418004992014) (lf 3211535) (lf 3211535))) (node (node (lf 8486322021408760414342) (lf 139651063988348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 864785694777147436) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 1004407182454145074) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 6272640672762163413028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605864921497911300) (lf 878307490117713936) (lf 9002857875967457067046) (lf 79791760605864921497911300)) (node (lf 12953428137) (lf 7600959357463881646096) (lf 12953428137) (lf 12953428137)) (node (lf 114912858267791) (lf 1080969471201902644) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 7231889363602151653384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957263) (lf 107213927448620) (lf 8781505960878864318514) (lf 5435957263)) (node (lf 101717107859607) (lf 9371765731446508404766) (lf 101717107859607) (lf 101717107859607)) (node (lf 974931) (lf 1144030862041055290) (lf 974931) (lf 974931)) (node (lf 14020088513050675347516) (lf 801734195516096524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14765490324) (lf 131954482479162) (lf 1153051259730493502) (lf 14765490324)) (node (lf 34638576082975) (lf 9371765736944066543656) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 17181696012) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 7231970431693979353102) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 756683905322778640) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 954857687324721196) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 1098994319904112696) (lf 15638012073) (lf 15638012073)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1153022670682914852) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 774698309066784784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 109955995090990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 140753864646772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 864780749256523806) (lf 6936804527508742930474) (lf 2885804043)) (node (lf 92487031319406406334308386) (lf 756691602306826270) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418185) (lf 1144030862041055284) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 7231979435594699227144) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 10939220020) (lf 8781505964177399201848) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 900806795214782494) (lf 12416639145) (lf 12416639145)) (node (lf 1007691) (lf 954868682440998976) (lf 1007691) (lf 1007691)) (node (lf 9445881518900173848766) (lf 1098979471933243404) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 900814488306352172) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 7010501419716539875348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 59927477723179) (lf 954842291477315600) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162629) (lf 1080977167783411758) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 6124958618387998687240) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 92369915854888) (lf 8707718980185845383210) (lf 1171471)) (node (lf 64324987412501) (lf 7600833264370896437278) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 7527172402059630149686) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880247) (lf 738668406630367244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 13087244340) (lf 8707718990081450033212) (lf 10671546515)) (node (lf 1548349) (lf 6715389554328785485864) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 9371900864724097204300) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1062963868517138444) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 113260637421646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 900814488306401324) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 950373881993625642) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 9002839851673342902292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 774708755769425936) (lf 9002812839971183280166) (lf 11208351879)) (node (lf 34637770743847) (lf 954842291477364752) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815684) (lf 1144014369366392884) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385))) (node (node (lf 711647915559436422) (lf 107213926907948) (lf 8707691962986127622194) (lf 711647915559436422)) (node (lf 34638307680295) (lf 918821190502875166) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 927847081589604410) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135256306679992) (lf 855774093314916364) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 105557411708963) (lf 1153049060572987452) (lf 1302683)) (node (lf 35738356244527) (lf 92367298609192) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520221225040) (lf 122606552645644) (lf 193520221225040) (lf 193520221225040)) (node (lf 3178773) (lf 1153011674090078222) (lf 3178773) (lf 3178773))) (node (node (lf 22542605918217) (lf 711647909451644944) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 8855337969871575646252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 1099000916571226162) (lf 16175145191) (lf 16175145191)) (node (lf 3244369) (lf 7231871364596804927524) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9731907719) (lf 1080971122617221136) (lf 8781505954281794551846) (lf 9731907719)) (node (lf 16174817453) (lf 9371846788543219826704) (lf 16174817453) (lf 16174817453)) (node (lf 131405532684431) (lf 927851479636181044) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177961) (lf 7010564463514253410312) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435957257) (lf 13086654510) (lf 8781587025672157134898) (lf 5435957257)) (node (lf 135802505322663) (lf 927828389891883038) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557378146326) (lf 7527172407557188288576) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 14020088509751603462204) (lf 936842186350477324) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 105014032031887) (lf 139651063988282) (lf 1153035866970128452) (lf 105014032031887)) (node (lf 69823216672815) (lf 7822284270745919422504) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 950352989795991572) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8781496933888400261134) (lf 3309863) (lf 3309863))) (node (node (lf 128105521160359) (lf 7084306408210998558736) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 1144008871808827436) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 1062972120223285308) (lf 7315742763) (lf 7315742763)) (node (lf 3473761) (lf 1153014974101405732) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1940ea523d832a077413681c6a47715540b95225814a08ba910c211052547ee22c876c854f068c34b82a68f971fdc3e551d98c1608ba759c59f0c653ac68f8876c9cd7068c2b782a69c9f15bc2be863a8ec30784735411da3b2068c08a8e5b032a047416b82e905d63a84735922524423ab42c885b703c206c43b688390ef2072c0e3805504be09b47238e7923f63ac208ed1d90346045472d8195054a0a8c34b810b02223acc727859b00760b4c0da877310461d8408e51d9846a48ec8ec8e92a477045472d82431c6548e61d48292a46f0fb40145235813a02ea919c3b709b60f1a917c1a3245d48c60d185750afa0764917c019055548b61b0835d15ad48ae00b801f03b215dc15552298222489e0d182a8a44b045472d80371c65488e32f8632a4431b6475a521f8b4217e290ec6710bf1486e03281d6a433172428951c18092470290bc6970549204e41a8812a42b181431a474d90761d32909c7870e6a474a398c7310e9a02ca908c19705b60a7a397c72f0015483e2d586348f6720d43d941818302037a906c6130a85482e1db859909b60f228cdc19d23354826229844b0a851e5641c8794a40f14f422d41bd833a16940de52058b56480e0ce81bc87c30eec1f0520180ca144a8ffc5bb0bf147f602f81d4a3f7029432d51f983a2074c00b8575046520862d781b9833a06e239dc73b104147c641c87788efb067402585b10379189e2c983b7007211141e486a70c4d1cd639a877c8ed7208c3b551ed877a018423f85c507e9477e31991dd8c0e18242a151db8c0a19528eac16b0a853abe2c38029039e161c01486c5028e0c220dfc19d0b5e1a5c0df8011054d3aa63bd8c5590761e1222fc1f1033a20cc0dd856b0ada117a419c00d001e07542ba822e90631a0c31a47a7833a003c0df4797833a06fa3c1c60b045906de3ca88390f4d04560db811523da05623a8c4590e9518f60ce863c8e730eec02585b107b91cb61dd804b0b620f7a354c19d0b4a06e222cc8390f0506de08a819d008e06dc75785ab037d06de7198619008e04548f6819d08b239e40df81b723be15bc2d285b10b5e07c47548225088a476c7448e6b1d020b6c62a868f8d761b7a22fc1d5002e08ba22cc2410c32011c08a91ed1d1206740df856f0b6216bc7548eb3088a08948ee8ba0844b117c2958458822b067411a825704aa09347578e931c6639e42ff809d23e21a3c75483bb0b6206f40ed81f10406081c13b8e6b1d123ab42db81151c9e089435483df023e1cb2354c58b077613642738eb30de60b14354883110661cc439a8811103a176431383f708760f72396c3bb0e5a0f82112c19902160444740833105b608943c38835055a1e5c14e472d8052155c271c43108b5047e1f68420822b3ab42c58e89077617fc7198e93046a046401a82c3023e4754740811508760f741f084e308420fb48de8174822b1a5c04e85ff033202ec3a587510e5a1ce43c1881f044a189c1a282a90d5e31c408a855302e9475675986f31c9e00d404e85ff046a35548ea862723ef02ec8fac81f23e71fdc3a851d5877610ec1f0875f8aaa13b208fc035077602740cc8331021a08943c1872d0e961d7c05d811f087613641f048078e9e1f2641a87c88d1f38cc01c82571d5e11142ca83b704aa3a4c1268e7923e202742ff8199046a067434781bd0ade16bc75986f30c4e206440e872d0e6a1e0c3e4822507920cc426d8e8123b6393a347ce330072095c757844504aa093473c809d046a06740f882071cd63ab42db868f0e5a4752347ceaf1c6616541db809d0bfe06647498783100e08942b483310d1e3a041548111022a05b28f8c09d0bfe066411a819d002200ac02580471d52393c1db8595088a02ec3a5874f0e5a1cd43c187c9044a0f2419884db1d02478475951ed840606748f48ea923da06e40238e4f1c6600ac00783b7033a15b42c485ab0b5e3abc759844509b60f243e487350e9e08bc73c91ef813a090405d51ed840647ae0ce81b6a3d3067402585b10375479e40e91e5906a1dc28f1c597007606d2118c615015608c28f0c6970551477e8ef8e4f23c23a2410181b9036e15b40078230a3c30ac41658e811d6616bc34b82a9002206fa8efc047036e06fc101856f0b5e3a2475991dd85663a048edc111055147661d68358a3af182c31d51d58e9602ea405c735101615a231ec2a3054a00442b781be8c7318e42b6863ca3a7066402a826103911d8e426876281cf14fc22b40e581ca005c07351d18346058415451cf80a616dc0e451cd8156150a8e5c0a50c1608ca8e4c0d52389471e3458292a38b057c0c151b58ab246d2204c4090a2535ae30886569ad335a46b58512a3870aac2be8232a3830eec27385ad07c146fe0ce85b1037d183e307860d0a8546f60b0816300511f8e3fd85dd90821f8a2edc5dd0ac2176a8ddc167015946e642087fa8fb710d4244473d8e7a1f6a8dbc55907d210b42588482a36b0fa424351b38d360aa232dc6110465196632d85750cb146c61918156a35f1d9c4018854a35b02a411847dd8f8e20ec3ee51ab8bfe188a8d4c5b50c0219228d3c30f06ba0a5c17251a58a1a025420f51a3852e0d0416a51a1876e129c25083c4a33f1994331915aa33b057c0c2519b808e06fa8ccc111054d3b860ca81b09cb3396401b80311c613966770802d1cb1) (ReplayFast.packedGroup 6 0x2a6e26783c309b927d637392788f3f21343cf484b969205623f5c84d0fd613fa41fc6bd0d82161a3afc4d10ebd1f063e187c08fb320b43ec476587064aaa068c76501a22d3c2a58729169a485c4258b3f16762a6c0c689f5027a46c493e809102522d1459e8b4b21261a9c3fe87e5107d2cee0af92ac9097212c59d8a9a90971d940688b4f0a964a6c5a886e70e522d3490b818d24f227d4425884d0fc21fe48498b4501222d0c0ac50938a32129c2af4b3b969e4a6c5a886e71676212c42687e1169e152c90b813902a62d0e094883f257a2cf25a0c5c10bf103460688b42917b010403f88bba37a05ca068d217117622f40c78191153627d42ae81392392054c8e280d125291d965a08a9b242e1d9445d818d13ea1b7428886bb0d721ad40a98157167e04a403f8b3d23322d2c0eb8b4f0d4e44dc84982db22192d06967815f255a2cfc90b8765117604e436e81530d6a04a45a08b3d23322d2c14b8b4f0d4e4432968c4bb090d4b3e5a1921725361d940c78a9b257e4b3635d86dc96771acc59d8704a59702442fc52c98e0a4b1e950855e96770dfc59d52178652485a962c2cf20251e8e41b87a2a5831ae435a8586a42f2d0c9609216a587212c42692c2a4ef49dc42552c38f720e8295fc55d02724afa960d29b0aba04e419192bf871e467295ec6a716954a6e3b286b725362d0c39286dd25360ca45a152bb8ab60e248ce52b98dde1bb42c3469d89aa1bb434e52b78b3e17e2276c4d10aa613b295ac4d109d94ac62ab84b5085a115a957c59f0c6913a626884e89003200c400529ba5360e642ad88bb117a063c54d91c902be04e40c180d1252a0d640b6529b832227d293fc5e724fd48762dd859f243920fe08c81291696133c28a84e08ecb1d9494d8a9a8ecb4ac41ad883f16a21d949578b430e4a0ed45a0831d167e0dc459d52b1a5362a6c95892af16854ace37483450df14ac641f8b510d6e156c3b288bb0e4a0e245a0871b076a1a5418e8b4f167e2cf41528349052e4392957c83f16a2156c3b288bb117a06444fa81392392057c8e280d1252a05b294dc83f16a21d9434f818f16861c945a08b4f06520ed459e838706924a6c59f464d8c9619342c3483f907e2d3a955c6430e0d20fe34f8b4125562d2c375854f107e1be41a48b3ca55b15741c2814503092d2603f8b47811246f241fc69f16824aac5a592ad168614542a784cf0dd61d9441f88471082200c3fd884f0fce157c27084dd02322d1c54d9279167e0c7493e4b47891615740af81710a56155c5a384a3078612344fa8b45169203641f48482a55b153c2678363068a49cc943884709e6200c3f384e10232153c94b8b3f031e2a6c0a2832302a54aae3b292ab168615540c78a9b250b057c94252ab8aaa13443b288bb117a4a14094832902c605840a984eb02b204ec0228028a553057c0b951c982864722953c16701a2060a3d2c7c30f494a961a79272a54717c437052a18ff24a7e426884aa53b1acc1b48704a50b04a40b852798d660e043824765969e0cfc34f87650aba156c2ac8a9b16a22d242a586e70df220fc420884f16820dec383864716751d963b28b43250a485e0c78a9a8ecb4a1454d9217169615545a78b3d067e1a7c45d88bd16821ba40ae854b25362cfc93c8b5106f61be441f883d108221343b287fb109e1fc438387050c7e13f427984f702fa157c29280bf08d2122c2128485169149e618e86bb0d561c941c386e10e361c7c2dd854124f14a6e2a5815d0dd20a5c1b9929986761eb4426883d0df14a1609c9284a52f1acc1b49286a50b1a7c8ce835b169e0cfc2a5929716860e141c48b41167e2d4437486b325094a5e1cc8358a4f71acc9435217917622f493d8b43031e064454d89f5027215740af91c9238a034494a815302a20c8c044802909ae485c08b5295824e0484014529387d21082948c841107d49ee5a78b41067e1a7c948927b15354a4628a86e90a9e133c194813902a60464270928f8fce200c42386f8a51b0a5c16a528b852e0cea944c32925011f9641b87e4a50f1b9c942d2730e0a4a0e41f8841109d4a0609c8152a37346e441f527f8d6e156c2ef85870dde192c38c527b86520cfc34f8b4124fe2d4435b927aa4ff1ba428a84cf0a960dec37c883f108e2104401884f0fce1c1427086b302322cfc93ec13d02a549ee26c855b0e4a1b842d086af0dda0e9438d527989a21ab430785868ecf200c3b35277909a1ee293ac13d0d860c12939c6e70df110de21b8542836300fc0d852718aaa13aa937c553079613aa3bcc0770ef220e439f526d8c221952935c6c30e35486e0cf85c9243548fe0cf926b05f2144c2e4923ea4d7067c0e992198d724862934c5810aea01640ea52678b3e18da932c2350c6948f616e85b92479498e2d3863aa45702a42a147b3834648aa3b8c7b30ee149861ce817b0325497e2ab84568553068c08882a9054715f431a411d823a068c0ac81110546497609e91b0a4b70ec41ac52598d6e1b7a92bc60504b949563008269013e088a155c1a30555494e2e081fd23f9494634b92288f0b015413081950f0a07242b08565035e47ec9224785832a1de43bd883910761db43c281af0ac64912927c67b0e261caa926c05d0a25492e088924983460a8a923c5bb0ca9491604f82610445490e33d83ab052549062fb86dea47f)) (q (ReplayFast.packedGroup 6 0x4d960478156a6c74b9426e530f8d664caa92dc5ed0b0d468e195815497ab16c41f0411f82724712049c093023e024404a828a977b14440ab4ab98fb21ffa471c13902ad238624691e2823f2f4c2a3851517ae047c470925b0bba1fec471848b0abd238e5e78bd30a8e14542f8842107d22f44246855e91c3054409c8ab911c2130c5de48e182a2143c2f88420823f238447184bd0aae4ce42f88127023e46f4987409381262f4a5dec18d1425024e5ea8093142612b42a3851517ae157c3fd85dd2522496c99c8bcf0c36468c5de86f4a673155c9ac530782764c5a8d1d2e517ad465e3028636973b035c06992952671024e5ea8b9d01260a325cecbd517ae02442a385150abe1fec3ea85dd24b6468c0a88159179e18e4287861b260e2e7436b86d90d4e465a92dc11924b5468e04884bf051a0cac2fb91a2a6c30e2c0c2535f8fb2214c384535da5de1bd29adc82b0cd511f623e8852a6b30d640bb535781ba47129aac51103094d4e02b91c4a6a31adc395534f8a7a11729a6c6bb0dc14d2e02282248f9f4a7c3e75349885e161a9a3c51f0e0511f63ec846e8873183c23e8438a68b0fa42415343818a3e2a9a0c43108ad4bde1f2846c8fdf17543f78810a347468c21083c10a1a4bdc26e533f808a0f6a99ec5a70c6920d60a38834a6771f8c26e53398aae4ac40b783cf23792cfe2ab8b3e8127129c24c8bcd17a2024c2fb9308a66f0f0c99ac4df26671774998c7fb0abd4cbe0af816e8e7b1cf4417532d827e00a2995c6e70e094ca630d866aa64f173436f53258b5a0f72991c11d055e396a990c0bf02114c7e2168480a5e7191423852d18b223b82967c15f24ff15540b74117827e045a92dd2e509c11cde30786568ad31cdc2b452458d861c6a8fcc5a307b946fe02591bea3c7109c23551cf80920f728e1c64306fe1c228d1c5f70845213637387649083168c1ec483b87d2106a41cc041008a13aa41bc05b0a250f561ea84e8906b050401448338d664b3a416c72324fd20960d191c290470c3c8d1481b85a24bca40bc55925a106c62ce81b08f07067c3c1480d834247e2404c1a10f05200e0cb92448fef096492d47f583ce473a3e1c1a110650a860ca91e2838b065c0e2419b83360a8214fc19b053d0a760cd829c8393065c0e441c7832e071a111c1990445087e0cc821e8443066411042278332089a1e2c3b707890f1e1db83c687930edc1e441af832a06ba0dac1950369138626784e089bb133c26e41b3832a06ca0d6c19503591ec63e187b08f3b1f0c3ce473390061cca005c83500151d0e41a87428fdf20ec3f7472f90761cba3e3c83b0f8d1dbe41d876e8fe720ec40d478f905a1e3a27fc83709fd1f4e42087d28fab21043ea478d90821e323f6c84d0fd91eb642687ac8f2321343c847b78f6e20923f8c7b7102d1f363db87cc8ebb1fdc3ae47478fee1d1a3d5c8230f551d5641c87548ad320342b447ef901215a2292c7f50a491fb63f885248fa71fcc29244ff8fda13fa399c7ef09fd10ae3e9842a80171ccc005531d8b6e072e0cb81caa63708b42be822b003e489a98cc15f24fb04e40c25271864649f292ac4d124e1482e01e920aa44b066492a51fd834248928f0c19f23f947262ae91c8a38b15748e251cb8342472a8d9c1a323c11f6e2ac87daa35b068c8d9465b8342196a1ecc3bb07b10f7e1dd83de9d0306848d6411789ae045a0ddc19d0375075e0cf81d683b3067c0ec422b834208aa0eac19f03a9074e0cf81d283a3067c0e844eb89a213aa277c4d109dd10e61df843887b70eec1ed43dd87760f72241c55909050fd61de83f484670684119422d834208b2117c1a1045d12162ac84848903156424044878ab2121a244c55909111c862ad87208e33156c38c471d8ab61c7272dc1151cb5047608e8e80854b068c1525199834646620c4c55d0311060e2ae8182830b15740c2471b8ab61c6a38fc55b0e3d1a7635e869ca4a7067c9294231834208c222fc24d08bd4c5e0149295026e05420c5c55d031546762ae919ca62b0fac28953118aae4c42989c11926194c460af930f86b205ca986c55702dd4c2e250861b23154c1e9848bd10842107c25f83c1260e2f3a984c3e909721082983c61b260b109c2235303885a116a980c5f10db5061e2ae8186a5ff156c97f4bbd8dd22ef297fc1450716467297ec51102a54bee2ac83e90a254be638086e70e561be42f892f78d3e1b7a97ac15302b2144403486df0b9a1012979c2cb05a64052953c55d254d4bc62088512a5df1f9c42352ed8d3e1b8a975c5a50bf14ba609e8154a5cf070c83c52e58d4e2e72971c50f08414b862498402a5bf1f041d047d1906e1f4296ec1390122054296dc6eb06ea1acc38252d98d760c8c370526b8aba0e2c93544df899e137a201c3e508051e4e416879304e94b5e35b86dc8e6f002c3fb8736a5ab07bc73152d3883a39be28781508fcf200c3f34e5f9d6e397c0f08e6e8faf21343eb51d983424762967c37f05cd4af636d869d24fd49be268926ea5370f34112482b905a20aa90bc5110db946c635c85df0db52d4628986db0be20fd2173c1c305cd2d3e4168792969b4a443dd4303885a150a180c3010a220c0a5a5c3490df12d26094927c968b11e40724b438122055a59fd1bd02dd2cf6044807f00511e860ae82e506761e843d7c8410f5d) (q (ReplayFast.packedGroup 6 0x742a41d483295552be1c18ce6945b15642ae8a2d15a2030c61f4c2b9856030c51454ad8bfa1892a55c55b0aba52ac613836f159952ae2ad855d06c20d8c56a54798ab615749e98ad528f2306a8d4c469235152a60208096a9231704a4854a780b20752a52c05903a1528e02c94a18b820752a4fc0ed00a201caa4ec3f70989526e758947ca933146468154958aba5254a4bc36f06d20d8c57554958ab61574a4a8cb106c22bdaa4ac55b0aba0d741b38b06a9274f74059549183aa00742c3548fa3e602caa46c38106ea2be2a45c55b0aba3074567837b186552260299474a90f0dcc67354858b8e0752132c265013e088aa41c55b0aba0db41b5835f160d520602981caa8ff16d42eb547d80aa09bca3a547b80b200a2a3cc373184d51de5ab8b6106f62a72a3ac5b903914f4e2ad855d27a551ce32f944aa8e318ac2c3546f80aa16dc0e44b898936128c5c4546d8bae1fc43c0546b8b8e4782a34c03703590b8e16182c720590b8617184fd05c1519e01c83c5100e02d2a32c0311dc1518e032805f090551862cb945b23ce1892a2fc5b50b224fe4a2d545d8c0a171c33984790cad516e01b8ee0a8b3105439c545780ee51563e687489f5b51547d682cd2001515615b82b51f35514e323870688db0f94249846ca8a3191424c846e83b3144438c871b0b8e0bf40ec4d2f9a5e34ac2498d38a89f513c16382b12019513e80d82bb21bd51362508499094e349a697c48d093a34baa25c6050c6546ee06d91baa893105c2d1804507bd511e287841102a151162cf85a70db5510e28c84930abd028e08780a30051510628c943f8a96157a9cbc6eb272d50f624c864128761c0c27984f90abe2ae4235543b90a621543ec880108d613c42af5439811204ac0a85437825249faa1ac519094e4b22a19c0450b46105c1ee543183860dfc832542f825213aaa16c82b0ffd41761b990fa9d070fe46954e659d0607b40f08e649d0741740ef8e82a843508481282391e4d508611e82371dc53fe68588eff04863fd2781cf031ff23bec11d8edc9ff30904a104f039e5640a411c90b49dcf3b9c11e82431ff13b9e78182371dcd50ae1209152a85350a4a1590bf047a3cd2a15c23f04923bf2a14d13f215a09047915427894e12744da542591aa236414b88dca8473cc411c90baa843091c7f8541f857a3f52a0ed123055e40daa0dc61104595066045808300513c3e10291ea9def3bdca0c823b04723c3aa0cd00d04823b6277bd0991fda091c77b5417a82e506480882cb1f31506616482c71f69505e8708fad05a64002a0ac5ab03714ece38e871f0d824ae22fac5f52765504e2a4855ea8231524250855ea81f152424e855ea81b037406d8028a817011c02584eaa81315b432b54078aaa13a2a02d4050c3a186c5d05405991e187c5d454038a3e11aaa00c435005105de2aa812d02ed4ffe8de923aa7fb20fc38f416d82da14bc0bb53fb8dd21be29fcc5d727ef1fc43bb417182be155c0b853f58dd64b229f9c50f083d04fe0b2813f03094fc615c82e4a71f4e3c1e2411782ca045a9f7c15f02e14fb62eb93eb80ee4fa63a38814a7cf11e4264532d884e11ba0a1c14326594d56297852d07124d541c4871aa7cb1ba430d86faa7c705840b853e18c3a45da9efc3710432430a3cdc6ef0e410b56270879b05a94f768f2874ea7b7188437d53d98986108a9ebc04727ab16bc3cb53d3a79e4f469e8838306f22baa9e8cacb06f630429e7d3cd06ea0e0456653cd86fa0dc41bf8b06a79701241f053c98f46214496d52c7a58e1c229e3c54d09c1103620685128b7f16fc2de8512a76f151c2704771835e1dc41aa52c5a76e4f1c96290eca78f0ae415e902ea76f413c9db9168a78b151c25692c8a7871acc96453c18aba156c1cb53bf8786137a977d2ef24e54ef6400855ea7771a648cc4e018d2e46626e9d3bb1c02364415e8dd2a7774eec6ef82cf1b154eee15c82b51b454ee66d38e05056a378a9dbc2b522194ed62ab81728f4b1e9442b479b8fce1e6a946c34925194ece1f484b708410f461e8812d24a94ec618e86bb27414ebe2f8841aa75b0c74966480b814a00a2215c80b08554eae2538be2a75311e426553a78c2208ba907c60b241d4e9637583790e094e8e1e08456a7431ca4951539f8c9e12029cec6a716954e6e2dd92b8a73316ec2d08586a72f0de49555395a5721c6296bc72525ad2d2e3748b4aa72717dc3705391870e4ae438d538f8f9a1dda9c6c5f30dc54e2e2d483dca713059c06d8182a70f1b540ac43f587ea144a9c2c6e90fd94e0e09989f50d6613fc428538186761ec63d88848a6ff10c422e53598276025a049c093025215549ac537d87d212029bdc13d02ad4de609d8150a347020c09d91a2a6ef02440ac5339884e1fb299bc4c108b54b96288815097af0cac97e8a1297a714fc22d4bd18b5a0f7a509c5f306561b82049c0932672284c5eb4bcf8a8e145424e9336979b035c014462d885a049c2ab92b108b618b41ef4a1382322f345e985470a2a4b9427085dd0ff6157c24584a9092612745098bd1179e049c9bac557256210b49b1c3df0b52116a972d2e517a54ce60498bcd17a6151c28a8bd726722f3c24e83c30abe1fec2ee9362a6e71c8c9b8c6b70dc14dbe195936d811e05629b5c61908b94da609c92a723924a529b3c6b70e31) (ReplayFast.packedGroup 6 0x182431955878aea18caac2c6e9125d560e379918eab031a543784d9b9b360dec1c08a46aaff0e1c922544f84ae18e20a0c301061205049134fa1a89e3ef47d082af1f6555f62b7857d0c6555ee213848d0c8e50ec38455798c8e03149965577891a504aabac5ab0f2d2f360698bccaae716bc9015571a44e4b12ab7c3f1091155b62aa8542aad715641f49506aacb4f6c1a582192ac94f6e37493daaad31a7c99d5567893a128c52555658f620cf29edc34b27b5558e05f94dcaac31bac25192c8aabf4da496e555d8c8e50eaaadc0d92389556637392c8aaaf16a49e553d387d24f4aaaac1fb00b2025a99dc49d07864cec2af5553890a12241f484ccaaa3512c3cd8632aa9f127453d554d8d3e543aaa5c3472a93086419e554781021082aa2c37b27e9550e41c8150a96f0d9c1b08cb0a92f525ca5b8b06aa831914a9e873d0cd554fe25286452a7a1cf4291553d8c8a4cb2a9dc125025a00a2a9cc16302e5426684c90bf21ea0cc489f5099aa7242d41969098aa730ccc19790e8aa6f0ef42698512aa6b187c3355533a85e4c94a8755318a5a15040b7552f9d4e45d40f69036aa5b058c21a80acaa57068c0cf8306aa53140c26a9527a44e0c1aa5bc361296d5496210841d2a47168c1f05521832228faa8fc18f2a3b06444f8551b8322063c4f655198322063c4ef407d909e1ebc19d407b80f6000403e538582ba4e12a1cd42f2a1e50e49925517827a023c18f8156aa2b225c44c8028aa2704ec0428150aa2304a40b7550f82521d7aa6ec4b926894efe2a693bea96f0d741b18af6a923067ca485461848e51829f2c55127c95236052822a887314ac21c548b8c165372a26c36929194f46a5b948a9a5f513469751c38d66470a171c2cb05c54f3e9e88701279d4cde2ab9336a87b156ca1e53298a8e4ca219cc5ad06715436373929c83b3018c0ec51bb886a46ea787c0431e1d4d062ab9340a6c305149b041b1832a06c23c1c2510f05542e1288808a8071904a018706a803121c24283f12801542684984a70ffe1c76415866e8d831b0435e92b90c9a1c72a83c4d10a2511ae24983e508d554062a18439814e10e2a7ec13902ae4a9c59e54ef884e11b2a1ec4d3077a1adc28952cb8dd650f26edc34527c924861dd942f0b0615e42b886af12424ddc9b68ddb02a617e428886de9c37386c96582c5059e406a965d11522c60b2481449b7a9fa23dc4db861f13a5386e899904b0582458a6edc7291d6d367e14b941692430eeca178015077e15fc2c184d3004e008c2b892272a0208d41178797124253c437894ef0c764b2c1a982892a0a541c2a194fd1bb6367c15e8e1aaa0f05ac781550582d23c0aa7bc08f0bf14b2ea7881191396275c4bd92cb136d53be2bf857129de4a3c31a52cb8a8e2f3c4d594e729d612e44e994f713814a3e1dd83bf0aae130422b492f8d4e4a3a490d501046a0eeca178921126e24fc1a586e9259624fc2a7857f0ae21ca431a893b29de501428a892f0df61284a81d3bd108d4b2e19486e30dba14449658156a51f4a3c270550184fa04641dd942f11de237c46b88f729ff151c28a86a709c21f944218b4a8dff154437f833f02d953f6a7e861b0c4223caa7ec9b50c3a23aaa77c55729dd53eea1785830ae21abaa7cc515278553de213943ca85f1554a174fe7a52249ca75bd21702a5397e75b8e5f03ce07b47f354f586521adc39286e0a9e712fca73535ba6b6214aa78c32925ad25ee37586e712f553be1dd83bf08b953b6a0b8fbf055e3e8a845c6550911411610281ba9233191432089189d6f3adc84581df208953ae26194e6a9d30ad4732542187760ef420f4ff9a8423fe2965c2130af215c414492caa9c7069478182451dcd26be36194e2934726bc246849d134526be4d78493133d539e1dd83bd012210729cfc4bb077e0ef49cf53af87760ef49d754e589a60ef435d94e3827a144aa70c32902a5537e0c68876a9bb094431b54c78f2e09dc9015479930e0f0c4c753d381a610d4241535d8e464d9a994c5150abd496e2a7935d09c1148e252932889cf12dc41d433989ce0f7a19bc3390a460cda2f2c5e524b518362dd860d0b0d1bde37b851b0dfd381e05293a69b8f0e041bd8bac9b3729941b98a56922f156c2ae93d328f2366c9e683771961245648a89170b0d36be2e081f10b4a06ec00681d49b37156c2ae9479279a4f4c57b4d83845608b40078dc69ae703145964d5f87be115a6abd4c71ace357c1228d729aa3185c2c347f5832e1fd26a7cd511b06366c0f38d4e9aa336bc6a881e11aad36be0ef81ed1b5d373e9fb85d49b8f15b40dd4d698a0e14242858e071ad1358e6e38d63047635ca6e3c239048e371a6c3cd5f1b0e09046cf4d779b9e08e46bb54db85e253662e081d2a9af17cc39554d58b4a0834a69c0430375531ea638247048637faa68c775299f1d1c03954cd80ee532e3a38774a99315d431b54c79b2209246cf4e07848e381aa62c5090ab61cac34386dea987156c345872aa983156c341872aa97f1d4491254bda92606d2a4ac55b0aba5254a5e948d290f521c58a54bda92a156c2ae8aed197a52ee1bd8ca6a97317fc11154b78aba520ca5b838306f22be2a5bc55b0aba2c541bb8ce6a96b30c469286471a3152ce0c68b12a963190462047b58b8e074a1aac355016647cc3da54ab80be)))) (q (q (ReplayFast.packedGroup 6 0x10ce2198488a6bf123c9af56a1a492492c0898150ad3f1114a30569d869224ba553caad1556186c553569ba99606c2b4cc0a504655a5ea2a83c4ad2b211c4009328ad2704e495d40a38652055c0a980570082028a06ac0d511fe23f40145691808606f2aa1d06320a208f4777479390a6070c3c9412b8256550ab47c697054957260ae813306e605f2259c557085a12ccae4568d80a200b40768076ad17162c2db83ff0cce175a88bc58f0fea0f143e3877aa1c3445c80890eb0582438288bd68b205a0abc88b568b855a0ad480e568995ee063452b563782b2055c09385050a1604ecb1b5687831a294a43fc87f031a22c2b27c19d2c9e531ab42c347052e069c8015683acce0e5a6f0d6471bc15a06093816c88df1f5c94f846eacff0c6c5a4567da6324fbc1d19280acf7070c13a5679802e0752275c4eb0d5d3e6e7cd82bf2039061e0af8186acef184c11656758d2a564c357483b896220ea99cc549267159ce2689672aad74becab5967389aa1abab38c6c30e4111be238846f09f24d1ab37c50f03053efe18d8b428e5f0bc47df40af876e1dec3bf87c70e5e1d1c1e280af00ed59b6016858b088a59ae1fe83c49f7f07cc0e84fb99f723efc1678f9aacd30ca43705667865204f492e92710d764b649d692512947084ca518306accb1adc3918a12acc7063c049566182ae597e02c81fb03a959760c68a0a972b03645ca5621828e0c124a4c9492b1b04f4ac4c6bb064654aaa9ec5eb0bc64ae2a5bc54b2bc10f5635683d4a92f123ca9e5483a96e525a21cc53f08714ede28a93b6a7a31454b1053bf88965622918c517277d46c6a4193d08c2b1854ac647b385f61ecc918823296a346c45a8462d896a18b2b2dc17727fd4e4636193909bb715446ed5659abe6115ab2bc6970d5d5956245845aaca707f41495323a89201141ef85ad0dbd3a269918e88aca316bc35755098ba25422ae8c6a72ba124be2a58515125d3f9e7f387faac9f00542c3564d8b4e1abab25c6f5058a1beab24c6e70df5591e26b84d505554a6e25f929aac8b1c2427c9402ac874a84a29563987de120ab09c42d2add5816b0996051a09584e2539612a5f34be495153d38a2a58e22f4c4b927a517862f485e0ac8303b4753563f86ee329a2f0c5e10b0d58f626095caac77152c37d56398d3e4edab1bd1bd0a8558d624d8d00ac5b58b453384ad1a0958ce22e8225085a132ab18cfff209a0904776562f868e3392b16c4a9094e29bab15c54b24e558a62d6845cac4f126466f5625885a1212b11d1b90df558862a384dcabc31ba430e95e086071564181561f86ee0dcc512561d81922a32a2bd4570789586e3e38810ac3310b4258937cac2f1b0c1c3871eac0b129cb0256159572510a756cead2076077c8435607ac0e213ab09c4991a01584629f816ea6bf19049af91e2a35f46bc0be557b8a9255eab07c12902b158361e0811909bd582e6708373196d1b06360871aac13129c2508cfeac0f1ebc19e56058926345a8e6c5a907c13a0674091ccac0714fc620433980920ce2aedc3672bb532466488bcf193d4c963db8780a56b13ac99292b491c31f5c4705601808e47aa9bac4b526e957feade80d3236d57f63b781b2a96f0dbca5b55fba85a19b2afcc0472ae50b9e099837d05cd57de2d485a709d157d624a83e50e7b0324322873cabe716a431a55f1871a1c6a619c377186534c62ba86349a5b34b425384931a8934b669884991a59357e2ab930d02b2212c29f80890ae6357aaf4c15d0dd257a2425c84b261957be2498d36a74720043f3855f09ba122c9d155ed8a9e24baaf5c53f02e557a61bb82190696187419e87b10df5579e4009442abcb160431a55e38efa1172979c3e525e557461a995d0abc30d2c37d524d80c24932aa3d2372a8d56ce2468cde8cd320ac3345363897e1082679c031036533b667695b319e531069b18456818731040618a2eabbf130411255dda3ea1892aedc36b1821576621684b508b5575e2c881b48dff4a4437f55d58c42186c5db55d38b3a06d2ae8c61d0ded573e02f80deab9b0f2ca175379a86e04a4a17816302c20f5c0148b3d26f1138e2ab8091097e042412c84e301d154462a99510ab970d64ae4c62f08b51cf6336873d08e111d623a8512888f154437d851f088d47b68f68512ab8f0d841b38c4eab8b50bca998129008a0562a5dc3812975570e1a28a348beb02542fa53158d8a4c52ae0c5a907b156ee09483d12a2650bc1dd95baab7f2d341d055bd87d212e4a9255bba37a50daadcc3912b6f43ec7e582bb206d1f4e21287d28f7b1cd43a7478f8f1e1ef2176c2ed0a2548de1de9236ab6b1d343a055b3878633d2ad8c6c30e3156be024938aab5b1b9c3748ce6a39b473411553db8aa24f6a3bcc7f500a61de2ad5c74700ed559637485512ac956a624780c92a79569e32d958d2b4b058c2a145258fb21492ad1d04f1faa0aec88655a1a22e0b3480e4fad9f5a405486c82bb1f714e069c08b4aab3f4fcc0a855878ad6561a21ac3bf086a4a52845c579077a15fc1df908aab3b094431c559b80ae037a35fc30906021afc9134bd580962f52accc3db009205b2acbc60b046556560239202aaeb011caba55938ada15bc378559187e2144aac7c1d103a6018c90c558d815608caac5c3570c711c7638e8844a3f3104c8fc55898b52) (ReplayFast.packedGroup 6 0xca4b1b558592ae25642ab8cad0652561429f854102c2058c59e9636ab0b334428a854718b605cc0b7833f0232561466a572b8aae057c9b4816eae534de4add9532ae4f11e432c57258aae57ac22e5723ae460ddc1bc8aaeae472a8c1c18b7c8823144c2088156ae4327dc0c6931915395c7eb8f837907060dfc5518b3b16e55c7e5b08a0916fa06341b88aaf16762ddab8ec1a3033e0c02b35c58f2cd55c6e2b381caae3303e405956b98b72180413196b8ae2f47c422c91d30aca200ab8ac5070a1e14042df8213082217e27c4c2110bf13e1e7c38fe103ce3ab27c3c1a503da3ab2723cf891c8e0ff47c350c5a18a0ff473c4e5980663962b89d6db0d195c468b390bb04c641e20dbc2b3036d595e35d832325b21b742d09656ae1f02540ab570d8c8a09d2b85d43d13394d5e09d9356ae130f0c28b854d0abe2f3c3fe81190fa24bd2b83c2af22115c1600d802101c55c0eb818ae7068a2b62b81c341069e2c12b80d3dd01755bfe3a88222adfb05441078152ab7f56fc6ed56fb84260562b7cc37326c15bde02c94a8adeb10c494a56f3823257b2b78cae516060a5c57956ef824e05bab76c0a701c5576eaed96eb15d60d7c56556eb86ba0d945664807900e02eab74c3fd28cd26be2ad89ae906f04ec41b55db86c2576ab73c09b01de52f2b72c44528cd52f61238597297934c62b58d3099e7166c6794c13983a2b3c1b98c12adaf5a0c8e2838cad0704f409c838cab431a2c1485583acee506c38c554b8d76144aaa4d549233e45443309152aa9345548ae866722c152861d2816ca793446481781dd20f14e4e33c96daa72304a40b65193ab06464a7dcc1e903c63f6a40dcfb910365682800c2cf20014e0615c90e0a5574aac15982c920054aae80a82bd21b148fe10386a8a35b0e1c3619275235a1c6a758d6690b4253c223fc47f01c9379e1959392836f0c640db86909bcb00c4a408eb11dc12a4e12a8f0e9523563c17b923e951f165c123945a88fb191c062847d0e0529e63eb929f23c613e43814a6d863a1aec1824a5f827a0c1251fc56b0b8228ae35786de85cf0c441734a1b83fa52824f6c519093a4f6c42bd1b92825075e52f885714da28fc4f6831d14f22a3c9c08a9315220d245158379272e213c0eb87af1435028e051818894f3215c536872913da1aec18e813d0dba59a450985df0bce1abc34b830714a3075402c925c93db29444f692ab145529465288a3f14be0dcc0ae8a5f10ae29b49c08a930dd601f452f834915210a569e482e483af28fc52f92ab13da0ddc54883490dd2057442b8a6d27022a4c2a5807d14a204f40eb884f10fa2a3c53c96832289075e35d83490dd21ebc948833b24e60a5415e82b30d3e0c141839015223237946f386df03ee075a03ec29700fa4b6a955ca3f14be215c536813916764c6495d8a5106b62a4c14b92db1522213c1a487af25560ca40a9924b075643b2704ce092b1e420a97cc6e906965522955c33f14352a261d283b1075a448a53cc8570e5229b250dc85714da0d5c52f8a1b147e1ba4aa5821902ba0cdc4f682972dad21f637392aa90f7191c213943b28a5215e5488a5f2722280c549854b031e27b40a291c5068a28ac1b68857151e1b9c1cc887d10f61aec191927124ba049c09080570052036c5449453109e2154948880125f2510c53c56e389f211cab70c06503a95b6e41686ed26b94e4651f8a51061e0d741a28a0315264b0c987538190fa21eca7a872529e216849c08a51272215dc3575381ad2627b452f94f11522152c1b9815d0d3e4d8451f52998dd24a629b0c6e9052e0d249c04a03aa36057c98c936106b6297c5288a2b147e2a44187829706821adcb708a8f2cca280c0e196db07415b862a5830f052e0d041d087b90f761efc3cf929110020b845a5909303861a7c53c8a0324830cac92056db8f721e7c170485795225b6c528836910ad5b7e23787f890af294498788570f8228fcb6ec34f061e0e82b6dc3990e02197c3958a910d7628ac52f83230dba4e5c1a2869f109e4a44b1556d9827602140ab56d79676294293bd27725b55b568b2902f047642eab69c83925695b462cf86e2a6731234a0993390ff1484e90988028e3f1adc38f52018e2619620ebc5c10d9a075c17e920103a95b3e2e091e09aa3134c26a85370a723542b66c5a307bd09962ff8264ad9710fc1fd83c4ad9308d431b56c78cc611a425756c585ee075aa4dc5750bf14c5609e931483af486c0eb80630a250a8616982a0a1d7526c0d9502d802e003c04b4fb5829e05b2781d02d1e0643ac16782b51f6940b6b6296c7205a0afc80156c7856e0b4480856c59f323e7415c8fa2a1d73c0c7d782bd1f8d3c0e16982cd057643aa773cf031dce092411f8ed6ad87198ca5646918d22066ab60c59b05a600ec0d9569b80665a6c03b56bf813e4894067875d0f115af62c881b2ad7707740d956b98392001c11156b78a82062ab5ad2370052021420e56b386ae4aa2b58c0db0aae5abe94a967cac8b4a7c3eb864108de05ecb2255418c365502a7ec13902ae53f4081816503055ab602b94a8a6b3054c9ac8158ad5756ec9bc9438ad5329a40c789e89f833f0416382bb21c53f067e082af1f6d5a9ea8c8adb031a28dab52d6a52d4e3e9415b9012ad4f0b3415a8fb6ad4b40bc7e482bb21d95a8e74e83fd229d)) (q (ReplayFast.packedGroup 6 0x539c4354a3d8e02280c2bd819f033a1604434893901220a1c47e865d1182191c2f88e5e926f24cc66181190272471405f931906b64da45118a3b0c8e24fc1e084df0fc21f5c94f87070e12147cb71446f926211b409c91c5017e064449993290ff211bc3238a2311fa23fcaaf8c069267330c0948937126a4da40eb49319986280c499893126d228f466b8c89140631b464c8cc30252324c2a3851526320d6c59d8c5718ca1acc9fa4c89940631b464c8cc3126624c49b48a3d0252324c2a3851508da31fc08c848b0946322449f83c109be1f8494f819118e62cec62b92db18c931b65018cc3126624c49b48a3d18da4c6249fc121024e4d04b5a446d9986280c98c846d126624c49b48a3d127e3264636c38919ad319e1958156927f280c2368cc3126624c49b48a3d095204a464985470a324c641ad8c970dce4b243598c5703220e14639492d8d6e4af248ec7f90ff61e442ee8275276e18fc34f91ec88db330c0948cc9023204e48e280bf26320d6ca2187f90f5a1f5c94f846d0a42147c48e92bb125a3294a298c0c925b2cec9988c9118da303c9e392f91755247609c91c5017e330c0948cc928861fe43eb846d084a147c1f2849308e253bc3fd92910bba4a7c28c931906b615744968c67128624fc98794e51239319e28c8cc302523324a2187fb0bba4a4409c91c5017e1fe43eb94ef07ca124c238846d0a3e109449683f702324bb434f84e118ce3272998d30f28a63002976ccc3024e04e48e29319071e56249b483230d76497436e86df00ae535c04b492d998604a46648119140604e48e2815f287a4bb4633869f26625c1447e892d0c8a155c9da963d12714cc609c943d19864da49984c6789c21be463a834518cd4cc6998934718094cc631f864523da31dc0c88a40a3db1adc8f652ed8c7e303449e8c9d0c8a1adc9db8ca10d3e47b639196db0db5330e09c94e1198531f64958929091a126c63e972b147133262a391ec9987280c9988cc91985335e0c88c72999304e48e2815100ae280c998815f02de155c29481530656038c816927129564bb46648cd70272157435b8513081e0a4c3918191146627e45118a3b0386123484453478322288a998c13902a204048e24cc98272054c1959271238a52ac97681511406057c2ae8c7b18a230145b381c3266204e40a891c502be4c3496e8103287231c4637933f18ea123466453318d6e301402b80bf01c628dc0b7902d093614a42ab851318e231e4207953f21121c8c63b52eda4e24c64380838e998731cc0c88a3c99734a54a704cad927a24fc94a4a039972280c3808139263232b40a98329071d32b65018139238a036406d935726320d6c08c812926624d1c65688fd126a330c2a385150652247c37593a52592213c25684a90bba24e449493b70e5217c49764cada68e4d5c09c91c501b60364998812914064c641ad9295126e14542a38cad2592122c25684a912764ebc49553479972280c09c91c501b64d5c2ae86b10d6654dc48d9294a66321ac4349294a65b057c98651ed8a963272656ca030dce32b2866c5dd27a133462aa81292cf932e609c91c501b232e46688cb90272471406c80db26ae49c494a819110d542160c88a3899734c641c28139238a036c9ab8927124a4a549384a03940604e48e280d91972036c9ab92bb1282335694a9288940733545018139238a036465c80db26ae31ec492929502a2023435b802909ae4bea66aca0307d204e48e280d91972036c9ab855d19aa4a540a8808d0052135c28986b719af06445224cd58272471406c8cd1832221a2666c30d0626055c04a88c0940704e48e280d919724c64501894110d20e24661c191124932e698c894310d60e240c88926940704e48e280d901b64d5c98c815f252a32e41c492ff02a6330c0a886d50db20cac391950f295605bc2ab84cd140630146378c5116ce31dcb1681c30ba2421a501c139238a03642669357012e011497f94ab0322280c5198a39144627e45208a3b0386129c664c3c32109330e09c91c502be157435b953102de4d9c29491ec99734c6409c91c501b229140c894a118f532b63758c6a98b71aec1834c17a886191c3fc87d7253e11ae9a3846a976f17dc2104af389524b22529c5bf0bf125661b6957a92af335462d83351972255c4ac854b031e06445798a5302be557cb9594371986332466885190d4e4cea43dc56b0b761abc36d45258a92123443d4335ad0e33445db8cc92662294c19a8cc3031a2bcc9448119179d0cd6b438bb726625754579813925764a2460b8cad19ae1bac09c91c5017e332452984a319a21534267895712b2492cb5980db014a33342648659084e191c866932d21fe0cd429256b38242049c94a923726ae02142649524ad0f4cc452981290aaa5a1a5dbd33114a6155c5db81292d0f59f40c68af2976f33445db8af32bab4cc4b434bb7a78e2edc66a5585875642ea9e3c5572d652ede98c8cad02724aec66b86eb176e0d2c62d892f02320e940b8533192ae256499893792b094cc666483292baa316c2aa8cd519a21a9c66885151992152499d8cc301222d0c9bb850f0232049c9e395250bba122c998572f826e054ab96d30702ad575662d972d02e605bca1b833f06ae04646688cad19aa57542a686e90d4e1bf442387e7276d5cb64ab89590a7e15040b08163167a) (q (ReplayFast.packedGroup 6 0x57c9da491d85120aa4068813906522d0cb4994e105ae492c48e88f911f62f2c5fe8bab29fa499a48ec13916861acca9086e7126a23cc48e88e6926b04e45a186b326d21b9c47888e5123b152ca1a48f7827224da47ac37f2af51e462108423079e48da154c8f711ea0aa450f87910a2a151c48e8ac5027224d45dc8a6d01262f248e2931925760d6c5ff86b30dd64b2424d8bf126ae036c65c4a6d8552064450f49358552287c49a8191012524d648e8b3b1589247615494388f230aa450f946d17ee18b609492ce855324d40498b9917721e44154869f17322ee409e893501260c6c31687fb0bba24749db462dabfe2f84154869f0a32151c99d8be909b224d40498b9917720c6c47b94432652424c5f8848b17f618b46af491d8232054a154c93501262e645dc82a90f2359fc5fb42a9926a024c5cc8bb9063657fc5f082a917d21274b8442a989b224d40498b99177257fc47b88f50aae04f418d925d24e21aec9d6807f01121e4409088bd0dbe0e9c48e8a6d0b3e0aa25ccd5ff17c25bd45628935012623dc47a83292e1a2fdc2a38bc906e62e64a788bff0d661baca1a8ccc973324d404995ff17c20ca447a88f72e1a2fdcab48be90a8e0b5c34f968f17321f843fc93d128860f049588bf0973324d4049832917922ea494f92db17fe0a0c39280d120ae2e62ab4c5470a321274ab49708ae1b4de4ae255ff926a024c194893501260244b86811911ea56ec5fb97312dea2b1447b8bbd2e5a57fc5f893a117f6126499487f90ff617749db869f29e259145ff573386364deab86c091126a5c340495731812224d404981272e1b0ca40ac56f5926a024c09c88f711ea4da4a7056e3809247e249ac39906b223d447b818f126a2b12b6dc09518cd5ad609c838f03095acea0593d4ad0f48a470086b50db911ce3238472acd7029cacd5643827a58f69288306ac3704f4a538156abab04ec0ab55898d72177c370427583860dfc32380c504e954fe08c816caa671e7c8d3552186fe0dd45c954d781365c62362c5770d8a4eae913830497fb4eac5fe54a1831a2832a36c18d158950e60c68a1ea73700ccb35534787120ed2998c6b72a7a1b82976cfb91ccd415e16b81c306220a5c8229056a57b17749db5267852e0c4486e52418aae48ce25f845aa3a31adc38f939b0e35421635b96db0dc141162ad87b52b1e3a0e29c93669cbf0bc43da4cd780920f6a666c28917f5330e0a58512995b12dc9be4c9f888651823d0c2970f413266249848d17b1324e2cf86710c6932462208e828d230acc3484c8981961d743bf4c87ac36174a640c6050cea18da63ec4131f11176e33383ff03de176a636c5b50bae203c8f882630fe9317e97e86e098b3079c2db83fd0066165488b87f50c3e51b262bc7f10bad00f601e923298a7014c2db81e70395313ea879448981310544994b4183fa2d02600c7cd0e9201e25b5c67f24cd28f60219044947348a48e8816e940701149c549438a1a1b6a4a0c02d088259aa49fc6db0d761ad41554937811e319a49ad36902d924cea9983da926305b4a9883af0e3524a60a18512923b155c01496cd26fd1e4603f80890aae130459f96f5188111be35d92d9243e1b72236c31b0d860c22139c3e5092e11c206accc308da24cc48e80d518de24a49b4908481ab24744998cc301aa301447e9369268d035648e80d525fe24cc4988cc30252280c09c91c5017e4c641ad846f0036008449289352e0a246c5a18ccd195a246c48f8345065623040e1893707424ca43dc84990f221e7c49c827305c20a0410c9424923b035423ec139287911be4998cc302524da4237952118e911be661936901aa4bfc4998931023204e48e280bf26320d6c28a854708de11f451a8a331282122c24c848d148228ec49f83c109be1f843f487910f3e1f044a1891d13f1250eb3280d49283035497f8cc326d211bc5198a35126611f408c8139238a02fc98c835b26521fec2ee93b70d3e1adc49b924113f124de40287c10ff21e7c3c8891d83860c4c1d0827306620b82237c0d525fe24cc09c931906b6471405f893109364ca40c88c51198604643fd85dd276e1a7c35b846f24822d9a237c7f90f22070cb86891d18ed035649980d518f60644237493381aa24c42368cc30252046409c91c5017e4c641ad8b3b2576317c64f8c8708de303c28a85470936157c3fc87fb0f2217749db869f0652055c04a8b7103865c3465187290be21b8a23eccc3124a249c9b48a3688df330c4a1894126d2291206ac931198604a409c91c5017e11bc06a849b08fa31d4602892b8c8e1c16b6f932888fb24c406a849b08da330c094931906b62cec23e87051902314c28a854727851c1698c8b3b12620354661812906b604e48e2832902ae025423e8cc90e0911f628f86eb1806313c359847c8e0b126c05f870509e61acc2af964318011c1624d92c90e0a14544298c5918122dac5a786472cf511f624d864708fa1c2428d943a81ab11bc236813901aa21a4492892906522d0a06ac46d1986035449593691471035623780d5198604e45a193690652249a06ac46f01aa24cc2a3851512624c641ad8a37167628cc51a86b30dd655ec964848b126d03566618121024e04e48e280d526d2288a06ac02301aa21aa237c93108da11bc2458499091a126c63e89330a2a151c51e8937926e) (ReplayFast.packedGroup 6 0x21f2381c50d0841194e19488e28c83461c8c586612319109e2a7834f1345009e3818427004e11f44bf442790f221cc329889d004e109c3208647120d190627c8959120d109e43c8027091a2594320897b084d1906320828912ed13e6246854909e613e42af8ab923c52276013896c8e07009c329889d031e22c2213c549084e50ec53c87030ff213cc2af488b83222282235c6b308d521ce4458653804e21cc329818d1139251e25e93ae88d71904235488b804e21e444588b198422592445d28f12ee53cc4b48493077650bc4b993290ff24a7c3eb83e51116251c458897f08fa063c44e48b186d2500a445d28f12ee53cc4b48493077650bc4b993290ff2151c26983bd186e26bc445964512fd222e1dd83bf29e6539492e9517114a149c034888b0a32124ca2184570ffa13043e888b10ba2100a65cd29f2a19312e3fd957698930e2493e4c47863646b2622c20b2b29310e09c8b42938341347a5823921a9249e0c7819110b5229e0c788a692330e2c93581452d6d0cd659d8334915b145499d4895988e505c15982bd1f3521fe1c7919c90d7124c3824579a9c63b9a070d07f05b6447a013c8ad0652009c2c180e105ae0aac49383bb002a15fc2b8942f0af20d5c3cb86af29e21bc4329891910fe30946cf886a90ff009c2c182d70556142436e83a710d60a5c6eb4653827227022bcc8ad124e0384329889510fe0ca4013858305ae0aac2bc8149187e27044358297145515e62bf8579115a249c07088950652009c2c182d7055615c4471886b052e593c515d0e112a640049554953a1c20b149554895877653ea43fc3bb285e0ca42c185712502056461f86af004e160c16b82ab1e0621ae435818d1129194e1dd942f115a0ca42c185710ca6144451546538afe22b4a7a8579124e03844a98653077650bc19480270b060b5c15588790ae253844e083970de21abc36f8509184a21fc48cc37306ea22e243fc57f004608cc43f8919218243dc1989140984b0efc2698a2d82d247524e0c023003a310a4a9c3bb285e0ca42c185710e521abc37148ad924e22b443c83bb10ee126c0c688a1285e263c28a89c11331038649388ad01c221dc4a58c37031a2282070c92710f215fc26983bd004615e400e8c25188a254c4d794e50d7630dc62580e10466197462484cb145a124c24d849914f5312604a85f7284128b670a8d7b1b8224641348a2c92a70ca443c80150afe009c0118579003a21bc24d828512ae0634a8a969302722444329970f01c624644a94c45924e31144378015004e008c00e8c4898971ca45094c25924e3092624c18d26325452622c3290b06009c09e86bb2755309600a802700460074612886f031a3114a8a4c258652160c0138579003a04f435d81d52a4d249e45688791842249a4ded517137a255a4e1c72906521aec938961b2c864eb24dec7290652284c2889364924f26641dd89bd130e53cc4c18493285e263c5f489269383152c3748c370272252cb858375278526f61dd942f131e1454267848d0dd24ce45f4815d01aa22824d1c6a7252d22d618983a0915b21e44d188ad031e22d2456c54b0776063c0c8885b285e22b44de88471002510c99488a50916539a4dec3bb285e22b49ce8894934711f42ae94e507324afa4c5c19103ad254e265934292431bac320870691530a5c1ae90da90f324844c58879138650f409c88a890f32704490898b10f2254c35d8c25115121e637383bb285e26f42a385151242262c1df836927860644245887924be268a454c18f1151311ea0b94ed05620aec80e4c3f841a5a42490c329004600744908c3f1152311609c8c4381c6471261fc18d124221e261ec3bb285d30de35d8c258aba0514a9b4c23823249c2610c3291241268e24594e71345306e28c92e08c4717f42cb862323ce519260acedb1df208ec78e4c1184aa20823dbc7b70f152ffe8ee92ae97fb0b246794bfb81fe0ffc03d4bf78b1a0ff401e4bf1a5c6055a5ccc24d147908261049572958b18e430286350ad616a4958865694db011c0dd491181aa2e642a58ac5070a0e241ad891112ae308c625930f109e3344948939d188524465cc8a6d070a24446088a25095a2fa46688c1497d3152cb4a939c92232e642a58a6d07120d6c6688911144e309c61084ad0dce53e2488c35b07122e6409c91c519a2152c374834929c20ca408c81270242238c4978057188e2444487802900fa036c29092cb18792f8618882e497931accaac4b9999a22b146248389189a29b41c2835b184a28bc60c8c450dd61acc28a93c496bf095c91f442b82324f4a1f3c3e507ce10aa562cb5f158a30925afc3a50e520ca49448ac5070a5a1c60c8285065209fc944813902ae01048f58b5f181a5a141544ac5870a0d6c5cc8ac518224c3c42785dd2512334408c8c2118062ee635393b6958b2e6439483a5050a29b41c281390652055c9448041294a09fc5dc8ac516aa47ac9e44bb986960d245c74ba9a9aa4f225ccc54b050a0e141c48c1b184e2d846688c470a2a4a2406a8119052e0c441a486a705a92b1609c815725b6213c948962b0d3e1b8c9c685f126a652a2536c13914da0ca4a70892126d129b647e8903070a24040d1813911ee0ca445f8a6d24ce055c08191c494db287c09c8b43051229b461a8499186d29b62538493187d287e09c955a926b))))) (q (q (q (ReplayFast.packedGroup 6 0x71411a85390a6e135426984d10a020a4c33f86791b8a372424086170b2e367cb6197050bc236f421d88408fef00246da8cd70422354c29c85030d121fdc0829253247236a46dd81df05260ecc38d971f2e411fde0048db50fee335c34480091b6a08441498d531af2335c34480091b6a084401881c5046a03ac6b0809b2422077c6d485c129b20bac6d99221251e06d42c4859d18fa36f2947c0091b6a0af436b8dcaa443026ca4952119aa600c40e28235292649aa6e6c0091b6a488466bcdc319ae48446a94cd79aa600c40f6926b0eee1fc43ba874723e616440e28235001236d49558dbf1b9a372466b807700a2014c6bc8da903f251aa66bc67d07ee358466b843b016e026c6bc81052751335e6a983fd1b7a0fdc2688cd7038d37360048db51aa600c42c881ed24d61dd43a387770fe24aac6df85b51b9a4a3c6e286610ba937369558dbf00ee01440298d791b52373408281f90766471a955c3ff00ee01440298d791b5207e48f0946b0b66372433285d6a51f13441fb83fd1b7a113cae0526b838a08d40048db51dc2166c2c88dcb0dae370a908c0f91ac11eae6a980091b6a07b436c8dc2838b07146e28d61048e22c40e28dc50f560aa437983591b6d07160048db51b9a1b646e186830c72484421d81c51b7a00246da88b11b9a49ac3d5859b25561f2c3ba88152d8217646bf83fd251d4aae905939b1afe4a3e0a78d52838b373434192110c7207140048db5116249ac3d5859b0b52113c31a8dbf0c0a372433285d510221dbc0d982bd053e36ca935c5b70b6a36a46e481f90cf60a32908c8b103b60a3270ac3fd1c2922c60048db50fef0ecc6e647ab9b9600246da86d51b991dce33a85678c0a195a2b0c6890dc100260048316838f14ec294816e8013071c0048dc50fee0c3428186dc85bb063c0cdc0d5156500260cd8d611cb235e40e380091b520c3428192530dbd071e6b08037033600246d491171b8a165c72c82471af206d43ba87cb24a659cc6e1856b0b5a47846de81fb2cda354a0cdc4d5058e0abc6bf92291b65002618681c1001216340cd400983ba00240e387730f560b7218bc53b0a5205ca16ec1c1061a140c282829f060e36cc16d80d5062e0e641c6429f89aa135c913429d8a6e13442948c4107b5071e14e81c68013002414ec59b0b22372c6e186d31b990026004877b0ede140c186850503820c240cd81c7ad76071601b8d608013140c186850503820c240cd8dbb05ba077426880090f2a1db40e2931d0396370c2b096bb007e00c46de94491aa507160ee84d10002014cb5d96bd1aa616746e194491b79066e15796471b6500266dd923d1b920b74281830d0a0a070418481dd0a7614e429b85290012071ca40826b1aa635e408088b1168a35846df80fd1465002614e8db71b760b74281830d0a0a070418481dd0a7614e429b85290ace0a7c6d9819b242200240e2837906be0ddc93583b10e3622c457b526b8a7614140c28aec853f140c186850503820c24b23429d9b760b74281830d0a0a070418481dd09aa135c16082ab1b660cb414e829f00125c6a3eec1df00620b1ca6896ba895f0f143ee84aea4cf155c22d47df81ea1f7a92bc74d01691f7e21f87dea41f16e4a3e8649a64a19228f3c46923c751f43bf875d019d475639c95f909d146b62da803103da0ffc9fc8ee0a31b07aca30518b85925c1a8a0c68b099938362228e0ca22f169cb3946558ad615b432a4e0f8886383a870c4a9095a34aa860c4d12ad92a6e00e802301bd145e28b8a9a9f8f143438b848088f71564280847b0a853e8e05280de90370e34ad8839285c7206c7d182e31f3a0b247e34a2b94564aac8704a2ba70228aa845c65524da495a83fd63309993e8e40d82e305820b147d1501d87ee4e2a4b9c60104c625ca754c6bb0d6e0e52610c60104c602744b9d4891d52088a485c02d01f601da448c1fb12e51f7e6cf83fb0f921f7cb6340c381860304b0e486790ce30844858027031e287c4484c219842219e433901d031a224482bc9112631407643381911215400619588e2878f0ff41e34f9b8cfa4f9a773c5112d893ac613496be9827576c6094eaf806e52f272cc0372dcd3856019911692ef00fc4bb4dc1805a527a236c13d08d9367e2ca96ca9af70d9cb754ccd8d6e3ac2456c5491159163626b858c91ff167447f4c9384a6483a5fec1e917f930de3028c92980f01a472c403d8b3200f20ffc1ff29b5300e8458026887314dc21c4209808608221eac55307a92d469cf80268aeb47842ba91fc9573009c5a84a8b8a2a4e8a53cd71d1d5d1ea630895a68b1b1414a9443198a9e4e720dbc36f297500162c681b706320014afe87a891ff00fc1e446e59482063406a8ae48cd353d447f88fd0cd24e4c605466991fa23fc19492d70d3e1c9435b8eb129ea156c33487190a721b943769331257230343578c070b7e152c849813b0ff64a4437c833f2cb5268e336942d265119a6a7a863f18065a4c56485cd181a0634511827d171e52dc30e8669108908062e08201294d25fe35c85c10dc125ee2ab855507c125de2ce938f036125ce02c948492db463c82681ed1d7525a64b493dd151d25a601b844301e202da4b2c7132e4d241e15d82bf209d22c62ae85430a0a061244ec48d151521f62be856d0d5d21e62cb94648d7f051435f487386da) (ReplayFast.packedGroup 6 0x9dc461813f04ae09343be931902da5c9455795f9028e5c841cd8aa716aa0dc414b90e521b60b1487c4b55831a27f2553c18d13f50e6e5518aa72131051e02392030ad60c041cd81d5028e2ef41824aaf808e48a42b79202918727e40c68a9f1182230c05148d1831a2a7a09fc6bf065209dc468872516ae04fc5aa48d3895a540a468c6bf07620ca413e827f04ee234450397212632234c0c68aa306922ab2503d10f20422d8416482c7228649447e148d3940a27644fe8a0702ba21343758349109e443c81087af055e0cea468c72511a2234c504818d01462aba5b9c349221d2d868879021055e439235fc32906ae0ed20a0c141248904fe09f814503121afc36291e08e371adc38d4b57ae4651da5aacb7316aa2d5c1ba8b6096e72dcc1bc837116ed2dce5b9837f16f92f262508bc8a68702240ac533b8a7a1c5424453319abe049c9ba40a38272028c93e532587ba13ba8d7c481090618fc05f91af0e154c06152968f0d321b72971c32528320562970c1392d554b5e09c8150a597244493e52bb9e26404c11c909c91530c3c45451a5855e0acc8274969848e25a22f7c5ef2349304eaed8c1325760dc41be8af8a57758fc57650bfa17e4aec7f982411dbd4aee123823b1df942fe79a9033047242fa955cc150482091c7f7528f8d6e1c8c9805275862a0e82935c61b0ded495e02b847902064882921c661295948b62ca80390789488605280e2a3f716ac12b8a3d089e47ea908d2570e8147ee12b872d23d2081c210511f8b2207b4770500580a6077c03b4fbf8c02098c1114d8f847208f46c74e138ad65322707c09d03be08e44b94e0d8ab6156432c4779805a1de26e6d6730db5372e2ab93029b93154c98142f385e6144a6e2c5a5040e17e20c0c05d0301370e8658f3f047240f212dc5ab04b6466a3dac7b5223d050637686c30282585c2e381d50032051c9d54dbf85c648a45154dbda176097c83c4dbba28a36ec876464d8dda1bbc32693fc9b770ccc85d4db7823205647e08c3f1b6b407c158901290af128442b93e489d757e42754c6398c6399a236c38708da585a6d9d6230abd36c68dc86f49b53354c90b460d8dda1c7ca7a8ccd0c193616ac6895a988f0b1c802446d863611b46239275022222440ac4d7f8022025a6bcc13d1f7d358691695c715b1354e2d086e08bcb156cac694e50bc9318e63190709aa32cf40a8436786c20d9c65744eb8efa16bc2754cd7808e06f263ed6590c71179637686ef0a72156c09e832325b24cc484285e50b7e11ba631c1ed1fb51c7630d871d1bb5115622a8e0d1c2522c66d88da503be35623fbc415267d1eaeaee80bc83e707cc72f461789aa134c9cc45e1a3f652e22c6c4d10a024734ae08045084111562208e0e873f19cca25439b83ea529a1aad1f32e310adea478788839714140ab4175841606f2004c0091b0a135426b84551aa6072c12a8d611b6e05d40f8820304f236a46da92270b1a36cc15682db01f228ca0bac4d509ae489c0048d85039609546db8db3056e05d412b8dc51ac214dc294877d1b7a11742228c6306aa0cb463883a91b750d5629485370efa11741a28c8e856f00246c282b7057235fcafc8dca82eb00246c281cb04ae371412a8db71ac211546a98db502ea372c379835501f2281c13e839f17010d560048d85039609546db82571b8a05d46e586f31b6a0b1422a8d531ac200b411a819d0a6e140c0f181ef1b52370c92985c10b4a35e430b8d5101da026c5a086dd0bc236ec1cd83548bc3490c38994dd0cb105d60048d850396095429d85292bf205d20e5c0091b0a178441084551aa600246c285e127ae35fc01781db03e2080c1038da91b6a370c02985b70f5636f41fe80790e7e47c40e582d705b606fc6d947ab801246fc6c245e18012361428185e10f56080c10386de8f570024b008d848bc31154282815088ab00246c28f0f0012361410285e12bf2372c3d58db50a6e1344294825504ae36dc6e282c50de611546e28d610a6e14a46de845d088a323a2f0c0091b0a14ec29485e10f5600246c28503147a53543efc5af0dbd1eae0048d851e1e00246c2814f0a7614a42f0c25502e911565ea872d082a116a0ffc045239907162c881e10b6e175a004c0091b6a07140a781c6838b14dc28085291aa6335c3fb8dbf0bc235e407a81c503fe167c2d18dc508aa36f420e843f07f629d20ffccd71aa607fc0ef8da90b82067c0e280091b6a084430b8dcd0f561b5c9d694d88c2f19fc33c8d5083ff07143fb8dbf1aa617846bc80f500a2140429b8483001236d466b8211006249ac5008775092656aa0e2c7f71b7e354c2f08d7901ea014401887df07ee0714a66926a838b335c28087f70fbe10742d181c5050214dc2f08483001236d41088d530a721354268850303be1eac6d485c103fe52440ea871b001a19641f0862b0c2d1f7e0e282810fee36fc6a985e11af203d402885010a6e120c0048db519ae00c411a85390a061b644588dbd07f65a6c0ef8da903fe2d0438d859f0cb237143ef8dc8916300246da8cd70dae372c2cd85e11af2354c01884d10b465b345a08f89009236a42dd8d7f03be372416990ea8bc3335c6a9803124a636a40ef805324d61dd43a385e1108303ac03945e19aa6335c9298da903be22c4018926b0eee1cec3ba87cb0fee36fc0048db50422)) (q (ReplayFast.packedGroup 6 0x4a0e941930ea84346fcb5984e8a8330dfc9875417a0520abc8745403a806187430f8d10a807348c3108d0ea16f34141e18d0e8f4b40ac7968239216d0b9e35991c30f4a0b9aa00c45b021210c459e53fd865204f435d97332cae528c96c53f990a21e8c41953f1987e3a725bec02701b22df460153ed8aba0ef41df80272a6e0364244871703114f9e35f8774a78b003c9e253d983860b829e9c36d06c62b320ecc1d9042d4f162188c40891f123caa051a98e4646a26f2c1df1bc901f6375807ca7871534a0052438b16490a2f0c23b0bc10f1e2c783c692d3026c4b44f9b820a3e6a4a9c30d12a509a633282689dcf1414773522d83ce5a2a88fc031223d36a6222922c9b3f14446d44ccd8066367a5a2c72519991cbe02f872e887314c421c43e7820a2d12057c02d015d0ee61dc83e68f430dcc3d04a3f8aee28fa704ce0b1c112a2e2a38a8a98db079c63650858e4642128d4c54d2e2501f61ba807c84d309a48d44f8780d23e1a907c46904de483a35ec6bd2be109ce3238272a75f045c6a8447788ee144a953d61529dd354609c92a71aa126c61de83bf13614c9636294a689db13b499251218816025a86dd121202e0af486d53ab804e12ec2a646ad8d5a179c36d53a98cfa45629d1c64f26b9256632384f912b1351630d8d44a73f477431a539d8be202449ec53998a76062a435c64710d54e3e2f884e6a71b11ec2895381861e4b0a52fc6bb14bd4db69938306a6cb04ec03f8156a6c32bec1e18afca69326cc112845b079a4d22993c51324325b8293bd3270cdd34ce2548d328f9f49dc45a44038f9e100a90fc6dd243e1b82977d2ef09c14d4e2cf8b40a613174420249b38c6251c224ac49513654be6117800f03754bce0838150a59b3ec4068492d8646009c39186b70ab617c436b882d125a135492492ab803204dc1fa51a58aee46922f2c5e526cd4a8695c936685bf436483182df221d208e29d81828f330a5c41182d50f32491e27a84f32a6547560838224a35f2c141ae8af4a34b15f432b513787fe2f6a6d9c4a10cd93516250866a9a7f4e2406e802884e703141394d3d812256f269dc57b0b02195a69bcd4511eb1acc47a4d29aaa61322051c9110145343637186b50d5d1b060ae86eb06f646ba326c64d0d8133c6b3b9366863b152c37483491b65050618e8725070e0a0c0a049c38e52270a663c3232599322e022845c96e31acc5b84c398a5a14f422b49cf939e27340144b23812253da4e1d2d90be60ca4ac489c28f6357843d892f89367032497947df8b4a1f7a4d8c489004d194e35b87208a43343461c8b23248e34fc59d8cc70d6634f42a58c8b03ae4c641ad930f023e415c09c8cf10dd626cc4d886532512035402b8349252a01f49c485211a6e126caae4c8ba6320d6c09c92471a7e33c437589b313624694aaf955b226e4b2261ccc8b198e34f42a58cf1248e34fc0c681d71af234a43758289187234ec3b292a12125322e67892471a7e34f46458d8986f6057437591d49a1b34344c5818f1646491c69f8c391b1234f2923ccf1248e2c8c0c78d0d29ea1c944d989b1199a47441c38cc718720ddca78869f1a7a152c0ae93611915491e92396931a19491e4d989b10322075c09c811f26d204040a851d5869201f28d2c9b313621464aaf8d28a26f57bc694505d81224c226c4d05d0c7e190c3238d3b1b1234da82ec6e7136626c42a5813920ba557caad87071a5234dcaf38854a0bb0d8c6784fc39f86417481382491dc9417612282471e513f0e7a290430486456a6a4c6e70d6604cc1c09279109e214494887a30dea1becb2593f0989b3f0c6a4864518993f0e32194b09f83502c8ea95730ebd11ee03085010a8611ecb764fbb83c2418a7d8ce9d205e07b48af4f9f84823a2a6dacfbb202e0aec86d4c15a556429c60a82392035362606c84bb090a205c29f966e9933053cb694c0f981e438c80982c92219311e192936c981f469480f82bd226d2f6e02985b727d92df61df8b7c8f0b0b043c2454d877a0efc24080268a2f153428b4bbb99322f9424e8bda96fb0ef401384bb09052dde115948d0152060a5b8c6eb04320de4b0393a496ab2d545e54b6d86ea0e0456c4b69808653549ea86e296c72f141bd8ac08f4f08b4115856d0f4d19c63028671248d2d861bd8c0e8bc302742f08a8e96af3f046da8fa496ab2b1c5dd829720b92abe35d8308954f0acc6c44a51852e43ea4fec9fd188e3ec24fec2af05623e7a4fcc04323d5276615292490afa007c11748d1827e0342461c5c114a11f6e20983388d7f1d1c6e041478602171c0a3416780ae0394071816724f90e1690c94a6827f09dc13e86bf13fa0e144ec813f07560ca41d286930e160e5c5538297260253c4a7a90ed21c636dc1608fb72bf2404a385c3ab2ccd1afe0c68277070a09fc09f83a5155612b435f939115511afe13b8385154609f43498be915591a4e46889f88737036c3ed4385873604fc1c283a507560ca46688139238a057c2ae827d04ee4c04a708653024e015c04b81730a521c2c51586bf0d261044370470babf230fc37146bf94561abc2b685a72d3209721cdc27704fe2db409f838916e20e14488827d13f2190c5b286eb06b62d8c359870b10a620ac5b78523278e2da21b8c53f0a5e578a0a3c1d303aa1b0cb10413f8d7e0ec4194827d04fe) (q (ReplayFast.packedGroup 6 0x201cb61809d0136459c85d8f81170f093470342b79e620f242068b8722ca40bc6d782b7046a08e485d860b23962dac7c0915f190e4564342959c990f03c45c542b79e620f242068b8722ca36bc817859d00720fdc403844122b21a1420c915f2b3a42ec643916719223e04a5882b7244932467018e0500ae32440ed81eb03c2446483c91e103a20bdc90c4c918c02380c70281b10eda47c422c96b9044641e413381fb23c252ac8a282fd2431321e7cd88911f0241e40f097170eda06c2403c039100e0f125c3d02f00720fdca778da9048e1f2c3e6881f0ea602f405d809d013642ec7c08b8701fa45625c3c41924ae457c9219166881b0f242068b87190e1a14a274c8784ae0f0491f8422970f103474e8f3100720f241fb91650b2a11146d487cb0f9a20543a9874912ee08d412090bb08be41e45c3915f03ce16dcb4685d71f0219847039166970f169410381bb14eb011c0b6497781f202f2206ce9d1e6200e41e483f7205e16744bb91651b5e280c8ac86851c260d566d7840d22be447c1aa8774881b1a146d78e031c0a167ca4590bb14ea02cc3a791e528ca076c0ef81e920f244642e08ee70da2103253ac0eb01da13247c0847924a6539a501c0fb0882519a4bbd02f1d3a00e42228da9048e25dc3e68fb103be1d4c83c94d724a63e02081c103012d08362dd820c92671a9c154420d841a4baa003c00712151eaea7c84a12a9d0f2679887ab079224cc33f86851b5e457c8ac8a03229e2e2c07587ab1e620f24499868522b253dc33f915f1b5e19d401c8b8b07f2163c078849b078a3e0469387cd2396321c3a990bb205e08e405d49338792197c3d58f3122ca29d48ac81070d1219f4263915f22ce17f4643902f170e24ca643c2050086025c02d805709122ea629595ea970f3cc4b4f81eb1f6a446253ad165091653dc53a80eb050204047c0809b170e457c346889120f22e2c8a78739205e07844b44b8b87f234aa5c3c679286653548b3914f205e00e42ca8247170529d6a7b9165170e457c07e8a7507f224ce8a7804512652e1ea7b86792866459c8a780390b2a03f45c18235048e53548174b83817a47d4b6143c98f563cc45c191591a5e53dc1e490e122ca53e46d7810102da513c020902f2716453c2ce946707f2457c109859f243a5c542434b83820e13321e4c7ab1e62110c87094f9020205b47c0809b0792457c3338c91229e1ce499f91cf238240bc092856f2ae23aba1e4c44321c253e40808f810136084ca19914f007216540a491c5016a519c3a784a70f922e2c59283c9031e05ec85b914504fa0ea41008ba88f573cc474e8b870f56459433f86851b5e457c8ac83ff01f6321c14082871a56453c39c938b205e4b340078b829a5711042c79466990f3a74342915901f619fc8af83ff0cea459c32f8a750882453c39c938b205e3ec4007945f046a2e0e11c822b21751eae32f8e9d0f564564344867d1706459a615c58b088a5ba25c1d15f0b6a162c74e8b83229e1ce48178fb1048e373c43c4b838b6a162c1fe8c872cd91eae07d84430f5629d4140828717b22e0c1238241205e42ec22f907903ce48fc8af47ab888603ec32f802d07fe0fec8af914f0cf21ce48b3902f0bfa091c2cb87aa970f3a747988c2b170e457c6959159099a0414075816d1f02014472c95af229d3966a278e9d07fa3a7481794e32d36384e11a86389a573cc46158daf170e457c74e8d2b0882524472c914e9a570ffc07d802d1a5602d4332874f22ce47943e48941229e1ce42d4902f232e08d488f4daf813a026ca6490ba970f3a74016859f29162d0485d9079013a014c5c39159099a131408280eb08c23e0413080cf0eae1d34a6b82350472384c6e2902e970f167ca4590bb1d3a03ec6d784a1093a110453d914f0e7240bca718239170e09e45ef4daf9d3a03ec2cf8b4120f2014ca4590bb013a00b405a874f0e8636bc8a795c11cb305dc9c54daf9d3a0fec03a4c2b9d3a3cc48b294fb01d630ac8ac810502da3e046d792e7088a453c39c95992382473c81781250ade55c472c52e7a2be026c74e802d016a1d3c3e487432736453c39c8fb11b8136be74e94fb020a3e0426284611b5e1114b71914e9b5f026c74e805101d600b405a874f0e961d0c3aa80cf019a063c0bd91451b824b9c13e83a9223207a40f1902f1b5e41e2973c1db1c06381492e958f25ce32d2615d165088630ac8af866707fe34aa615cd2f091645946158235048e090481790bb1b8a523411896389857110ca7d80eb005a02f43a791e50f9233348a787390b4640bc5a085971856516aa7dc4cd22b203ec22194f99506129c53a54f7888611048b28a03229d53ce0778f80a9df110c222915929db10548a754e7a2ce383c83c54e39d3a40bc7d881df0b3e2d0483c54db87ee131aa48c44308825242a68d60102d953268e58f80a97b11e46b554bbacae4db2a58cf8101de3cc2a56d6a322bd30ae0ef9078819352b461580c1019229aaa56c9e5161a03145675361a6c22c02a51c2391e61527e4489078a9234594ae0914ea91f1544b2454779616186c589520d8c2a4832a38d119205e4f240f488911d3951b658292db15e90a8e2b782a2a897184c378543d9e2a405411c909ea8773c5480a8247222950e611284570a7e4e7aa1ad5f7273d50b64fc91eb008e0562237c97f08dd) (ReplayFast.packedGroup 6 0x35ac5018f81236e015404d85f90176168c3a78195229d280e6b5842d24da040402b94bd014a0a4c06f935508b5242e15b81b5200a41e479885bb0cf24594501902f0b4a081c6e28d272176242c106ce9d041a105c112490b856e10ec029802d12161d3c8f74d27849a184497c490b87ee1f243a18da91216453c209915894070adc0da8f310b7619e48b2843b048e00dc547877523e642dc05e80bb2176026c6b58f8108f237248ac822501f6512474e4195807e06524bbc03128ca1dd43a387bc91a3084446882928f7b014c150c0ff00e506d615b843b22ce0a840da8c911d3a25dc8af8a0320f2079c7988daf005a1ef47c091cb2e223854a44914f0ef6113c3a6915901f602d23dec02d01da1ef2501c97722be0a840da8c911d3a095c15b843b03e247a4798914f2d4636bc2c79467140603ac8ac8685051d25de1508b5f036b40bc0da9423205e25dc15082b723b22a0e05493b48f57457c15b843b1d3a3ec40768a8307fe5a8c2279158836b40bc15b843b036a457c2c88d2721761eac83c81e11e6234ae85b93dd28b51eae15088ff1d3a459c3008977056e10ec0fd80d103d644647988daf216e1d2c22c922504463e0413387ab295523fe15b843b223e23fc3ba4d27a05e06d48af85910542459c8e58f810f0641e40f0947d0ef61dbca2d8f30836b40bc1509167056e10ec0da90bb0c02349cb888f311b5e5bfc85b4d27a2ce0adc21d92531f0248943c488ffa3e643820dac2a10cfe40bc4bb860b255d06563e491e5032a0edc2ce88ff001606d408d814f1f9125de1509167056e10ec11a82510c5e3cc485d8daf0c0242dc3a7874b23ca116411192252e22099c7c0914524a6457c2c8911f28b63a740ed81eb020248e488c42a18542349c11a8f0f12ed349e150823522ce45946958d27217609047984d279d3a0adc21d845f20f248fc8af81e71e6200b46938f8101da026c3de4d2b854225de8b2902f0b5f091c79842a1a2ce459415b843b0542457c9218819103a11643e48977232e3a7469590790b5e42ec7df809d1e6116be1028b99049a16bc2d89169229e482cb008fc89a5708147018e0508be42ec9128f8123c234aca52519792ee459c15b843b2486207c8f9881923e2465c83c81e70fea51f4b888d271f01465e15b843b08be42ec798809d005a02ea4bbc97722cd438679890b7806e48d24bbc2b70876490c40e91e5205e19842fe897720f207845478f3092ef40bc88f8e9d056e10ec0fd94a51e6200dca3095d703d64464175814f2d490a868b282a127e23cc48b382b7087600b44bb8207049a1aa2150d16522ce0adc21d902f1e6200dc1508977a176027405d874b08b24894a5c8f8124a65c42150d02f056e45944bb8e9d1e6200dc21d8201216e3e0404d80bb0e9e479454793c90dae053c8b482a11f9142de109810100ae0294acd92212c3252a404b934b0d124a241494977a05e165c7988977200a41e24bbc031056e10ec0ef94650eea47cc4bb50059c063814773c1fd0b8317040ea94d900ca018caa547bda8fa1ef405a4eaf8efa453a5b5c23523d5040e02b8102841b10641064a83805a026c908968c917700c4a49911e913b025c02b94f28cef1654b72420d8cee0832403c5910b6e0714407881123e21dbc0e480011dc119ce33991968f570bc48a242f985f2144a204c7ab094643821e4c89d15050d56330947e856f0adc8a784090b520d5440382b7229e10242d48f31205e0f2411a823923ae42ea1e4c2b7229e0d54a19915f079210548ac840903fe155402283bb0b223cc401b8daf081a1d3c8f28ee103c241e40cf80591175103605984a301750d5615b914f06aa102412b91be86ab0adc8a7840906aa0f22003c02d23e61d1c00380b286ab40bc7988e9d005a16a41dd83f716d6103407d915906aa104c2c8915e96d740bc74e82350472320485d91670c16472ca458b6b1f02197c8af8fb10b2216d472fd68d27d2175a206cf311b5e40bc01680b30e9e1d2c8f2874308b2447c8af840d1f02494c8029078881b19fca4590bb205e3cc4b46922503b6077c0f4916720f244642dd8c81033e397c8e8908a88130adc8a783c907ee3cc48b28409082a50cca77840d040a1df272cc09d0bfe3f24312803523ed10368af916522b2199c798902f170641e47018e05081a3e040fd91e1295634ae09e9218970707840e293f7151d103612380370b1603c44b48b8303c2527c8b34409a2ca0f2415b914f1e62102420687cb846a46fa206c2b7229e3cc41e484091d3a0fdc20691590826457c2c587cb1f023e6c8b386611a4e42ec636907903e21df2693c24d29191f2e15b914f0b62012c798802d07920fdca6b874f0e865a340ed9202881b0adc8a78f31079210242d8804b1d3a00b41fb80fb088602f43a787432406076c0f8890b00a641e2204d02f048e3a7401683f708124564209915f1f62447c3ba91f329ae3e047cd91670cc2517a204d02f048e165c74e802d1c06381407d8443170602f48b3874f23ca3b840ed8fb103be51c42dd90791dce1b4420442b7856e10343e59165192316ac403c25714791f2e15b840d07920fdc79894ef1922456420c915f0f9608d478747cb9b521f2c40f8595100e490c04d91671f363e02648cc91046a090451e94d5217615b48af91fd1f02321e04d8c86992336a43e5881f0b2a)))) (q (q (ReplayFast.packedGroup 6 0x6de0db948719794d361bc8acea67f1344a1a41b7836e513457652e986464ba298ad3e50a41111e3ea9291088d4be6a86836927014bbea878129270d0bce17a82f2a5db153c9774f9fa4324782739ce2b1f3e39ca7a0cf411d9e03ec7c54f4181ea03b47a052eba5d63bfc07a8ec2a5d703b407d8f6ca5cf128453452cd8e8e0a82921c60b04a20adc31a514781ca573c0538480986f30dc8a342f985ee0be291acf6b04723d5273ace751c59488624e848d1a010f1e01983c6a43b1434a22520f813622ea870d20f01fa4382398c7310e81484e35b86da8227044c924520f9e4e03e47495147a2a23a4c1fe91469ceb39d411c8e54a41742cc11c9026a40f057c1c84fc7882e01142fc829d029216fa2f9c5f30be2025a6c7c4811f8e0fbc9ca4d658012363c6b251eb81ee47aa8fbc5a72da147d68138f29047242ca856d021215a08e479151eb81fa3b1a8ebc5c72cf24e9a15bc56b0ada0adc0ea47b78086016498a809684d31edc13451cfa16250ac79351c587ee133235fd47d0d7e1dfa8cbc0ff22a5455e0219572841b1b440a692f104190e260298388954b2a9476380f31c59455635b827d2b0544de0f19114a1c303fc71650b78a5a481a816c52d269d40162dd8d6a97a714bc5e94fb9883240b27d8c5572bb13ebe2d291fe9f0339d474b82411c593abe2ab8e87aa72196a72cd06f2162098c8aa4e158592455a701ce0325da418a701ce0303be3ee480a4e039caa07747434dc980be48826d7c5b10096480c13d87969a4f155caf5845a98c700342b581d4986f30dc8a483ff1d2130de1fc83fb1d292e1e569900305623e72569c2af058e3eba552c0ef01f2390a547c5b70b2217549fb945a90f721ec6314a03a1821aba494cf7d1d8e091c7aa490b848e3c8a43dc87b03c2079c72a48ff81862b4a44ec59103da373c88f487ba04e3a540ef9070906b43343fd4803a2a640941238f268f7b026c0768c2a821b043400547ab8e72372439647a18aee21ea3c1c23504591d461ba838116051d0e8df97248cbb1574494418b8286062a324c18d1549170e2e1865c856f005c117403d8f9200f205ec321269902e641a8306800702e400180bc8417082c15b43c582661e821c4c02d00ed06060528180856f56540b6420d906e025a0f9c5fd241d06d622c96b8832b16d42dc907082ff0fdc1ee40df81d6037a05ac5b90c92522204fc1b5013e05fc64882570b563a7491f915f016a076c0f381bb20f20034a4240b5836a027c0bf8257247e457c6488e9d056e10ec7988daf005a083483c8053032a113c8ac80fb07fe02d4ada8076832b0adc21d809f02fe095c6488e9d247e457c7988daf229e5a8c2c780f928cd05fe0da809f056e10ec817817f03b607cc74e889120f207848af921d07ee105c8a78195007e16741e290bb0f9a1d4c7988265847242da0f9d02f0c0a19d403481df1f62538c83c85bb24a646dc32b417fa05e027c0da82b7087605fc74e819521763cc401b8239216e1d3c8f28ee1036216448a7915f0426105c90e4195aa16027a0bfd02f056e10ec034803102fe41e40ca915903e642ec7988239216e1d3c3a187bc83e7027c0da825123963e047988c370f550656034902f013e0adc21d844f229e3cc42ce8195217608e485b93dd28c9065604f82b71e6211440da86751c06381412891cb23b23e040548bff0f5505fe8178069036a027c15b85c70ee610b40bf946303aa07f48af87832176528c47f417f813e06d42e387730cea0adca2e84b11e623e049a987aa813f0adc21d9165032a457c2c58f311006027c0ed81f31d3a05fc8ac82250cce16c48f48b992b2a08d472c90ba82ff06d40f98e9d112241e44018043013e076c15b91651e6210ec083867d02ce05fc7c090bb0136098412094b90f1247cc8f780b9007253b444e41f3813e076c40182b7036a45940ca915f1e6210ec01681e703de41e488c946b08be07cc7c090bb228a09048f7875104c9027e40182b7036a45940ca915f1e62162c21d809f1d3a2244102804320f216dc1c49159044a199c2d891e9173208d485d85ff242618947c0881d0202015c409809707ee175a1c4c89120f20814083867d02ce3e040bf90bb0bfe0904909417f849a0a3a0b3c67d020e11e41f3972705260e240b3409fa2ca06548af8f310b1600b404f907902fe456433380fb226d05fe0ca915f013e41e42db82b7036a3cc40168803087605fc7c0809b01da02d43a7873523a642ec224c24d283505fe0da867d056e45940ca915f1e6200b4401843b1c0638141f39727170e42ec8f7874f0e6a1f243fa939b04be453c8a28449089a05fc38a8542813f06d48b2819522be3cc440181f128d6117c7c090bb013e03b46158eae900706548af81b5205e200c7d881e1293d200e15b81b522ca3cc401b824708762a3c3ba91f3216e02ec85d80990cb5083603485c703e251ac0ea91e91f02013c8a796a3273600cc3e6874900ee03ac07a93a9051d06568b281b5056e19e42dd8f31121606546e2820d036a076c2d28d27217616ec33c8dc507ee0adc21d802d23de1d3c3e48da91d5d065648581db056e06d480290791e6219e48b2843b205e091c0ef8e9d032a42ec12e85ff216e1d2c22c88031f0204041474195a00a41e4485902f03be3a7415b81b51e6200dc8b2824728e2076c2dd86790876) (ReplayFast.packedGroup 6 0x75a09fc0e128f60384208827504fe1b9c2a5895715361d941ab8329292204fc3c9818d15951e4e256854b0c8606347328ad715d6225c5778be92db24ffc578476586ae0ca44f08a2510da52443b288551002424c52596d9237a48ec9da81d7149a0f46250932884eb0384208968881c309d407093c704fe0f443c986b310d309fc0af93c7292249f482b811f19a24a241ad94b9024221a42788515139627246a58521281a4d7c6a348698f6a33e4ab08d408f6b12b4a2647938d6628bc54a8a8506fe190c668854909424fc496343d181c209fc9e3827508222a644eb8ca513aa350c6a69491023e4a242518cfd2496048414b940d189a196426490fe81c309d40708411167227c413f8b35095a51b442a88012652539c598427584fe21a413a80d507a2057c9e3949124fa415c08f8cd102724a241ad811902424c3c427885310aa177441588010f262ee44e289c70a4234fc69b4793895a190c99485230a410f4606a815f24fa3344944835b03ae046495e427590d203842088a3b06ae09d213bc3d1247509d62a58329279e04fc987827710a62d3c41587b515922b94a3586430f2609d429180bf15c246dc56f47b5872e0c445b987b494770d5c4f189df13de0d2496d807d109e056c94893b527ca27a2434c27f01c210441ab88691482057c91d8a3a94832ba459b8b07095a2fa4a738b32947703540af927d2512046492583ab1476526467b4a3b8a96145435393b70bba1f943fd88430abe0c642568cfa90d327cc5228a6519a24a24374834906e3075c173c119125d03860c6813f179205e4208832903b60b9c1cb8d9b29224d64094924b03ae145487b8a3b06ae0ca40bc827f153652444348017003604ecb96805b06ae0ca41da827f03b6070c54b8f751b5636b49da83110a260dc45228a410d72422c07050f78a0e074a5e4c13f02f210441ab832917920e5c1da42e784fe0b9a5e4c17908221ca417381db02f20d5c19494912db207441cb886990d228ee5188a231b12289a434c17915363dd41888a4521ee21a4520864310a646f441593b51a8a28ea54bcbc9152e300c1888a4097930df45e4831107563dd25e4c54b148a2f2451d4411a9220ca4a7a8277082250bc094960f082e4d62208c3290e4a0d5c09f827f0ab609dc5a294f529e259cc2e09491298e4f2434f85cd26024d1c35b86af0aee16142c185f925425b64208863f237a143c9da816d02320524a92848b29da53bc4ab866d105217749db94b703ad53be39281c30cd20c4480f82b521c553b68348e7103d23faa6d8c61b1b625042a73c357272151eea3d8af4a9c70634573520da41a08ca171ca2b24960b8a686cd0d0dc13d8e1de83bb0835277604195d487073d8c4ee837f0705536652b89f306fa28c2a6bc6b30a322bcaa18c4a927e94f360ee8e62a263412489881e91d711e4e1bf86430f250b9e4f88a99145e2a541738a42a5e3455c37186dd187e2ef2529d2f114a51ed65818acd160e4f3432187b52861532618882e09eeb070c1be90649ec70e041c14f579eea3d8c0ee8f56a97b143c0ab54b98a92151c29054b7831a2bc2a48c3572d010f4609483d1292152c62aa92a8a93f0a5c1705499852e0d248765491aa2646f2a43c18d15b14f8e92593e32491520e0c68b04a8e3128ca3843c58dd61acc1e2547fa1f60cc486153cda79a4f3c61353f9890612141f7926c9b9b074ca6c958f0ad61ae46e6522f83a607442bb922e9e9f3d2c3798f4ea57b4c3c35392bd109d0e0e512838313c1300e09993f913e92a6e54d8c02a8f7063452a4155a4a246cc0aa8d7f803235faa38c4ad164951ae5728add15d22b2454f86431cc9519632392c6a8c746dc69e5157abf2455c0ac545d87564462a27c50703a94c260389308a89b190c96347938f26470a6a8c49d2881045e08b8d50a5cf12b497354458936345a978c6cd25e1399684984a70ba257ea5edc6cf0db2144c90d8e6520163f640f38e5290474ca43f193b682cb1574a5588232b1d045e09c855d02ca045c0c182a501b215dc34c8bdaa1ef28d45228a41272e288a070c64306fe038487b54398ffe20ac6a252f397862f04b0c8bbe951f078454741f783ee1702403c1e1100d30260228c08800b07ac00251558e4a4552569c2c115a5297e01694d686ab162c1aa492d8646297a2efc5df12594aae09c92f28f330d043cc4d5fa6ee357a5edc4d7255528fe0f38bda9187230ca6c460d8e4a1832002c2af0009141e35c8a3e88f7141c23d477983ce1de28fdd1fb17a90dc612b83708fbb014c3ee543584fa0a0c48e53878c864e1aa15d44b0a8529fe0c88a7ea847126c68553f7a24638240ee9036a7e314540eb534d86c64d329f4cf07048e3ffa495c49b12554d9e35b86e126ee54c48ff9366a7bb5bec14750558a2a5262200c18d14b10ee625385d107721002678c723283633c24d1c1c30432415239bc4990c8a268a181c55706061cda37ecb13031a29c2310c4a9094633fa2a8c6210aa21bf29dec84709524ef2469c54b11a652da9e9c20f0dc14a2e0ae928aa753384470e84451ae94e9e0f08e70860f1aec09e8323060d06dea4181b6a72b0f7ca1c40b9aa5651ec05c538b8c3a188459253878e0e1c2437386eb0d6632ba9aac36f27a54d3e98c832b24714d361bd934c997b32f471780ef1c8932f607c80f31d91)) (q (ReplayFast.packedGroup 6 0x1acc13985150a8e133c96d837510a2214c42a93f50f461f6406e849b08ce276c0af8131025e415c0518a1502720c9c50680d1062220ca097c12f09f6060c0c280bf08e62442098c5470a2a07fc359837527ea09cc06e849b099e4b6c42a846713b6123450b855701462854430885d10a20e64231842909fe064c09781350262047c82b8769064e59f4506800b01a252ac9259601052e06a40e18fd888cf1d9c099815d02fa119c39940dd81ba28742708a188beb04cc0ae87d30d8113860518a1525b621443d18375141617d40688a0d0622070ca4f40dda5b6213c2ee85470a2a1acc1ba93f5031a128c06e8abf17ca155c06a967d023224cc27040dd8a8e1454359837527ea128c0c680a310be155c426884b236e23c44798ac301ba036cb57484d9576239c472884c90bf23a44758abd109b4d5c09c938919a9212e2a385150d660dd49fa80f7031a4b6c4298b4f2c3218fc2fa846b01a259ec558446ba0ae17d447641ff84e6255c46c88db175a283c0c68ab503fe4ca4251849b17622ecc9ab96b1023d07fe37580a3175e13643fc929f17220de4a298707176618fc25b87290be24e3cb0c868d03fe4a4a139c5150a8e09cc5d6884b141e12b42af87f9253e11aa425c27311b623640518baf1096557c55a484b975a1bac28a8547099e371c0ae884b0abe55143fc84fd0ec61fb4b22817d084a558c5d9484b8122236c46c848b094212640848bb1173a2eca139c65f014614542a386b304e60aa4373884b142250d455b83812592128424c8bc125e628945e1484b8d661454256952111dd09ce359865f014614542a392db06ea213c9fa9291095a128424c82a9063228345d08ba3173e2894b0c40a384e6151c05190930ff24a7c42591c325b62e4a425cbad08d74e5c5c84387831a2ad2139c3870a8e028c84982730ff2597494f884d05510e1e2a380a321260cd63fd85dd16762acc1548c23177109ce2a380a321261fe494f84a7055209cc59d8335109a4e5c55b433597262fa45c742738552151c05190930ff24a7c3eb8273066a0e1c4fa8ab0870f151c84987f9253e2e4419ac84d23862ad2139c273272e470c5d64273972224442358b95030d028e051828904e6063450583351386283a19aca0d04e60a1415480d10622300a139c54704e60cd40af92ad023e415c144885f10c6283c3598c17070e286219ac28913b509ce28a85470952157c3fc929f04e6270c55a92db156d09ce2a385150952157c3fc929f0fae057c956811f20ae09cc19a88d911b62ecc1c3d35701b6335219ad4190551028e28a854711e223cc4258ac3066a1acc1c380a3143a2f1c1bc94309097212c08c8bcf17ce23cc1fb854709b20ca45d38933276e17740c687fb143a510c51d484b8a2a151c4258be7093a0f0c456855f0d3e1ff43e8832925e9212e425932d1585212e47988f1031a2874194884a947728ec5f74a97a7de5bcc06a4a95a1023a940f3917294830574b7c451b83ba41c219dc7b90f7e1eb4400855f0a3a146c19d491d8d3e1bcc93b48ef8a965562476d67b01a11e469a587908c1b4724b2d4141978a1834049898b02822b0408f80bf11de23b4aaf972b01b22f7429094b9254e2fb2306c14115824c641ad81391676415cb498bb517f22e9496d829710a221543d188010c1a2f7419380d103865322193c3272e1d183647688ef02822b0459d8bb5070e075c201c4a928820aa21c3d369188e24720a0c38717f205045da813307021acc0c78093178a4b6c0c6885103ae1e8c5d28283052e2f8406841418282063c9fe809282830c8c5e2838717f205e45b1818f031a024c0eb87292e6605046bc951717ea01a45f68bdd1a5a034428c8402870f23bc476818f01261c945208bb5070e1834abf4a41831e024c5e28ba5052e0b5c39283292602438c0c6831103ae0a0c068414191de23b42f48bdd028249c4a70812f14822e5a0a0c8ed11de17a45ee85191476148424e94130ff24a7c9b48ac1172e2a540a08bf905524ff4426872917e917a6b6c93770bd24a5254acbb50266290647783f7147614845da93650a3252e424e8ba50abe1fe43cf828301a2074418881c320d220cc3928bf8947712d49984a25958a3ec24ebc40b0a252756b6a89d5209a08fc7ff49d5846e091486a48598322063c42c49cb9d72077c84649c99eda3d944b98f8a938b369c70c81ed1ab525fe0838e6e8ec33e1c75687611cb525760f38ed492b7358c6c349219aee369a434c7931d7e09247ad4793848a090c76647659dae3be40f58f00885f10bc22d446f827a4c94237470b9a62167c59146c5a37e577a237c13d155d09f635d813d08de58f466340e184fa0382201c5d108062482321c56d0465141e01384b90a9913e61dd92b1004d0b0e7d682ad95a60b0c1568f9887070e0ca6c44e98efa502cab984e8882325fc0e940e181c20c26194870b04ff1aec09e927102421b14b30830884eb1aec09e967f24ba0c2428394a6827f54fc91840e181c204fc208827519b2295413f89571832190c9e38ccb12b62574a48811f02724a24434812109f234fc6674275827e038413f895708224f1c13a827f12ae12b49e387650f26186c0af927d20ae0d6c321935b270d1e4e65580d519a22fa4290476581aa33446588be919a509d652684a104e90d5ea1c941084eb03546688a4717d2) (q (ReplayFast.packedGroup 6 0x7435794f10336008c68692170be64abc0c294e0804703842bf85710e5218d41d88022833715c42c183bb285e1abca7880e1002a1e5c19480270ab215fc0ac8157177a485c36f8729255e061601186f1184905060a081851116216a0c2d4df124e05061dd942f004e1564a7284d3077a04e423e919d01aa144c433835b02821ac40c28191131e26642a7851511de1ed425484a3132a260c4a38986830b06444ce40238afe008c11780dc8283075c443888310de109c43b40dd84ba15e404940d181a22b34613836f18390346068836b295d0346583836d15f1028e1b0835f15a9024e0c281410a2a151c06880a3026a024c0c88a21052a037498c838b141e0c3c508829706820aa41ac86a72a7e0b520c2c1350336037209ac0dd014604d40688a2119a2050428a85470272047c47c88fb052a4a2408c8121024e34fc4998bf3276e126c9994135ad26037606880a301ba04d44ed8ac7032209cc049413581a2028c0c7818d012609cc51040dd81a203741c38a0e81bb034414a80a301ba276c563819101260ca439294f526022adc6db82a90dd20a5c7db969d0252050206ec0d1052a028c0c7818d01262884a788a110d3e0aa42a58a4081a30a5405182a901ba1554094942f2a1e50841dd869f026a59f4b3f8c472d1e034415682dd026256ec9bc81a9030a57141ad83af16a90b762a5829511ba290446c4185a85e0eec09495bb030a5aaa156c0dd025204d462380d10aaa59f4a1783bb2842028c4468ac72b765aac9bc818583525714288835b126104d606e8093031e0d640c240dd826a024c0c782a90a96050414a86a701ba0ab41ac8ab70dd254fcb4e42ad831e0ab414a813925fe4fb496e8c432abe046418688dd0f32236206ec14105520a5409a8093031e0b744728abb11ce047cb9580d901ba2efa16ec2a9052a050435388ad026a024c0c782dd2622155c049818f05520a543538359156e2ea418c8a8b108d0b7614a8abd023e036406e8bc0855b028c47d88f9158e5cacaaf8beb115a2f8a09ac2a9052a0504353854b014604d45e5831917d21ba4423848b2d3a20043f3811927a20f041568be301224b4a156c3c101460f0ca218beb25622fca09ac27305520a540a086a70a2a152c16e82ad14820b945e088ad177e0c9ca088134864f0a543fd85dd17720464194937685cb0aa40a0854b052a1a9c16e82ad14821454172848b098212d425f855f178e2f0c5df87f90fae12545c942e58aae0aa40a0854b052a1a9c16e82ad1482237c46e855b065253c45a293651abe0a24b3986af252a049c9ca82a3086248ca156c2950d4e133c2a58bad06322fa4374815d107a211c3f687e7084a4f4421e82ad17610b76b498ab7052a1ba4b4e811906521c945a2936f05124d9a156c55715150a560518bab05ba024c39288d711aa53d45a291d1074a23540518bab11ae0b74049832901aa2acc0c68a0d26ca0a245d38b8f29ea17340b68ba927225a0494a9155028246f4056873701a62e8a139c72508d90616a588177111e2234b94413182ee5ca2051c1310126028c0a08cd12cfe06140c68ab5156e4b6c4278855252220041398abd2b9a100c55d4273aa1e1a7c2a48ab316960aa20c2c0a3028250bc1dd8131012659fc0948555030a371c13988d9141e4de4add8c471f8206a406842738262024c05181412cfe06146e3813304e628440ae8a1125b621443d186b301460504094950f0aaa5084b478a0d052e01f4172833f055909ce35981310126028c0a0967f025250bc62380d123d206a446a942511ba0c4414a41a9825250bc1dd950f0aaa4de4add97292b8a5b4c0bb83af07461b5ca97418581460504a1783bb0262024cb3f8cd1025215544468ab5156e276c9bc83752b765ca4b558c471f8257140bb8113075e2acc1d195b68263028c0a083990322063c0d48131030906a60518141285e04f41dd81a9111a5aac4ed41a9814605040cdc55506b24a120c2cab511b2236c9708a0e82630aa4a86884f2522152c05181412a1e1a7c952819a81bb2eec5f440a381ba028c0498701032204c455b88df11ba284495f936924e104c637580dd02622acc0c28ab524e20464b4e82a8830b028c049834106c61bac9c0929c8263035405180930682057c37585150e020aa4af6811924e25ad206ed6630147028c0d48b9f035204c405180dd031a285206ec0dd1846037492e8089014606a41448bdf11ca239c28a807f237a24cc15492ed0dce0cfc0c293b517b106a606e831b027a054c08c8d7902620aa437394a12d3a063450841858a2a151c6d8413181ba2cec28a85470262276c0c28ac3095a0cd42af41858146037459d93b1157504c605180dd167635e455d40dd814609cc06e8131175e255c5d681a9030a1ac40ffc7290be259a20d4c3791721061606e827302620aa45d6932b109e4a4418c8b9a8263028c28a8547099e1acc0988461004e0a244788bdf178e4b6c1ba885527ea119caaf8ac2826314542a381310abe1fe494f92db026b0a245e341318146151c267848b05122f7c5e38bef25b60fa4427812f286a2b0a097c6eb0d6617d206ec273014607fc35980dd178e2efc508818d156e04bc5e195210262128c5e092f3236e18fc05f870910a62d3c23541318a2a23bc154412f8d6614542a3849b025e0dfca32412f831a415c55b40dd83fe) (ReplayFast.packedGroup 6 0x6441998327004a004c010801b110a4b3c96e930d139e26b44dc86a711590d86ac6833305860cfc19392f90322063c01280130042006c4369515143e4b7408f92cf12a224044a680bf10d6255219dc11f050212ccb82433385860b541ac830b03220cca161c2c312f20c9c6c28341033a067c0d1830f052e43b482c900321b21b6487381e106562332161c2c302320c9c0c782df02be04a40c8833b12e221c428a8bb9143e4ed42ee896f189625aa19dc30b064e0b0c0c782df034606742b9858502521abc0c892c526320d6c0af81190dd25a740eb8a1f276a26ec29083870a4a1c8c4e642df8676226a161c327033a068c16f82c286771ba408c81292d3a22aa0d3c1c3034e3faa19ad50f03ad0c9e06a836a86170c2c1b580d506170c9c2a5830b069e25d41b7890303220cec438818f11360cd41b283a10f761efc2ee88012126259c96e811902522ee44b8433b86da4b0c439432792f20c2e2c285810af615cc185832713a224f448a8d85023e02fc09c835f06820c3c14b83a103221ee4440879f0f5a1f5caad82e1066e26fc131849908e213c419d432786160d841bf832706f2057c4808957032204e408f886d2ab602fc4a88499091e2fa44a7951112a90de61a28379074e0a5c18786e9068a152c0c883a10f721eec3cf929105c20c6437c81c30d3e543c0eb88f711950e9e14b8379122604e40c8886511ee556c45f890d116a12643dc924706750e1ea87890e86ff0c2c09c82d52b1a21fa1bcc35b26310d8606a830b831e0d840cf81a306f20d6c1ae88970d8604f4185437991665c0c44982d5004a004c01081a300360de4ac6951506fe0e34454437f8036008401280132b1a545436a832b2a1e222445588b5169a0c621bcc89305aa009400980210346006cac69515052e0e3487d436185aa009400980210346006c3958361031e224cac69515072229421b0c36106c622da1b7d58d061e25121b5c18f11250cd64be832712890cce1408880864f1b0c0cf81a30716051418542c3833a068c1618fac86371a1406e42e5920e507c7d242dfad4a1b5478142c3833a068c1618b8685ab0b541d8801505be160401282d5075a004c01085730b0a0e9453c891b01c204d40d0891f27be23f216fc5730b0a0b7c35782d5075a06740d1812916ad0b7e16a83ad05ca0b7c33f86e285bf0b7c16a42e585aa16042b980e10c6a0b7e00a819d075a068c2c08025074a004c01085730b0a29e4070813503423bdc85f8c1505b20acc157894506663ff216ac0e1026a0b540d081a3066a0dac2c0819d0ae60b7c172831b1b76400c11d883121310b7e00a81a30b0a16040ce8025002600840cf8573064e240c1b783b3140e29e44a282d905bd0dbe0d0819f1b7a451219ac2d501c204d41d5833506d70d4c1a38978866b06740d1902f21da0abc1d4945c864f06840d1819f21ca425c82c825f12050c6e17282d501c204d41a3819d0666281c1d9914485cb0b540708135068e06840ce81a3212e3fc4157909f076636ea16ac2d501c216040d0819d0ae618d406e42dd8756275216ac93d123e038409a88fd034206740cf834b0432414c7f882851182070c0ee891b0636427a156c13b0d8e1b5441b8156855315aca04429584ea31dc06a818f15c909d637280151942038409a893918d209d464d93792b7632344f68c8284eb005465080d515ca31a4374815d01c204d449c84cf0a2a09d464689ed2672320c64a83290bd109d600a80d515ca09d465189390aae0ca43928b4529ea08bc9b291d1024e46f41d293b484eb063c63b8c0b002a31a41bd8ca106521b9407081350696057449c8b712aca255c4de8c8d2cfe4dec93893fd04ea155c1d388bc84bb00540d0880a845f00549b28159168e05ba0d4c3430f9d066e1218ff6830b061463c80d5031e2b9a0c2c3290506303406a8ae7033631741be8b6f038631ac0c283b1074a38220cdc28924e20a0c5b78d79190a32842e88b49181a03545738119024e32746428bcf2bea323c9ba8c96830b005449e813101aa2b9c0c2818f18f21c9400a893d02620354573818f18f2061460680e1026a0b5c1418b6f22aa41144d1418586e6329496d885510a2213c35986eb026632742678cc90a2a4b2427f848b08ce0f8c0978c96804f4b6c42787af06ea038409a8347052e009c19b815b04324b2a013c34700f900761ad92451825005661e8015004e007427c81850a42271c4d285190335009e00e802707760efc1de84b929ba040420e401589b20054117863f003a13e40c285470352267c4da9427212639943ff88c9105609e44db866a8353145426c8015030a066c4d488ad12761a9c4e94015803a13e40138015077e06a20cdc22f0c7e0074a0884a10ffe20aca9a8d450cda024c13c819b13561744467422f803a153408289b08353537408095bc8337007401384b90a0e3d8c31f85cd1b6506160cd8185004e00744338b5116fa12ec2ac83bb09f25394a178289072a252c4c39479093a45ac1be88a08337061400e94eb0512260a0c2c01d16a22df4a758185031e22920c2c01d16a22df40c2818f1171061600e818516a22df427c88a6830b009c00e886706da14649d5863f16a22df42ac8549093a063c96386b329ca22620a0c519281d008e1fc8ea2803b15c40a080e1002a1e5c1dd942f0652009c2ac857f0b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32440ed80e1026a0e6424e84d308e6090c8188fe31eb209ac02a817b0136032c0c9876b0eb5134e0708d31294d12760ed8f291dca3c6c11b81dd0eca490c7794473a226146c8134403820e04dc69380e1026a04dc0838403053a15e4118810101220a24697915527f10a7614e8802880703847874387820e040404881370512038409a8b69070e47dc20186371902522c30484851a5e3fe2201c289026e0e1c070870b051204dc0488107070e076c07086e30dc24bf419c84730aa6039c2014473a3ee34321c3c0e116d20e9c09a429d870e09141248ee2826f005414481db01c202a41d683b1004a50b41de810701220224080849d08e6475414e94490b46154cb8a8b2308b6500435c8531026e144a24ec289075a0ec407081db285a0ef404880a90dc61b8497e8339000a47521dec1db077a230c247d131091e07ac0f68e8c891f4b5480f447d802a009429e8541216e40b40828049005259dc0564473875a0012238c7130ca911b612282491db50b161628e1520490b1616082c5207d11ae4ab8cbb0c3632d216ec0e105ba04d2231c3f70bf110f69a68c3316290c061a9834d1701051e18081cd028d10a63958c0e88170afc6c68df7057a374215fc2bf154e368215fc2af0592377212dc25b1e3e0af4784425b855e0b24788400581c20a8c1d8825b2c9a0afc12d80e105465934002860b255e0ec4371400581c204d41d882a304b65934002840b12421b8c054855701c20a8c12d964d07622ffc0b48eb6881735d411c8da4800b038409a83b112423ffc21482a304b6593486b83a5218642ac00480a902d2155c5ff922908164aec16c800488530384151825b2c9a0ec475b425b8762038469880a904b649bca7085110dc2487c14193dc84b702a42a983b101c204d412d81692bee4cfc31a860b1241102e7a490490472434a201c4d11a62169c9cf8509243d0f2628486dc877f0efc85482af21350efe16482bd21290ef6a7683bd03c64f321dece8d03be407a1ddc3ab074a038409a83a70752542cac243af9ff6090c78243a9875208dca5143a9a05e08f477643a7874e40bc776824920990e9e1d385af22c90e9e12282431e950e1e81e82431e7d0db69c5836c86fb03843d340a981c20df41d683b1057e02a21bec01501520094070882127ae4f54007801125c50b2e1fe8778857f48fc37142b186fa0ac486f82bf22650ac61be82cb056244221becfd11f660acc7de40a98152038409a958b052a50141d889c10152038414a94052b160ec41d2917701c25234a0d81871f2e46540bd827115910de692a92b50816541a1b0cdef058e3602054c0a901c24c6cac580e1026a0eb460a83b101520d84163837d24a20de21bec3b12b16038409a8ed31f5609047e94379a75a492a1b0c0e1026a0ec4b1840a9ab16038409a80a91dee0eb41d88c15055e58c2182d04b04823baa054c3ad074a0d841bc80e104620e941be830506c208ac11680a90ada15f450143058a161424182958b01c204d448b8d6886ff365c6cc854286fb03841d883a506c208c41bc8da716ae3694516437981c2506c1d886950e3e512a1b7c5430a06354cb39436d966a187c5934361875a0cee1d88c0e864f402481f82b320310c2e7868f17055e3b7a16fc30b05be126c1e4830b893212842568a8085bf0f242518d3885ab42ac89a82411e410b0e35b86bb071d009616182d5004a25244cb892512c20b7c2a58a411696227c42392810fce04640948bb913190b7e34f82de85870c9c185802505aa0cac463830d132e2494161889f2b1a25240ce81a31212300c1be899b0e460e34adb43278232009416a830d1292265c4928129131a1a9c5dc87e90f3a4a344b0430b804a0b54195892506160cec08c899702520c9c4c686190a2a1a9c92d86e912c10c9e08c89910252263428a8bb9064e17747d887fb13121264a1f433b823226444cb8985094204a44c68333a6521f8c5dc430b85aa00944c8832b132e24942c080130ae60c2c199833b0db21b5c1b086a7131a49bc27789850c6647e4985433b85aa00944cb832b06160ccc4c888c70b020674009819f0ae60cec82e898909321d8425f897f130a18cc20f861b07c24bbc4b6433b85aa0094195832686672644463854b033a067c2bd8573130217e425385d12a121d8430d8985064e4aac25a889f121257d44c4430b85aa00944c8832b118e265c49280130af615cc00d830b066626042fc809709da129c2e88107131a1a9c8c2433386560244193c875031a227c91c93188617053416a802513220cac4cb85850b0215cc36a86cb0dae1abc18580912ad649bc26489850c664c2a185c8c70026006c4c08097094e1744083918685bf1a9ca87898c85870b540128949132e24942c2819d0ae6068c9679319131a1abc1ad86a71e060cfc1b0872313364a0cb154025864e0b0c0128333031e0b7a161c02502320ccc161833f064e0c2c19d86e9125e04a4ac68954867756344a2430b8586009416a835902320ccc19f8327061616142b9836d02520cec357897112d6109c5e7897d251e259a1b6c1190dd224bc0c882810252075a1b0c19d0346568a012c2d5031e0d841858025116e1adc391958d2a6257c21b5ca8f20c1009601286b706161c8c2ae8585002615cc00d8139259e59943578151251e025c9978a1f0a522ae2012c36102be) (ReplayFast.packedGroup 6 0x572a1b4c33f08ca2c4c59c8af516622ab41b493b70fd21f0445a4465831e349468c8cbb1a3e1acc1c08133099e14549db87e10bba4a7c3f587fb0e12119499448838a8a155c09e925d064649c45a1807f278a138243bc877143e21fe593818f026e344243bc4bb085a155c14495ca89ff492c9288cc6825f13fc1f1812e90e704d46634235846a48523adc2351c9d13be11a84ee832708d40c940938eb6024a362c2350d890386070809290e308d4678486f846a34c2436c23523ad0ade11a82b690d708d4a694867846a5342151c235054519ce11a86728dcb1b940494865846a4e7a431c23513f11e9e11a87a690c308d4740485f846a2dda42ec23513b1216e11a8c7c8aeb08d42ba4853846a4762426c2352c011aa611a86a8909708d4931483f846a28f2418c235247d208611a8820905b08d4ad0480b846a59da259c4b30125202611a948c900708d499e44e389c6024a3f1c2352ae91f7e11a88088fb308d4a6a47d3846a360a3e7c23528351f0e11a8e068f7f08d4a0a47b5846a4f5a3cec23526351e5e11a919a8ea308d48fe4725846a47a2118c235046118f611a87c2837f08d40df463b846a18f2315c62b0125095e12b80928c7308d43cb425984b2024a12ac2550125094e1298092849b0934049425184a2024a127c24f012508a61148092837308d40dc41bb846a06ea145c23505150a3611a828c851f08d414742818502024a13dc27b012518be31780928c6308d431d45ef8c62024a115c23504550d6611a835884f309e40494383868e027a1bac4fb0f6909f609e8937064649c45a1827c852308d41484275ace6445cb144135826a009413a818d14de0dd41bec5550b5e20e49774375826a09d4691854b052a3474353837d24e20dd21bec11929fe338a1bac9571482338a09ac13529c204ec194827f82b205b401280a9000a155c0b7853f191611ca116c18d1b3504d6392827507560ca409b80e1026a02a40028557045a0ea4b00919b237e1f7c2f79632845b009409481272cee08b4118857f0ada117422d841507bd04d60128121024e0ca409b80e1026a2ea413f828f13ba11cc9da863906ea5234a0d837d1a524f0c16f829c86eb05e4a14818d070509d613a9319075609de13a82770f7e0c4c13a80d5004a047c08c8127024204a427d87331a3a29bc68b849b26521fec2ee8bb91a4509de97f872a84eb0c4c588872506262c440708135166a09d41a9854b026e27bc59b86e7065209dc3a88b2f169257345818957163a0dd4a6b47518dce038409a83530d4e24bcb158119107a49c494f89570ea24c3a13bcb35026e27bc0708135115e02a4592947106da18e48a9948f099a211c13b880126522cba189c79d0f9e2cd41899271052a04640948b2f29fe2c0a189c79d0f9e2b4459a895706ca1f4c0c889ef26de2aac0e18313052a0d3c93a87b90f3e5bc417047d395a20d9408c8129052a2cbc1a7830f17724b7c3f447cf87321adc2ad92ff263204e43878025052a1efc27d87cf18ce0a4a3e7c3990f7e049c012811f02421ccc92584fb0252255c1878139029e015c27080a705265b6c265932326820b7c86e8ded224a0a5c5168ced069e44423dfc02526324a0419592390f6b160c08b47af804a13823cec3990e551e6635c86de8ed341ac7479139227a316489f43bf877e3fb47fe82b31fdd06d68f881b48ecf078ca444765a99a06ca098c6110805005600a81308c1b00543064277802a09da3adc01526911d0e00a93ae8e670054a064117802a045a05cc01501711c2e00a8d8e8de300549d9465d802a19720c5c01503151b9600a89b28d730054960464d802a193231bc01523a118d600a90848beb0054b9645e9802a2f320a1c015028516be00a97288b0f00548f64585802a4e4a2c1c0152abd15fe00a96368af30054b554571802a54f22a6c0151abd151600a93788a630054983451b802a54ea283c0152cb513ee00a936889f3005498b44ed802a2cf2270c0152529134e00a882c893b005441f447d802a4ae2239c0152379100e00a85868053005401443a981c204d41d889c12c6208ec9f4419382da55d43a14185875242ec78382431ffd04fe2ee813e826f0ca400a813701c204d40c98129024e00949b4840326ca46f49da81730a8a0a2431c8283285a0374116856d0afa1abc6df818516ca2a7c5a995e90529100e9b280150326009494a816b024e04a409080e1051202a4002847d086248cc62081072c6d064e00a934302b201fc144816d0152009459f413781c204d40ed8289026e064c194925d26ca2ef40ac81d108e6380c269840301c204d47018243046e13b424e92af0c1638a40f48ef88807038409a819306524d940ac925d03b607445de8473026e380c2698289080608f4270860b267a4abc36f44ef8ae65792270ce511fae078c7f744d389a609142708e8b03ba39b2270c1e903be419a269c4e109a6078c236901a89a7134c7f244e19cba134e124840288e71f7c53644039c4a3b540f18eda870f0384a684193826e3ed40758289026e041c0808387080611cc0c98c9103b6038469894a709c2134c2768edb03ca3b52276c1eb03c23bba270c4e103d63eea270cfdb03ca4052269c0e1026a08f412184d31fc23d447eb8c870c1657cc7ef44d381c207944048fee83270eac0c9447388060a24070870a8327)) (q (ReplayFast.packedGroup 6 0x12438c0fd016d209e6ca8dd7055e37aa3d8c9fd1b691e866ea8de9055e364a153c2a71c025cba39bc32b0dbd1b0e81b86c322e91c6e5bc8b8129fe2dfa37dced905663baa257c3f90072163c22084ae88fb11f439046ef806e02ca361d083151e3cda1b5c2af0592441215dc2bb1da63f3c5478fa685770aec789836b220d1b0624d84a30322342a13fc27f12591ab6050833f25151a968d88e0a8d43524c77042eb85d648ba334c0a11bc2369415e8e1e8caf049c27088370be9158e01b856288eb156423a4563813a09943a7874b23ca11647708563044519366f18da7057a38821b0c3611b31192e0db95b88b0f02842c3818f17022dfc5f48b788b0f2ab45548be915450b9617290130b0e443231ac1b70722185e8bd9037057a43ea301d17b206e0b4c7e545e5a1ba406415e912a8bbf41047e682bb2205161e1698fb68a2f151428b962c8a8b128c2508a6e8a2f13acb0c92e71a1d13ae275944514dd13c627884ad09522c72278c9e7094e27ba276c4eb031e12b424c89ea89d712b424c8a6a892758140c784eb163a124c59544eb894e126458c44dfaa36075c0c68b0e89b7429489782411e35134e0c889e289770c341d0446f853e46cc91386dd0dbe15bc52943e38122042219ec5ad264659cc4eb427f872609ce39181ffacca1adc2ad80250bca04f419192d9198e134c32585790c2e52ea099c54f24e502860ff80250b0e13c40bc8273014231ec1bd813318ea1554b5381292a1e1514add9437045e49c49b786ab09d6326490386d50dae54bc5b3413384e607fc2c384f1014231ec13f8c71067a0a5428a84cf0dd605740bc96a7025e4ce4639412f8a8e14542678c7b02f212ec60283930772314435993a50d6604cc427812f10a10ee6191927124ba545c090846e867b1454a0887f9253e4e5c602427f83fe09cc63c827309e205e41ac96a70a2e13c40bc82730b0e151c0ff80a118f65a9c2ab8515099e0dec375865f067a0ee439583c104fa137c6288119026649e43599383261a215447783e30a7e119c24586c118e5028613984f102f2161c0ff833f04fe1c8c14a8c790a96177c63a84cf0a2a215c63885572d4e0cf41dc83c109be02849e843b983fe0cfc28a885718e2155c26786e90a964ac4639849926521fe43fd9385252210949b586fa867b1ba42a581ff067e1f842ee87e5270a1fec421842521261bec63786192465028635086a503fe0cfc28a885718e2155c26786e90a96248c0ae80250232136c938822f261a4dbc62886d902c2058c5b3837309da39bc9b18c6f21261fe43fe87630f5a4e143e895c9067a180c05083b88bbf152c0ff8025067e543c34f93fb108e200484995bb18dd09fe13f84f104e605e41e896a684ff1adc13984f102f2161c0ff8025067e0a54b53827d071a31e438f871b0a5a150437795312dde50dc0908c750f42145432b88570bd2518c9ba8c7084e709fc13984f10b0e038443887290cd208641bb83a5218509fe13984f10b0e09fc31a83a50bbe0c3454445df85120a142ef463586ee2d822efc72902f206343498a2313860ddc9fb427f84e61ca40708285075a177a139c137052a13c42c3827f01c205740c682731486288cb0f854b0f6109fe1d88137052a03842788329000a09fc09493fd031a08b41d293e1148509fea70813b04fd177e60888310dc5161e0ff8c6109e2154609b818d146907fe06a81fe8a2355340eb41ff831e07fa161c51105864672278c0d503fd0f461ac828083ff0f441ac8ae715b21ba40ff813d0a96009419f84f113be15e457185150b0e0a5442b8adf0aa21fec3fe92910fa24fec37d869f0c320c8c92e8fb10d1e2d0c0348ae10b9a306c56e458789e20a044ef44f187a2064456d44d38d86156c09e80252cca0c8c31a872326e6192c66392a30c2e05549b643d195ce07fc56c80e12cfe04dc57189df0a2a234c4e1829483ff0cfc278813715ce277c2a58ad909a62ba40ff83d12a1e573434f8add27f614649de43d189a62ba41e884f115ce04dc4ef8ad915c614544698295004a1614a7a44d395b20f445738ad70d662db4995884f10aa4a4440093db09a62b7a278c35907a32b5c19f80e115b62b9c56c8d610a961ba41e88adf0aae13c457485510ff6201494887c127f61bec34f86190d6e5464aec8ae10a2e543c571833f116a2a7c19586df1592173439b455181c200942a88ae30a8a5a9a2a8c0e115b6155c994848b2a3209649818ae10932145e140829489a7155c374854b067e177494893fb0df61a7c30c950f09a62b8a278c5570a960cfca869297109e215434f85dd25222004a87964915c61864269c5152652122c5e982252c1a05ba1e8c0e115b62b9c56b843b07a207fc3fc8cb915d107fe56f8549004a0cfc0ff8ae715b20f443fd929127f64f9434f82950d6e1c8c36d85870dba193c2ef43d195ce00946a88add09a656ec1408ae307a20a52269c0e12d4d07fe0ff8358874713c4470882683ff2b6457386e901522b7c19f86b729e21a7c2a888470fce0e8c571851703fe2b721d1c6b70e4e009435686ab0c9a134c1d1937090ff162c2db81e70bad21de372845c8fd7584422e41438286060a3f4c67f0d061b8a384c58f07fa28fa232cd190d4e34521b4c87f06d21304012888286d321fc43b85570982009409b8545050e0da408c816f0a7e) (q (ReplayFast.packedGroup 6 0x119e11f823d1e890eae6f98df50cc237c21cbc3972875066e8fa819b047a0eaa208cfef1df2090c84f43bb8f0603721dccdfd1ae2090c6ce43b59d863afc11b8ec6875708dc772439788da3c74121901a86ef3be411b8eda843308c4405922b0455066e0cd8f00835321a4494412f96d606e40088e6a8183028409780c10d06027a097c1a901c204bc06a82190696521a10cc12f01aa538a060c0c10352038405080dd050a219a060c1a9065203040d480e1050a1f4c09780a1076a1a0c345829d042a03dc07e837723d503060d480e1050a1f4c29e80d5043204bc1d5878310121f3c3ef880b072e0eec38c88690a1a0304062843315c10dde3c98ebe84e71f8c0b64219938606a609780eb0b2504be0d4841118c214f406a8adb06ee04bc63d872304e65994628838d16ce070c704412f882206a410c8c750a2a04ba10cc2190142009400a412f882206a463080d50e020e4c56d8219099e151c09783b918e631441b986b325b6551423388548d27123498244118512086610c80d513bd086652181a9146e104452287270a7a03840508a3506960ddc10c914521761e9c1dd44118a9614f40bc81a9146e038405086e70e1228cc4fa884f25221ca4142832925e21a4c20881c327923fac12286f5211e1a7c3f447098352270c51b46fb83da3692379cc97068a31920d4c3990352164a378c0d515cd164e06a96a683530a1c0c786f101aa164c5748a9f0502028401281a915ae04f4191925d168602245738add0aae27b456f46f181aa174e0c78ad88b2703542c9434386a20d0c6354593aa32063c06a855b0a7a028457382730e46599456b8dcd153e070c2c9453d8a7a0354602818f159114f629e80d5159114f60c68137144512069d1853d0e46193c8d48481243a174a2c9c59320f1158e11c856286cf0d9c8d746ef847234aa351c0250f3108be012822e83530d740d4469789564c22313c203070d1896019870887530ea406e460f81224d8a01fc03f2ba504c60d081308bc3200c12c45db909609622eac2ef27750226044807f05d311cc0b941a383461a5c20141178b0613ec9408139233a1d0c1748116842b202407041cd839a1eda106c2150419174e38586f0800f03ec003459386a20a02221c5ab0b4a1a3221bc4370805004e007801300221e42214c1e11cd10f9e34180dc877f03ac47f80c31ae5019e033802886d718bc112433b9d3a3af43798eba862746d46bf93c2860b084c0808292857f4954b28425b801e003407141318b7604c2091c6fb016e0acc091830d077e220c18240b784b6254c1ac80b684b7254c186833a816f0c3412d81232022254c12c900d061a0f9c1df80b720160afc80786610b6a0c4c4398259201a17fc0cc859301c2175440887f323561a8c80987ef0592264a189c95304b24034808830d112a0a0413d8313064e1a2c60743138b6a198404e859308865b0c40c881d08b2204c7df85db0ba63f6472983f72ded0afe18682bf0cf6303a181c74d14bd0afe091830d016e404c07084290e221b7a05bc95304b20f9c18683bf024640348088895057e0c4c181865f0c1e1784807836b016d178632f809d0bfe178480987870f161cd43e4873b0c4e401c2d1841316823f6413187671ca6084c0a48a52816f027405b9007007247ba05bc5a3082647fc13c82130996394c23c802d1ea603b405b460f8606197c186812312a60964806831307ce0efc04e8895064e198c80780fd06d602dc01680391ca6401c10985a31f8d0dae2dd83030cbe0c34091895304b240341f383bf0bfe40440708895057e00943a787530f921cec31390070b4610a40b4816b0d3a183c2014303861a048c4a98259201a0c4c1f383bf013a17fc8088593112a0afc1b585e1201e19e4312881f23e60c0c18782c9198e255a181c67901c2343c2dd867904b202ec0b48303005a40b46278e528627225421d844506250dae8088593112a1e1c3c587c90e761894313836a8bc348947df8f5324a63f621f3c24f12a50dae21d83138886401cb7183268593063c189412392a60b24157888502460dac127909a86d70c3412d895304b2462c07082af05920f9c74285e10dde04041b546ef8cbe165c7b986ef020e44044b4866303ba442c448905e8ddf027401b80e101661d3c8f286ef1dc1178615782c901d60dac0778f7286d7197c1b585e10ddf076c149436b8cbe0abc1648293042607ec444836b20be442c333825f220244344b290f887cf03e404e8259231607a443c877523e61bba091c30d04b600dc4a9888504b2462c15782c9112a0afc12783bf013a221c7b9812307ce3a140f4949310f10f9e15782c907ce084c0fd836b151e417a1f3c05702020abc16494a902920fdc7cf905f03ba2e0c50285f106d5048e15782c9004a03ac07e80f922023a1402b84e1024605241f3910b11123e7ca548fb90fed22260ed81fb0bc2098c82f47f787ee0dac5c1905e824703ac2ff813901fa03e48808e850246076c0ee8f9f20bd048e020969f28c243f421d87f7082a048c39984c6910f09648c580ef013a00dc2cb888705021a84439c315062221cc4ab488781c2221c0f5831506220dac5378a490d0e331a443c09d006e165c3504885855e0b24186825b048e220c88446fb8df60b241578dde8df7368c1598d8a84b7096c37d4883945609641ac8a2b0fd2) (ReplayFast.packedGroup 6 0xfd2382d0d31d7246448468e0f209109d629b82748dd7009c0c7821c8d634774b6445db86b659c4609406380ca018caa5958e884f176c85642bd857a395473082b91ca50af615e8e85059e39f215ec2b5057a3a6a208c427082117fe3678bbc8ad315a4270458f831a2be22b4c13b0106319a292c59d00a61d9228ec4dd146d14462ab86192c6513765248a5914e205c41df854b09ba59944ff8311052e0d249fd8a41107a27943cf931906b64f6451444dd949229645388349077e152c53793fb1482211c4f288010272424c5338363adb60a4a0b8c4dd06c605c226ec02709ba4e440eb44dd8a2214720b8ca7314921acc01380d5263252c41ad81d70a8e145453883bf0dce4c3c477884f0bba4a445dc84dd0dea046421f81708a3b292453989e5146e29c46c48a588a2329c409e8323146e054c08c94ff14b113f6b4082e886c7296497f8a73146e1bac538834906c505c60b88a6889ef1c8c38f44db8d161a0c14e4243a082090c7a144bb869a0dc2214c19102b9109e213907b03be3a8a213c1ed085110960f681e11cd910468188fdd03ce395a1e3d0250d1640ba1dfc33514e106e60dc80dc876f3bc479681f31e550dee1df837b0492091476f437b921640821bbc23128550b561bb943c856341247f581e71cc50a6e2549634804f009c5394299962a04cc587421d804e27ca10dc0250d721b6a0dfcfe52086079c72e412f9fea090477140af982a136c057812f1ce62a4c0df8ef9047e3c520dfc2410492427a097c0af037e3054097821b048241440f881b90ad647843de8f6884373bbc0cbc1f10372318c5b5412f815e06fc01983b70b1630540cb85b700a631640978c5305ae087477c823f0bfe086c78a80a10c760a64784421d815e06fc02981e707fa00cc1208da901621f349168749214601dc16a80eb042a20b20dfcc15037e090412490a10f4a427a0dfcc151e323be43d2823f0f2104be3c087f10ef61f1c1fe939b0c3e21fa057cc15214e3c740cc823d013a44540508a930f4a39cc89383fd005a0edc2c7812f226630443da81db03e23ef48338053037e1dec05787c702360f1a0dfc0530b6e066462987f505ae08740df90df05330a6414d8568825f08f488a87a5224e163c050869f06f621340dc8b6b1f7a0ac42b5800d17ee04bc3e282d723e2314c0ea906686f70ff40ed81f120ce16dc2ec80b187fa204440a87c70e8e4e6c058838886e30d4cb174309840610420bec21327a5032661f82090dc1030e061834f019104ce353813282bb1b9c0ae817d06120d8e1b180d486130d3c06a417d82ba1b9c1cc96a7069e0d8a0aec18f0a960e640ae89e12a1a213c94896a7066a4a920aec0272962075c28a931906b604e42ae854b0dce03541a78335084e2a5cb1592870a52155c42386b1149a200428994132aee559c1f48a4e80fb14ec41b8472804f028419f830906e21bac013837b02ba01f452a854b0a2220f44238763253e2004995870709fa13cc27b863f02fa50fc3f680bf08d2122c2128485149d009e184802713c212ec31681d68977009c1848a5506e2152c28889e126320d6c37588490f82028409c833f125e0464944815309762922013c37101420cfc96d807d109e1474948802713e21446050833f0a224fea013c3710a4a028401383588a4b0c2438080e1257d0dc61b8852513c50dc61848a4707020dc2292d31906b60dc65318309148e028419f930f109e4a44b1583358d3e1a9c19a43098612028419f8a630dce0d8a184c3090dd6028419f8363864649c45a4837086131edc0c789f10f6e0d8c375862d03ae0c24012835904b20c8c92e811f0ac24a0402b80bf145e2a340b584e10a4a191c0538a852caa1c123dbc30914e11e9e1948129285e583c97e8bd7008a4e849ac4511863214422b0c14526ae49c49c484e088ab134429b852908ba148422a85030d16158222ac4551ada35c421f8d6e8f4b1f2c12a40ad815a00a2208c2070dc10dde1bb823d08211e6611b8d5c8bb71e947f982430f310eb61d687df01c10eb607082150f4e028405483ad050a19fc3ad87bf0f6e176c88b964d0c12181c2aa8a390dc214245168b568f6f1e9c054867f075a085437147a781c21e9c2d58727050a384a3d3c0e1042a06123d2d0ad047a1e62318c5810c611e668568efd046e3b7a394cda51b4e150a1d9ca2b01810ebe3d283af047a08dc77443b1a906298a10ac13704290e1e7b88f6f0cca3db210ac387042a0384394828f07660ec4277816d276a058c3a94793908e2004a1f475393ba13821bbc3771e290eeeb6c84e0870f085407087291c2508560708729070e0ec406e8231042a0eec3b388091a510efe8198f35048644fa061c3bf018627c21ddc0e107620e1c06e86110775085607083b1070e03741188729053a08543e1876708124d1416f4215870e0ec439480e1053a03743b382150ea51e4688a82411e291e2e1fe939b00663002087c4d7021e48221c3c0e1076205b43da8387040a081c1d98bbd0e6d079688e917103ca41f23b3d3b502c608aa3a9c48b05be46d4204474d894e126463f473b8c164992393ca7503751c2e43792b68e1344540f29072870f0ec41c340678a0a140426b80668a1b456c74b81ef2229133e79f823d219511b60b693b5008211ca1dad23507690ba62ab82e888cf119c780824921a1)))) (q (q (ReplayFast.packedGroup 6 0x24482e806f0bba1f943fd884326524fecb13406fa76e4f4408c83c12b3d002e2a780a10d4e096419f806d0ff64a449fd800b15f101b628a90932652504467f8fb10925002e2a786a701d61be437b93fb0a3e186c66d896312be2de466e84a7212617447d887f90ff61ff47a38cdf0fae17743e8800318364bdc9db874f00de01b4063811b0015004e012802706fa045c09580b7067e2c3c670854b0dd2004c68190930ff21fec3d692910df21a7c33c8cb72c161ab2009c12b004a009c1be8ce10dd2152c08b8b0f06b2096405b80a1067e024482e925d1a2a32dcb05849914821ab434f87ad0bd620f45bf8013262904ce0a593f323824962046c47324fd009e0958025016e028419f854b011a04cc98c862d06b641540bc8723004e0b8414c85612b5a0a6c3c986f885334c641ad862d0a960a6418f8d0924f632ca18fc4a9288222b43fd85dd25224edcb158119265a344a14cd0550a960a62170d0550a961a7c35386790533348465b8d030dce1acc5794179811a04cc316905502f204ac2a580b701420cfc39581352c5a1adc97f8337287e13746708d030ff61ff43748857063a4a443e885210df21444996869f0782046439b86970e3504ce09580a102661a7c35385fe826704ac2a5808d02661c8c09a962d05320c7c17087fa863f424c0c68a6685c304cc391812b011a04d4b1682990a960cfc94893fb08010a662a5833f16120cdc8498b0f0ff6543c948869f27f62be2099c08d0256152c19f80270266543c34f82e116122c542548fe7288104ce013818d01420cfc5848299095246e4a20408d825602dc050833f063e04cc21589e515da04f433c83230d76497404680952ae6119439583bb02521554a1795cd06f2302458584a306c11196046812b0ab61c8c13b84ad066e2c3c09485552b9a0de2215c1330256028498c862d08561c8c97f8713196e329c28b8be8885702dc09c96db0c5a4c641e2c38f0cf20c8c93892512db2513c183436986b209640af855d0aae12f4ae590b70a6e0b0c9c64133863e04ac2a580b701420cfc16b84dd06d21cac1e29319027218b41ad96db0856128c24d84df0dce4c3c42792910df204cc23284950a41137e6898d1b092b0d64259442ba6320d6c050842b0ff24a7c9878d2117d2339a215c54b2652157c6908b7f09ea4c3c18888510f4620cc61643c58a96028419f8b150776543c34f9273107a4a7c96d8af887772c3c14c86a7108e20043f3932927a2126c1e084e716190da6050831f0e4604ac13b82d709ba12b419b83bb06b209641b48b0f28ee543c094942f0daa5a3c3d28fa087775734587836982720d8a19bc0a1067e1a9c5f493290ff6177494893b70dee046430d8af9265a337218fc0a1063e0b5c34e431f82f2009405b831f031a5aa40b88a490aae57342ad87230d6e04f433c832324ba49c443e833d077617849bf431f81421a740bc812b004a02dc19f86790d3e0b8439181350a8a186c37b884710024ca402d84de85c30634013412b82561bf41708d25063e04ac58980a1067e4dbc9388b81078a32ea170c0b70e4604d41b482e10932129c68c905d1a0d0b8618f836924e232ec050936f17020c44012837d1a3e04ac589833f26521fe43b1879f0f5a33941b982972b920cdc170826118610da609586fc863f04ac58980b7063e1c8c09a86fd0252347c28a811906d23444a088bcf0ff2341c3eb905d1a3256a461843698ab60da4048905d0c1e12fc5f88d190a1e14042118109065612647cf877d0ec22e021b4c1291a3e151c0938d0726ea424c68c87f90fae1254618431f82562c4c05b80a1067e1cac69286fd063e32ec1b485eb17020f1618883c519c90da60948d1f0d3e0da421d88ad23824e74683431f8252347c37e813d0cf20c8c34f8b4306d222b4683412b804a045c3168a711a3e04ac93892ff063e3492095d319197604ac1c7431f823e02fc0128121024e1ccc618892b1a3104ae3168d1f26320d6c0128117027202dc05087230d6e1c4c6188ce50a2e0a5c99487f90ff61e7c2ee812b0dbe10ac0a9412b861a0cac17081c31701016e09e84d102521554a178b490af226bc095831f02a2016c890469d831a1372009c0910c1e4a6c25f921b0026480c3b0467986461a3a2ffd50f09bd17b613082ca8bd7023c2ff87368bcb092c3c783a08b5f083c145446f81c22d6413d8c2e886f507487d440b8ab61574a4a8391104d102605b82a50d361a6433c8718864f06dc1c887b08567049c9a142958aaa16bc41c960e816f1c1c12a846f01421b4c36c889502d605a410a86870e561a74366840b298a0a5412c80252a1e049c32b832716825b342f280b706ea0aca05bc0a120fe58cc05b8780864f178c2b88436852b1c1c12c821508de009405085a50b42168c3b2816b0d0e1b64a62840b0d9a17ac32b937f0bda41fc14a80b7881202dc15783268bdb11bc10a85a50b421d9436c85ed298a009405084fb11861794159c38d1826436c05b82af056640d23c0d63305291d962d085a508de028436c88948e0f08541ac446f842a1c1c2ad86cd0db21c8c3b281112496497409e821308dd1d9636c8153027a044a38fc5570fd505be239816e8e0f1a1c39545d58baa4b922f2c13d18b50a5605084cd0812179211dc0c1052904be6e1823b048e04ba11dcee31e7e08ec77f43f5a49a) (ReplayFast.packedGroup 6 0x23c1599573004a045c09b800b0142029c0db8391086d029e00c8025022e04dc005827f04f90066002800b01560064079812702d605a409081292cea02a42ae9319023e04e447182c306de0e3c05380b88153023c00c8005015603cc094967502d205ac09380a91822002cac4802501421bac13f83931826102c0e987a10616150c07780fd0b0e3d5cb3580a70be903ce04780190152001460880ab01424a0413f83268033001404780e11042002c0508b57074a4c640708005011e002c05487a710fa1e0c41089c30156049c00c80f31a1a47dc77b8c15217e4f3c16c822d15ed03ce2d086c90cfe17ccb39895b106d00660708005011e002c3d3887d0f06208400c83ad075102ae0549373004a1612054c08f00220a3c070401982ae142c0e58bbd02b200942ab960f0cae59d4218857e8023023c1494005811e002c050801101c253c419483c90dba1b8c28186b50d5202a444a8019000a05ac0b4837701550066012800b00220ca436e86e30bce1ae405080e1011e1aa405488950d6a140c1e494f1003102ae0918c148153002c00883290dba1ad490b8cc72332054a00cc16b02d20ddc09191dd182900460058cc706b202ac079812f054a4c0414f8113249215bc2bb857d0d6a0064008821b02f25a840be8b2301521574106417d850217ca0bcc08f0ab6102428994470bf104be05580a101e6002c17240f38156002c05084ff181e002c0558cc7025e1b6c35b92bf01e504be368814b001613fc0558cc7014219a432685bf0296002c05084ff0156193466386690a2605f4093812102d205ac012812f023e4afc399847b02f20fd2097c00b025e02820bec00b09fe02ac66380250142045c097c38d1826185a079c00b0db61adc05440ab86b20952054c00b198e0e440db80a10c6a13fc301408f8016023c19596fb18bd023e195812902d205ac00580ab042605f428185090d6e087404795930a85023e094812701560254005832b04261b8c5e8816b004a1d4c0b4817d043a47dc9bf856d0d6e4b640a48a93011e277421a80a7098e060c2e1868d01523aa411740ab804a0cac3a9800b18ce2ef46cf92171426379c370830903fa049c09483df11c62ef404c89dd02d6076c012800b014221f435785e10d2a4dfc2bf80a9015610d405391a50926131438c8109025e3a2437580f3139108be005832b2602023c109809502fa1b8c28486b717a208742b691f72b024dfc1b7822f050a02a2117c00b014206dc375830b01de59ac7c2421d801634320bcc571242504ce6718d23069208ea095c37118c20d2c63c4023804604ac750411580460454095d16b07fa45ba011c0231d3e0ffc8b6402387f6008a08dc74d0475002e10a800a818f156423b40b78466196c3cd406f8a4e14a4548406da97e297a013ce77048238c2009c11929fd002e005818f016e004c26c802700da1cac13b811b00de151ca8f936f24e22ab406393292126126458f905d1659031e0c78af5067e031a037c11b031e0284353806f025605e4423813282f320043f3932927a213b427883c1107504ce0c780a10632134a095c0a10d4e063c19f812b0ff64a4418c926b15f904ae28a819128225aa2037c0a10d4e04ac09980911cde01bc21085dd09161fec99441338a2a153c05086a709b204cc3fd85dd25224f4418c93608267424ca088b168257155c986853f06b2096422d871f09160f0441a93288237046408d80a1031e14545dc94ff032217743f287fb10864ca4a0895d10932096457f89e31f622bf208dc18f067e046c58f812b064604cca8e412b831e0cfc57a819113e241740998b2d065612645569329018f20143e080c68237151c35b90930ff620142ee87c1276e1a7c33c873715ea2ab4063c367116901b6391818f0026136401383590502064410e4027816e4c6409c80270e46031c03696db0789031e391931924e20e3a036c025022e047c1ac806d04f65ab492e4027804a045c08f81392632057c2ae80b701421cac13b86b725fe1c3c389835904b2009c063824f04aa0a4c19587372dfa1d4c153816b067246ec9bf80a705be150c1bf83ab055e3762063c139099613349ab938909c24cb2013c139004a045c1b14013804a009c0c7801304ee1cac01280b7018e046c1be854b025605e434f86d502662c6ca2087fb25224acc580413381224ddc5a194bd0c1e04ca0bcc0b7031e00941be812b0cf22bc41178179287d08be0c780a1100a1f041174179831e02840bc822fadba0d74580417989e613d40c780a10f721e7c8d38b008257129c24c8b1b20ba2ca208dc0132a361cac2ad802509a2543c094855525de0ab441c816e818f063c598950f0252155436a822f2a3d009e08b862d1315004e39180b707a2004c013806c811b0cac145406da6321c8c1c740278c5a047c09c815f0aba19e419186bb24ba49c4b3a833d06b205ac12c847b08aa144a009c3d10e46009c1918012804f0094050951b2a1e04a42aa942f0daa5a3c19384e90096468c04640139692546a005c02706b20a041ac8259004a009c1be8117025602dc050872b026a004c353854f00161b549b282b308e6031c036809120ba4ddc5a184e3026501b60368cdb0ff622b42ee8cdd26264eda063cbe929fe122c08c854d26ee5822005c12b026a004c1ac8027016e17ac2a780a10d4e009408b833f0016)) (q (ReplayFast.packedGroup 6 0x8fe002916101e63a5c79580071efa01640f8845f216a459410a828d00d908b600281ef1f8a011c02c82a9022641cc0f89202822700140798e97024a3cac0038f7d045a093408990b4845b00140f787971f8903ce00280f3045a04940839153040a016424c8b5c81e7001407580071efa3cac04d8125020e454c0799073037245841308449216908b600280071efa03cc8398055024a3cac04d80eb019e1d643ab873518aa07242b285b722b616943ec8b99044642d20dcc05504de479a079c005020e454c1028f2b000e3df4075845f0372224485a915b22c2552407984690e4a12bc8a5420b84d2452a0f7c0052a7d0496002816d000a049474b8c3f000a07bc10590b5024a3a5c0839153000e3df48ad80f322c222440a7870883df00140928e97020e454c0ed8f2b000e07bc7be420b800a049474b810722a6076c79580071efa09340f7c7d90e4a456c643914a824b0014092915b03b606e483981e3222a00142d2820a837300146fe8dff0b810496002806903b617340f3850d20e600146ff8dfd152101d636c9164800f00148b28005024a01d48148f2b020a454c0808e9700b206e410a915b051a0ffc0f6911f000e1dd20dcc005024a01d481481011d2e3cac016810522a65b3c839805303be001436c86d3222a458c15094cb17f90496092880904f101d600281251e5604148a981011d2e117c12690730ea2014c2b6823f000a00b407583fb00ea1d043e3894122b6081c3934125800a3cac85a809d01ba04148a981011d2e01646fe8dff024a0fdc1fd83ff2296456c02585b103ee081c7d781bb049e41cc8b089730db244da092c0051e5642d404e80dd02023a5c016810522a603ac6fe8dff037204948a58423088207dc8398053242201d2092c005020a06e406e819d009616c45d4816d12f6116c5ea8125040e480a0dcc00501ba03ac0dc914b1a4e1ce20dcc0051e5642d404e80dd22a611045c5946722b605b42cc82072bf2458a02cc005050e096402c828103aa15ac0f78575037107be0028259050e0164a429161045a096c50d915b2296454c32f80eb1efa11a42578f2a80b3001413a800500b23a5c116914b22a60fec12c805f1efa0194143865f01d60a24140824f0d0e19ec8ad842322c2205c23484af170a30d468081ed03de09c42f242698e722f543819506845b001412d822d04d1096e0028274845b001412c8287045a3df414087250aea0372116c00500b23a5c8a983ff1e5600b412c82870cbe03ac02882810e4a40a406e81ed0b2221b403b91610e9216d462b4059800a09640cf8287045a197c0758059050204044488a1b020e07547958f7d22c2456c8a9856b08d220fc06e863d095e452c28383e084b30014116907304b63a5c12c914b2866456c14382810202041c3928f7d22a640a406e81e10462093c33d9161090a11a41378b5a84b30014839825b1d2e09648ad8101020e3cac7be8c8722a5096e002825b03ce09a612a915a84b70014143825b04d209648ad83ff22a609d6345916484b70014019803104b509a60028053050e197c07580770e921fc412c915b0c4a071412dd14b0efa40a212cc00504ab1a1c8b2424f800a4592120d15b0c4a08fe3e5914a846f00141fb83fd07ba452a116c005045a0a0406e8231266d08be0028934845b1b14140421dab66337210dc0052082456411b90ce841b00cc6669455054104960028507024a005caa341c1800a0ee412282491ab906de00283b2811b0ca404641878a5e14ec10c417d800a0e9a0bcc0050916136c1d3416b800a349a0b4c0050d0e0e9a0aac00502d904be80b906503c2446a091c3fd21a5044eb8b874b14bd03ce1349224817300dc35040a984f203845ac8187031e2a72053c7df084d02861cc8592811f031c0714011a39e133c124823f1dfd002e2b785770bf10016008800b0142595c09e832325b20014047802524ba0a54a17841702a90286002968f00230014008808f1821006677680f91cc50046002801906520c8c36b80a90022197c12c80a70d96023c012800b01e60e349e09683071e4114316811f10fa5a64050871923523a0c3769531018e4934357814f017213842c485ad098e02641fb8113024639c48468ef501f222ea091c1231c763d247838c6d1e99048e547870482273bb4731904d209240e407c8c2a814302a412c80050022006419483230dae197c079838f071a18b443e811f2d32023c00590452d064f0405386cb0142193c33e825b0226054415d85df00ae025c7768da5209a3ffc07e83f713ae027433b90388227001400c8329064602a4008865f01e60e3c38a838d0c5a21f408f969902be023c0059045278209640a7816b0172470421c950127521ca400488b11aea38742cb86ee81e7001436b83230652023c00580f32632304a079c6c30382382205cc16b02be047c05481390aba004412c80a7000a0064365832906d209d419c8513205a11ea008c0a700320ca400840a9811e0064194828b014f00940538743000a006436583230652023ca9880a900160284608864a8153002caf840a7800a006404780252bf2053c08b812906520d6412c832318260e3400286d7011e002c0538dcd0822161c8ba86c30cce45da053c00b0d49006600580a90d6e1b8401280050b4218dc00c8137022e029c1c640ab831e2a82054c019000a) (q (ReplayFast.packedGroup 6 0x37f4020825d0216044487482db0d22458c363808e816b00147da403b800a011c814863f000e454c05a8e9700ae06240f080a9029e083c0fb85af1f8a456caa4803b0b2216d496887770fe2175c1fb83f9012e01148a541e1800a076c81481f722b6078483992692d3203720fbc0050152001c12a82928373456c9299072831300140c4915b016a3a5c0239115029a030405483048313001402380b51d2e44540a691530cca08ea0a6c00500ae40a4a0b82c71f8a0104088825d01b902d60029153008e40a40348031016a0624929814d20e6445470189770b36458c0dc81ad282e0b1c9288fc483730014029902900624b343ba4189800a454c31f915b2a9216448d6414d800a02d4023902924a641cc0ef8005000e095446840b5800a454c023814d10120014814804724a641cc0ef8031216a01e613194890efe1d1c300805300f201cc24b84ab01690536002902922a618fc8ad95490b2216d40f683ff0bae20543a38bfa80b300141744047800a3df48148f2b01ba011c02c814d1d2e044c0028689000e0a44149965303b641cca3e83030ef5053602c8689000e084c054829280b30014003805903b6049605480f3a38e459202cc00500b2452c8ad85b520521644795800701e63a5c076805107fa5a34b4d87490fe202a42eb865f052103ce002915b0b6a40a4795803701e607ec0548591000e0a2c14992d10cbe373a079c0052052456c7958037000e41cca3e877b0ede4b44054882d049d02a6002811280b300148ad805901523ed474b40a9800a40a400381ed01521cfc3a091f10ede51f488f907303f2044c14540a9800a3cac81481ed1b810166002902922b616447958037222a07ac02c8e9701da01440798fc5024a01dc1fb80a90672458a092c005205244540f58f2b006e1d043b796bd1c364944a0b40f383d600dc16393e72d7902a6002915b222a07ac9f38bfc80cb0fdc19c4059800a44548148007008a1054aaa907321d60b1c70d83391f89011e00281a11efa3cac04d863f000e454c0788469008e3a5c02c915b2a9212bc8a5804500ca44540f581b920e607ec03ac313140101960028045000e37f46ff820f029a0c4c50081e1070a41ca02cc005008e3a5c7be8f2b22a603c404d820100ea41ca023c0051efa454c79580f10136011c8ad800522a637f46ff805903b6077c2e0907280b300147be8dfd1bfe06e47739072808f16442da866503da0ffc72f4007800a02a474b80071efa01948ad8f2b008e40a404d80eb117600140798059051a044e10a916481e7001400380a91d2e03cc032915b1e56011c814803701ba3df4075811320e607e488a8dc10e821d143b7876b2d7a505c3d99261227d044e002811322ca0a0c02c872a822700146fe827901523a5c02380dd1bfe03ac0038f7d1e56026c032915b024a44fc10c81090226093a092c05104d605ec64487f4822700140548e9701e601948ad80071efa3cac04d805901d61c4c8b0826f019a0b2c3bc846122960fdc22684c481530014079804701ba001c7be8f2b013603ac0839153015207ec13c907303720492054c005020e454c079804701ba001c7be8f2b01360164075811320e606e48b08189015249b20c4c00501d6001c7be8f2b013603cc0839153022641cc0dc916100b2062432c80a9a2ca001407980071efa016410a8713051a44fc13580a8831300142e28ba90905044e002810722a603cc03280071efa016444894a722c255242e48469090e2e32079c00500ca456c0239029000e3df402c81db03d607b40f091151d2e41cc0838891294e52948a9954922c2172417882f708d2121c89f818902f62caa032c005008e40a46fe8dff01e615ac0898e9703ee41cc0fe81d303aa019411681e905f24452116c00501e607dc83981fd000e011c06e82b70b123cac8148f7d013603ac05c41f7800a044c74b80f30b1215b47958047205203740ef81f70ede1e0ca2d41f7800a001c7be8f2b008e40a40898e9703be1d046e041bb87f61104b4b968c822700140239029000e3df4795809b01d6041c100915320e6044c8b0807580ea06e2089c005000e3df4100907300aa041c8a980f30b4647548a585891e56011c814803700b203ac1548461022609ac89f847122c9044e220809b1876033c3ac87c9234103ce002804701ba37f46ff8ee720e603cc0ed827904263a5c08981258f9e4582089c005000e3df435f8f2a81e700146ff8dfd1dce41cc023902901e601d60ee8075222903ce00280f31d2e041c8a98dff1bfa01647739073008e03740038f7d1e56026c07581b922c216ec8ff8d6b17525372079c005000e3df46ff8dfd1dce41cc02390291e56077c07986bf22c103ce0028047205237fc6fe80591dce41cc0ef8f2b000e3df48ff83f722ca5a3436986d90e82458c70d876f19e5033602a826f23c5011e0028dfd1bfe011c2d281f7022641ca023c005047e08b479580f31d2e00b40038f7d00a207bc7e28047024a03ac8ad80cd022641cc0f881bb04b2452c12d807707ee08dc3d5844d2bb1096e04d873084b300b404d83fd0e625a32066c005047e09640038f7d01e63a5c02881251e56026c02c80eb0b6219548a583fd2d1a1cfc3aa80cd22ca05ec389913e84b31184116823f800a45840798e971e56001c7be80eb047e41cc089826f0b6216948a582cb22b5) (ReplayFast.packedGroup 6 0x148ae428f800a3cb2144c00522cd0a160028f7e850700147ce427f800a40ba13ec005205509de0028ff084eb001476e4271800a408a136c0052041037600280dc84d3001472a4267800a3ea212dc0051e1509660028db884ab00146fd424f800a37e2120c005227508fe0028e04847b00147e44237800a43620b9c00502e508b60028e8e844f00148a84215800a3a52105c00522250826002906e8403001479341f7800a38b20fac005204907860028e92839b00147b041b9800a418a0d8c0051ccd06be0029110833300147bd4195800a3d520c4c0051d8d060600290b082db00147b54167800a414a0acc005216505360028efa8293001485d4145800a42e209bc005213d04960028e428227001478a4111800a443a086c0051e61042e0029158820700148af40fd800a41e2079c005223103be0028e9c81c300148b440b3800a451204fc215000a02cc07080ef0696027a077c0050166038407980fd01de2b6207ec0b301c201ac1a980d481e702cc00280e10aa203be1a9809e816703bc09b83b1000a03bc63580e11676415c08f8139195e217c0598b7b2956070c18883292a8502ce00280ef296233d42a38515167632bc0af8c4919fa1acc98c835b0272415c09b8a63064a5c3c14280b3289a33e2077c21501de1bc4002838301c103be09b8215031a599c00280e114860d1c52a829706e643b48a2863b054a4f8c42e82dd0aae1d6a066c0051506214a059c4ad1a6502a600294290fa60dea047d0c5219101ee21895a480eb10b4b1c4009800a00246b2823d0f3101b600293b480d7001404f404f804a011e00284fc808719ec900404183ce1e2a01ec6ed0d7900ee0028723013d001e0028fdb20ea41bc0038ef08073001474c8e931c5a001e2fe8c9e800700149c84001800a459410a8005000245848b28003000e493c89f4007800a00048b08007073a445433d82910526076c108820f03f2080c8ad8e9720e640a42db805300624b442c8876d1bca47c41b281c8800700148b28003000245840038dfd1bfe05c4389913f263227940bd8f7d02e21c4c98c851d027a1c4423f8512806b00dc9684003800a00d474b800500063df400091610072495c0b3820501b900e60028f2b01fa454a001c00501de3caa000c003000200ec00381f10071000e00290730002001c001803981520a2a001c005000200ec01e80391d2e000c8a98207233e090201ec00500723a5c00191968073000401d8007015208141454001800a000c8a98f2b01fa0014021803b000e37f46ff80391d2e000483981f500810006002803b00723a5c0008007049a081401e90b480730014034804720e6001401d824d007242d2023c00500863cac0018001007618fc003824d03e2494c8f090b513ee52ac2e48267228e44fc0a280470716191c5044047800a000c8a9919f22b6000401d863f000e37fc50084af263e082a021c0051e56000c8a98001007618fc0038f7d013611a407880cd20e6010c74b80511d62013a021c19d008607d403a4003815200ec001800501e60932001c005216a00140018007024900f613189f6807300140008973013a3caa001c0050076000c74b80010406081c0f8819520e6014c13181c90efe1d1c01a807300f6583c01983f70e5a452a01ac00501f23caa001c00500760814795800701520a2c0218dfd1bfe05b40018f7d0206103c0a4851322ca1a2c9a84003800a027401d922501de1e248f980028003001401d800703b600d47be803d01520a2c795824d013642d4912878923e600048a980ef000702cc0018039087651648a54001a44a1e248f9809b08d203c405980011d6100f6002803b007a011c027c24d2169011e002803b006a3df401e8e9700da3caa01ec00503b6001c145804f0e4e16942864035800a00ec01a8e97007a1694929907303c6011c88a404f800a189a023cc4502a900f600280351d2e00ec795802d03b6001c8ad850d03ce41cc22f91e10e5e0bac85a856b227e43a484c81990c020274aca8267144e089c4828fc500d604343c34035800a076c01d80071bfa37fc02080051e5600ec01e81db000e02a4145824d216a02748a9804300ae025c8398fbf0f1247cc01a870922b6105c8a58039088221c201ac005029e3f1401a840c807b0014795800503b600ec0038dfd1bfe02a4145824d216a027401e8041a3c20734a55403d800a00ec0ed800701520a2c12690b500ae010c04b8415229610648ad83f720e61c247df8209029e1e1c8b1803d1f8900ee01d804103b602a404740418076011c0278041000a044c00280f3800e20b48b2404f800a16e42da81b880830014795803b008e40a4003804f22b61a2492988d120e64454020877b0ede51a40d88e1b058e452c3ed8fc48083001488a804701ba02940208e9729020b5c16d90e9104a04440ac404f800a038402380dd014a010474b803b2052001c6fe8dff0b22447c3b6877723e21fc42ec83f707fa45948a59141089a013c0af920c809f001405280071f46573c027907328ea4c7413682d7071a44fa047c005000e03ca020c005008e02d488a814d0476001405480470cbe0104182915a8083001432f80a9000e459414880052052164402380b5222a0534054803b000e06bc3b691f10f2a0a4c0fd9073036a48f485a913f030201040f78fc4808300140528057000e))))) (q (q (q (ReplayFast.packedGroup 6 0x14d40b0816302764d9404492370a261b443074089813e00942c9855701120b4c02c813b18ce2d9c00a823b00264dd425385d118e60f9439e853c835b1db40d6423d8a4e05ca0ffc4230025025604a8012834f10b408bd37d002503660f08ea1065a0472009c1170016004c06c82e3163a069c4d38375057d069e08b82e301b24bfc58e40d985c608f457d80130c5a047c60f8ceb017e08bc28a8ce928221fe43eb9497034e03640ff423d851a004c11e82b8851b004c146823d057a0d740c8862d01aa075c18c8b4d2db90a3611e801305c60a3211ec2e300822c7c1718041047a004a15ec2e3057a004c577894d059a08bc1bf8cbf1982128499487fb252232a46ed8cc4859b0af416e8a4a822f0b340098a7f059a26b4171811716410af616682bd19de0b3415e8d35057a004c1a2809f0cbe1cac03542bd85c64bfc57d82e325fe004c15e83450dd20c8c5a4927116360b9c56e42bda5fe0af400942cd802606440c782cd05a10c06270815485c7063c00942dd8322004e16e800b013e004c65982e31a120c04533822f19fe287c0d388f518510c0604f80131966342435982e31a0e18b498c905506b623bc11786208027027c1718d0719b618b406a92710026340a171c09f1a0e0b744c08b09031a002c5338d09002a0b4c3738d0320aa31bc1718cff060232cc9388119125e0d4c14043018d4e152c4fa83810d66352442788ef087e4332171c55700da1304b0142dd813e341c04f82dd1612057c0b9809f05ba2c2468285550aae340c82a8cff28221fec94880d50632336a16ec09f1302063453382dd002a32cc68182e318de49c43fd81190bba2ee468342dd813e341c04f8301022e2c2416e8cda8603027c533962d031a2c2431680d51a062fa466d42e3813e341468193292c0a58b4b0482d326e90b7604f854b031a299c00a8d0318de1a9c52042d3824e0552168c025163e045c53e42cd804a063c214811704790afe0c88a7a857b063c58f42b9832229f2156c3452b7d08f611e828d8322279a11ec8a3047a005458d423d82aa2bec08c94ff15b907fe0c88a5a834f027c68081a7163226840c8811714ed069e04f818f1a01038622283fd06050326156844503ed031e11e82d301c1030e04682cf059a3f52046d04f04fe0b447d2403d8a6a05ca01dccd702a9002e39181ff013e1c8c01280c1018e00ec0058281007a304c06180e52dae3e1201ec7230d6e00942c286db007a000c43e80c1023e5a64b478347011a1c8c35b855b004a4d74741852d249a0e2c270408d8cea0372005c09f007600942ad87230d6e1614370832b1b9a1b6c060808d10420d341a983010016069c618403d813e1c8c35b80250b0a1b8419586db1b5e57e406482bf25ae00f2063c09f0d6e4e8c240864f0a7213dc1c69683018e047a0f2c09f0946508a0dec09f19c20d2468f412f813e0a32005c00b0083009408b400b813e002c628818f15ad002e0aa81270156002c0a7812f037a1df490295952ae615ac2b7919903a6027c609838d152a010415c822d05ba079c17240419cfe43bc8798f0d20b643d42228040825f0554005812f03ca1b64925832683cb04bc0aa800b0296053c09080ab05c61b3c18a8d4f076e0c9415e81e529d214045ed82b91fd2079c8234325a496055218ac14b243648bc0f2c32503c90b8e49f8326825f0554005814b029e02ac36a86cb0dae3804097921b06c2079618b8512825f0edca7482b080170554012812926ca011c20582e300165934abe875b0501002e0aa8129004a102c171887d26ca011c05580dd025e1b4c0058091077904be04f80dd015610344068c13071a04bc0f2831508d5002e43e85a10d5e002c206c7830501102e04f8155024e21340de915725e24964140872a8157027c5ba80ab013e2dd44628191022e27ea204d3eb06a9100604f94b487eb15cc318407580ea476cb12404180a601021f3c52d0a8205ca1eec09f29650f466b580dc879315b4a4d43c79e963e5c0768eba878b0acc1249180800b001461b431b800a0c6a053c005014d0eee002886682ef00140bb43b9800a3e021dac00507690ebe00283ae876f001443d42bd800a0af21d9c00509b50b5600282d48023001400843b1800a0eda1d6c005078d066e002819a8757001423643a9800a3a1a19dc005067506a600281a8830b00140c2437b800a0dea1cbc005072d0e9e0028e74874b00143b3439d800a4aa2044c005011109ce0028272873300141f34193800a064a1c8c0050ed10e3e00294ac87170014a9c429d800a0a7209fc005027d0b8e00282e2870b001454b4383800a43b200ac00500290b1600282c486ff0014306437d800a2ea21bcc0051b7d0dde0028e0286e7001472c4371800a35921b7c00524150da60028eae86cf00148704365800a2a921b1c0051f850d8600293b8862f001418b4359800a5c921a5c0052a910d1e00296a4867f00146ab4337800a3fe2194c0050a0d0c9e00292c4864b00146e9431f800a3bc2189c0051fb50c460028d90861700146b34303800a3ca217bc00520e10bae0028f2e85d3001483b42e5800a44f2170c00522850b7e0028f2285bb001483542d9800a3c92163c0051eed0aee0029138856700148a742ad800a3a42153c005215d0a96002914885430014836429f800a3de214dc00522990a660028e98852b) (ReplayFast.packedGroup 6 0x1f742cd81450da601aa1b8c27700f20c4a16ec2dd0623113c11f430b81f2016a12cc30b04b208e4188435d81ea03b410042dd8b5203fc11f845306ba1cec16e435d8a7214cc2a0886485bb03fc11f806b06ba133c16e435d879e058c0b084ef246e2edc09742dd8f960dc4904423faaae055207fc685032619fc2c686850cfe1a0c07f8103021a08fc08580ef07fe03ec009805b0e060a1c16e84208687107c00942f7854e0fec0c042e98b521cea16dc4bd002509fe38683e482b305641fe82a6800f1a2c003420d85b218941814007800e083207fc0ff0026040c07783ff021507ce08180ef03ce03f207fc3f7000a197c07f80eb05020a1c392810304fe03bc0f980fc815f037410180ae82930ba40a4820d86ce016a07fc05b01de03fc085414985d20834186865f09161a2c342867d020603bc07e8001051216dc2c582f704f6085c19a835518da203c0a491f129020b6c3ce8382866b0fdc1c781930e710bde2db80ef0cbe0a2c17b889d07590bde126814918420432174c20d05020a1c174868b0d0a130c0be80130e4a0e3a174c287050203ac106865f000a1c94003810301de03f4085827f07fe07ce2c88031147d001e1438281000a1c94075865f0cf61a0c06e83b306c60cfc0c380070ea205540b9856d009225ea003c001000e162c0f981a907fe0ec40168a3e85a303d407d818883e706c414c81e103e6049214bc19907fa0b1a106c67f00021a1c344810b01de03f4029829705020a1c086817d0e4a08341e242978d0e1a2408580ff00b508f629a823c846f1a041f241d78ca60f920e1c6b707c904d6164813483730db40c784de82e3064427a415d83620a841fe82f6800b108c0028012825704ac25d834282b7130c0094153804a11ca0a8c3fd0025024e210801280b7024c0a8815300b605740c789f280b7016c049815102a6152c1688171037227844ef89e3066a0a5c1ae929902b601b20dcc18f012505c604982d10016000c0eb8515031e05440a989ef13c6215c4f4416583de2ee2043c0870025028612b822480b7024c0c7805b012605940a9405b8126054c0a88859031e49c402d80a10232075ca7f89e282cb054421489f28127121c0a981b9012613a40e1409389e2121c0dc846d02e2054c2a586b702ca155c0a8847b099a04f411b92fb2c3212c41c684d50ca257a4049423789ce070e0aa812903ae2fa420641b9801605c20b2c4cd02e211fc0b2848b08ce1234240845482cb059424b92710925059608c840d02520efc41181d682a308dc16b84f102ca04e494080b502a1059608f80bf0c5a075c0b2815302320484093802501aa0b4439994ff177224bc5138a5d0fc2147c00587d728a229820b2c23702a610a40b2822f150d059631681d702720b5c06a834f061e0cd4456801314625b6c5048165038603f40dc86d505d108de0af8153046e4bfc0b8842914ca50dc0eb80d5184653fa11bc49302a6291c1a286e902be50dc0eb84290a2a295c11b8385149908dea1b81d70a2a124c0a9834510ae002c4ab415389d622045178153153211dc1178a8512b22a349ab811f01b60c020a9c4ff14aa11dca8f813914c6140c52182d1061e0a5c11b924b02a5140e05a84770016547c9a7847711c6547a27fd2ff09d7547c23b43e987d2004a168c2d106820d3c53142b98c3a0ae224bc2d709e10e162ab838488cf13ac23f84ad092d08760cf800d002e017c0c54027a25207748434011800a004423383f907fe009c755409f813e0872099c09f026504ae04f812a8977027c25d44fd813e1b0227bc09f0bb513d604f8648877f027c1df44f3813e163a0b8c09f02e113c604f851c860b027c18244ed813e1c6a275c09f0a890b0e04f82c289d3027c27544e7813e58b221ec09f0879007604f801c81a3027c06844e3813e488226fc09f2805137604f8c1289b7027c40d44d9813e3aa2269c09f2985133e04f94c0899b027c43a428b813e0a2a149c09f05250a4604f8290898f027c68944c5813e342a257c09f18e1126e04f8b0a892f027c6874495813e2612249c09f1491121e04f8a5888ff027c534447b813e279223bc09f14e111b604f8a6e88d7027c68a4469813e31ca232c09f19bd116e04f8b0c88ab027c5354449813e348221fc09f19c110e604f8cb6886f027c68c4435813e347a215c09f1a21109e04f8b66884b027c5bf4419813e2e0220bc09f18c1103e04f8cdc881b027c51b440b813e31d21f2c09f0e550ef604f8d248727027c1c943a3813e30c21cac09f18590e3604f8a288703027c588437f813e2bb21bac09f161d0d8604f8af886a3027c5674347813e2c4a192c09f16290c6604f8ada862b027c1ca42e7813e0e32171c09f19c90b361be845a848b155c122853f00d909160c9862f08b5064e0c9806d0a6a2f4c24587cb030e0b320c9c06d0c521a0c0c985350a7615042978861030906fe1b183b7037e091421241bf876e0d8c0df824912ba389216ec50f264d0b46ae18a42859b0c6c19b42bf8c8a0d5c1d18d4481130244009405980b2063c06a8088857b145499a42b986a20002044d70300d5016604f805901aa2b6a02cc09f0b26009400a82d318ea0164638808918e634f4009828d83de2f3a044c09f0b26009400a8c750a2a08ec02c8c7128221fe43eb95a90a79016604f859305a6009403680590a76)) (q (ReplayFast.packedGroup 6 0x3c115405383a60bc417d81b68047008c0ff403980720a04143800b072600cc05486750cfe1a14053844300a5015671882491d55014e392886b022a07fa019c033087a0342028c4230022004a01cc281050e05544268039023e0a0440480dc8073055411784fb0ae616041fa82810c6500ce9aa80a301a100be1be8456805b493428d4007805a01cc01c802f00a601540ca80ed04ee026c0288077006604bc0ed800703fa0c4c1308dc10e7e47c43aa91d328fa033c2d9827d08c2159a003c033025e00b40398039005e014c02a819501da09dc0038271033617b41fe8313002607e49f9815680e701cc03b405580ee0154039c033019a384a02ac039047200b4017805503da07a41b78079026d015603b803300aa10ec7094055807200bc029802d076a001c603805500e501e636c806a80e703b49088dc080a701dc8e58039006600bc003802d180e04bc14881db01d60414002833703fa01cc1d783710472051402982a705ee1492029c1ab0472051415382f700a61104a2b40398066001c01c818900f2494c058407980720624003803300f202c60028105052101e6017802d04ea0c7c0ef805300ee00e40c491cb029a001c0198c0700e60a3c2dc826303921dfc3a38841052101ce2cf8234807300e4017800705b200b413a80770066301c02d8079016203840ed80510b3a004c1fe83030b3e4d4c108831f022601cc39f874123e21dbca3e8bfd03660a3c17582af0c0a16ec0d1825a8163001c16c8077006600bc05883f707fa1c2c18140b180b601dc01980e1002501e6990805a80ef00cc0178007005a301c00080af0162001414e8ccd07f61f343a480c901960b440d4805100f201da065d253025e0a4418f81db01d6014c03b40c9800233343e6874907f6091c07d80c90352494c097831303b60e22064c59500f206ea058c007005a00040578033005e301c0588445052203ac08281a900a2026c064812e816300cc148802f005a09d4058806b0db20e5c0f48007180e03ac08281a900a201cc3a0876f17fa1b4c17540b1800e00b41b1802f000202bc1fe801327e600cc03580b1025e07e40ab407983b604ba019c02d006605e403c40af85b2091c1384079805a00cc0038169000900ce0038032805b001c03c802d00671a1433f8004805b01e40038291005a032c002402d8916069403c8619005a092c3c68829005e065c18f8053000e0b6401980eb020a06240658303041a0ff40f380770e7e47c4a3e866a805b01e40178197005a02bc065c2070f7d02be0038005015e0c2c0828296815f16ac009829101d6041425f82c703320734a458673059605b41318284805b00bc0768007106202bc028802d00f216ac0cb80ef002605640ae826101e6032c10581e300e61cfc8f8947d046a0a52079c05103ce51bca67877e81df00bc076805b000e20c4002807901c312fc70940cb84061efa057cc9300f302bc0978831000e00bc0cb8001000a02bc03580b100f20ff41818291020a066404d80eb01c200cc0ae80530193076c908807280f300bc0cb80071062000403c8005015e01ac058815d00a60b64152802d03ce0a440758105058e01cc39f91f128fa1f3c14d40b181620b6415082a50522079c029802d002603ac08284b90ef21024163826b0536010c15d40b180260a440758105097202c46d487cd0e9203240cc81cd03ce0e22064c09b0ced02c6019818906060c7c02881e718b21024135828f00860b7a057c0071062001433e868b0002065c01781f3066a0acc081810d01fa0a24058835480f320c403c830d02aa1ed45de8737109901e605783ba80ab026c04e816c805f00bc1d38273077100e605f8364805f1f7c0fb8007000203bc01780050d160a440fb8001048e09a401c81db01de001c064802f000a1a2c10a845f036203ac0828125013601e414c805504d608b438982d480ab0154003946f0efe1d7406580cf02f61184021839080f3198413783a5187500e6077800703ee000401780050d1604ba017c24704d21a1c103812e800f00bc00387cb01b9001e03c828b03b6016c01780010236197c118800702fa1a2c33d83b301e6091c0a4803881e709d407d8268800f076c0f88203040e001c079414980b60434343868b0cf6001c181820107fe0b440098cad1b91046e03c829081ff07841ae829e81e70524079407980f20a1c3928193005e03740be8687023603fc0df8006823701e41438725005e0374118833f030e0f9c86040ff8c7a0adc1f0407980f201240aa407980f200bc07f872d07b6043e1d280dc81ff00bc00080250b060df492081b880f31554017815502e61f2c29a81872a0900be16e826702ce03fc2d48e1310de0a8c9df84ef046a499422783cb07ae181c009802f067201e41c182831b8a084412c8337021e0ba41bc811a85d317a4242428380f20ba4101925905a900be0b380ff1c260f5c2d48267005e01e631c83a6805f059c07f8e130796004c1eb8453089e16a49df886f04ce0e146e28079005e00c414143858c720ba21c1c0130e4a0f24174c33707fe066a16ec0ff00b6384c227836685ab0f94035426781fe0ba20b3c0ff0b520b7439683df07b200ac024844f08a6112c39d807980260cdc1d383ff10de216c11a819b1f120f241d7935305aa076c1b88079028b059c11c831e80f301e40a6826701f6) (q (ReplayFast.packedGroup 6 0x77c227844d039a08bc01640c39aea35640768d7c805b012c06e80c3005a00cc1c9804b02aa01941f282d5003245ec167805881870684061402d809603740d0855902aa01240fe819907160ca41b4802d2c2507f62b681f7871608ca0bbc17f02ee068a0dacf491f2603b475c41b3832e068c0078642835b085419440ad88e602b20cec6b9249901f635c807c809716c4025897b0efa06741c5819b8ad205520b2c6e324b20f920acc187022904ee01c8114811f039404741258d16045207fc22d07fa0aea07ac3990309036607a807e819b036407f80cd065e4baa08ec3af0336199419b4111823a0ad472d40fb82b2061c0f440f7848607fa07ad47f065e0cb484e402d804a134435b802c8047008c00240f181e61cda068c13b022100c607b848b022a00c406884a501e23b3c0e681c9040a076c1098f5d1f22199c2c88f950dde09441c340f1822a00c406886630cca03c47cb8f8f04260592078c1150cca122c01880d1094a07340ed8115039207ec102825104260e1c7ac8ecb03ee3d9a018c11509160b4407d80f51e8207340e486630cca076c7668ecb04a2095c10881fd25d63afc7628ec100620b040da81ac81a3045409281b30cc6199410c80f11c6e38d40e681c904a2095c10881fd03b603447128e2b0f0a389a10cc1150cca198c2528e231c9639240e681c904a2095c0fe81db01a238f471f81f784c6158a0d9ce3901e23932092c1f701e20492068ce2901e23902067c07f01fe04746aa83310a86185473c40c58a7a06cc32280c51e823932066c0cf0199023e04884db01a1008e0ff8023095608640474145828a024a121c4ab018108e62e28342846b113c0bf42318b76118a115c08924b90866197807e842b052441b8092841b0d041a48418832b0fa40b381948417056408a40098e760022101c42d01d501a608c806925d1059634381cc8167146445683c30d3e10142e68678802704540ac801280ff01fc0c884f3016608bc20740b380fe0644171807f032213cc316843f09464ca43fd85dd02ca105a005c00b0229027e1fe834280ff010404f836101662bac92e809f00820d840598aeb004a0054580807f0112011c57e8c23179d027e0c7809e82230524289409f82aa049c08c8025002a105c21f811103e6080c207809f179e13840a4820b0269080e0aa81190222005421f837d0aae01b402382030417122c19982e284072f4c02d84570c5e035c1e0811508ca12640d8409f82aa046417183330916027c069805a83e704ac0034111802a10fc03f8089008e2f3c20740b3832202cc02081108167064402080b3069e174a059c0b3004a064400a40b383e202cc18785d2816702cc0f88111831e2c12059c1f103e6080c6bd818f022202cc36a8ad90d4e0b82101c2d705cd07ce0f8818f160107c60c880408027061c1f48012826709ec08ac115032204ca0f6c4d1005907a61f4809283cf4d5c3d741358126548c0ca411580820454099c135026601aa075c3e90905025e075809683c703aca6d41df81d647120d2c0eb0349074e07584c881c703ac07141cd81d60a4a0e4c0eb0521039607580e4821303ac145405b8212016a0b4c16900b5059e0b3805a82b7056c02d40818102016a044c08900b50706260805a837f12d402d4105820a016a083c10700b506ee13c805a81af035c02d407f80fe016a069c0d300b50406080805a8083010402d41b986be0ab203ec53500f906de72381fe814f029c1bd41b38de611a2086cf4f021906c62a382bc80f7155c03d41ab8a921a4a00ec01d006506a62ea8bbc812f0fdc04b41a587ee132a0d1c3f707b106661fb83de832f0fdc1ed40138836004a0cac41d002506262588012830f12dc00941838826004a0bdc415002505e61e5801282db0f3c0094169897e004a0b3c4b900250576203801282b317c40094157879a004a0a8c3d3002505362f18012810302040094085810a004a0a4c3ed002505161f58012826f00942bf411b804a17d208ac18f07020b240358b3507020d3c11d4015802a016a01fd1e5007d03060608eb482270ac44e581ed274d03f6399818281e717dc009406380c60752077c4912af103862b383d081a33cdcb208f84819f033c71780f11c89033e07a80fb1d9103367c18f3301da3a82065c2ef05d9009e013903a805300a403d84730d610326121810a818f064c118925e8187020c02340c1a30e0ff48bf40b1a31e3aec1fe9180815f14149cc40a9820e081414540a39e7238cc79e842302a1024627b8032811b0b9c26e823304da0b9416f80990b2202e203cce1302f901de2908449087211ac47a839480e706441ee4055811a030c06340518a62564427c40398072016a022c32700b100e6143828100721a0c343868b008a01541cc886300a1015602a8281050e1f4a02ac0390cf61a2c14082310d061a1c0228055020212141b1829d00e6000405783f907c6004a039c28100721a0c343868b008a015414e809100721a0c02295df050203041a6835309c610aa02ac363053a001c211801307fe0fe402a404580721a0c14082870e4a064c06e833f046201143a8856d0c26061c0aa90c12795011603980390d160a0434182870e4a037419f8193000e0114118818707ce43041f183da80e700e43418281050e1c9406e80730ada1e0a039c725067e03740e0821912f6) (ReplayFast.packedGroup 6 0x24029805b8052005c12b835880a701042ab80290012005c0e08169020e06ec036815507ce0d641c5853b0a6a167c1288ee70462118c048857b0b7a00ac36c8656805708b40154009801200a40e0812f040e043a004c029038205a4228859f10de13bc39d8463040e00240c284d310ca058c0cd403d8096028201cc2a9234a16ec098856700a60892014c557059a01bc5af805b005200e408a803d03761cec2538336807b00f401c812f0aae05541be806108ad01be1be806f007a155c22b815503e60182037c03d007204542ab8c9100da05541be816308ae565c08e806080b7155c2d4802e8053155c0148157005d00a62ab80290599014e02580dc8053155c017844b02f205b401e80390082155c1f3806d02aa0184048853b0a6a0584277812f0052021c0a4805b23f6493426c80a6807b00e42ab803d00da0df45e984570c0a16a40b6805300b6080c0408d3b0755014e29d80391c1a014c0a9403d8aae01bc216930308ae16a401e406f80de00e4154803d807a0552037c557005d019e1f880d70905018600b92670b52010402a8557071601b429d8535007a069c044805b01d2014e00d819c807b0124032950f033100ce2ab9625263e10b4280806107de037c20180a502c601ec34d86ed00a601fc019803c80ab155c315842e80a7150c3878392807b43c41208331217900b624e847c80573cdc8bc8ea7210640dc70790c280331644377401780ce005c00c802b0c5a05c2015c04b005a05ec0ae8183002e01bc00c81790aaa134406e827b03a600ac10b819f286e156429f85410f521222015c02d003201bc13d81830aaa0c841ce8115009603742aa83e707520b9c26e811a803300b402980190312032a00cc01700a600ac0e9844d007a014c015801703a61134016806f003202f402581cd018603740bd81730a821ea4057808e80a7014c02a804b00de15b40fb80dc80ab00b40ab801703a6012c03781cd01ba02f400c818302ba05ec29580db0912195402a80d9197901560258019002e00b40c1815d02f6015206dc56d2d31030e0bd81b3031202bc07280c2817b036c0aa804b00de037405e80190c2618440488017005a05ec8e0818901ca32f206dc04b00de16b406e8233001e058c03683e0817b02f400c85ad0056005c02581cd09b2156c016818302ba05ec173831705e6144c17e8216817b16b40158017039a00640168183062a0f9405e40d989ba1a3c19081cc815f0f9435b80f080ab156426c82e70e264cec061847505e60762029c01900ce005c13d8170803301bc033802d030605ec0258019005616b402980550cbe1a2c0819193231e3ae4311867d23210156345904880a700b400c802b0b5a15b40378067002e05ec02580532d320c6a029c15f0ad6197c13d867d0d16007c1e3805503aa014c10e405580aa3bd47a68ed104de201a02acb8328be4242015c02d030e0b6c32f806f00ce005c0c1817b00960f84006800f005619f413d868b01c606d400f92d10eee1fc40e280550b22175c2da919480ab162c2eb83550b6607548484019802e006411781d2803300b40c480190195007e7af8e6301da3bb200cc15f005a15cc0a880190a0a135c07e4019815e00b40a885ad0b1215cc2b7817b00d6057c0378067002e060c0ae804b00aa036432a891901b6007c1558327003203e40c8877081f30cec07c810c81b7197438b818a81b3012c016817b02ba060c00b80af0b5a054402a857302be0e6c0a140558ae615bc06d865d039a036402c805523320c9a06cc0d9042e0bfc98c40d985ea4c62057c02d03120574065857302a202bc06c81c30cb903661cd8471263102be2b984d70a6e1ccc05784710911032e9e5815480df00b422781a100de08fc0af81870ab2113c2d484d10aaa477a037c0cb089e16a40d9806f005a06840c38559002e060c0bd804b02aa555c272819f0716037c0e6924d0d9e085a065c02d0342061c22785a902ba032a037c06f0621032e3198605086501be06581a1005a057422794370a7e01bc24440cb805a06840c38017039a0944268817b00d61564227818302ba012c7cd819f042e18b4a1b8163045a058406f80d9249a1a6406582aa833f017c0cf83288343005c227868503a5046e0eb917522f219848bb406f8b520e7a033c1db002e0734037802d030605740bd804b0d16076c033406f83b6005c016818302f6012c089868b0399019e24789c50342385c37d8d58802f00b40b4818302ba05ec0aa80492382019c0dd806f0d1e074400b811a80df01bc0b9853b0a6a068617c958e80cf00b40c1817b009606ec033815b80d6044c03f80b7841a07f42134067809600b40bd8183020a05a40aa91c1009201040ad815d038e03741f284d30d6e1b7c03385291985019e0d0838b00ce02dc17982e6838f00b40aa81690252555a0d9c4d12796071a0bbc393006605da016c04b02aa01240d980dd04320e2c119856d005908662268555032d00b6025802d02aa01240d980dd034200540cc41fd868a2dba0d9c5a9046905de81b8f371f0a45d49078ea6805b0864016868502ee012c0d980dc82ef00b43428219009603740bb855503f90866016844f089a1a2433e868b043205cc116c54102be136a10cc04b096610ec32f817301ba15040af8163011e024411980b522ee448c81b8f3722ea17ec8c6402d834a)))) (q (q (ReplayFast.packedGroup 6 0x2e009801d002204ec08f862d01aa02fc02b800f003e055408c8127029e048404b820b0016513c33c91b3060d007e01081548017002400587010276079403b833326521004b6f84368027002400f8519027612a411d801d0212002c008862d25ae4974a5c80210abe078c3fc8013253e01c40c880ab08de506420c401f801204ec00e80cb003e00a411d800b0e02004431692d724ba04640c8807706661062014c0091711007e00480cb04160074008813b023e4b5c92e94ab005213f400f402984161df4afc81ff068604944a1401f822604943b0401d8022400400e801f0265008e08f832b0106022c940812104b9007e102801f014a032200fc13b0952025200ec01f02660494054801c804304e49c481e6803f4004008401d808e05f2005c00f003a002c1de401d84760024008862d001e002c224813b098e128c00dc1ef06650046007813b031a0d1c00183750012006c3fe87d10ff24a7c3eb813b0936128c1a8800b064a03bca0c845b06fe00445e78069016500460ac80108037002409d849b09464ca40018374803300242a585490855004e08881e0802304f41f485590416004c0f486bb06461a3ca83833c801f064409d400d80124072003c353000d00260088091001202dc00681db0012003c0148031003208bc00f40198022006c00e843b0c823d0c8c3803d04a2410400c90ce803f155c00e802f0042007c19594bd006d008600e801100aa003400d815500ca0df41f39267018617bc17383210d45003e00e801100aa155c0ed800d00121564b1281a7263e4c0c11784ab07e217bc06f80210066002425580110036007421d86411e86461c01e82510b9e410437790ce801b0024006802b016d0036007800d02a9003e008801b003a002402580fd01ee00e4011400d8036007400681e9028a0382006c00d001200740078043045e497c21680e480870074021400f801212ac03e801d001e010e02481990b52372c050400f8aae003a006c009095601f4008801d09a2154c1ea802500861aac032816b08ae003c31586e5086210b4072800d0d72171432e4043801212ac01283d509a201f4008801b003a002402a86b90db603a401c807b00fe07b432d80cc801f006c00e80091872115c0db80a30a7e03b4067400d801a003a01cc713005900de00d801d012a024a008c009017a042400e80b10022081400e80b101b5004600480bd014e006c00e81ff0022011425480c08057020c027401b803600740b5401b8086006c0048211016d006e015801b0aae1b4ca87944901ce01b200dc01d00120d9c0578009016e00dc0158557015e01fc00e800901e612ac01c930304a2006cb1280750e26033200dc557003a00dc981859f015e002402a802b020608bc036853b02c6037c00d805d07e21ae428940398052007405780f3007203fc00484ab01f2031201bc0090212084c0f9402b815e002425680ff015e0074004912d01f2410404c8f8d01f600ac0ed80b68057007421d8f43006e00aca344099803a03fc820843b24a642240ee810700aa3d0c01b94690eea47cc13280bb219e026411941079012086a081c55b005902be00e804301fe037430a926681230074057809081ff00740048207021200f2073c01d01cd03f600e804b04a6089207dc0bd001103e600e80f9021606bc36982c481f3007407c912d20320b3c369912a81f3007416082c50da6410207ac149068503c632f900481c3197c07040398cbe00e2074c65f04fd038e32f816481b703d408a40d98cbe077a068c65f2939032e07d8114818f197c0e940c38cbe075a018c65f006102f632f81c8816f197c0e640b1818e045203cc65f00f102be1228114814f064c08a40758cbe01d2052c3b30229028632f82a88137197c182409186d60452047c65f1c25021e32f836c810b197c26f407d8cbe3832037c65f1d65018632f958680bf197caa8405b8cbe4efa028c65f2af9013632f812e808f1a1408a40458d060452021c67f022900b632f83e4801f003c071402b81365c02014c009045e039200ec025003a007c0218557002e0b4c036837d008e0f9c29d8535029200a409b80d1068605d40d486c9008900a60218017003a007c0a483430aae0b6c021801703860f940a6855b01a2135429b8876803f0214027401d8aae010c00b800900b60694216845d0bde18ac012806d008e003403e85570086005c004805b034a10b422e8025008e01b429d838b07ce08bc31585ef022a00a411b801f08f2472c12b801c805300340d28559093a014200fc5570086005c216845d0012095c128801f2a5a00a401584e1009a05ba015c6712c25007600e80df00be00aa014c009087606d401485cf0ba21bbc016405b8086005c3178358808700240e486850d1605f400481c903260b6c344868b0d0a02a400380b104923d24016ce3b07fa3cea014d0c7024639ea004c0090052041c0f940098052010400481c1020a041c02d8025005a0f940bb402d8052041c00b83590c5617bc02081bf00861dcc0168053a4ba0b9a021c029002e0d642f7862b093a016c0dd810700da155c0aa85350a760f9c0208009037e05a42bb8a39008601bc023404380fe171c029808706b6010c0308113016d021e2e28cc3028d014e03f84dd05ce014c20880b680df0fcc39085cb039e0b9a030c38f0e26014e07f82e48013) (ReplayFast.packedGroup 6 0x5c01891831e7a11148be804b00331d8405a8026802f001402080091559004e009837d0909004e00480d301ae00140aa804111661382007c029105e20040a0400d81a6035c180400b86fa03aa004c18f002100160088007002601740078001002e00142e6806f0bf6182c005800d0046042c04c801f030206bc3698257044220a416281f50f0e00fc004400b800e01740078001000a01bc305859f00ea005c01b824f04aa3b9c1b940058022001c00b805d001e000403080130032008c0858251003a0014b2f818106e60824005825f048100760038011001e005c011822700ba0004009825703ea16441288181040202740858021003200741e085a9001201d401c87bb06e60d6c1d081eb017205c40fd8366804700dc0034019800e00dc0088007001a005c02e800f0002004c0d7822704a2095c0c0820103ea02740f580350b221db405c8459043e088c03b86010032211200bc015000e004400b85cd0916026403f401780460044003805d001e00040128057002600342c08017018601e4194887c8047001c02e800f0002009402b86090b0201d405f802b065221f4011402b81ae55ba012c00700ba003c00085a70b3e008e00680c2801f003c008401d83e2004200ac1910023005400e8139023e0b0c31680112dfa319c04d814f040a008c36f805101b9007600a8011065600940aa89dd024e11cc0154015803a009400a80470376109c0aa811909d900760038025002a00dc0ed807f009a0f9c1be802d0dd200340248089045604dca5e81cb177a149c00e80432b1e00ec9948377037a102a016c00702aa04640128015006e010421a9329005a06c43fc83c10fae00cc0174049800e01fc0168519081606f404b4047811e0214022c12b0001010e003805d006e15243fd87ff252220ac37a80a32c7500e635b805e8057001c0c680730056033418c403386fa059c0ca810101d500be0038347074601f421b402d851a001a015d43706e90076049801706850066415807a800f001c01681910082006200dc02500290066003818f0039001e00d804102aa0464094804700fe001ca7f801880370644003c1550092001c08c801b0086005409380470666122c0178089297a02ba00dc03300920634022807f0c5a2fa4023400d800e06440068007008200641868007001a14f4053807e8033063c015400f868a01fa006c0b10d9e0034007950e801b02c4006801901920c5c06080bd07d2144c0a5815480330034003834f002602c40648025001e05541be86d90cf20c5c0828127024202d402080171986006427080ad04520934031808c803303d41f880be801b001c1a780b10db2055405a8127000a020c02a80bb0196022a004c05d088d001e00780b10db21b3c003800d01920094019801b00ba02dc00c84d1280e1d7c0968017001206b200cc00f01621b64003800d0036017405b803300321feca2080390122013a00cc0b10656003c36c8007001a006c02e80b7006600643ea80cd084a027c01c804f0782016c0d5846a807302d401c404f816a07fa00dc0332a1e006c023400d81aa063418c4007801e001c006950f08150036024803726521fec09f80490a2a0df4052863f00d211a4054853c800f02c436c800f001a0204a8780470112001c04a801703de0ccc04480ab03d2013a04ad407008e07bc1998089091607fa040c00d01621b3c36c80c9004a003c02e80cd010200dc0488089032a11ac054839481230244067809502a9033e00080d106a6005a040c4d1280e0ca40408215000e005a066c6a700ba00dc99483330ff6046437f40b7811e033a006c0b701b20332004c00d001216c406840d9807a017428c831d00fd033600780cc816f00bc00d405b812203442d480b700b503460009189059e40f2067c35300010336a87804681630164035834900fd018e0a7814b076e48640314079810203d2034c167022d003e0aa86d70daa01a411e8079029e003a03cc6d50d96033403486d700f202c436a86d70d9603340a78a9102b502c60dd820f007202c2031c1f900c500e60608038819b0c24afc405180a25932065c1e90141016e2d4805b00ea045a01cc0bd002e0fa41a1400b8072002a064c1030015031e078800a818b038400540c381c6002a004c00902fd030600480d9001502fe005800901a102f60058009018d02ee0048196816f00240d140b38186002a058c0f7001502be004813480f3002403c800a8157126400540a9857e002a053c1b900150286050800a8137026c005408f8012023c00540878012021c00540a586ae002a051c91d0015027ea84800a810b002c004808481331c74005409790ae002a04ac0092aad02460048bd480df0024037800a81170d2c005408380124732030c00b0012018203ed5a90015017e005800900bd016e02d800a80a30024028800a80f7148c00540779bb6002a03ac00b001251ca038c009279501b6849800a80d300248e0404d809a002a032c61f0015017630d800a80af0024911800a80ab00241f0404f80121312024c009095d011e0048520808b002424d40438012125201ec49f001500de250800a806712b400540318ba2002a017c4a7001500b6004842a8057002456f40298cda002a010c02d0015007e337800a803b002459340138012002c04782b8802302dc005400f8a023564708809f1c2d)) (q (ReplayFast.packedGroup 2 0x1a006c065000d002e1a08010800b00145984001800200540b34001802a00140208009116600340058007007a004c31f80010b9a003a000c0050022010400480170376023c0438001069a2b9a00bc00500260104004837d00ce521400b808f04ae2ab4003803d0062006200bc00700260df40339485007a) (q (ReplayFast.packedGroup 1 0xf9c044801b024e000400580530165000600080a100e201d490180dd018a031c11c400b80d60164005807e801b00340478044800f04fc003400f8a92) (ReplayFast.packedGroup 0 0x540208009001e000403687fb0006001c0024001802a00340dd804102aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34528 : (runProg 6 (evenMask 217) (s34528,get4 s34528 0) p34528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h76 h78 h87 h88 h90 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,Z7434,(R u1 Z3 1)⟩,⟨Z1025,Z4792,Z1025,Z1025⟩,⟨Z1858,(R (R Z5509 u87 87) u90 90),Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z6596,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z174,(R Z4042 u126 126),Z7544,Z174⟩,⟨(R u88 Z1243 88),Z4876,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2043,(R Z5619 u90 90),Z2043,Z2043⟩,⟨Z2880,Z6833,Z2880,Z2880⟩⟩,⟨⟨(R u88 Z385 88),(R Z4374 u87 87),Z7721,(R u88 Z385 88)⟩,⟨Z1407,(R Z5262 u93 93),Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z5754,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R Z6966 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z767,Z4554,(R Z7829 u64 64),Z767⟩,⟨Z1591,(R Z5380 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2517 113),Z6212,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,(R Z7144 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,Z7453,(R u65 Z29 65)⟩,⟨Z1064,Z4812,Z1064,Z1064⟩,⟨(R Z1888 u108 108),(R (R Z5536 u87 87) u93 93),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2754,(R Z6712 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z207 1),Z4216,Z7590,(R u1 Z207 1)⟩,⟨Z1278,Z5196,Z1278,Z1278⟩,⟨(R u48 Z2063 48),(R (R Z5648 u90 90) u126 126),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2952,Z6857,Z2952,Z2952⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z4428 u90 90) u93 93),Z7746,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u124 Z1448 124),Z5284,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2310 45),Z5778,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,(R (R Z7000 u64 64) u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4594,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5435 u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6342,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7198,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7478 u64 64),(R u65 Z63 65)⟩,⟨Z1105,(R Z4834 u90 90),Z1105,Z1105⟩,⟨Z1956,(R (R Z5570 u87 87) u126 126),Z1956,Z1956⟩,⟨Z2795,Z6735,Z2795,Z2795⟩⟩,⟨⟨Z308,(R Z4262 u90 90),Z7609,Z308⟩,⟨Z1318,Z5216,Z1318,Z1318⟩,⟨Z2091,Z5674,Z2091,Z2091⟩,⟨(R u107 Z3042 107),(R Z6887 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4466 u90 90),Z7773,(R u107 Z554 107)⟩,⟨Z1520,(R Z5316 u93 93),Z1520,Z1520⟩,⟨(R u109 Z2327 109),(R Z5833 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3352,(R Z7024 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z936,(R Z4668 u126 126),Z936,Z936⟩,⟨Z1731,(R Z5456 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,(R Z7256 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R Z7521 u64 64),(R u65 Z127 65)⟩,⟨Z1160,(R Z4855 u93 93),Z1160,Z1160⟩,⟨Z1996,(R (R Z5598 u90 90) u93 93),Z1996,Z1996⟩,⟨Z2841,Z6791,Z2841,Z2841⟩⟩,⟨⟨Z348,Z4330,Z7695,Z348⟩,⟨Z1381,(R Z5240 u90 90),Z1381,Z1381⟩,⟨Z2178,(R Z5711 u93 93),Z2178,Z2178⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6939 u70 70),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4514 u93 93),Z7791,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R Z5339 u87 87),Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z6050 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩,⟨⟨Z993,Z4772,Z993,Z993⟩,⟨Z1782,(R Z5479 u126 126),Z1782,Z1782⟩,⟨Z2660,(R Z6530 u64 64),Z2660,Z2660⟩,⟨Z3707,Z7405,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,Z7438,(R u1 Z9 1)⟩,⟨Z1029,Z4798,Z1029,Z1029⟩,⟨Z1866,(R (R Z5515 u87 87) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R Z6626 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4190,(R Z7556 u64 64),(R u76 Z178 76)⟩,⟨(R u88 Z1247 88),Z4883,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2048,(R Z5625 u90 90),Z2048,Z2048⟩,⟨(R u88 Z2885 88),Z6842,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4382 u87 87),Z7728,(R (R Z401 u70 70) u80 80)⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R u107 Z2236 107),Z5760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z6982 u70 70),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4562,Z7838,(R Z775 u80 80)⟩,⟨Z1608,Z5390,Z1608,Z1608⟩,⟨Z2522,Z6306,Z2522,Z2522⟩,⟨Z3524,Z7158,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7457,(R u65 Z34 65)⟩,⟨Z1078,(R Z4816 u87 87),Z1078,Z1078⟩,⟨(R u45 Z1905 45),(R Z5542 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2763,(R Z6718 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z237 65),Z4228,Z7595,(R u65 Z237 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5202,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u48 Z2067 48),(R Z5654 u93 93),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R Z2972 u60 60),Z6863,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4434 u90 90),Z7754,(R u78 (R u76 Z498 76) 78)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5292,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 Z2314 109),Z5790,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3308 124),(R Z7004 u70 70),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z897,Z4608,Z897,Z897⟩,⟨(R u88 Z1656 88),(R (R Z5441 u90 90) u126 126),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3582,Z7218,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R Z7482 u64 64),(R u65 Z70 65)⟩,⟨Z1115,Z4839,Z1115,Z1115⟩,⟨Z1970,(R (R Z5582 u87 87) u126 126),Z1970,Z1970⟩,⟨Z2810,Z6743,Z2810,Z2810⟩⟩,⟨⟨Z320,Z4284,Z7618,Z320⟩,⟨Z1322,(R (R Z5222 u87 87) u90 90),Z1322,Z1322⟩,⟨(R Z2099 u112 112),Z5683,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3080 124),(R Z6893 u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4474,Z7777,(R u76 Z593 76)⟩,⟨Z1526,Z5320,Z1526,Z1526⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z5852 u126 126),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3359,(R (R Z7030 u64 64) u70 70),Z3359,Z3359⟩⟩,⟨⟨Z959,(R Z4686 u126 126),Z959,Z959⟩,⟨Z1756,(R (R Z5462 u93 93) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,(R Z7264 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R Z3998 u90 90),(R Z7530 u64 64),Z141⟩,⟨Z1164,Z4860,Z1164,Z1164⟩,⟨Z2006,(R (R Z5604 u90 90) u93 93),Z2006,Z2006⟩,⟨(R (R Z2862 u24 24) u64 64),Z6798,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z4338,Z7701,(R Z352 u87 87)⟩,⟨Z1387,(R Z5246 u90 90),Z1387,Z1387⟩,⟨(R Z2202 u108 108),(R Z5717 u93 93),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u45 Z3115 45),(R Z6943 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4520 u93 93),(R Z7796 u64 64),(R u78 Z703 78)⟩,⟨Z1579,(R Z5344 u90 90),Z1579,Z1579⟩,⟨(R u49 Z2505 49),(R Z6070 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3471,Z7097,Z3471,Z3471⟩⟩,⟨⟨Z1003,Z4776,Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z5486 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,Z6538,Z2666,Z2666⟩,⟨Z3715,Z7409,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7442,(R u65 Z21 65)⟩,⟨(R u88 Z1033 88),(R Z4802 u93 93),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1873,(R (R Z5521 u87 87) u93 93),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z6650 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4200 u87 87),(R Z7565 u64 64),(R u76 Z185 76)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z4892 u126 126),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2053,(R Z5631 u90 90),Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z6849,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4400 u87 87),Z7735,(R u65 Z440 65)⟩,⟨Z1415,Z5273,Z1415,Z1415⟩,⟨(R u107 Z2240 107),(R Z5766 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3242,(R Z6990 u70 70),Z3242,Z3242⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4574,(R Z7847 u64 64),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1621 u93 93),(R Z5419 u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2526 49),Z6316,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,Z7164,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,Z7463,(R u1 Z38 1)⟩,⟨(R Z1093 u93 93),(R Z4825 u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1925 109),(R (R Z5549 u87 87) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2779,(R Z6724 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z263,Z4240,Z7599,Z263⟩,⟨Z1310,(R Z5208 u87 87),Z1310,Z1310⟩,⟨Z2076,(R Z5662 u93 93),Z2076,Z2076⟩,⟨Z2999,Z6871,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z528 43),(R Z4442 u90 90),(R Z7762 u64 64),(R u43 Z528 43)⟩,⟨Z1471,(R Z5301 u126 126),Z1471,Z1471⟩,⟨(R u109 Z2319 109),Z5803,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7008 u64 64) u70 70),Z3320,Z3320⟩⟩,⟨⟨Z906,Z4626,Z906,Z906⟩,⟨(R u88 Z1666 88),Z5446,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2558 113),(R Z6398 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3596,Z7240,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,Z7491,(R u1 Z89 1)⟩,⟨(R u88 Z1125 88),Z4843,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1983,(R Z5588 u90 90),Z1983,Z1983⟩,⟨Z2830,Z6780,Z2830,Z2830⟩⟩,⟨⟨Z328,Z4310,Z7623,Z328⟩,⟨Z1326,(R Z5231 u87 87),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3087 124),(R (R Z6900 u64 64) u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4486,Z7782,(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1534,Z5326,Z1534,Z1534⟩,⟨(R u45 Z2337 45),Z5976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,Z7068,Z3378,Z3378⟩⟩,⟨⟨(R Z983 u87 87),(R Z4714 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1772,Z5466,Z1772,Z1772⟩,⟨Z2647,Z6494,Z2647,Z2647⟩,⟨Z3654,Z7288,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,(R Z4006 u93 93),Z7534,Z160⟩,⟨Z1168,(R Z4866 u126 126),Z1168,Z1168⟩,⟨(R Z2021 u47 47),(R Z5609 u90 90),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2867,(R Z6805 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z357,Z4354,Z7706,Z357⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R Z5726 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6950 u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4530 u93 93),Z7808,(R (R u78 Z720 78) u80 80)⟩,⟨Z1583,(R Z5351 u90 90),Z1583,Z1583⟩,⟨(R u113 Z2509 113),(R Z6086 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7104,Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4782 u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u107 Z1828 107),(R Z5492 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2671 124),Z6550,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3733,Z7414,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7447,(R u65 Z25 65)⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨Z1882,(R (R Z5530 u87 87) u126 126),Z1882,Z1882⟩,⟨Z2734,(R Z6688 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z194,Z4208,Z7584,Z194⟩,⟨Z1257,(R Z4903 u126 126),Z1257,Z1257⟩,⟨(R u48 Z2057 48),(R Z5637 u90 90),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u113 Z2934 113),Z6853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R Z4420 u87 87),(R Z7740 u64 64),Z459⟩,⟨(R (R Z1437 u12 12) u60 60),Z5278,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z5772 u126 126),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3258,(R Z6994 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4584 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R (R Z5429 u87 87) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z6328,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7473 u64 64),(R u1 Z42 1)⟩,⟨Z1101,(R Z4829 u90 90),Z1101,Z1101⟩,⟨Z1939,(R Z5560 u87 87),Z1939,Z1939⟩,⟨(R Z2784 u126 126),(R Z6728 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z271 u14 14),Z4252,Z7603,(R Z271 u14 14)⟩,⟨Z1314,Z5212,Z1314,Z1314⟩,⟨Z2082,Z5668,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6877 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4454 u90 90),Z7769,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1488,(R Z5312 u126 126),Z1488,Z1488⟩,⟨(R u109 Z2323 109),Z5819,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z7016 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u90 90),Z4646,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5452 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7248,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,Z7513,(R u65 Z117 65)⟩,⟨(R u88 Z1136 88),(R Z4849 u93 93),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1992 u70 70),(R Z5592 u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2837 u87 87),Z6786,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z335,Z4322,Z7688,Z335⟩,⟨Z1361,(R (R Z5236 u90 90) u93 93),Z1361,Z1361⟩,⟨Z2155,(R Z5707 u126 126),Z2155,Z2155⟩,⟨(R u124 Z3096 124),(R Z6935 u70 70),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4500,(R Z7786 u64 64),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5330 u87 87),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6026 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3385,Z7077,Z3385,Z3385⟩⟩,⟨⟨(R Z988 u87 87),Z4768,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,Z5473,Z1778,Z1778⟩,⟨(R Z2652 u60 60),Z6510,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3684,Z7400,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4024,(R Z7538 u64 64),(R Z165 u12 12)⟩,⟨(R u88 Z1239 88),Z4870,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2032,(R (R Z5615 u90 90) u126 126),Z2032,Z2032⟩,⟨(R u88 Z2873 88),Z6812,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z364 16),Z4366,Z7710,(R u16 Z364 16)⟩,⟨Z1395,(R Z5258 u93 93),Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R (R Z5748 u93 93) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3181 u64 64),(R Z6961 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4546 u93 93) u126 126),(R Z7816 u64 64),Z724⟩,⟨Z1587,(R Z5363 u93 93),Z1587,Z1587⟩,⟨(R u113 Z2513 113),Z6118,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4786 u90 90),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨Z2677,Z6578,Z2677,Z2677⟩,⟨Z3758,Z7419,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7435,(R u1 Z4 1)⟩,⟨(R u88 Z1026 88),Z4793,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1862,(R (R (R Z5510 u87 87) u90 90) u93 93),Z1862,Z1862⟩,⟨(R u49 Z2700 49),(R Z6598 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4044 u126 126),(R Z7545 u64 64),(R u76 Z175 76)⟩,⟨(R u88 Z1244 88),Z4879,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2044,(R Z5621 u90 90),Z2044,Z2044⟩,⟨(R u88 Z2881 88),Z6834,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z386,(R (R Z4378 u87 87) u93 93),(R Z7722 u64 64),Z386⟩,⟨Z1408,(R Z5264 u93 93),Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z5755,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6967 u70 70),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4556,Z7833,(R Z772 u80 80)⟩,⟨Z1592,Z5382,Z1592,Z1592⟩,⟨(R u113 Z2518 113),Z6296,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3517,Z7146,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7454,(R u65 Z30 65)⟩,⟨Z1065,(R (R Z4813 u87 87) u90 90),Z1065,Z1065⟩,⟨(R Z1889 u108 108),(R (R Z5538 u87 87) u93 93),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2756,(R Z6713 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z231 65),Z4218,Z7591,(R u65 Z231 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5197 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u48 Z2064 48),(R Z5649 u90 90),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2953,Z6858,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z489 76),(R Z4429 u90 90),(R Z7747 u64 64),(R u76 Z489 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5286,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 Z2311 45),(R Z5784 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3295 124),(R Z7001 u70 70),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,(R Z5436 u90 90),Z1652,Z1652⟩,⟨(R u113 Z2551 113),Z6344,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7200,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7479,(R u65 Z64 65)⟩,⟨Z1112,(R (R Z4836 u90 90) u126 126),Z1112,Z1112⟩,⟨Z1959,(R Z5573 u87 87),Z1959,Z1959⟩,⟨Z2796,Z6739,Z2796,Z2796⟩⟩,⟨⟨Z309,(R Z4264 u90 90),(R Z7611 u64 64),Z309⟩,⟨Z1319,Z5218,Z1319,Z1319⟩,⟨Z2094,Z5676,Z2094,Z2094⟩,⟨(R u107 Z3044 107),(R Z6888 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4468 u90 90),Z7774,(R u107 Z556 107)⟩,⟨Z1521,Z5317,Z1521,Z1521⟩,⟨(R u109 Z2328 109),(R Z5837 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R (R Z7026 u64 64) u70 70),Z3353,Z3353⟩⟩,⟨⟨Z941,Z4672,Z941,Z941⟩,⟨Z1742,(R Z5457 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,Z7257,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,Z7522,(R u65 Z128 65)⟩,⟨Z1161,(R (R Z4857 u93 93) u126 126),Z1161,Z1161⟩,⟨Z1997,(R (R Z5600 u90 90) u93 93),Z1997,Z1997⟩,⟨Z2843,(R Z6792 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z349 u87 87),Z4332,(R Z7696 u64 64),(R Z349 u87 87)⟩,⟨Z1382,(R Z5241 u90 90),Z1382,Z1382⟩,⟨Z2198,(R Z5713 u93 93),Z2198,Z2198⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6940 u70 70),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4515 u93 93),Z7792,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R Z5340 u90 90),Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z6052 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩,⟨⟨Z997,(R Z4773 u93 93),Z997,Z997⟩,⟨Z1784,Z5480,Z1784,Z1784⟩,⟨(R u124 Z2662 124),(R Z6532 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3708,Z7406,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,Z7439,(R u1 Z18 1)⟩,⟨Z1030,(R Z4799 u87 87),Z1030,Z1030⟩,⟨Z1867,(R (R Z5517 u87 87) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z6628 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4192,Z7558,(R u76 Z181 76)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z4885,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2049,(R Z5626 u90 90),Z2049,Z2049⟩,⟨(R u88 Z2886 88),Z6844,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z406,(R Z4384 u87 87),Z7730,Z406⟩,⟨Z1412,Z5269,Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z5761,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3237 u47 47),(R Z6983 u70 70),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z776,Z4564,(R Z7839 u64 64),Z776⟩,⟨Z1617,Z5393,Z1617,Z1617⟩,⟨(R u49 Z2523 49),Z6308,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,Z7160,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7458,Z35⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4820 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1913,(R Z5544 u87 87),Z1913,Z1913⟩,⟨Z2770,(R Z6721 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z4230,(R Z7596 u64 64),(R u65 Z239 65)⟩,⟨(R Z1306 u93 93),Z5204,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2068,(R Z5655 u93 93),Z2068,Z2068⟩,⟨(R u124 Z2975 124),Z6865,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4436 u90 90),Z7757,(R u76 Z500 76)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5294,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u109 Z2315 109),Z5792,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7005 u70 70),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z901,(R Z4616 u126 126),Z901,Z901⟩,⟨(R u88 Z1660 88),(R Z5442 u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2555 113),Z6370,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,(R Z7226 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7484,(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4840,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,(R Z5583 u87 87),Z1975,Z1975⟩,⟨Z2815,Z6744,Z2815,Z2815⟩⟩,⟨⟨Z321,Z4290,Z7619,Z321⟩,⟨Z1323,(R Z5223 u87 87),Z1323,Z1323⟩,⟨(R Z2100 u112 112),(R Z5685 u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3082 124),(R Z6896 u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4476,Z7778,(R u76 Z594 76)⟩,⟨Z1528,Z5321,Z1528,Z1528⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z5858 u126 126),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3372,(R (R Z7033 u64 64) u70 70),Z3372,Z3372⟩⟩,⟨⟨Z960,(R Z4688 u126 126),Z960,Z960⟩,⟨Z1768,(R Z5463 u93 93),Z1768,Z1768⟩,⟨Z2626,Z6442,Z2626,Z2626⟩,⟨Z3639,(R Z7271 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z147,(R Z4000 u90 90),Z7531,Z147⟩,⟨Z1165,Z4861,Z1165,Z1165⟩,⟨(R Z2017 u47 47),(R (R (R Z5606 u90 90) u93 93) u126 126),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6800,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z353,Z4340,Z7703,Z353⟩,⟨Z1388,(R Z5247 u93 93),Z1388,Z1388⟩,⟨(R Z2203 u108 108),(R Z5719 u93 93),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u45 Z3121 45),(R Z6944 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4522 u93 93),Z7797,(R u78 Z716 78)⟩,⟨Z1580,(R Z5346 u90 90),Z1580,Z1580⟩,⟨(R u113 Z2506 113),(R Z6072 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3472,Z7098,Z3472,Z3472⟩⟩,⟨⟨Z1004,Z4777,Z1004,Z1004⟩,⟨(R u107 Z1818 107),Z5487,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2668 124),Z6540,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3716,(R Z7410 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7443 u64 64),(R u65 Z22 65)⟩,⟨(R u88 Z1034 88),Z4803,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1875,(R Z5522 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2725 113),Z6658,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z186,(R Z4202 u90 90),(R Z7566 u64 64),Z186⟩,⟨(R u88 (R Z1252 u87 87) 88),Z4893,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u48 Z2054 48),(R Z5632 u90 90),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4406 u87 87),Z7736,(R u65 Z446 65)⟩,⟨Z1418,(R Z5275 u126 126),Z1418,Z1418⟩,⟨(R (R u107 Z2241 107) u108 108),Z5767,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z3246,(R (R Z6991 u64 64) u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),Z4575,(R Z7848 u64 64),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5420 u87 87) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z6318,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,(R Z7166 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,Z7464,(R u1 Z39 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4826 u90 90),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),(R Z5550 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2781 u126 126),(R Z6725 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4246 u126 126),Z7600,(R Z268 u14 14)⟩,⟨Z1311,(R Z5209 u90 90),Z1311,Z1311⟩,⟨Z2078,Z5663,Z2078,Z2078⟩,⟨(R u43 Z3018 43),Z6872,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4444 u90 90),Z7764,(R u43 Z531 43)⟩,⟨Z1477,Z5302,Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R Z5812 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z7010 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z907,Z4628,Z907,Z907⟩,⟨(R u88 Z1669 88),Z5447,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩,⟨Z3601,Z7244,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,Z7492,(R u1 Z91 1)⟩,⟨Z1128,Z4845,Z1128,Z1128⟩,⟨Z1986,(R Z5589 u90 90),Z1986,Z1986⟩,⟨Z2834,Z6782,Z2834,Z2834⟩⟩,⟨⟨Z330,Z4312,(R Z7626 u64 64),Z330⟩,⟨Z1327,(R (R Z5233 u87 87) u126 126),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5697,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3089 124),(R (R Z6916 u64 64) u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4488,Z7783,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1537,(R (R Z5327 u87 87) u90 90),Z1537,Z1537⟩,⟨(R u109 Z2360 109),Z5978,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3380,Z7071,Z3380,Z3380⟩⟩,⟨⟨(R Z984 u87 87),(R Z4716 u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1773,Z5467,Z1773,Z1773⟩,⟨(R Z2649 u60 60),Z6500,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3665,(R Z7289 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4008 u93 93),Z7535,(R Z162 u12 12)⟩,⟨(R Z1169 u24 24),Z4867,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2022 u47 47),(R Z5610 u90 90),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2869,Z6808,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z358 16),Z4356,Z7707,(R u16 Z358 16)⟩,⟨Z1392,Z5254,Z1392,Z1392⟩,⟨(R u43 Z2213 43),(R (R Z5730 u93 93) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3176,(R Z6954 u70 70),Z3176,Z3176⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4532 u93 93),Z7810,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1584,(R Z5352 u93 93),Z1584,Z1584⟩,⟨(R u113 Z2510 113),(R Z6088 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7126,Z3493,Z3493⟩⟩,⟨⟨Z1017,Z4783,Z1017,Z1017⟩,⟨(R u107 Z1830 107),Z5493,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2672 124),Z6554,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3735,Z7415,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,Z7449,(R u65 Z26 65)⟩,⟨Z1045,Z4807,Z1045,Z1045⟩,⟨(R Z1884 u108 108),(R Z5531 u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2748,Z6696,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),(R Z4210 u93 93),Z7586,(R u1 Z195 1)⟩,⟨Z1258,Z5193,Z1258,Z1258⟩,⟨(R u48 Z2058 48),(R Z5639 u90 90),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u113 Z2937 113),Z6854,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z469,(R Z4422 u90 90),Z7743,Z469⟩,⟨(R u76 Z1445 76),Z5279,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2300 45),Z5773,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3260,(R Z6996 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4586,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1626,(R Z5431 u90 90),Z1626,Z1626⟩,⟨(R u49 Z2531 49),Z6332,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3569,Z7192,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z7474,(R u1 Z43 1)⟩,⟨Z1102,(R Z4830 u90 90),Z1102,Z1102⟩,⟨Z1943,(R Z5562 u87 87),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (R Z6730 u64 64) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4254,(R Z7604 u64 64),(R Z272 u14 14)⟩,⟨Z1315,Z5213,Z1315,Z1315⟩,⟨Z2085,(R Z5670 u126 126),Z2085,Z2085⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6880 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4456 u90 90),Z7770,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1489,(R Z5313 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2324 109),Z5824,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R (R Z7021 u64 64) u70 70),Z3328,Z3328⟩⟩,⟨⟨Z932,Z4650,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5453,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z6418,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,Z7514,(R u65 Z118 65)⟩,⟨Z1139,(R Z4850 u93 93),Z1139,Z1139⟩,⟨(R Z1993 u70 70),(R Z5594 u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2838 u87 87),Z6787,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z341,Z4324,Z7689,Z341⟩,⟨Z1362,(R Z5237 u90 90),Z1362,Z1362⟩,⟨Z2175,(R Z5708 u93 93),Z2175,Z2175⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6936 u70 70),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z618,(R Z4506 u126 126),Z7787,Z618⟩,⟨Z1572,(R Z5333 u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6028 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3386,Z7078,Z3386,Z3386⟩⟩,⟨⟨Z989,Z4769,Z989,Z989⟩,⟨Z1779,Z5474,Z1779,Z1779⟩,⟨(R Z2653 u60 60),Z6520,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3686,Z7402,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4026,Z7541,(R Z166 u12 12)⟩,⟨(R u88 Z1240 88),Z4872,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2035,(R Z5616 u90 90),Z2035,Z2035⟩,⟨(R u88 Z2875 88),(R Z6817 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z366,Z4368,(R Z7711 u64 64),Z366⟩,⟨Z1397,(R Z5259 u93 93),Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z5749 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3182 u64 64),(R Z6962 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4548 u93 93) u126 126),(R Z7817 u64 64),(R u16 Z732 16)⟩,⟨Z1588,(R (R Z5371 u93 93) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩,⟨⟨(R u88 Z1021 88),Z4787,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,(R Z5504 u126 126),Z1850,Z1850⟩,⟨Z2681,Z6580,Z2681,Z2681⟩,⟨Z3759,Z7420,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7436,(R u1 Z5 1)⟩,⟨(R u88 Z1027 88),Z4795,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1863,(R (R Z5511 u87 87) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4046,Z7546,(R u76 Z176 76)⟩,⟨(R u88 Z1245 88),(R Z4881 u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2046,(R (R Z5623 u90 90) u126 126),Z2046,Z2046⟩,⟨(R u88 Z2882 88),Z6837,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4379 u87 87) u93 93),Z7725,(R u88 Z389 88)⟩,⟨Z1409,(R (R Z5266 u93 93) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2234 107),Z5757,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6968 u70 70),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4558,Z7835,(R Z773 u80 80)⟩,⟨Z1604,Z5383,Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z6298,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,(R Z7151 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7455,(R u65 Z31 65)⟩,⟨Z1067,(R Z4814 u87 87),Z1067,Z1067⟩,⟨Z1890,(R (R (R Z5540 u87 87) u93 93) u126 126),Z1890,Z1890⟩,⟨Z2757,(R Z6716 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4220,Z7592,(R u65 Z232 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5198,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2065,(R (R Z5652 u90 90) u126 126),Z2065,Z2065⟩,⟨Z2963,Z6861,Z2963,Z2963⟩⟩,⟨⟨(R u78 Z492 78),(R Z4430 u90 90),Z7748,(R u78 Z492 78)⟩,⟨(R u76 Z1456 76),Z5288,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5788 u126 126),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u124 Z3297 124),(R Z7002 u70 70),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,Z4600,Z883,Z883⟩,⟨(R u88 Z1653 88),(R Z5437 u90 90),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2552 113),(R Z6346 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3579,(R Z7201 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7480,(R u65 Z65 65)⟩,⟨Z1113,(R Z4837 u90 90),Z1113,Z1113⟩,⟨Z1962,(R (R Z5575 u87 87) u126 126),Z1962,Z1962⟩,⟨Z2797,Z6740,Z2797,Z2797⟩⟩,⟨⟨Z310,Z4266,Z7612,Z310⟩,⟨Z1320,(R Z5220 u126 126),Z1320,Z1320⟩,⟨(R Z2096 u112 112),(R Z5678 u126 126),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u107 Z3045 107),(R Z6891 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4470 u93 93),(R Z7775 u64 64),(R u107 Z557 107)⟩,⟨Z1523,Z5318,Z1523,Z1523⟩,⟨Z2329,Z5839,Z2329,Z2329⟩,⟨Z3355,(R Z7027 u70 70),Z3355,Z3355⟩⟩,⟨⟨Z957,Z4678,Z957,Z957⟩,⟨Z1754,(R Z5458 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,Z7261,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u87 87),Z7523,(R u65 Z130 65)⟩,⟨Z1162,(R Z4858 u93 93),Z1162,Z1162⟩,⟨Z2002,(R (R Z5601 u90 90) u93 93),Z2002,Z2002⟩,⟨Z2846,Z6795,Z2846,Z2846⟩⟩,⟨⟨(R Z350 u87 87),Z4334,Z7697,(R Z350 u87 87)⟩,⟨Z1383,(R Z5243 u90 90),Z1383,Z1383⟩,⟨Z2199,(R (R Z5715 u93 93) u126 126),Z2199,Z2199⟩,⟨Z3105,(R Z6941 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R Z4516 u93 93),(R Z7793 u64 64),(R u109 Z657 109)⟩,⟨Z1577,(R (R Z5341 u90 90) u93 93),Z1577,Z1577⟩,⟨(R u49 Z2495 49),(R Z6066 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z7089,Z3462,Z3462⟩⟩,⟨⟨Z998,Z4774,Z998,Z998⟩,⟨(R u43 Z1789 43),Z5481,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2663 124),Z6534,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3710,Z7407,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,Z7440,(R u65 Z19 65)⟩,⟨Z1031,(R Z4800 u90 90),Z1031,Z1031⟩,⟨Z1869,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z6630,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4194,(R Z7560 u64 64),(R u76 Z182 76)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z4887 u126 126),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u48 Z2051 48),(R Z5628 u90 90),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2887,(R Z6847 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z414 1),(R Z4394 u87 87),(R Z7732 u64 64),(R u1 Z414 1)⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z5762,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3239,(R Z6984 u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4566,(R Z7841 u64 64),(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5399,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R Z7162 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7459,(R u1 Z36 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4822 u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1918 109),(R Z5545 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2772,(R Z6722 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z244 u70 70),Z4232,Z7597,(R Z244 u70 70)⟩,⟨Z1308,(R Z5206 u126 126),Z1308,Z1308⟩,⟨(R u48 Z2069 48),(R Z5659 u93 93),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u124 Z2986 124),Z6869,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4438 u90 90),(R Z7758 u64 64),(R u78 Z503 78)⟩,⟨Z1467,(R Z5296 u126 126),Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z5796,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7006 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z904,Z4618,Z904,Z904⟩,⟨(R u88 Z1662 88),(R Z5443 u93 93),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2556 113),Z6372,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3881,(R Z7485 u64 64),(R Z87 u70 70)⟩,⟨(R u88 Z1122 88),Z4841,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1980,(R (R Z5586 u87 87) u126 126),Z1980,Z1980⟩,⟨Z2818,Z6745,Z2818,Z2818⟩⟩,⟨⟨Z322,(R Z4306 u126 126),Z7620,Z322⟩,⟨Z1324,(R (R Z5224 u87 87) u93 93),Z1324,Z1324⟩,⟨(R Z2101 u112 112),Z5689,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3083 124),(R Z6897 u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4478,Z7779,(R u76 Z599 76)⟩,⟨Z1530,Z5323,Z1530,Z1530⟩,⟨(R u45 Z2334 45),(R Z5871 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R (R Z7035 u64 64) u70 70),Z3373,Z3373⟩⟩,⟨⟨Z971,Z4690,Z971,Z971⟩,⟨Z1769,Z5464,Z1769,Z1769⟩,⟨Z2628,(R Z6446 u64 64),Z2628,Z2628⟩,⟨Z3641,(R Z7282 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z151,Z4002,Z7532,Z151⟩,⟨Z1166,Z4862,Z1166,Z1166⟩,⟨(R Z2018 u47 47),(R (R Z5607 u90 90) u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6802,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z354,Z4346,(R Z7704 u64 64),Z354⟩,⟨Z1389,Z5248,Z1389,Z1389⟩,⟨(R Z2204 u108 108),(R (R Z5723 u93 93) u126 126),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u109 Z3143 109),(R (R Z6945 u64 64) u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4524 u93 93),Z7798,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1581,(R Z5348 u90 90),Z1581,Z1581⟩,⟨(R u113 Z2507 113),(R Z6074 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨Z1005,Z4778,Z1005,Z1005⟩,⟨(R u107 Z1819 107),Z5488,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2669 124),Z6546,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3719,Z7412,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7444,(R u65 Z23 65)⟩,⟨Z1035,Z4804,Z1035,Z1035⟩,⟨Z1876,(R Z5526 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2726 113),Z6664,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4204 u90 90),Z7578,(R u76 Z187 76)⟩,⟨Z1254,(R Z4899 u126 126),Z1254,Z1254⟩,⟨Z2055,(R Z5634 u90 90),Z2055,Z2055⟩,⟨(R u113 Z2924 113),Z6851,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4414 u87 87) u126 126),Z7737,(R u65 Z449 65)⟩,⟨Z1424,Z5276,Z1424,Z1424⟩,⟨(R u48 (R u43 Z2243 43) 48),Z5768,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3252,(R Z6992 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4576,(R Z7850 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1623 u87 87),(R Z5424 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2528 49),Z6320,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3553,Z7167,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7466,(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4827 u90 90) u93 93),Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R Z5552 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u126 126),(R Z6726 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4248 u126 126),Z7601,(R Z269 u14 14)⟩,⟨Z1312,Z5210,Z1312,Z1312⟩,⟨Z2079,Z5664,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6873 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4446 u90 90),(R Z7765 u64 64),(R u43 Z532 43)⟩,⟨Z1483,(R Z5308 u126 126),Z1483,Z1483⟩,⟨(R u109 Z2321 109),(R Z5816 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,(R Z7012 u70 70),Z3322,Z3322⟩⟩,⟨⟨Z908,Z4636,Z908,Z908⟩,⟨(R Z1674 u80 80),Z5448,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3603,Z7246,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R Z7500 u64 64),(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),(R Z4847 u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1990,(R Z5590 u90 90),Z1990,Z1990⟩,⟨(R Z2835 u87 87),Z6784,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z331,(R Z4318 u90 90),(R Z7629 u64 64),Z331⟩,⟨Z1330,(R Z5234 u87 87),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5703 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3091 124),(R Z6932 u70 70),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4490,Z7784,(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1545 u14 14),(R Z5328 u87 87),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6006,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3382,Z7073,Z3382,Z3382⟩⟩,⟨⟨(R Z985 u87 87),(R Z4730 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1774,Z5469,Z1774,Z1774⟩,⟨(R Z2650 u60 60),Z6502,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3672,(R Z7292 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4010,Z7536,(R Z163 u12 12)⟩,⟨(R Z1173 u24 24),Z4868,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2028,(R Z5611 u90 90),Z2028,Z2028⟩,⟨(R u88 Z2870 88),Z6809,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z360,(R Z4362 u126 126),Z7708,Z360⟩,⟨Z1393,(R Z5256 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R (R Z5741 u93 93) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3179 u64 64),(R (R Z6958 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4538 u93 93),(R Z7811 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,Z5353,Z1585,Z1585⟩,⟨(R u113 Z2511 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7129,Z3495,Z3495⟩⟩,⟨⟨Z1018,Z4784,Z1018,Z1018⟩,⟨Z1833,Z5495,Z1833,Z1833⟩,⟨Z2673,Z6558,Z2673,Z2673⟩,⟨Z3738,Z7417,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,Z7451,(R u65 Z27 65)⟩,⟨Z1046,Z4809,Z1046,Z1046⟩,⟨(R Z1885 u108 108),(R (R Z5532 u87 87) u93 93),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2749,(R Z6698 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z200 1),(R Z4212 u93 93),(R Z7587 u64 64),(R u1 Z200 1)⟩,⟨Z1275,(R Z5194 u87 87),Z1275,Z1275⟩,⟨(R u48 Z2060 48),(R (R Z5641 u90 90) u126 126),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2942,(R Z6855 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4424 u90 90),Z7744,(R (R Z480 u12 12) u14 14)⟩,⟨(R u124 Z1446 124),Z5281,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2301 45),Z5775,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,(R Z6997 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1631 16),(R Z5433 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2532 49),Z6334,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3570,Z7193,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,Z7475,(R u1 Z44 1)⟩,⟨Z1103,(R Z4831 u90 90),Z1103,Z1103⟩,⟨Z1944,(R Z5566 u87 87),Z1944,Z1944⟩,⟨(R Z2786 u126 126),Z6733,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),Z4256,Z7606,(R Z273 u14 14)⟩,⟨Z1316,Z5214,Z1316,Z1316⟩,⟨Z2087,Z5671,Z2087,Z2087⟩,⟨(R u107 Z3037 107),(R Z6883 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4462 u90 90) u126 126),Z7771,(R u107 (R u76 Z548 76) 107)⟩,⟨Z1490,(R Z5314 u90 90),Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z5826 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7022 u70 70),Z3337,Z3337⟩⟩,⟨⟨(R Z933 u90 90),Z4652,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5454 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z6422,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,Z7253,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3989,Z7517,(R u65 Z125 65)⟩,⟨(R Z1146 u70 70),(R Z4852 u93 93),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1994 u70 70),(R (R Z5596 u90 90) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2839 u87 87),Z6789,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z344,(R Z4326 u93 93),Z7691,Z344⟩,⟨Z1365,(R Z5238 u90 90),Z1365,Z1365⟩,⟨Z2176,(R Z5709 u93 93),Z2176,Z2176⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6937 u70 70),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4508 u126 126),Z7788,(R u45 Z634 45)⟩,⟨Z1573,(R Z5336 u87 87),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6042 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,Z7079,Z3388,Z3388⟩⟩,⟨⟨Z991,(R Z4770 u87 87),Z991,Z991⟩,⟨Z1780,Z5475,Z1780,Z1780⟩,⟨(R Z2654 u60 60),Z6526,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3690,Z7403,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4028,Z7542,(R Z167 u12 12)⟩,⟨(R u88 Z1241 88),(R Z4874 u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,(R Z5617 u90 90),Z2038,Z2038⟩,⟨(R u88 Z2876 88),Z6830,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4370 u87 87) u90 90),Z7716,(R u16 Z368 16)⟩,⟨Z1403,(R Z5260 u93 93),Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z5752 u93 93) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3183,(R Z6963 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R Z750 u47 47),(R Z4550 u93 93),Z7818,(R Z750 u47 47)⟩,⟨Z1589,(R Z5372 u93 93),Z1589,Z1589⟩,⟨(R u113 Z2515 113),(R Z6166 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4788 u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1853,Z5505,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6586,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3760,Z7421,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7437,(R u1 Z8 1)⟩,⟨(R u88 Z1028 88),(R Z4797 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1864,(R (R Z5512 u87 87) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2712 113),Z6616,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z177,Z4048,Z7552,Z177⟩,⟨(R u88 Z1246 88),Z4882,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2047,(R Z5624 u90 90),Z2047,Z2047⟩,⟨(R u88 Z2884 88),Z6839,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4380 u87 87) u93 93),(R Z7726 u64 64),(R u88 Z398 88)⟩,⟨Z1410,(R Z5267 u93 93),Z1410,Z1410⟩,⟨(R u107 Z2235 107),(R Z5759 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6970 u64 64) u70 70),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4560,(R Z7836 u64 64),(R Z774 u80 80)⟩,⟨Z1605,Z5386,Z1605,Z1605⟩,⟨(R u113 Z2521 113),Z6300,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,Z7152,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7456,(R u65 Z32 65)⟩,⟨Z1068,(R (R Z4815 u87 87) u93 93),Z1068,Z1068⟩,⟨(R u45 Z1892 45),(R (R Z5541 u87 87) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R Z6717 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),Z4224,Z7593,(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),Z5200,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2066 48),(R Z5653 u93 93),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2965,(R Z6862 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4432 u90 90),Z7750,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u124 Z1457 124),(R Z5290 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z5789,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3299,(R Z7003 u70 70),Z3299,Z3299⟩⟩,⟨⟨Z894,Z4606,Z894,Z894⟩,⟨Z1655,(R Z5439 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2553 113),(R Z6348 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3581,(R Z7214 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,Z7481,(R u65 Z69 65)⟩,⟨Z1114,(R Z4838 u93 93),Z1114,Z1114⟩,⟨Z1964,(R Z5576 u87 87),Z1964,Z1964⟩,⟨Z2807,Z6742,Z2807,Z2807⟩⟩,⟨⟨Z315,Z4274,(R Z7617 u64 64),Z315⟩,⟨Z1321,Z5221,Z1321,Z1321⟩,⟨(R Z2097 u112 112),Z5681,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3079 124),(R Z6892 u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4472 u93 93),Z7776,(R u107 Z558 107)⟩,⟨Z1524,Z5319,Z1524,Z1524⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z5841 u126 126),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3357,(R Z7029 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z958,Z4680,Z958,Z958⟩,⟨Z1755,(R Z5460 u93 93),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7263,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,(R Z3996 u87 87),Z7527,Z139⟩,⟨Z1163,Z4859,Z1163,Z1163⟩,⟨Z2003,(R (R Z5602 u90 90) u93 93),Z2003,Z2003⟩,⟨Z2852,Z6797,Z2852,Z2852⟩⟩,⟨⟨(R Z351 u87 87),Z4336,Z7700,(R Z351 u87 87)⟩,⟨Z1385,(R (R Z5245 u90 90) u126 126),Z1385,Z1385⟩,⟨Z2201,(R Z5716 u93 93),Z2201,Z2201⟩,⟨(R u45 Z3108 45),(R Z6942 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4518 u93 93),(R Z7795 u64 64),(R u109 Z659 109)⟩,⟨Z1578,(R Z5342 u90 90),Z1578,Z1578⟩,⟨(R u49 Z2496 49),(R Z6068 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,Z7090,Z3465,Z3465⟩⟩,⟨⟨Z999,Z4775,Z999,Z999⟩,⟨(R u43 Z1792 43),Z5484,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2665 124),Z6536,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3713,Z7408,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7441,(R u65 Z20 65)⟩,⟨(R u88 Z1032 88),Z4801,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1870,(R (R Z5520 u87 87) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2719 113),Z6638,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4196,(R Z7563 u64 64),(R u76 Z184 76)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z4890,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2052,(R (R Z5630 u90 90) u126 126),Z2052,Z2052⟩,⟨Z2893,Z6848,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z437 65),(R Z4398 u87 87),Z7733,(R u65 Z437 65)⟩,⟨Z1414,Z5271,Z1414,Z1414⟩,⟨(R u107 Z2239 107),Z5764,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3241,(R Z6988 u70 70),Z3241,Z3241⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4568,(R Z7845 u64 64),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5418 u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),Z6314,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z7163,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R Z7460 u64 64),(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),(R (R Z4824 u87 87) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5547 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2776,(R Z6723 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z251,Z4238,Z7598,Z251⟩,⟨Z1309,Z5207,Z1309,Z1309⟩,⟨Z2072,(R (R Z5661 u93 93) u126 126),Z2072,Z2072⟩,⟨(R (R Z2997 u90 90) u126 126),Z6870,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,(R Z4440 u90 90),Z7759,Z512⟩,⟨Z1468,Z5299,Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z5798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z7007 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z905,Z4624,Z905,Z905⟩,⟨Z1664,Z5445,Z1664,Z1664⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,Z7239,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7488 u64 64),Z88⟩,⟨(R u88 Z1123 88),Z4842,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1981,(R (R Z5587 u90 90) u93 93),Z1981,Z1981⟩,⟨Z2821,Z6758,Z2821,Z2821⟩⟩,⟨⟨Z323,(R Z4308 u126 126),(R Z7622 u64 64),Z323⟩,⟨Z1325,(R Z5225 u87 87),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5691 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3085 124),(R Z6898 u70 70),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4482,(R Z7781 u64 64),(R u76 Z605 76)⟩,⟨Z1532,(R Z5325 u126 126),Z1532,Z1532⟩,⟨(R u45 Z2335 45),Z5972,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,(R (R Z7036 u64 64) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z982,Z4692,Z982,Z982⟩,⟨Z1770,Z5465,Z1770,Z1770⟩,⟨Z2640,(R Z6448 u64 64),Z2640,Z2640⟩,⟨Z3652,(R Z7286 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z157,Z4004,Z7533,Z157⟩,⟨Z1167,Z4864,Z1167,Z1167⟩,⟨(R Z2020 u47 47),(R Z5608 u90 90),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6803,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),Z4348,Z7705,(R u16 Z355 16)⟩,⟨Z1390,Z5249,Z1390,Z1390⟩,⟨(R Z2205 u108 108),(R Z5724 u93 93),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u109 Z3145 109),(R Z6949 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4526 u93 93),Z7803,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1582,(R (R Z5350 u90 90) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R Z6078 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7102,Z3489,Z3489⟩⟩,⟨⟨Z1009,Z4780,Z1009,Z1009⟩,⟨(R u107 Z1827 107),Z5490,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,Z6548,Z2670,Z2670⟩,⟨Z3722,Z7413,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7445,(R u65 Z24 65)⟩,⟨Z1039,Z4805,Z1039,Z1039⟩,⟨Z1879,(R Z5528 u87 87),Z1879,Z1879⟩,⟨Z2731,(R Z6686 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z190,Z4206,Z7579,Z190⟩,⟨Z1255,Z4900,Z1255,Z1255⟩,⟨Z2056,(R (R Z5636 u90 90) u126 126),Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z6852,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4416 u87 87) u126 126),Z7739,Z455⟩,⟨(R Z1434 u12 12),Z5277,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u43 Z2244 43),Z5770,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3255,(R Z6993 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4582 u126 126),(R Z7851 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5425 u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z6326,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3557,(R Z7169 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7467 u64 64),(R u1 Z41 1)⟩,⟨Z1100,(R Z4828 u90 90),Z1100,Z1100⟩,⟨(R u109 Z1936 109),(R Z5555 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2783,(R Z6727 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z270,Z4250,Z7602,Z270⟩,⟨Z1313,(R Z5211 u93 93),Z1313,Z1313⟩,⟨Z2081,Z5666,Z2081,Z2081⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6875,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4448 u90 90),(R Z7768 u64 64),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1487,Z5309,Z1487,Z1487⟩,⟨(R u109 Z2322 109),Z5817,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7015 u64 64) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R Z930 u90 90),(R Z4644 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5450,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7247 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,Z7512,(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),Z4848,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1991 u70 70),(R Z5591 u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2836 u87 87),Z6785,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z333,(R Z4320 u90 90),(R Z7632 u64 64),Z333⟩,⟨Z1360,(R Z5235 u90 90),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5704,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3093 124),(R Z6933 u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4498,Z7785,(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u78 Z1559 78),(R (R Z5329 u87 87) u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6012,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩,⟨⟨Z986,(R Z4732 u126 126),Z986,Z986⟩,⟨Z1775,(R Z5471 u126 126),Z1775,Z1775⟩,⟨Z2651,Z6504,Z2651,Z2651⟩,⟨Z3680,Z7398,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,Z4012,Z7537,Z164⟩,⟨(R u88 Z1238 88),Z4869,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2029,(R Z5613 u90 90),Z2029,Z2029⟩,⟨Z2872,Z6811,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z362 16),(R Z4364 u126 126),Z7709,(R u16 Z362 16)⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨(R u43 Z2217 43),(R Z5742 u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3180 u64 64),(R Z6960 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4540 u93 93),(R Z7814 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1586,Z5362,Z1586,Z1586⟩,⟨(R u113 Z2512 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7138,Z3496,Z3496⟩⟩,⟨⟨Z1019,(R Z4785 u87 87),Z1019,Z1019⟩,⟨Z1837,(R Z5497 u126 126),Z1837,Z1837⟩,⟨(R u124 Z2674 124),Z6562,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3756,Z7418,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7452 u64 64),(R u65 Z28 65)⟩,⟨Z1063,(R Z4811 u126 126),Z1063,Z1063⟩,⟨(R Z1887 u108 108),(R (R Z5533 u87 87) u93 93),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2750,(R Z6710 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z4214,Z7588,(R u1 Z206 1)⟩,⟨Z1276,(R Z5195 u90 90),Z1276,Z1276⟩,⟨Z2061,(R Z5642 u90 90),Z2061,Z2061⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4426 u90 90) u93 93),Z7745,(R Z484 u14 14)⟩,⟨(R u76 Z1447 76),(R Z5283 u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2309 45),(R Z5777 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3262,(R Z6999 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4592,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1637 16),(R Z5434 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2549 113),Z6336,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,Z7194,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7477,(R u1 Z45 1)⟩,⟨Z1104,(R Z4832 u90 90),Z1104,Z1104⟩,⟨Z1955,(R Z5568 u87 87),Z1955,Z1955⟩,⟨Z2787,Z6734,Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4258 u87 87),Z7608,Z300⟩,⟨Z1317,Z5215,Z1317,Z1317⟩,⟨Z2088,Z5672,Z2088,Z2088⟩,⟨(R u107 Z3041 107),(R Z6886 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4464 u90 90) u126 126),Z7772,(R u107 Z551 107)⟩,⟨Z1519,Z5315,Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z5827,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z7023 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R Z934 u90 90),(R Z4666 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5455 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,Z7255,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,Z7520,(R u65 Z126 65)⟩,⟨Z1159,(R Z4853 u93 93),Z1159,Z1159⟩,⟨(R Z1995 u70 70),(R Z5597 u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2840,Z6790,Z2840,Z2840⟩⟩,⟨⟨(R Z347 u87 87),(R Z4328 u93 93),Z7693,(R Z347 u87 87)⟩,⟨Z1371,(R Z5239 u90 90),Z1371,Z1371⟩,⟨Z2177,(R Z5710 u93 93),Z2177,Z2177⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6938 u70 70),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4513 u93 93),(R Z7790 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1574,(R (R Z5338 u87 87) u126 126),Z1574,Z1574⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z6044 u70 70),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨Z3412,(R Z7081 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z992,(R Z4771 u90 90),Z992,Z992⟩,⟨Z1781,Z5477,Z1781,Z1781⟩,⟨(R u124 Z2659 124),Z6528,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3691,Z7404,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4036,Z7543,(R u76 Z172 76)⟩,⟨(R u88 Z1242 88),Z4875,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2041,(R Z5618 u90 90),Z2041,Z2041⟩,⟨(R u88 Z2879 88),Z6831,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4372 u87 87) u90 90),Z7720,(R u16 Z371 16)⟩,⟨Z1404,(R Z5261 u93 93),Z1404,Z1404⟩,⟨(R (R u43 Z2225 43) u47 47),Z5753,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3184 u64 64),(R Z6965 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z764,(R Z4552 u93 93),(R Z7822 u64 64),Z764⟩,⟨Z1590,Z5376,Z1590,Z1590⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7142,Z3505,Z3505⟩⟩,⟨⟨Z1024,Z4789,Z1024,Z1024⟩,⟨Z1856,(R Z5508 u126 126),Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z6588,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3761,(R Z7422 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34528 ok34528)
