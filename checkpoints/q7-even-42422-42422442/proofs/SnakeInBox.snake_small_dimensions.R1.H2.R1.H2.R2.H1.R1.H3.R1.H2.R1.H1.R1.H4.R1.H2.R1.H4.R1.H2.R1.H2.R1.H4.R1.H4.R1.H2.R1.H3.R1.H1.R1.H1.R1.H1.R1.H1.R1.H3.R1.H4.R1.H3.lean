import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 134152364916786) (lf 57349)) (node (lf 10994736873683535806474) (lf 9150539907251877609496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16175079633) (lf 139650191573046) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 7231862342004387381256) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13490266249) (lf 138551552344092) (lf 13490266249) (lf 13490266249)) (node (lf 105015642841239) (lf 954868679756480540) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 9371900852629469298742) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 114358605185036) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 1080971125838446656) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833759) (lf 136350046027806) (lf 140200551833759) (lf 140200551833759)) (node (lf 8302034753247350751392) (lf 1080977167783411788) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555360443678942) (lf 134150351650836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105014166282391) (lf 92369177608216) (lf 105014166282391) (lf 105014166282391)) (node (lf 128106595131529) (lf 9150404808059149271080) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 134151156957267) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 7674611236765148987428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3391869) (lf 13154877508) (lf 1597587)) (node (lf 95119232770189) (lf 900806791724777500) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206597) (lf 14227767372) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662138960) (lf 8781695088973470040072) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 42334217805837) (lf 1144021519011135528) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136297) (lf 131948912148508) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 1008911876090331200) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 738678309751390228) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10268893331) (lf 139651063988300) (lf 10268893331) (lf 10268893331)) (node (lf 614467) (lf 8855301933377975222302) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9372081009808703979598) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 11141382182) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079192) (lf 105563317338136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535388872717) (lf 1080956277062467624) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 950373882530496562) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391821) (lf 1098981674178215972) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 114362363281476) (lf 10000375941)) (node (lf 16174653609) (lf 1116985074618007580) (lf 16174653609) (lf 16174653609)) (node (lf 581655) (lf 139652204838996) (lf 581655) (lf 581655)) (node (lf 8121131123) (lf 1044923083876270092) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706439) (lf 15033720928) (lf 13892706439) (lf 13892706439)) (node (lf 12685041819) (lf 1144046255204073500) (lf 12685041819) (lf 12685041819)) (node (lf 9224371956932425629850) (lf 8855446067257749012544) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 8707601874500905631764) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560988168) (lf 1144046259834699888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 954873085387358340) (lf 9150512888952648220702) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 1004392885984198664) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 129753110380600) (lf 3391773) (lf 3391773))) (node (node (lf 1026915284114751620) (lf 8855256894083166552088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644900102929432590) (lf 116559775957036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 129757338894444) (lf 16040943787) (lf 16040943787)) (node (lf 3473749) (lf 104464745218086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852209157) (lf 107215269134364) (lf 40133852209157) (lf 40133852209157)) (node (lf 3422855189) (lf 15033171996) (lf 3422855189) (lf 3422855189)) (node (lf 2023575) (lf 8855301946572114755638) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 8707664920497642422284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319049) (lf 107214598144054) (lf 1319049) (lf 1319049)) (node (lf 139101174472877) (lf 6715389548831227346974) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 8855365006862502707272) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 1071938082557067284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579275) (lf 1134990677302804504) (lf 10671579275) (lf 10671579275)) (node (lf 57729259987013) (lf 100066832859176) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 14966423564) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 13959954512) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 8265096202707324796972) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 16376291444) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490145) (lf 107763548586026) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1540152) (lf 1138821)) (node (lf 15771984011) (lf 9298167903037351002136) (lf 15771984011) (lf 15771984011)) (node (lf 679955) (lf 116561118134336) (lf 679955) (lf 679955)) (node (lf 1080995317913796814) (lf 91268592222216) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885787659) (lf 819744752982736926) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161190) (lf 1135012667535654940) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 9298276005921082507318) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 130851279847436) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558434312338) (lf 1144021520621748288) (lf 116558434312338) (lf 116558434312338)) (node (lf 175926223028280) (lf 7379517371482252951582) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 1135030259721961548) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 103365100175396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843072142) (lf 8855193843688383250456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262138234951729288) (lf 864783492532666408) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 122606552809508) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 9002812838871671652388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1098992670905106512) (lf 1409359877)) (node (lf 11611185293) (lf 1008893184392282140) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406084) (lf 16912449612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 846754804666581004) (lf 16175194345) (lf 16175194345))) (node (node (lf 11610988683) (lf 13087719478) (lf 11610988683) (lf 11610988683)) (node (lf 8120705081) (lf 1080977167783411740) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 1144019866924712000) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 87970862792724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546515) (lf 1080980471888609364) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9371954912317672259668) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 1044928582776586282) (lf 3162383) (lf 3162383))) (node (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 8855446054063609479208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579047833768) (lf 14161510456) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539277) (lf 8707800041680603316260) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 107212584878104) (lf 130855037943876) (lf 13221666949)) (node (lf 1581225) (lf 900814488306286620) (lf 1581225) (lf 1581225)) (node (lf 1827033) (lf 139653010145376) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 738667308461096972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171597) (lf 16107044931) (lf 1171597) (lf 1171597)) (node (lf 12819259563) (lf 92369580261406) (lf 12819259563) (lf 12819259563)) (node (lf 8389402717) (lf 9150666030031676768320) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 765693304271880212) (lf 2056435) (lf 2056435))) (node (node (lf 7969714099905612644488) (lf 756688302966538264) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 9298113863140357341214) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 122604673761288) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 114361827065936) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 7379562404179991855128) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532684431) (lf 138550008840236) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 1827004) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408215) (lf 801734195918815274) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152082650513412) (lf 13086851100) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852204069) (lf 17046683676) (lf 7852204069) (lf 7852204069)) (node (lf 5973385289) (lf 900819986133090358) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982863572) (lf 9395699724) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 936836692953890952) (lf 1116992774085738550) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 69823350956087) (lf 8264916051025648255006) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 9298113886230101524552) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703836) (lf 1098981673104474132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1279038238836817932) (lf 86871619387416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 116559507521576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 116011094409236) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1099008062188847212) (lf 3195179) (lf 3195179))) (node (node (lf 57728185999369) (lf 927825091357147160) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 9371954890327439704108) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 720654014831771656) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 129753781469226) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1098992666072973368) (lf 1138823)) (node (lf 59926403964965) (lf 9372026936926361485336) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 936852085713534984) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1144003926154002462) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 954873077803057180) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 7600959383852160712768) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 846767998940528654) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 21475369016) (lf 9150404802561591132190) (lf 21475369016) (lf 21475369016)) (node (lf 1925349) (lf 1135043453861691468) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1098968479770247204) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302231115) (lf 8855301938875533361192) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 1044957720103157796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 1062939679261130788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 15570796648) (lf 2483134469)) (node (lf 15906218125) (lf 1144001175226662940) (lf 15906218125) (lf 15906218125)) (node (lf 9003002017000365523092) (lf 131955220676686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 81373255860236) (lf 16175145169) (lf 16175145169))) (node (node (lf 43432789794827) (lf 13423370312) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737953443865) (lf 1117009263874179100) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 9150512907644345892928) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 1062937482922655764) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282159239) (lf 1144030866671910996) (lf 12282159239) (lf 12282159239)) (node (lf 46734412128261) (lf 9298059819944828796958) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 9372081013107238862932) (lf 7852597349) (lf 7852597349)) (node (lf 3326223) (lf 97867272749106) (lf 3326223) (lf 3326223))) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 9298239969427482083368) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 122609505796152) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 129753378816036) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 1135014318682636312) (lf 129756331606096) (lf 2617319431)) (node (lf 131954281644200) (lf 1116987273641295900) (lf 131954281644200) (lf 131954281644200)) (node (lf 1728711) (lf 138555109113976) (lf 1728711) (lf 1728711)) (node (lf 8389566565) (lf 90169349013516) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071631) (lf 16912449571) (lf 14027071631) (lf 14027071631)) (node (lf 1126004373065187498) (lf 756691603917439006) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820701) (lf 9372062987713613070400) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 8707664924895688933396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972865490711117960) (lf 864774695634042904) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217785703672605851654) (lf 9371954882630858309662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 950340894631034892) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 1540256) (lf 3473695) (lf 3473695))) (node (node (lf 1035920284480454790) (lf 8265006119719660945432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125265038) (lf 9371765739143089799212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 14161576004) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 1098971775351849002) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10268778631) (lf 116561319460892) (lf 10268778631) (lf 10268778631)) (node (lf 1387172460663029780) (lf 954863182198259740) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8120967257) (lf 9371846809433940754486) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 1062952875548573708) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8707800032884510294036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164980977407000588) (lf 711652309108768792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 138549740404776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 14161182740) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 16375873652) (lf 3391797) (lf 3391797))) (node (node (lf 128104447402121) (lf 1143997876692156440) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595529) (lf 105565330604086) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 765699906710355976) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309929) (lf 1098976173398360114) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 15838576696) (lf 1204363)) (node (lf 12684992683) (lf 756691601501437980) (lf 12684992683) (lf 12684992683)) (node (lf 102762089264516544363790356) (lf 131954818023496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 107761266884616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 864783498371137576) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 1144024264971190300) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 9298059838636526469184) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164280) (lf 1044938477173276686) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 113262784528460) (lf 3691192343) (lf 3691192343)) (node (lf 106115624304800) (lf 864777994974527518) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 8855446074954330406990) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 91270202982438) (lf 3211529) (lf 3211529))) (node (node (lf 12953329817) (lf 8264916047727113371672) (lf 12953329817) (lf 12953329817)) (node (lf 15772246155) (lf 8265042157312772997160) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 14161362986) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424585) (lf 936852087592583204) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9463472261) (lf 107213658325027) (lf 16376103028) (lf 9463472261)) (node (lf 130304812884109) (lf 900812289282998300) (lf 130304812884109) (lf 130304812884109)) (node (lf 974937) (lf 123159530176596) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 87970325921804) (lf 16846315699) (lf 16846315699))) (node (node (lf 1216014782356905990) (lf 14227767331) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12819341491) (lf 1135030259721961500) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 8855392024062220468288) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 6272631656766815633428) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330428896601853558792) (lf 1135030264486920288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115943859833552900) (lf 1116979577060163614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 9372063014101892137072) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 1098976176351641650) (lf 3473689) (lf 3473689))) (node (node (lf 774711505958748292) (lf 819738700165857304) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 61028197523471) (lf 105564659515436) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 1826872) (lf 15906726091) (lf 15906726091)) (node (lf 3342673) (lf 11140530214) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 548892) (lf 134155988795496) (lf 11208351879)) (node (lf 1089971177395601554) (lf 13422362652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 864791189114060854) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 765688906225369100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14026907785) (lf 17047249022) (lf 14026907785) (lf 14026907785)) (node (lf 1126004372394033306) (lf 9150341752166807830558) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101305045) (lf 1080973869248512072) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 855765297222058004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 954846689523630104) (lf 1946378251) (lf 1946378251)) (node (lf 15503843527) (lf 9298275992726942973982) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 122608164110348) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 1098986071956291652) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 9371810764144247308312) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412365) (lf 9371846803936382615596) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 15839420524) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 1044938479052324906) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520453) (lf 136347495194652) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855638) (lf 1144014369366392860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 9371873831031705026614) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 7674728317161321299980) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 927847081589628992) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117023) (lf 113260301500446) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 9372026963314640552008) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 127553281785876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 8855148807692109463576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614661) (lf 819747496258879528) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 14966587448) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 91270471270436) (lf 3350935) (lf 3350935))) (node (node (lf 15637749897) (lf 9298086838244058185752) (lf 15637749897) (lf 15637749897)) (node (lf 16174948559) (lf 123157516910646) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 1044923083607834632) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244399) (lf 104465550524466) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 104466221613112) (lf 90117)) (node (lf 1342130965958639626) (lf 9298113859841822457880) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1080987069898670280) (lf 109964048269376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 8781388844198808289288) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 110512261243017) (lf 139651063988252) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322675) (lf 1008911876090232860) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272265) (lf 9150593966940080570422) (lf 15101272265) (lf 15101272265)) (node (lf 16712130743) (lf 127552744914956) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 1135014321366990912) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019871287656606) (lf 138549069316126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764448) (lf 1117009263874179148) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443547838) (lf 747687708834709540) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191075032088930599054) (lf 6715371531134182948888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 9297978760649094119464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 1310803) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506497) (lf 93469494558756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1044949475376562256) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 86866519113756) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330671253) (lf 15033172044) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527921232) (lf 127552476479496) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9887652997285959254020) (lf 13087637548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524279136281) (lf 136347495530524) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 1080969471202000960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933528) (lf 747685509006147604) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671562903) (lf 1008922871206674467) (lf 10671562903) (lf 10671562903)) (node (lf 1614019) (lf 9150449838557864919070) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8855446078252865290324) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 93469226237994) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1134999473396219944) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 1044951123972915250) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440973) (lf 12617809956) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 127556503011396) (lf 11074117765)) (node (lf 1581229) (lf 1134999473395925020) (lf 1581229) (lf 1581229)) (node (lf 974871) (lf 131956428636256) (lf 974871) (lf 974871)) (node (lf 8389566579) (lf 1062937482385784844) (lf 8389566579) (lf 8389566579))) (node (node (lf 13892837519) (lf 15033983072) (lf 13892837519) (lf 13892837519)) (node (lf 16845873331) (lf 1135043453861691420) (lf 16845873331) (lf 16845873331)) (node (lf 1810525) (lf 9150593972437638709312) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 9002749779680795328532) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560971784) (lf 1144050655733727352) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1026930679425286276) (lf 9371873817837565493278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1004393985495842824) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 134151156957240) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 123156845821996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 130856850522222) (lf 15772246187) (lf 15772246187)) (node (lf 3490133) (lf 8560226090190170095654) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 109964249595932) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852154917) (lf 16107044892) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002143725928598) (lf 9150449851752004452406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461525) (lf 97865930522636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14027071625) (lf 954870335600754742) (lf 14027071625) (lf 14027071625)) (node (lf 138551351550124) (lf 7379472335485979164702) (lf 138551351550124) (lf 138551351550124)) (node (lf 778319) (lf 9371873840927309676616) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 1098959680723943444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302683) (lf 1143997876691763224) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 105564391079976) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 14966439950) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 1062977066146562152) (lf 3309863) (lf 3309863))) (node (node (lf 31338833158153) (lf 9150485864056349065240) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 8855392013067104190508) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 16376389748) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3514795) (lf 8707800044979138199594) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1098982770468175928) (lf 1204357)) (node (lf 1053936882281627786) (lf 9371954879332323426328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 123158187999296) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 93467615510536) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2885804043) (lf 954852741804097566) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161174) (lf 1144019866924613660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 9372062982216054931510) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 134149814779916) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 109964249628744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028280) (lf 819741998700740638) (lf 175926223028280) (lf 175926223028280)) (node (lf 876647) (lf 1144037459110920268) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 882795697656070180) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 9150341748868272947224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 7600923341861002149928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 122608164306980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 97867541135396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 13960183888) (lf 2483101701)) (node (lf 15906218149) (lf 1080950779503951900) (lf 15906218149) (lf 15906218149)) (node (lf 8117540287063797563540) (lf 17046683724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194321) (lf 720657313635139596) (lf 16175194321) (lf 16175194321))) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 3825541145) (lf 1117005965339246620) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 7822347334334842257472) (lf 2056413) (lf 2056413)) (node (lf 136905708339416) (lf 103364831641620) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12282159251) (lf 1135023667417153620) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 8265042151815214858270) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 9150666041026793046100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 1062942981286101034) (lf 3211535) (lf 3211535))) (node (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 9150593959243499175976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 14966816824) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359055) (lf 114360215797796) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 134153572876356) (lf 13221798021)) (node (lf 16174817449) (lf 94563100622876) (lf 16174817449) (lf 16174817449)) (node (lf 1777863) (lf 136355548954736) (lf 1777863) (lf 1777863)) (node (lf 8389599349) (lf 846766899294666764) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805698697) (lf 16107724912) (lf 10805698697) (lf 10805698697)) (node (lf 12819194011) (lf 6715371534432717832222) (lf 12819194011) (lf 12819194011)) (node (lf 6510321693) (lf 9298239982621621616704) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 9002776801278559600660) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134356) (lf 774702701744455704) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5302198343) (lf 9371900839435329765406) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 116011094310920) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 127555966599272) (lf 3359007) (lf 3359007))) (node (node (lf 127005875298439) (lf 864774696439644184) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297862) (lf 139649520484396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 14161526846) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 8707664936990316838954) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 116553869975580) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852204053) (lf 864791188308672540) (lf 7852204053) (lf 7852204053)) (node (lf 8120901717) (lf 8265042165009354391606) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004498644) (lf 882808890453426188) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 8855211861385427648542) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 9371900862525073948744) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703804) (lf 12617678868) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164980977407000588) (lf 6715326495137909162008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 123156577386536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 950367283447365652) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 15839002732) (lf 3244331) (lf 3244331))) (node (node (lf 11342766245) (lf 1080947480969445400) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632502292552) (lf 9150666019036560490540) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826572574827) (lf 81372987424776) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342691) (lf 130853293113386) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 13959299128) (lf 1204359)) (node (lf 59926403964941) (lf 9298275989428408090648) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 1044938476770623496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 3825655849) (lf 1080973869248479260) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 7822320312737077985344) (lf 1007709) (lf 1007709)) (node (lf 66528440393785) (lf 846770197963816974) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910035) (lf 1080973874818842696) (lf 1677910035) (lf 1677910035)) (node (lf 12953575613) (lf 9297978755151535980574) (lf 12953575613) (lf 12953575613)) (node (lf 1990885) (lf 1144050653250650188) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 11007164452) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 6715389545532692463640) (lf 12953329823) (lf 12953329823)) (node (lf 99740291179273090748661770) (lf 9150449844055423057960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 14161313828) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 1098968476816965668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 1071986466303623276) (lf 4630618117)) (node (lf 103915460010125) (lf 11274616860) (lf 103915460010125) (lf 103915460010125)) (node (lf 729171) (lf 136353267253326) (lf 729171) (lf 729171)) (node (lf 1085498367919587536) (lf 738678309214519308) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 43432789794823) (lf 1335372) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023593) (lf 1135023662652096540) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 9298086860234290741312) (lf 1826971) (lf 1826971)) (node (lf 8389615731) (lf 1071944682177413140) (lf 8389615731) (lf 8389615731))) (node (node (lf 6715326495144419672198) (lf 1080987068958376032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926090784102505085681668) (lf 9371846796239801221150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 9298276029010826690656) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 103366039699506) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 61028331806795) (lf 9298275998224501112872) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960491) (lf 127557509644344) (lf 7449960491) (lf 7449960491)) (node (lf 3490127) (lf 130852890460196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617368583) (lf 1144021517937393688) (lf 130855843250256) (lf 2617368583)) (node (lf 1466419) (lf 1144008871808172060) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 139654620758136) (lf 2023635) (lf 2023635)) (node (lf 8389566549) (lf 846767998806310924) (lf 8389566549) (lf 8389566549))) (node (node (lf 1712271) (lf 16912769148) (lf 1712271) (lf 1712271)) (node (lf 1126004373065187482) (lf 7822176178857304195102) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369933) (lf 9372081002112122585152) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 9002812830075578630164) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 900803493189877784) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 9150666011339979096094) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 950357387305697292) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 12751994942) (lf 3490079) (lf 3490079))) (node (node (lf 8486322021408760414342) (lf 8855301930079440338968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 8265042159511796252716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 14966980688) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 11408965674) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342520455) (lf 131948911812636) (lf 11342520455) (lf 11342520455)) (node (lf 1387172460662915092) (lf 1008906378532012060) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 6510288921) (lf 1008906378532192310) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 1071960074803331084) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 105564055633984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114341567) (lf 105563719991326) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 9371954905720602493000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139544861982818492) (lf 8781587009179482718228) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1279072873654419468) (lf 7600770210677578252312) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527523827993837576) (lf 139649252048936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642343) (lf 14966489108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506485) (lf 846768000416923684) (lf 3506485) (lf 3506485))) (node (node (lf 11342749833) (lf 7822347312344609701912) (lf 11342749833) (lf 11342749833)) (node (lf 14027448521) (lf 12214435894) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324303) (lf 87970057486344) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342697) (lf 11945836594) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 16375513144) (lf 1335435)) (node (lf 11611234445) (lf 10603446300) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 138551887888456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 8560226073697495678984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 900827139132686376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558553) (lf 113254932774940) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 9371846814931498893376) (lf 679963) (lf 679963)) (node (lf 13872496543863466033208) (lf 1062952875682791438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080563219) (lf 116561319460940) (lf 2080563219) (lf 2080563219)) (node (lf 1597507) (lf 7600923336363444011038) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 9150666037728258162766) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 103365234393126) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 9150359763266782461976) (lf 15100813465) (lf 15100813465)) (node (lf 1053955576127045770) (lf 9298059825442386935848) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803241) (lf 14966669354) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457353) (lf 1044938478649671716) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 1597475) (lf 129755123646526) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 92364077334556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729111) (lf 131955623329876) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 103364831576076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480971) (lf 14228414548) (lf 10671480971) (lf 10671480971)) (node (lf 12819341483) (lf 1144037459110920220) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 9150539929242110165056) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 6567779561946705330196) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330573011789929414664) (lf 1144037463741677664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377215173) (lf 1134993975838081054) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 11946688562) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284316102818) (lf 7600878297068635340824) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100949364644900102929465414) (lf 109962706092076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 116011631607876) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 882808892198256678) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208417415) (lf 1597468) (lf 130857722298476) (lf 11208417415)) (node (lf 3825623077) (lf 622620) (lf 3825623077) (lf 3825623077)) (node (lf 1826967) (lf 7600923349557583544374) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 846770197829599244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319053) (lf 864791194952532022) (lf 1319053) (lf 1319053)) (node (lf 12953559213) (lf 9297915704756752678942) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1117002666804346952) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 882786895388934164) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2080595987) (lf 1008889885857382424) (lf 2080595987) (lf 2080595987)) (node (lf 13893165191) (lf 9372080983420424912926) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 950367282910494732) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 13154648132) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 900803493458673688) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434573) (lf 1008900880974053420) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 15839518828) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408225) (lf 1062952877561839658) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 136347495456796) (lf 13490004101) (lf 13490004101)) (node (lf 93696104703966975552176150) (lf 900825483422728220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 8265096208204882935862) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 8707745985290935238668) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704458261) (lf 954870336271843392) (lf 5704458261) (lf 5704458261)) (node (lf 12819292319) (lf 116558836432926) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 9298276015816687157320) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 9003074038853966594068) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 9150296712871999160344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147973) (lf 7600878305864728363048) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 14161510560) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 6567806592340562624548) (lf 3375425) (lf 3375425))) (node (node (lf 1044928033423917192) (lf 9371873814539030609944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353737) (lf 131953610063926) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1062937482117349384) (lf 132507192090831) (lf 132507192090831)) (node (lf 3342703) (lf 9002947954557074407474) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 129754989428792) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 9371900836136794882072) (lf 11611234443) (lf 11611234443)) (node (lf 696403) (lf 12885524544) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 90169080578056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7379454317793297612932) (lf 10940039198) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 135801968418983) (lf 1080969471201902620) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950553) (lf 9298167919530025418806) (lf 16711950553) (lf 16711950553)) (node (lf 17114783987) (lf 9003074034455920082956) (lf 17114783987) (lf 17114783987))) (node (node (lf 83572884127876) (lf 1144019866924613667) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 139648580960286) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 1080987063388209228) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555359906676926) (lf 765702107344224292) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140627843104918) (lf 7084306412609045069848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 9371765736944066543656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 1728672) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 801730897383931940) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1062963873886077008) (lf 1089541)) (node (lf 130303739125901) (lf 927828389891653660) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206549) (lf 16107044940) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 129751499767816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797112474035109892) (lf 12214255651) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362543145) (lf 138546787221532) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 1116998268757835840) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 765699907515662356) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10268893319) (lf 1008922871206674499) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 9298023791147809767454) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9150593983432754987092) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 103365502828586) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 10201169944) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 9298113868637915480104) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 14161428530) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 104464611000356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 8781713136357328388164) (lf 13221601413)) (node (lf 16174817453) (lf 1144006672784883740) (lf 16174817453) (lf 16174817453)) (node (lf 103367511432038938879508502) (lf 136354475212896) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679253) (lf 10738565132) (lf 7852679253) (lf 7852679253))) (node (node (lf 927828394254614662) (lf 16107044899) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12684976283) (lf 1144050653250650140) (lf 12684976283) (lf 12684976283)) (node (lf 6510321749) (lf 9298167925027583557696) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 90169885884436) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954912905) (lf 1144052856904466556) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 950357387037261832) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1310776) (lf 3473693) (lf 3473693))) (node (node (lf 10847144904496058220550) (lf 9297978751853001097240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967695) (lf 131952938975276) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 134154580099188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539285) (lf 8781695105466144456742) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740061028098481635332) (lf 5100560412) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852154901) (lf 16643981340) (lf 7852154901) (lf 7852154901)) (node (lf 1777753) (lf 9298023804341949300790) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513108) (lf 103363488710668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1712265) (lf 1008913531129298998) (lf 1712265) (lf 1712265)) (node (lf 1564735) (lf 774706002426953758) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8265096218100487585864) (lf 1040479) (lf 1040479)) (node (lf 139104664395965) (lf 9932570644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269907) (lf 6198817661073102192664) (lf 1269907) (lf 1269907)) (node (lf 57729259986953) (lf 11274911784) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 950350790772703252) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 1099005863165591656) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 9298059816646293913624) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418185) (lf 9150539918246993887276) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399415980) (lf 720652915320127496) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3539297) (lf 114360618450986) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 12751192120) (lf 1335429)) (node (lf 1417261) (lf 9150666008041444212760) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 9127264264) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10403029131) (lf 954870333990141982) (lf 10403029131) (lf 10403029131)) (node (lf 1107986125593821334) (lf 109956263641116) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 9372080996614564446262) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 747685508603494414) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 927851487487967304) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369022) (lf 7822239229252087496734) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 1135039055815114828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 936838893184614436) (lf 3293443) (lf 3293443))) (node (node (lf 10805829785) (lf 9297915701458217795608) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443753096) (lf 7822284270745919422504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 950373881590972452) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 103365099323428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1062977068025610344) (lf 4630585349)) (node (lf 12684992653) (lf 1116979577059786780) (lf 12684992653) (lf 12684992653)) (node (lf 9003002018649834406036) (lf 116562057658446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 6051198665889813790732) (lf 16175177961) (lf 16175177961))) (node (node (lf 94567463469188) (lf 13087801408) (lf 94567463469188) (lf 94567463469188)) (node (lf 8120639529) (lf 1135020364117164060) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 8265069192104676802624) (lf 1810587) (lf 1810587)) (node (lf 136905574121688) (lf 882793497827508244) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10671546503) (lf 1144030862041055267) (lf 10671546503) (lf 10671546503)) (node (lf 55530505183301) (lf 8855337962174994251806) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 9298239993616737894484) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 1098971778305130538) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 100344827939107644646129676) (lf 9298167911833444024360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 116011630624824) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 8781695104366632828964) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 1008913529116033048) (lf 8707908152260916215888) (lf 7231862348606289805445)) (node (lf 1974441) (lf 1008900880973791260) (lf 1974441) (lf 1974441)) (node (lf 2023641) (lf 138554572243056) (lf 2023641) (lf 2023641)) (node (lf 8121131109) (lf 7231862344203410636812) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171593) (lf 16644333688) (lf 1171593) (lf 1171593)) (node (lf 16845889707) (lf 7084306415907579953182) (lf 16845889707) (lf 16845889707)) (node (lf 6241820749) (lf 9372026958916594040896) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 801722101290909716) (lf 2072701) (lf 2072701))) (node (node (lf 972861642219094152) (lf 10200776728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6912811079) (lf 9150593953745941037086) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 1044957718224109576) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 129754989854828) (lf 3408159) (lf 3408159))) (node (node (lf 819747502366670982) (lf 7600923333064909127704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8191291231262545068174) (lf 7379517379178834346028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 14966833214) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490135) (lf 9002812842170206535722) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152083657170950) (lf 116559171977244) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7852040213) (lf 900819985864507420) (lf 7852040213) (lf 7852040213)) (node (lf 5973385241) (lf 9150485880549023481910) (lf 5973385241) (lf 5973385241)) (node (lf 1135041812513980628) (lf 936852085981970444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422724115) (lf 1135014320695902262) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 9150359766565317345310) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 8855446071655795523656) (lf 2089183) (lf 2089183)) (node (lf 1139548161054572732) (lf 7674728321559367811092) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1279072873654468628) (lf 7084261376612771282968) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874249) (lf 131952670539816) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1044951121959649300) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1099009161700474990) (lf 3309867) (lf 3309867))) (node (node (lf 11342766217) (lf 1116976278525280280) (lf 11342766217) (lf 11342766217)) (node (lf 12396716465226540220488) (lf 9372026947921477763116) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856929871) (lf 738678308946083848) (lf 62129856929871) (lf 62129856929871)) (node (lf 3178857) (lf 134151828045866) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 15570108472) (lf 1335431)) (node (lf 59926403915789) (lf 9372062965723380514840) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 13422395464) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 12617580552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 13087604776) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 1117002666804314140) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 8855337980866691924032) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 93468018163726) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080579607) (lf 1135017070347386952) (lf 2080579607) (lf 2080579607)) (node (lf 12953575585) (lf 9371765731446508404766) (lf 12953575585) (lf 12953575585)) (node (lf 1876163) (lf 1144052852273938508) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 765703206855852070) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 774702703892070424) (lf 15100813471) (lf 15100813471)) (node (lf 15772278987) (lf 9371810772940340330536) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 14966620196) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375433) (lf 11006312484) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 15839232108) (lf 4630683653)) (node (lf 130304812884133) (lf 819747494782369820) (lf 130304812884133) (lf 130304812884133)) (node (lf 778329) (lf 138552290541646) (lf 778329) (lf 778329)) (node (lf 7852679219) (lf 747685508469276684) (lf 7852679219) (lf 7852679219))) (node (node (lf 1215988393071165446) (lf 1597516) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524816023577) (lf 1144030862041055260) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 9371873836529263165504) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 1098966279941685268) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 1135030259721961507) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 927828389892030494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9372081019704308629600) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 1044932980823097394) (lf 3408153) (lf 3408153))) (node (node (lf 3020234789) (lf 7084369463003828371480) (lf 3020234789) (lf 3020234789)) (node (lf 61028331806735) (lf 9372080988917983051816) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 127558314950712) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 134151425392676) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 286748) (lf 129757942218856) (lf 4765048839)) (node (lf 12282388627) (lf 12214255644) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 139654889193596) (lf 1728663) (lf 1728663)) (node (lf 7852564565) (lf 91268860657676) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805682313) (lf 16913031292) (lf 10805682313) (lf 10805682313)) (node (lf 1126004373065121946) (lf 8264898036627138740254) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241755165) (lf 927851479636213832) (lf 6241755165) (lf 6241755165)) (node (lf 1711436586065756252) (lf 97866467393556) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080612379) (lf 83567984214040) (lf 2080612379) (lf 2080612379)) (node (lf 15503794375) (lf 9298239963929923944478) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 116007872430092) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 936856485370658884) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 9150449835259330035736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 8855337969871575646252) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 15571083368) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440987) (lf 882808892466692138) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110511187370119) (lf 131948912074780) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 1116992771199516700) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1135007169977614390) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 1098981672567603212) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 107215269232704) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 109961766567966) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 9150666034429723279432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 9002947938064399990804) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 7084369471799921393704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 122606553661476) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522869) (lf 7674593222366639472676) (lf 3522869) (lf 3522869))) (node (node (lf 15637749925) (lf 8855364980474223640600) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353743) (lf 113261912113206) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 103364831543304) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342701) (lf 1062952878098710578) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 936856487249707076) (lf 1597579)) (node (lf 15906218155) (lf 819741997224149020) (lf 15906218155) (lf 15906218155)) (node (lf 102762974708232082422267924) (lf 139651399532616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171752) (lf 8707800026287440527368) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 107213658619944) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 116553870311452) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 927847081589702720) (lf 1007691) (lf 1007691)) (node (lf 113643491687329514818043960) (lf 12617629710) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080563207) (lf 123158389325900) (lf 2080563207) (lf 2080563207)) (node (lf 565315) (lf 7822284265248361283614) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9298239990318203011150) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1062940782262845478) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454617) (lf 9371720692151699734552) (lf 123708011454617) (lf 123708011454617)) (node (lf 42336231399437) (lf 9371846801737359360040) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 116011094655026) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162443) (lf 1062952877159186468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 89620398440472) (lf 130854635290686) (lf 11074084997)) (node (lf 12953428137) (lf 927833887449874460) (lf 12953428137) (lf 12953428137)) (node (lf 778263) (lf 136353669906516) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 882793497290637324) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 14227767363) (lf 13892706443) (lf 13892706443)) (node (lf 12819341467) (lf 1117024657037197340) (lf 12819341467) (lf 12819341467)) (node (lf 1663131) (lf 9298113881832055013440) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 738671706507608084) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560988180) (lf 1117024662070427760) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111478853765) (lf 1144001175227039774) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9372081032898448162936) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 12617777208) (lf 3522841) (lf 3522841))) (node (node (lf 8412490009117514285188) (lf 7822239225953552613400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100948774286038799349235726) (lf 11543347244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 116012436914256) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 936852087726800934) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 100066497314844) (lf 134156257230956) (lf 13356032135)) (node (lf 3825623061) (lf 13825064988) (lf 3825623061) (lf 3825623061)) (node (lf 2023623) (lf 7822284278442500816950) (lf 2023623) (lf 2023623)) (node (lf 139104933028069) (lf 7674611223571009454092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14027071629) (lf 878307492667850806) (lf 14027071629) (lf 14027071629)) (node (lf 16980123837) (lf 9371702681051725103134) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1144024264971223112) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 1044916484390191124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2080595979) (lf 1080947480969052184) (lf 2080595979) (lf 2080595979)) (node (lf 8486430125394151096454) (lf 94569274638376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1098994316951322636) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1044949473497514064) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 7600959361861928157208) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 1144008871808434220) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 15973736558) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440993) (lf 12617859114) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11342651529) (lf 138546786885660) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123407757334) (lf 105558217064476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 9150539923744552026166) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 107761535320076) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329093) (lf 1008911880586788928) (lf 1946329093) (lf 1946329093)) (node (lf 17114325175) (lf 123155906297886) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 9372081006510169096264) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884494345342271550) (lf 129752305074196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777367054) (lf 9297870665461944008728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 7822239234749645635624) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 116012436684880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 765702100364902436) (lf 3408193) (lf 3408193))) (node (node (lf 1342130966025822242) (lf 8265096191712208519192) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 15101206729) (lf 136351656640566) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 1098966279136378888) (lf 140203907735783) (lf 140203907735783)) (node (lf 3375473) (lf 9003074055346641010738) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 134153036005432) (lf 1106053)) (node (lf 15772000427) (lf 9150593950447406153752) (lf 15772000427) (lf 15772000427)) (node (lf 942163) (lf 113262583201856) (lf 942163) (lf 942163)) (node (lf 1144046262788374758) (lf 8781397851398063046664) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 855784546461073558) (lf 1116998268757737500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 9371954895824997842998) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 129751768203276) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 1144019866924638272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028280) (lf 7084369466302363254814) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 1117015860944044108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148553160883421374) (lf 90170691354660) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104910) (lf 7379454317788934766616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 7379562412976084877352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 1826976) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 8707664933691781955620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3506557) (lf 1071971073140834384) (lf 872488965)) (node (lf 12684992677) (lf 954849988058529820) (lf 12684992677) (lf 12684992677)) (node (lf 134704470204565) (lf 16643981388) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 134149546344456) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797121270128132100) (lf 12214362166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543129) (lf 139646433067036) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 1135012667535753280) (lf 1810643) (lf 1810643)) (node (lf 136905708437720) (lf 801728704534691860) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282175639) (lf 1008922877850550356) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9298167936022699835476) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 882798996190953514) (lf 3326221) (lf 3326221))) (node (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 9371900844932887904296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 14966734898) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490125) (lf 8560226089090658467876) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 129755526299716) (lf 11074183301)) (node (lf 1974445) (lf 11543085084) (lf 1974445) (lf 1974445)) (node (lf 1777875) (lf 138553498501216) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 6567779557548658819084) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805698701) (lf 16107462768) (lf 10805698701) (lf 10805698701)) (node (lf 16845873323) (lf 1144052852273938460) (lf 16845873323) (lf 16845873323)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 6567806583544469602324) (lf 2089211) (lf 2089211))) (node (node (lf 720660063086346376) (lf 711652306021744664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1026937276495052932) (lf 8855392005370522796062) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 116007603994632) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 107764757299268) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 9371765728147973521432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 136350985551916) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1728700) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 129753513033766) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 5100822556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825508373) (lf 16912449564) (lf 3825508373) (lf 3825508373)) (node (lf 6510288981) (lf 9371810780636921724982) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863588) (lf 1062926485121597452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1712289) (lf 1080971125167358006) (lf 1712289) (lf 1712289)) (node (lf 35738356211743) (lf 7822194193255813709854) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 8855392028460266979400) (lf 778271) (lf 778271)) (node (lf 139104127525053) (lf 1062952876085444628) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269899) (lf 6346391613663047041048) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 113260972589096) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 116008409301012) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 15570567272) (lf 3162411) (lf 3162411))) (node (node (lf 57727112224777) (lf 9371846792941266337816) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 9371900847131911159852) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399366828) (lf 7231754255613330292744) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195235) (lf 127554758180906) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 13153894456) (lf 1597573)) (node (lf 24741897609229) (lf 9298239960631389061144) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 136352327729216) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 882808890184990728) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476770955) (lf 1008895937332641822) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 927851479636181020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 900825483691229248) (lf 778333) (lf 778333)) (node (lf 9372063017957968363702) (lf 846766899428884494) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 116558434312324) (lf 954873085252239432) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028280) (lf 8264961087021922041886) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 1144046255204073548) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1062939682751217700) (lf 3326211) (lf 3326211))) (node (node (lf 106113677910169) (lf 9371702677753190219800) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663051) (lf 8265006128515753967656) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1004417077119418404) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 855774093315080228) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1071984267280367720) (lf 1409392645)) (node (lf 15906349229) (lf 1134993975837704220) (lf 15906349229) (lf 15906349229)) (node (lf 9002984002601856041108) (lf 123159127523406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177937) (lf 846758103201513484) (lf 16175177937) (lf 16175177937))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 1080980466318344220) (lf 8120639513) (lf 8120639513)) (node (lf 1827019) (lf 8855365002464456196160) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 1044923084413141012) (lf 2056315) (lf 2056315))) (node (node (lf 12282224791) (lf 1144030862041055299) (lf 12282224791) (lf 12282224791)) (node (lf 42336097181701) (lf 9150485867354883948574) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 9372026969911710318676) (lf 7315726437) (lf 7315726437)) (node (lf 3293455) (lf 11409817642) (lf 3293455) (lf 3293455))) (node (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114897932) (lf 9371954888128416448552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 116012436029496) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 127554355527716) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006706695) (lf 1080971123154092056) (lf 127557308317776) (lf 1006706695)) (node (lf 1974465) (lf 1080958476085461020) (lf 1974465) (lf 1974465)) (node (lf 1777815) (lf 139654083887216) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 7674584201973245181964) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 855787295240175770) (lf 7379454321087469649950) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369941) (lf 9298276011418640646208) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 7674647256766074994708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972865490711134344) (lf 819738698689249304) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4899528711) (lf 9298167906335885885470) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 14966390792) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 134153036365940) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981128999074) (lf 7822284261949826400280) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297806) (lf 8264961094718503436332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1062965523690389572) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539287) (lf 1062942977796014122) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205152083657170948) (lf 116553870237724) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1387139474911428628) (lf 100060658843676) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 6510288969) (lf 9298059833138968330294) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982748884) (lf 1044938477039058956) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403094675) (lf 1144014371850010678) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 9371720695450234617886) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 9150593976835685220424) (lf 1826975) (lf 1826975)) (node (lf 1139548160517701820) (lf 107762072190996) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1279072873654468620) (lf 7379409281792660979736) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877828) (lf 136350717116456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1062965520469164052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 15973220462) (lf 3326251) (lf 3326251))) (node (node (lf 15637749927) (lf 1134990677303197720) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573321) (lf 9372062976718496792620) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897103) (lf 747685508200841224) (lf 62129856897103) (lf 62129856897103)) (node (lf 3211625) (lf 1062947375842525234) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1099008059235991608) (lf 1597575)) (node (lf 11611234469) (lf 9372080980121890029592) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632900) (lf 116561655005256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 7674728314962298044424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476885643) (lf 819747502097350696) (lf 11476885643) (lf 11476885643)) (node (lf 8120639543) (lf 1135017065582231580) (lf 8120639543) (lf 8120639543)) (node (lf 680011) (lf 9150485886046581620800) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 9529917454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910023) (lf 1144024269602144328) (lf 1677910023) (lf 1677910023)) (node (lf 12953559201) (lf 7379562407478526738462) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 8855392031758801862734) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 801732003874881574) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 7822194189957278826520) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893197963) (lf 900812289551695912) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 116011094556710) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408201) (lf 882808892064038948) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 15973449838) (lf 4630814725)) (node (lf 130303739076749) (lf 864783491727163420) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 139651802185806) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 765699906978791436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1216014781350232070) (lf 13826023502) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 66524279021593) (lf 1117015860944044060) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 10738630676) (lf 8523833459) (lf 8523833459))) (node (node (lf 31337759285257) (lf 1135030259721961539) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 1080950779504328734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 1062947379332612146) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 7379517368183718068248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556239) (lf 100067101294636) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 1728568) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 93469628776486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 1335324) (lf 130857453863016) (lf 11208302727)) (node (lf 16308953267) (lf 12885426204) (lf 16308953267) (lf 16308953267)) (node (lf 1827015) (lf 7379562420672666271798) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 6567806579146423091212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155209) (lf 17046986878) (lf 1155209) (lf 1155209)) (node (lf 1126003272882405530) (lf 8855193846986918133790) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389369885) (lf 1008916274136842312) (lf 8389369885) (lf 8389369885)) (node (lf 1711436586065690716) (lf 103364025581588) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1946378259) (lf 927825091356753944) (lf 1946378259) (lf 1946378259)) (node (lf 13490512007) (lf 9372026940224896368670) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 116011094343692) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 1062957274937262148) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 9298023787849274884120) (lf 1384489) (lf 1384489)) (node (lf 44535523156041) (lf 9150485875051465343020) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1099008065611399276) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 936852087995236394) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 131954482479132) (lf 10268778629) (lf 10268778629)) (node (lf 31339772796967) (lf 1135007169977434140) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 1144014369366573110) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 12617613324) (lf 8523800691) (lf 8523800691))) (node (node (lf 1946361877) (lf 927847081589604387) (lf 1946361877) (lf 1946361877)) (node (lf 140200686117047) (lf 10603823134) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 9298239987019668127816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 114359142055956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960965571011592206) (lf 8264852997332330070040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485861384) (lf 7379517376979811090472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 122607493185586) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 8781397866791225835556) (lf 3359031) (lf 3359031))) (node (node (lf 128104447385737) (lf 9150512885654113337368) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101206735) (lf 116560447045686) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 936836692550746120) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3162479) (lf 12617924658) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1044942878306795588) (lf 1335443)) (node (lf 103915460059301) (lf 864777994168942620) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726246480931749908) (lf 13825065036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662171728) (lf 114358336749576) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 42333143932939) (lf 954870334661230632) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772715033) (lf 123151745384476) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 954868679756578880) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 129751902421006) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691241495) (lf 138551552344140) (lf 3691241495) (lf 3691241495)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9298276019115222040654) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1098969579281874982) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 100065759117336) (lf 15101075617) (lf 15101075617)) (node (lf 59928820162629) (lf 1008898681950797864) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 950367285460631602) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375437) (lf 1071960076413943844) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 8707800059272789360708) (lf 13221568645)) (node (lf 1417385) (lf 1080956277062172700) (lf 1417385) (lf 1417385)) (node (lf 974919) (lf 138552693194836) (lf 974919) (lf 974919)) (node (lf 68727597867123) (lf 936836692819181580) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671480967) (lf 14228676692) (lf 10671480967) (lf 10671480967)) (node (lf 12685041835) (lf 1135039055815114780) (lf 12685041835) (lf 12685041835)) (node (lf 2056347) (lf 9371900858127027437632) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 846766899831537684) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 1135039060579942512) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026937276696404162) (lf 7822347315643144585246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 950340894362599432) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 127554087092280) (lf 3375389) (lf 3375389))) (node (node (lf 1026913085091496068) (lf 8264961083723387158552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929465358) (lf 113261241024556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 127557510332520) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 12617826342) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 107214597963804) (lf 134156391448686) (lf 1122313)) (node (lf 7852204083) (lf 14227767324) (lf 7852204083) (lf 7852204083)) (node (lf 1630359) (lf 8265006136212335362102) (lf 1630359) (lf 1630359)) (node (lf 139104933028053) (lf 93467883945996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1712269) (lf 900827140072210486) (lf 1712269) (lf 1712269)) (node (lf 16980091053) (lf 94568603549726) (lf 16980091053) (lf 16980091053)) (node (lf 138553499295956) (lf 8265069196502723313736) (lf 138553499295956) (lf 138553499295956)) (node (lf 139105067245757) (lf 1062930883168108564) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10671579283) (lf 1116976278524887064) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 9150359772062875484200) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 14161117196) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1062963872007028816) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 7822320290746845429784) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 7822347323339725979692) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416036) (lf 16375513171) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473761) (lf 104465013653546) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13490135177) (lf 138546787147804) (lf 13490135177) (lf 13490135177)) (node (lf 105015642841255) (lf 927847081589604380) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 9298113876334496874550) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 8707800028486463782924) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 1008913531800387648) (lf 5704491029) (lf 5704491029)) (node (lf 17114325151) (lf 131951999451166) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 1008919572671742028) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 115457101795695841518534718) (lf 130851816718356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 9371657641756916432920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906181) (lf 8264961092519480180776) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 130852622024787) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 846770199440212004) (lf 3440961) (lf 3440961))) (node (node (lf 10994736873683535806474) (lf 8855392002071987912728) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16174948553) (lf 138550679928886) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 10738532360) (lf 132507192058063) (lf 132507192058063)) (node (lf 3408241) (lf 129754318340146) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p31967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475636286c30a55474e0208105003202b28e8c40f0d8618ea8cdc4e107c613d23a9c75323360c328e7c4ed0d8e0bfc38451cd81860f328e5c40b085947262a085e0a38f102c21451c58fc61f828e1c5b50c4a41828e0c473233e13da8dfc13d237b05b48ddd13f0e6946e60aa8115225605e2842d085027946de26d86eca29716448a550a58aba150485251b5887613da8d9cff71f46096c80451af8cfe13b432b865d0d7646ba8d8c0f922a710148a951af8e0246b62fc85fd0a5546ae246814aa34f13948d351a9905a1f628aec4e522b9469e27b87d9105a45763a5882b22b946962469148a2fb13948be515f89ae457a8c3c4e9230d468e3f1874702d905860b080bb030546661539198a2c711b42029162a34341ac8cfc30b233b1f848cdc7e30f054666202846d022a03ec09e87330e6a20b4411874b0f7a05e424a841aa32f12242cc86aaa32b1f648c9c82d10554646272867b05d21be28c7c0ff22d54636272867b05da1be28c5c2fb025e41ca8afc2eb22bd45b68b68746a31311cc27b518788fe136428151858df2460e4159181905a45fe3bd830aa2fb13248979167104210e441187db09ed45ee33d82e922cd45e62749154a2ef0d4c1c55175a12a1b528b9c823104145c641287bf083545be3e1916d8fc6209c36a437786ee1e5e3de88230f2d1efe40987bea2d713448b4c40508ce106c2c2906aa2cf1394358912f0df245964108823105d458e20d813d22c31ef44118734a2bf1394358912f1042208c3a6882f22bb05e422186f8a2b71b1c33f915989da0bcc38151578f7a208c3a65155890a44f28a9c41b22a31efc409874302d9453e2ae8700a29b1b5427b9095a12a20828a5c67f09da161c29586c50bf21c028a4c1270295451e20586610b7a14aa8a2c6570cba14aa8a1c7e30ea5450684b816ca27f208c3a0513d89b6140a89dc69b22731f843f18816a26f0b9c83b913586161d2c899c82d0ef544c6093868b051544be35886d4a25b055483b912b82da44a63a59127905a1cfa892c12320e5448e1cc84c08bcf13a42f3512188fe1a9a0dbc037036d447e15a847902811d7e034875f10361c5a2b5c56d0ad6118a88ec5c10c0d446e36391198d161c0a0e9c1ad0ada074a88bc5250a32015c0e84b2d835e0b14596820aa22b01040565113902e44463f1873aa21f15042d1510d8a86168a830c5410bc508e611c9060a21715a430351098912118a860c5690b8243040ea510788c20532882c62d0a82158c0f785a2a20716cc0ff51018ac607bc86f44fd8896113427e50ff8aba181a0ffc08b03fd43f626c842ca1f71a0c244859f0d5143e6049820aa0c30104056906105c543de04680ac8f1f1f5c3c750f58dc60b8a879c041020943c618e8415066d43be30885dea1db11f423150eb8a861692874c049084e0432852c6250b49074e02e81d28d5b012485246a58d4a113435650e782ce05940114723903a1c8a385c70b0009418637386e101191cf60d590608e2b0504379c7150e791bae37584ab0de50d1e1918346a1cb017423150e38aba1692870c55d0b4508ce0d58043046606e23b3c76710361e2286fc05903a11fd62868761103a1f9a388c7110fe9437640d875ea1b706ac0258553037d1fae28687110fd543662ef90d78b6e16e426050d58a56008c0e5852b00461a34098828ea1a706ac2a886370382002c12c50d18c6e199a867c7610ed320743b450c383d606ac86781bd0a1e144486150cf800e00240e88519041543362dd820aa197431439050c98646012c2a98342a18f0c8c02585530689431640d8766a1870744860c011041542fe227828ea17b1c943c6c80b0f1942ee0d5804b0aa606f23acc80b0eb142e62e0820a8bcf136423d85008bcb179428885e6a16f069c02981c4a16b20b43a550b38a961ba2858c6370cd541361f2857520992f5e028855703892d7e5af857917ad42be64b82a713c52cb604c84c0959f19cc34f830f1022204c3bf44fd89d213f438084bb079516ae2d58acf165e15dc5964ad9900a1e6a56bc4e909060ff428045ab8b562b642ba8ad68b5715e42bd8b528b5316ac28785a8a15b13a42428502a11b13ac846437f86fe0dec23150ab8b821822854c6cb0d9214aa853c16100450e361aa835703a90e1e1c6844b070d429619184270a9e0d1a2dec5bf0b7a1302851c48b02994286245814e8b0b1f6c2c1c8230f7914262c285090b05427e2688419213b05ac84dc7bf10261d0a84cc4cb02d613d484bc741212b208c3ed47b387220ea2389c7130f65424e24184e907de422c25484fea1230bec5fc443d888610f437c508f89d20fbc846c35307a1422e1a984e907de0f32844c6c70e09183636086f08c17183428c860aa10f0504842c74b105a1cca841c48d029d420637c82d18ea61f8c41a41518b8613020a3c151089e051a167c2d1097e0b3a83fc5550b6617da83ec12902be062a83dc5430b4141e6154830aa0ef139c0aa906ca0eb175c2ee852aa0e7058c0c2507188ba11340418388a0df11e4151869aa0db0b9c833448f8c2e18548164435880a10d4247841aa0d7138423384c509ed41a683482a7052a318a834c9d50522270a833c11f02f1419623984f2811b023404884c0a0c714942889061808e0702726c0f104b138060d181b69bcf3804018802b1bcd380672680271c01) (ReplayFast.packedGroup 6 0xdf426d84e9256a1134232847b2302266c3608bef2562055427390790ef61df441688230e961ef40bc842d022a265a5f7c2e50e0626745f78be7022a4ae607b84d1256f193c8b1518186fa136c8c092b589d2100427f499b85660ac44cd518186fa11ec9478bd123022ee2959c0f922c546065ae82eb256246044c852b189ce266c5f280f709a246e28aac4e903364552955c4430d3d4a8e89f877ca51f0df4937c48709d2136c0cd850297ab15dc2bd8bd4a4330d2c1ba4bdb9022204c40047e183362b5a216c4d1251d0df65e8815516ba1f845dc837d24de2664158811525461d2c41687330e7e4864232846d17c2102c32f8bdb09aa10b2951c15509ce41dc0bc8bcf05d64a545f45219a43204f45f080f523e711fc8f9526f86fa2f445dc8b5d254649bc23992af133a4a9694a8bb6a4df4a8c15284cb02aa4a9494a899d022a498a3a0c0ff132d0df65e88bb90fc22d741be848d24de0a940aa9137179e4a545f482eb253a44d43be8443104646143a0927aa2a718f432f8be109a2454a1bec7e117722f445ae92ab08ce11bc1be4bed85320c3a1bfc48d0d4d0df624682a525464abc5db8683024e4a545ec8be70816197c26e84290d522f741be837f0b3236c41f38beca55f0a9489b52ab8fc212345e88bb916ba4a94341929525554ab6355856108c54aae265815525461a9c31e865f17ce4aa607f9152a54f19fc35352a5854a44dc5db52a38996055427382eb236a4a72950c0ff02d94956132816c8fc31f845e1518185d619cc15984e7022a460492a470d800a1f5c38647e18fc22f1a94fc4cb02aa47c627391f0a53b0a9418550b9835e42e294dc1150279488e20584dd244549b685d83868fc32f445dc8b5d02ea4a6c0d0929d252a139c90a87e10fc6205c3ed88230e820acc23884cb02aa49b42058481085a18f434d867317954a7627392150fb220b43a5929ca4db139c90a87db10461ef423884cb253e0bac936529fa51e2f9a94ed077176d4a6e5ae82b31e894a6608a8990885b1374216929781ea05b2833c4e705da419a94ac4ed24814a4e0f48e04a51f101407f864f0835381e22f814897a32f449478ade8f871f8c3e14e039c42380c0ee8e06a5231ccc3d5c82d0f554a3e0ca84db09d24844128528d89b643362748191090e140a0a1c1af219904e60a1843b02712f465e88adea50719fc8d791d18d4647448a54bd197a24a0a93dc4a1092605b2937c0f501fe47cc5f04bd197862f44935c2fb24ba033c8c54bd197722d7415286c124de4a3493b926b09c2267493d8bd0a51b0a9493582ff17954a2e09e9289a3d21dfa937c4ef24de0bfc5e584cb09c22d7415282e506161e0c3f187e109ee10e4835877d10461d042469185094205b407a8bc123e7102c8f9528397722d749418bc2a50f101423580ff0c9e134420d5283a5062f1a942c78506214a0e27082a524e64852940c18d231549b6270926c90072014401527f889e1184353527d8d02161c351527b81ee49e608c91eca4ef13b433f8702a3e7197c8f9526b976e0ba4935527588da4862939c7e10fc61e0c188527189de49be0c69124a4db48543f087e30f0641e2935d1c113210fc61f8908ca4d303e40b6513589ce44d2410c69b05130a244105267a2e61df2932c4d724c703dc8df508189ca4202929c47924a5498691a869aa30b13948c2525f8d624532921c40501f2490a92ec4ef025e058c0c5514d8c96453292dc1010045496632d852aa4af11c4835864f2275484e27084c90d62484a92ac74b105605e425086f8a46f133c91b5253827a444c34d525181fe13443279152a2370bbc274911a8513208c4074287850e1184144524f8e8e1f8c41352378d6219cc202846b0c9248da926c64b0da942068408178a4971a2c90e5249824e12040a5521d89da4872923c4ab095a0b4a922c4052487192420d518b89de462a920c2fd223548fe26b84790c9246c291ec5750b963d8a91dc07f214148e62749210a46f106c3de87c310461f8c407882f104e1a5c37b86130da148d62c1880ea46701dc0388022a46319cc8b3514d89c211c4264914ca45f101419584168eef20b43bb522d901e1a6a915d193101948a61a587c7905a1f1c22252278d0a1a24295522589424632911c4810859488627483fb090613fa3c2c7870f09487e41987b1900a1ec290ec6bb0e05486e22e8388a43303e409e51e389ce0bb48f152178c961a6a90ac471099613da909c6f9232a13da908c4010a09483e27782ff20e5483623a920b8aea1a7a904c26b027513ce23783e909e5481e2b185a4a40b0fe41e852038d061a9a900c6b1231947fe2c891fb0a55477616e91dca3fb03dc0b651fb8baa1afc37451f98a8e06ea893c16d224e20aa8fac4ef23e9478e35891e320cd47de22c846123eb0bc483951f389ba10b28c4c4cb231146d63bd8783105a1f8c3a587e1236a05e287ec40b21f947c68c481150fca05e43aac7870ea947be79e8f4f04d23c228f6c4cb08e6462409e91eb8fba47a64098736a3cf172c82e51e58d0219f4295515d905a45728f1c2d1231944d689a8178a3c3208c41086d6a3bf1ac48c151dd8d821bb28edc4450e6620b43e351d98ef61e0c41687e30e961f840bc849509ed460e1749183232144ce899882aa383139426591c0a3af13b417c8185097e1c0a8d4d1a90e95)) (q (ReplayFast.packedGroup 6 0x42d40bb52d9810212242cf92d8a63f160c3ed84f6a63b0cac20c83a726371e943e053198832160c98bc7db09e91ce6266832b0e72106298ac3bb0c364c4e3898806a6231ac437c530f82c6060a986d27b0da94856244859f242a0e22985c8250da94c262b886a8a60f153c1a1466f86563bb2334c66f0a2619a2916c46d0c92133c20d91630b06110c916530587220ef2981c49f07794c0627a858508354bfe09480f2a5fb1aec38252fb89aa03e493a832b23f94be6386850c8d271a4c22252f78d161c0a97ac61307754bbe9778696a5e7012c2a981c0a5e344e427d52ef887e0dba976c6bb0e014b469688700a5d30e441dd52c5a27e1fa2954c4cb25d1485622e86a8a40b01241a151fda2c210628f6c5f1077547662a2833ea3731a0c35451b5807600fc21551b18c7a466607a842ea2d3136427f51478256008a860c3db0b96427e1d383bb21331eac3cf4bd78cb2451a416c48125890cee205833a90471344954481d89c247b240dc4e123b1204e27391b8902313448d8480b89c246d2402c405213d1fee27090988fef13148b447f389ce46623f4c4d723f91f9e2759204836f14fc0db47e389ae44ba3ebc4e1242907fe0d281fe8fab06bc860478783c22f5a0bdc4e702f513ee27084fa838b06940e24201834e08020fec1a703f9080e0d38202866b0c7419a4337863a0cda199c31d06650ce618e8338883b101420e43bd89c60ef220dc4050835105e2028416883f101420f44f989c213e237cc4e50df105fe273817e82ef139c0bb417d89ce05f237dc4e50df51bde27286f68dff139437f43c389c60f0a1e0c4e307810eee27183ba877f138c1df47758f0e1dd23c9c7e30f251d1e3f187468e37202c38d47cd903a1f323c5c81d0f151e9640287a48f3b204c3ce47cb902620423e4c8230f911e8641187a08ee3208c3b84779905a1f2a1a8c77906a11f4e3bc87fa8fa31de43f947b98ef21ee23c8c7790f211cbe3eb872e8e3b1f5c38e439390360e4a385c81b0e151f3e40d87f68e53206c394450d8fd214323e6c7e70a19128e3ea84a28f971f4425147c98fa6128a222c7cf08891e763e584448f271f34222470f8f9211121c9c79d07250d463c98350800b1c3c00241c7834a071a279c4e109e54bae08f817989ce05e2974c47309eb138427a46fd89ca1bf2837c67520dd41b6273906ca29f13b48a74bd1891a2f428d3c48b234d4b9e0cf9238a24b13bc892513d89da44f2881c1a7220543e60d790f8a1bf06b486f50b18aa242c21c6c1ad071942262769088838306ac0e041bf835606fa19fc323067d0d1619183448c77103c31d40f3882203ca0ddc1ab037506f60d581bc837306ac0dc41d5835a0752282c4e90a09140e27485028a0313a428044ff89d213fa0e8c1ad03a1073e0d681ce839b06b40e64431881610c2215c40b085510be205842e87370c9c1cd434186460d021a1c32306850f3627583cc8a0f13a4283435d864a0d72105c1af04150f3e27583ce879713ac1e543d189d60f421e9c4eb07a51c2627687088e0313b4380470589da1c1212cc1b104b139360d88e4ca5cb049c841418989de06220c1c4ef030541ce2779072830b13bc0c2418789de061a381c4ed0e051c1e2768706a4bb0bec92e52e38d7649da970c2f7249544060d69100a187085c861507d89de41f28ffc6a70d4a49f433e91fe831713bc0c552df9f2a40540ee8fb8a5bb172c80c52db86aa118a96cc35307e60e2a96bc5e50b963daa832c47309c205048f590648e2b1c543f252d589124b4e2cc86a2a45748ac34d529989921ac43399298a29f1a248a752d18cc6196c8d652b781f64ada15bc57b056d4b3e2ea9226a59b13ac1a98462a59709ac1368f8ca58b052c0a78101246505862778160a4f30bec097828a8e77194c39d429f89c20a7c93c52bf8ca64b128c4c15523c51e9e41387e30f4d1cee20284d70e7545c63e188268f37049c0a6473b8daa03fc8b847398f2e0dba214c4e123110ade205806308f20adc95f8443087e050439c873b100a1f8c3cd881706e61a84194863d08514b2691a869ca58f02ec05f8022a48711e426b9242a58b135c95452c38246483a27bc4e109ed4a662389298a5830a2436a52bf881611e415b857b257e1a7c2208815102e20143f1879b0e760dcc09c832901ea10aa95fc479056e018c2bd814122261a7a95ec19123154aee274819122494ac633986b109ae192c94cc8210da94a3e273811502f148661ee9218a3f306ac8fc508788ee018c843524181ea472a908c7850611473635f86bd0a551e664098798a37f17648df47378e6e204c3bf830a885b10b41b747498f0e1d224cac4db132946fe2ea852aa34f048c0c6807f0291460626d9220905720b4272882b0df14466274913c97df44e434f4bdda34e10ec21c908097a31a0c355499589d20654908479589de0d4c1f991cc8e970a8433a869e860313bc18091188e8313bc30080c30e021174902442d8f561e5220cc40508310df65ae86c117a205541be84e909b62ee4947842d090a13fc1fe82a50e961d0408a899505ca49dc5ee8bd901ee13544cdc477237d265608a87bd82aa44d23a0cbd117724a3c1be842d090a13a43a5899d132a490495384d51326197c3a0912c8e972d74152815505d64a6489a433b88520cec2f1442d84a22d745dc928f17a2) (ReplayFast.packedGroup 6 0x51c62f48700a8df120c1fe8506a8db19247b852c988d64b2420d546b81f23ada959c4d102324acaa34c155251d519e3e5869ea8cb176c375546389060fec2835261a4c2105aa09c0fb2825518629085e2875f133419583aea8bf133c8b15085823e4214975516fa2de106aa2ec7590e49516e2e886d693fb146c335469d808e10d62a881c0883b02041c3436188e227f209fc40506c21eec3e285830f8e1bcc407813f06ca1a721b1c115210a4a3a1b0c405086a10741b1813f0e661bcc3e3881906c10d8e1b1836b0f8e203434e5459892613da8cad19509e927f6235847913f9157e2b0855f08c50dde1f2837693c3119c236846913c1515e50084731a49259e2a18966a8ab40e47fb82631f4504ee09d84f4a8a7153411b81c0a8a3030c0c1544f823204f2a26c64f099a4da2a25c32b083151268b8912ea88f0a24897544585da2fda915c6b124561be2a21c6730cea3202a20c69b287f44e427a543d88f21f2c8f4869f088604f2a1dc0090415089636086ef044a0b5a36cc8250db1504e2679412a8730fd42824225844a050aa1bc49509264202a1ac2070a5550ce327864b140550c61b58f5aa78f132c23893c6a75b132c9d6542f85ce047c40d830aa42b132c90a87d6a85b049c850542ba8120e0aa14c29524c9509e07b881ca81f03dca075425a3d249d2a11c683232d04ee41587d8821f2ee4127813a8213043c0058108a843106c3e2877504e1507e07c881c827704ec5e2541d8c921a6aa0dc4890b320e0aa09c1190ca6504aa0bd06b27ef1f6c2c19286a44b134483592158fb644fc9d651538bea1432895c2570cd904ee5dc819f0275419e242920297c311a498e4ae9a2e61b5209dc13b17812b8e07b82af10392b8607b8997852a207209dc9911772064c523813b178603e4268906b0fb644fc2c19287275a2bb24b3c5410dd504ee5dc9417148e265c09d896715c241ac5e14ae189a21f6c2c18ae10c7a2b8a570c12f0d060bd414786a5220249724b3cbb902761844570899915d203e40aa91530d06259a570c4d120d61f6c2c18ae115c703fc20d4ae18d062ee4308863d12cf1a94353844f09120b7417786eb051e150412492068277064c09d429f8a821a9209dc4d1027626645748bcf01f20554895906722b62fa209dc4d120d61f6c3ee858323d248944b38ae101f22f8414f841b103a04ec5ae863d242a2b8c9ce8ae4a44b41ac3ec9141232642d44c9922527ee19fc4ce5417978226444cb8a47282e2f0aa0cc6b10e75505e5e484290fb6160c9ad514181f213440aa91410851505684b8428a8270a548b1541181f6503e14a813ca81b023c105540ba66e1f62a04c03f068d501e19384c0a6db192c9b6436186c21a72a02c4c509e9500e30083caa80346a483553ff8c7a4772168c2d10df94ff62ae91d4a7f711840c553f9a16a4baa9fbd225133a0bcc90e53f58b86026410553f3906248929f8c04303814fbe36382d2a6ef167c355521580be04dc9bb9214a7db172c52553eb837a001c0e84be1823204540c98ae0932f4fac4cb847317c14fae236846713314fa63c8875ca7cf472c8e386e902064f962a58342a7c703fc39c53e18aea11d433984e507220d2c2f883bb0f5e1ec49e8883309321bda9efc15520cd4f760aa8178a7b70d7423153d98656411a98dc0ff1dd50ebe20b931b075d426684c83aaa7af105c9ead2350d2d4f4e3d7883126794f463cc879d06ea04449dd53cf8ca603fc77447938f26205a9e6c51b0ccd4f2e2a7833ea7934eb49e3d09709ed4f168e284f6a78717641a153c1852e1a6a9dfc7cb0d354ef622e838aa777017c0a753b9824e053a9dbc35307954ed60b0882ca7671f6c986d13f22e64c329d8c49d07554ebe3e5879925dd4eb60aa816ca757471427c52cf8bb24b3a9d4c3910ef14e9e0228340a74b11840a553a386964ba29d0c48d273f166c355539d898a119c1f1832b26314e6e0608022a733166c352531fa63e106a9cbc6951e811d2e2bd874aa72b19fc355539380fa051a9c8c6bb271f19fc380538d80fa053a9c5c2570c754e26225845f02994e1e33d9310a70b12340a653838aa60d1a9c0c461029d4dfe3d887dea6fb048c0a7537b87b24ba29bcc59907160e1c22e86ad25a94dde1948418a6eb464c3d586b10be21bdc21f83c0a6e716d42f153718ca64172954c3290c7a471a8f5d1eb25514dbe08c82a324e94db6157869aa6d71ec441986fc86ef0cac266837708314da6930841aa6cf01141a146398c7239329b2c4e5023219ec3c988350ded4d8e1dd921f0ded4d863798828a6bf11840c2535d8c7a105a9adc4cf01f6194c20d535987564d5e3d28744a6ab167c2cb8342a68719cc9a1535385fe4d463638702a69f20c408c879ca69b18f4353534b81f6458a9a4c6b10ded4d1e157813d268b110c34d53438be21bda9a0d16102714cfe943864f24c14cf61dd933b893a1bda99cc4a10df14cde85a9193244b4894833516988f645a299ac479055e4ac2999c6b1266319cc37b470f880a0e2c1c3834906521c3c2c18416a65f058c0c5532d803204123cbc797082d024e04990b88e271c4c413532b8ce61be2920c63d24814ca62de83c707351f361a983cc8afb15f43e687eea64f00fc1a05147890a141a098c131228d4c9624284fe8b0b161420b5323899613dc0aa93218fb2))) (q (q (ReplayFast.packedGroup 6 0x234e46988d50a554fae2b181eb0a8e4faa6a4cd491ab1550e0d881af05ad1e1e0d28786844b0b5c0478224aa83003405651a38086468aa9fc511037954f62a3953b808606f26a1c1e303b2350aa9ccd9b041e3582a9bc563039d54d6008820a9bb708546ed4dc18a86169a3d9c4750f6536d62a381f71b1300f40de4d499b1608546e04d419a8236246a481e71b6954ce38e875aaa6314642f1552f8e5202da2d8c5b1040154b62f88c34aa5715a40e7507f8be229722e9c5af0ba5364617582ed17e135361da907e9a8335040f481e31b2135066a681e51a8154a602b81d0aa4f015ca92c56303a1129625884a528f9548e27584ed16e617c45b35521a1ba5442a8fd45d014554760e880170a55546e0e5828caa3301440e2551783da015c2b481d0838f01440e3551589d613b430555138aaa15faa88c053038b15640e2550f8c2253c2a86c14d034150162339404aa1715fca84c7d10ec9541e2438502aa0b12343554fa184ce3e8285ec033066a42f405255038056380287cc5bb043a43e2a80c0311c0153fe3c8871ea9fb03dc155881ca9f70d2c1ee83bca9f30f841df54f7890e06740a554f58c6e0962670cce119b20f746804f87a9ea099c12e8f86a9eb3e441308fee99ab0f9c66a54f387b60f7c66b4cd587c20fa466a4ce187b20f8c67054f18b6a177aa77ceb71e26099c7a254ed88fe137432f91c6875f11a41d754eb8a82152435154b788de52daa74c46f09f5016602c81d4a9cf20cc41a87b1238a0eec21b84f4a9cb17c48f6867b26d5538e240807702060522a6fd19f09ed165e2cb86a8870300fc2a2838106852e662bb857517314f7e110804301592f5614a8c82927b0b7449e94df17aa1aec37782430a46007410593de927b24f4a6f8bd50a2a148ca7385e305ba08749ef54c985ba0c6249ec93d05ba066418c493da9be2f540078021003a005c90e844d29921aec16e86ed29ce18f4a6f8bd525c64b84a7294e31279539e35d86270e09538e473884f0546538aa72d4df17aa148c28a86110486178aa71c92911ce213c9598876a9c313741a354df835e0b740d882cea9bb0d7c2d054b98a96153c3754f7f952615dc51c47b387c61eca72dca3f0aea28e25eace5b1efe1aec90e844d1f0a0b74087c10f06312d7e5ae8bd516be2faa7edc03b01093dfe72d851105ba4874344845d0d761c147ed92cf0a921bb42548f7f05ba3f6c2a485110a9a52e47f8541f8232507a7f8cff11f4553667cc820f1cd952e635d82dd0dda12a4106921d0d12117438290f90c120f34a47c0e71ea13f6e106851105ba487434286bb25c21bbc9ef948f29713dfea6a86089cb70b7490e86bb0e0a53649134e4b9fb63dfc72d82111c953dfe1098f7e9fb739c47ce820f1fb5043e18282430332043aa6dce6d1fae084c81254d98b6a17049ef86eea9af4f7c37654d58192037c1e654d38012006408354d1800e004c08354cf88e20f9ca20543f8c4a443a980c01d001e02b28d1c54d037942ce23393009caf063c0c242a18542395a7f8ce77041e3f727e5c19d22313e262a881ba84e7193c1394f7f842a3dfa7c2c4dd0cc642cc8e34f7ba27e05a23bad09702dd09ce94380ff0f8a1dd41394ed384b63c4a730d43f0d3d395e238857717df2fbc27b4e4783e606e23b9c7731c8e08441078e609c8f3e1c1098e468ee73f2c7bd82151cad09c613891a30ee53b3600c810c9d773b347698f8904d63aea769c26904ce3b4a766cff11d9a09b47c252c98c9e4b22a66c54d0375532e020810c82e71354050817082d305a424a8172a993041401183230855531e0248022a98b11c427b54c389ba176433186e8a983131c27a407985f201e2a5fc4c707ce13d28cdc4c7233552f6023804b085552ee28e85230c111c26288860883ab075434485690e1150de08f867508e20bb4a1b940ba81613da853c6ef214e1bb2920c7cb23d24902978c47107d24bc490541a9834a06a413d54b9859e0b4c0b3820aa96f132427a54b588f204f2a59c47b09b2140a920c479248241ba99ec5f106964cf2a58c49d07754906920813ca95f152433354a9a38e52a48e554ada0ea1bbaa55d1cb238e03c4a54c04902094f7e25584ad05a90b4617682d127bd529e1ff859d0715529622f812d079a0e5c01154a387a20f3c22f84bd0315528623e838aa93f14642d052c78082011421550578aea415a03cd49700f1429e35d92cf25a118e616a8639059d01e696394970312061c09690a680e701e40398022a8a7010ca2951eba3d649d298bc47309ed456636391588f670cac26287b30f424c5aa4ec163030d5006227845f07114baea0092ea86b70d6c06083cca937148433554999e663aac1308f08a42719ec909549782be04a40c254958ca61fda98fc4c5263d524e9f48334a5ff057c97f5491825247d2144c69b05121b6aa47c2590032082aa46c115284d522e2bf948980d2521e38e87f0a90b0464a13548382322072a40c3d928ff0e441df533f88d64cfaa3ec5db0ddd49462359250a8bf03eca2f531d8be21bf28f6c3e507220d2c8f652f587ca0e4497a931ca8f7194c644508581f211b40aa9084a8f30fdc2825229823e48a2a3bc46b08ea277a9afc6750ce629e28ebd35f0a06113422791d68f271e4c34f547589060ff41c5535f895a12ac17c935f05f21c0aa39c0f71d6d) (ReplayFast.packedGroup 6 0x588a8bbc3ef06a6120ca159176ac8704c4b0292cca5531f2c3cc86a125520dbaae5d5cb101d3d767aa91d91eb913f630083f5287213f427f5641a35a1c02b1fc3292c7b18f4abc563b87ee179ab1cc0fb22dd58de33a829d0d3558d62a085a0ac67047c89a563185d60b9c643475f8f0e01443af562f861644d43be84a123c158b61758c48ac57393416b562985ce2fe2b13c6630bba1bc2addd0b5232656eab12c67508f21dec3bf87770f9647a413c906f04ca04f220ec3f30839588e37786ed0cb641d2b10c0810715587e3d887c097b71a645ed861aa79b143c9e6561d8af63cfab0dc5150a4e199ab0cc64b0c9e34b2b0bc5150a3a168aafdc50f2bf51a3e28e85270d1e3dfab0ac5150a3a1682abbc51d064a148c1939576ac2754a40a7536988d64da21d4c49d075158460f995f4ac1f049c1474da79b2a35cc1308da6a707012c9c1560d808e06fab05c54929e5582602381c0ac0f15dc79f56058d1a1a1c83a56038a2e14942f141cd839a073c02d856a844b1b0411250ed86ae43b2a30c51328c158061768bf8abb30bccaec8502abff17947b555fd8a821684afdc5190bbd57e61fb839aabef14442908666abe757c4a5752f785ee4bda7a0d5f31e8157d62a882292a7557ce75881371bf557aeaf895ea8507096c768428185060a04231444988921302af8c5130a42177a672c46b08ea3392a73d4e70df953061ec94c0838315340e0539b817a4e6aaf7c20505a957b62a881beabd7152433253f38e9e4fcaaf4c6bb0ddd579e275835321d94ebe15793aeabcb0bcc84455e3903e464c900513b8c9644eaaf0c2ad0d35577e23884c70c9e161289dc673227557763348ee2a17f113485f55db85e60c62aecc44d26a10e5e1a98396a78319d49e0458587c60cac2c284f4abaf174436955c9855e5722aeac1b51e25526e288949a867711f419d55d3a3e21be24e0c2af052e2702ae8c63d0de1573e2ba93d0ab9b0c2c89a877d0942572e8b9924cab934ebc22192b6a2ef120c1f79176a8e319c4a384acf85d6571421d8acea2ff0bac8bf95bda16a464cade55c78dae4ec624993b0a2ff0ad48bf52b7899a4adaae2c6732b870bac18791350ef6128441555c18c9656fe2e586d2ab7b0bacaddd32b09424a3aadcd0b5232605ec250932aab6f11e415a869eab6b4984ada82970aea3182adac475099a0cac32793d6ab6719d43398c66ab63192c3278cbc9eff0c9420684629cb73dfc2bd8e5aab5f131c27940a9815202ac01155ad824203ca9d2c44d274956aea6681bb0aa21ba2ad4c67324c1569e0d881ad0519381e2258e06aae3406c7728415201d169e03f85a72ae156962a2834690db101426687c890bb21b443880228f2f217c42e802280df51fc989862080db1e5c1b7400180da000403745c987ca172419683a68d331a6421c86a0ab4719cc269864b22cd487e33985f10dfa487ca3f55a1824e4e32930c475099a0cac3279260ab3f0fcc3e647a38722172c2ba87a2ab3b172c2ba83e507220d2c98a53af88f203eca2647a388ea134c324832b275e1e8c1d3559b89ca464c3e38499265556661fb85010896113c1e69557897a060aa25c4cd2895261e2bb8575130d54760d6951caa47132ca0542a18cea0a82a2fc65328bd503e08c940e86ef11a41bb520b88de482a39cc4690e7153ce2dd9556a8af548c5b64ce199aa3382859c3e129e53e8626290b2872709ac7d0435186c2515a190c32107250c7e18f8350a2bf05548af48118a9e2042acbc6b1232150fe2ae943e9caf048c72b53df811e4f7a723c03d1c8d51de23c9476a6b7121495341b788da4d6a0d1c1a3036d48de2729236a633119c2629318a3ab048c8ea554b88f6552a7e5c4871f95475e0cb91d6ab2b136c99254f7824e53daac9c29d226d5646235873aab1f17c4a5886faa44b03fc912558d8d620bac5ee558b8ea605eaac4c19d296547560c791f48d131a2434291d5235a1c12876c40b21d94ca61ee834b0775025626080952651561e3398821225d427e1c8909ea1830e4426990c08e774afc250873aab0b0634091814f02c248caac1c39129f5169e28e85150b4e55cc2d155818c9e192c495557f80fa16928b7c65322dd55f68b8841aaaf311ec26c91c69eef0c9c29183250a3a0fdcabc4e2186460c9428e851509060ff41c183850102168a701ce211c0607840f38f76aaf745c436955798c0e0f2a761cebb1dc6096c76155778c0e0f4aabac1f303793f164658fad8be22362710ce211f8a076c7d654cf898e533aab9c3ff2ac555c6191832509160e22a6cd4d91fad55be37c956d888605e2165c2cb098155ae2348822aad31b04377556789da1034192955b8d16556aab2c6c10981246619180f501ee10ac2408844921b24641ec83e31219246648c83dd1215558e191832500fe122c1c2556187f2557e19383252805506e191832528351dd62628775280954f60fa953caabb123420683250d06556e0938462aab302840b45557843a178aaaac0ff09a244b2aa9c8f5065623eaaa8c921122e0cac498554f856a52d21cbc0bd072e0f32aa6d4f10bbe16dc38052f58696135423b832b01f2106439c87bb0f564bd2aa5c4d90855204621383448db711b440846d38da6124c36d5549890e44f28f8c493094247c2aa3c0452a8b152c1a340c589d613bc00380090189)) (q (ReplayFast.packedGroup 6 0x3e4a2556cbacfa2684b3e8c0b2d3e5a82b64cbb901423012344c6bb29861a22b4fc11515c505ae26a81550e6a44fcb4f816aad8f03e49ce479d87ca47b42f8839106961ebc9b184990f391a263448702ad8b0fa41f38c8ead870abc1568984ad83084479256bfacfa0dcc91c8a84ad7b4614a3ad47506155aee07896b9808e043283dc32b12390d3e6c384c0869b453cb1a907b0dd107161a7834d0b920712408c04910215abea1e877ead4b0fa4b5256ad87d213ea889d11324195aae22583ccad4b1f64a7456a38fa61d92b4dc2eb06155a46215930723954dee1a594e90fb21eac9bd52ab8fb21f7485a87cb255605e2a33d467061556f69e28782a8cf44d4a33877ea23f011c0dc4365856a045423a84e70ce656f41759081101a1ccc94784990d3e447c1b2874eaccf37fc78981db1e4157ae83c84712bd5599608f82e702f94a5e94b91caabd71dec3c19193238a5a42abdc67324ad51d63be93d7a27e49ea8d4d1a920ed2b3e2bb8acea473136c91c5245a27a113490e47c1984644fc26a816c8bdf196c9c545ed8aee1882204c0fb1569101e07d8a5e859f06c40d782ce877b0b94925432fa7460ef420384090b920dbc2f785ed016202cc197437386e65aaa387c7cb27811a863ed913f27590dceb3e8c050d4259f4b51947506e61f04324870f2af64bbcb33470f8c92134c03f870f18c2172c0a3846b0c924912387c07f07fa11ac202848709ce047c33a870f27ae15c4b32557b8f8211ac32494752d46134cb4d967d192a172caf59393248b03d4abd9244abd7325432486910b522e1c2bb8f652bd63d8a3e0d67d2d3630221b9d4750d425a8c24384d32cfa049cad096ad08ea5a9432492ef06562e4420b857b0f82053c56c805f06e55a9635096a3090e5684a3a969b2cfa32e45c695b12d4a594ab56c6a12d4651d4b3e96ad090e5684093923b0c92325453d8b87250e48d4b2956adad46049cb4d967d2476324ab52c80f22e65702a3ac6a12d165a8a9ebc07f0d2e15c491d845f28e94ac615692b086e711d49eb843f06e55a6ea5986a0ace7172c33a8297051159969eb880d06521f1caf0c349070950b63348f70a47f01fca1646a18d4259f434886692b623dc2350d67d0d225784b5696af0d4259cc65046a1a47e59f4238967b0fb61f748b987cb2d7212043509665052e3d12b32d5c118b11a8609395a1252a1a8491d969b2cc91a8635085772d495ae6ae089caad6f152c2a491c6ad5f5ab4b5756b581ea4eb2b59c64b27815ab67a896a9848e0b8ab52d2b117291a8632586a0ad4748fcb5255e1a47e59f434896ad12a229f4238967b0fb21f743d587cb2bc22a14b39c5cb1ed657ccb3955e1890211c432593c114d6568451b95e12d4610fc33882fd0e0e17a4300937b14fd48feb3e8c112d42055491f967d181252ccb5456afacfa30329d8d1bb25350cbe19792f8a6af5884a9f93572761588626b96ae8b3b1174226859d2c415ac6b3e8c0aad5359f4b548c0aad5f1744a9f924f0dad5ab6b3e8a82ad535aa4b55d67d18214b1696287daad535a84238967b0fb644fc0aa87e8abfb3dacafe8f66ad4f0ffc1c556a5acfa2682b51c67315155a86b3e8a56ad3f0284b4ec23f17715a6e34885a91ece15d42bd8b90ad3319d45f85697852e0ab45bf4817ad2e205ab41c2ad2d055a5e8e29684ac73133cb1c541d88d65072b4ac64925dd1d2e23a874aac6f1924b1b47f58aea254a0e2c7f503895a4e5598a9706562a92b48d45926555a3eb2f8f6aaa7f1354050816e8443010c04782212a7e082ab26d64d0615264e0508992ad1b02844f8568b890e59d2b17c5cb2c5d58fe2e686d2ac3f0cacb0f93a28da30e9cb1f86d08ea71d4c0bc568989fa18041fa84a909560f2c22e8700ad0f4a544cf55c78e8a1d243d288292b8d4e8e1eb93a2acff11c41758673022a56f48f887d92cfe4202b42c4712cf55a0e2bd86988f2711d42ba834b080a1e4a5cbcb9719b215ec5d04b978aee15d45cb568187fa179ab3fc49509ed59f61548f44acf7132427b544189924c4e2389440a50b188498983c090334a1440c55cd8c960aa4185877f0f964d14ae6849522694d1621d9344ac9b593489a54678886519ab3cc4d30dae12741d35677a49e05bab26c77f087659329dfd29517fd4aa61d2836e8c9b1d243da46418aea11d43e592a9087e483204fc4d502aa0aa433982eb277e571483c91850c82193408d811d0ef61df43bf86b9232644fc3e586fd02da05bc34f855501fa027ab3ac4010a0d4bbe1f292ee813f027c97c567188d6193cb3856738c963dc2b38c15510454c161ec9304acdf11c414e942eaca70ab4b29566da7c232aab35c29718cd59961568b86ac3f587cb32566986565992b33cc61192a19d4ada52ef899a0cac2ba92eeaccb11ac2668416a1db049487643a98f761f048c987a507521be296dc68d25b5598e8da814cacc31a2c17e8706acbf152c19f52ef88ea4bbab2ec67505114efe17586732b860c2c21d93bf0efd596e093808321455966269945aacaf0fd48b453d788d64f5ab2ad64b139d4bbe20b87c10b062b6440792eeaca715dc34c565185d626cab27c5c3073559363e59344ac970cac7ae43adac7e0eb2b24c50f0c1143f623d90fcac8f120c1a983ef07090d961b2879cac8b19cc90b5623aaf24f94378542ba39a) (q (ReplayFast.packedGroup 6 0x3e9c0ed8fc2838b132c9e4417fa7aa106a0b5c16b2cfa0dcc273837502fe071423a832f1942327c26d84872a9248e428084051952328c1ea83f70ce632741a585f12b9e4f4a197c1c502fe05acb3e8373065e226426d84872a9248e428095b307aa0fdcada8cbf2cda32e244cc32f06ea05fcb3e8a8318be32dc14b867528990cbe0e2817f02d659f41b9832f1132136c24395490a0256841ea83f711ee23cc2ba93e119564ee48a4805f01ea0dda479ccb9172223cc65748f7997e2e5465a88f3a29215ec1a580f50e7122660e2817f06ea59f46608cb7102b193c977432f86ea59f41b9923918150716b3e83732caa136c44c417f86ea05acb3e837309ba12045c488f302fe328462c95492472179c14b8ca919460f541fb82ed0c8232743d788310696563a0bfc8f308ea2e241b9967d02d612040bf88fd2a92179cad983d507ee375426a8b7503ae2fbc406880f102a1f2c3bb91930f422b64197890527c223dc62d88f9023e0a5c176918d2b3609f437e849d0d721adc0e24905a7e63182197c7ab2b6611d44838905199a32d45c5857506960e441974bef8bce0f54aa495b309022fbc656920d27c20a5c62d4cad82aa11d41af8c61195e047c9e082ed069618f4acd957921fa1cfc360804901ea4b44b024befab6659ac9068ccc96eb59f41af86910b522dd4156961c9717139c633922919692dd623a84e716ea047c5c548fd86ea5ac20bfc37511e611d41af8b8906e659f40b5848109ba48e45418c5f02aa047c33a88fd198e0bb4360817f101a1cfc9e0863d238e472c02493c301ea4b44378417f88ea05fa47ed67d06ea0dcc91c8a8302aa2e2462f88fd11fe23cc23a835f02d6120426e86bb17de4f9c9d292cf0c7a03d437793c1101e44fc9684b8986e659f40b5837509021374ad088f3195a32845c495492472179c1568ca919460f541fb86730c8232743d78831267932b61b984dd02d6120409394e311e60d7cb4880f52b4259f41ba92ab277632b42f383d507ee304c60693e1180d581626e96229bab05acb3e96bf15164f8453f4cad86be1a442d481270902137420588ff11fa2e3c5418cc719820ab42bd815507ca4f843208dd5195a1d0c96881730d821bb43778bb90cb6581483a95df86b2118a9ddd2ab02d60dcc26e8481024e538c479835f2d2203d423a95a12cfa0dd491c8b8f1506331c0aa86730e96203c89f81732627091c5dc52d185be05cc5dc52ab86e605acb3e83752a92302a5f7c6bb0902137496848f386e659f426e965511332b5c601437586ea59f444c8c9f282e29f244cd67d09e259541ba95df18111d2e2bd82ad0d3d0dd6278965508e205acb3e837309ba0dd444c8c590cea0a5c53e84cb09ee4bc43a5824d194522661ba816b06e61374278965508e259f41f184c709ea1f643ed87dd216a44fc3e5874b113223cc1b9967d02aa05ac03e848108e25b2c31e93c118ce053c0888d9102f123ce2388a8b281629aa44cc471098e13c4b2a83e309ea05acb3e837306ea1f743e587db227e22640aa88f3181a15d4b4c911291e70dccb3e816b09e259541ba8471098e0f8c27a84dd049a1d2a44cc6bb0f96120426e835f08e229ac9e0863d27cd1d2e3ee87cb0fb644fc2408471113218f48e580f5275a1d2c5354899ad064f045ba437582d612041b984f12caa11c4b3e95a106ea22646548b8914fa19cc2bd82ad09962fba44cc4c708e259f40b584f12caa0dcc09384812b420dd444c867307c613d43ed913f11e60ab40a596b5146d23ce23884f50fba1f2c3ed913f09ba1a7c989857b0c7a5a8451b489988e2131c1f184f50fba1f2c3ed913f15162e540aa857b222610fc9dd43758902049c205847109da1a2cab38463069222649dd88f3171229f41568155099613dc95587dd05ca0dd434483e919454eee23883e3098e13d41ba87dc91331aec24084dd06be15d42bd889917224b4696893e686eb1e6424093bb06e94dae2f8936b25d15b2e26e96a1ad6a472ab2ad6552d61513623580ff28995956b3e816b2caa01fc6015655acaa59f4602565582d6051c07a84c708e259f49e48a56aba312049dc417fa16a464cacd817f0dfa0d241a580af0bd21f9c6565381889a4e0295cd39d18091d2e3a58a36a48b15c430d51138d3e1a5c135816c9ebb03e420d4693822a1a4a6c1c0f927591a4e15792b8856f003400f810482d759f41b996cb09b648e456b816b1396274c4e483e50aea0adc4ec8693139a0fdc2f396548d2719cc23a857507ca0e441a585f123da4c549b187af0b8e173c35787cb17721a5c16f95d0856f136c56b89c92472274c2ba83e50d7644f4a598505089a273c1fb870125de27342f4863d07220d2c37485c7262905aeb3e8c052cfa5a841b996cb2472136c56b869302d6300c6068575056e0f9465f832b25ea3d741fb8cb482d75a84b65869306e648e4b3e8d8302d632a465182b78ce611e415780f722264a6a0b5cd832d965a8434984e72cfa0dcc91c811508f2179c1fb847b2d42136c15b8b8b08f20abc07b816b25352e2e5ca8b91171619cc3ce4d83ad960dcc26d8ad72cfa300a349c479022a0dcc26d8ad702aa59f427386bb227a4914a5985051b06113417283f70e024a3c2f4874d0e9e1d443aa858323d21ec4b668c8f193e327426880f924ea0d2c349841aad9b11e460193a31956) (ReplayFast.packedGroup 6 0x1b0e31486c2ae5f40e434a9030ae5b0c4c18a8f50a5973b5c9659006ae5707d48fc5729862a3cf2b93c2ef1c9924f6179893cabdf008c87395eea54313449505725831a4b0ab91c48d26ed5c86265912cae3f00a4298836b082a0cdc47bc8f70b015c761138e46ae3714ec10a9500ae331eac8c992e92e2f10fc37b57158d060a2ab89c5d10b962f8a483c4d7120d5c461f384f8ae1f4694972970d80760432b85c127051644ae246920317a2150c89557098a1e158c33686a89f8302842e88e709b9704340a641cd9b9607347e0570786264032b82c29106154f1621c93c4959f0acc56757038d625bfab80c67b05d25af28a5c05d03a11b0e8a586c3271d4ce61df87d890371dec40d880b232610e499c4075824a01d4850413d82320a8c09e56ff8536460ab7ed0351f4608447ee56fb8d820b7c37756f9852258cab7bc455088e05328dad1b52d215bd633f8706ade73aac7a7826b1e795bc61cf836906695bbe2438506addb08342f143ed8c2a0ed41f656eb8c5a443ab74d30f0605174e30a85d28edb02dc397876cadcf0bac409544f8536513ab72c19528dd5b8e1fe848309fd5b860cd9506adbf0bb4a7256dd85f224f2b6dc15f030547862e584d70d6247b48f087acadb30674a835341a682502a5c4c3f717115b5e092818d017e060a76aced504ce09847f94ed59dca096c76a56d59d6e098479d536b9c2a0dac810521f87b64daa54ec3db243d131626284c709962a72990c155264213e2b69c4d509ae3422730c4711cc15106325867528815b4689f87db09f15b3e3259440ad9b11c49914ad7832a2b5ab65c2ff02c64d4484484610126062a000c53306d60004a7fd4ff066944e6238857509e644e434b56bf807a06fe2a381bea9871044205810ca4b31374a6192590dd15ad602796b1804e01a2b50c52f0aae0db430c857ead3314cc3c383350f161d829fdd28701fe1f143a48168825b02549fd405983aa0164096818aa2db1ac426b916d0fd11a6e5e18bc70d362b7a415c6b105d605543a9830d088620aa1dfc7ab23260efab41c4cf289532fe340867d0a56451465f566d8c024e42008d0b90022074275ecebd04ca3e4a785cf111d42105478553db8ad64f6ab35c6bb236d595618282a920d109f633d827cac9703dc40944378ffa201c3d591c509f213ec248843707754ea627184c72751588e780901b04ce3ed2b0ec0ef020957fe20595feac0b4b34af395ff881e19b2ae7c19102464c3a99dc30502d50efe1e083bf087e4cea5c4c0c31712065425484ad079a56d622f8182a89b1b1c38053e1804e14bc1d2923786d60cd2111c22303812f0626e865f23b92eee173811f02aa1d4a408cbbd080248e42f38bc917821924a318f71148e2eec07c832b1d6e20447ad442d978a10b45e593e109b2136c5e08bc92cfa291c91b8bb901f251344c853e1978a10b45e58bbd15ae2eec1f2857527c22644ae78bbf07ee56d2ae7c47507ca19cc272834b0f3a4dac088811505ca41cc56f53e195ae2eec24393e10a020fdc5df442d978a2ef4ae78bc92a9244f435d84db296651bca3b844d0a0a2f045dd870107aa0fdc2ba832b0bd22efc9d1834b0859573e5e295cf29662f02ae7cbbd0c924bbca378bbaab6b2eec5de85e72c962f02ad9c401228d56b633f93a0ab37194c8b795998872459aa91c2eb054e0c2a952c0f906c51a6e238869b17925a14325914d0fba1ac43e58bcb27824a9234dca472b362644acc8471127a2f2ca919417176e2f04240869b055a2d749ffc1992b411a6eacd8991148e566449e8bcb08e2132c27b87dd0f9619cca0b8bc109ba4ffc34d559bad3e291aaccd1d515be0bbc1798bb7286e2f2aac6c14f00ae07b40e854a5899613da345c2f70d164d42a2ccbbd0b96184436695fea89b18447e58bc925ae2ef2a25c0f9102505ee175817a91b7236ca17c1270d06569a0bdd193216a05eaa14c4c909f12e260ca959882cb05945c4459d87fe16729c5c687271533962388ce4a81711a4a2553d188ea4f42920c2a3248104fe23b813ea7c30f6c9f0534788f24d1aa03c4c92b19500e09494a4a7e70464a14537989124de29f1c46927c54bee23692faa5eb0f6c97a53e78b161a8a9e9c47f27a54f5631b866ca7a7197c9014b7589922dd29e4c2eb0be21bf26eac11f1ba94eee1758c40a67b0b9c1758c80a6070b9c5fe52d1a66e472a967c5910d514576175915c82f705ec0be84a108794ade1528310a55703ec7d052998b321a9291ac291285d2ba689a830b09422ba43be482b90561dea37ed0b523261bec37e84a12ad9206e175877b0f06206c8c991c528b210f2914c6b10522460a90bc6810d554826329963ea3971f6427c51498a9219b28a1c6b10dad425690481409f4f1ccc8f490b50fba3e9a7e1d1c522863e9e98b8495251d386e239811505da19eca0591f1092a42026eac67b210132fe2c886a4997311049814cb7822a05f2656c2af052e26d22c9c0b10bea4be21cbc3f3072d16262c985889957122ca00814c8b1316242954c9f881a501a630c5750c352fbe7c18fb1042639425c5c4c9225d2e2612a95ac96eb425436b4ad98c96193c63f49078b9a1b5a482c5cd206923f6154921691f30abc325929891ef1e2c3f748f387f2500a44cc11506eb0abc95b43738c9e4a1c91a869881e70954079432f9c36))))) (q (q (q (ReplayFast.packedGroup 6 0x1da62a086250bc102d602990b7016a1cbc3b145e38b6a189c2f14765808a43da385c54526cd142630c869506da07a4284420381160ed43b68202804b37ec78980251e3a3d6a0f6c55703d9160686e87868a5b155c0f081ed8afe542485b40ed8c2a15641da80b70bee1f4c39840259bf63c4c0f6805f004a3d440768213041a0cdc7208043086a14b439e8513046607ac2c08f3f1e6a097c7b2458181e2393408282b92702583a296c20d008610d47b28f3f04d63aba19bc20d2e5507b601280ed042608343b281ed1bca54f46fc41ed841a36d406b8e40838f1da410141a78902471a075d3a52a090096012836706d603b410980eb1bca039471f40eb81ae037c6fb4025804a3d4407687650426083411981b92e3a06ec0038de50a1e074471a806b83c20cda012c0ed042637ec0358025005a03ac71980d71bd903ae6f4855703ae14e4109820d03e610d46f9852d1bfa42dc34a948880d716042ab80ed042637ec10681ed00d607ac78c8e35008610d478f826b04be4fc47518f170a2603c4726810d2ba20412035cdfb01da084c2c088f70aae37a4027808b03ae14e40d38e33038e01acb7880df1e1901ae18e87890f221c2c38f80eb00d604d409b90f31d4123de78985571bdd16062c088f701da084c3b28def83d638d40648e8c8ecb37ec789458183ae1d9407682131bf642dc2c087f10e3a37a402780688b03075c29c820d0b023c4c0f58f191c6a1a5402184351e3d37a60f68def03d637b20f6c1ed03e63c0a3b2c5390ec25dbc3b248f783ae0cdc07682131bf614b40f980d71c6514b66f280c91bd10cde2ab836b005a14e4b4c87870b9e542a076cf231bf63c142e3820d066e03b479681b9008e09ac75243379e4a075c7b18f270a7214b41af8dfb1e0a171c10680ed2e565c740f58f2d1e5237c478a86950aae23dc2c0971f1c6e1fbc7528043066d00d601a90f09ec737ec7828f1d841a4bca296cdfb1e0a3d8c6fd8f05272e07d479481eb1e2a155c78e852f03ae171c6f8836b06523c8c10680ed1e5a481c34a80470a5a160471b87ef066f1e2c19b53979bf63c14106911f1bf63c141068f891e5a481e752826b1e45445602181b8866f00b41b583370826043400c91149ec743247934f37807a06e278ecdfb1e0a3ac61068e469c7307bc9034e2b8d821ba26fdc2111e5d071e78382111e4503b61068f890d3a154421a93f103ae0094025803d1c5637ecb9581eb1c723cac7588f57272e3d8c7a08f1d034e022418e855700a201ac38b90dd0e16071c076827521a63cda71cc2131d4a3c9c7948f231e2a0dac9f0813700a21e4438f806a9c57075c1068e2b1c8638f46f2972b03d614e47208e351c720dac2ab8051026e01ac38c871f2edf1e2c3e883350b9e15fabb6c4151eb55b06b608f4ca0c318b48304dfb9bf6084c6f85575807a55d2bb5c03f27c95da6797820f1e253da6290866c8a5b083434e873d0a5a15347b45489aa1216027b4c20d2e56009c0238f690372075c0f588f704263d8c9cb8f1d0aae0144a44858091ef3cac7948f271e2a4f841b5855711ed5d9e0fa86a4a72f3d8c1b58f569ed308349cb873d0a8e15347b45397841a084c796873d0a8e3ca434a8f229ed33da49cb8f62a10701f48415765833605aab12c1192c4948b607c922caec70a9ca135761a17610babafc195231546d68da814ca4830464920575d85d61bf29bbc4890d064ddabaac53f066e4fa69f481a2a9f75d54a05540585c251f2842c2e70536421299cc683091a2f4487586a6a6574ce4a0251d18cfe4742419c47107ba5d74a7d87ab0f621f6441984f509264caabaec4710ce61274248813aa4571924339922a8ea705543a9830d08861dec3be9193227e49ec37c545b89ae516abadc0f908315d6626e91f30cbe53b4374804927c95d5e175929eaeab1eec3d593a2a6a319fc9a847a7833e42b23d2c11502aa0bac84047458f4e1b5a1d6c7450e921e9441486d70da612741d65659aa7e1284b2c5415a82a4eb2ba9c4d11eb95d4615a93452a9d4c2e3df84a126154a26188928902715d3e32d86c11c9a0b4aba6c59f21895d2e0cb9118ae9319fc9a9574789ba1302a03c155280d5d1692787e2ae8742d49ee5741824606349875677acee44bab9fc5430abe1692b9ec07d029945be267846922dd5cee2df839aa46f10ecb3d50c589120e2a7bac5512c1915ee0d881ad050d142e299923683ff437486290b70a1607fa197c57b1eea0784197457b8366079c19742b3856615ec3398e609bcf00b46f357398bb65beab9bc5410bbd5cd6267864924615cce04190a0a6830ac407c80632681586632782af26d1467e8cf8428aafb11a4267957d2c7d573e0d881af05b131be2ba8c6eaab707e40a34d038ca6340aa83c4ed2ab534aead88ccf0ca632ea5e1d6191a6e194c69548118c96193c61f442d978620444c8819b08594b5e17581550d624614884c443226920465e18a4710222ee4216819515be4b5c07b912d22122eda96bc4d51779442607b96e7252a2f2a408c19f085b10b440895b3178d2046216910910222642216d2d7085a2f1a96bcbc5177a45e496b8bc8a2135a2c8845459815e573a884cbc52a0e136ca2c8bc8a067121c0cd95a0a05f16942d186832211123e817848f2046184c812502fa04e40bc30c9032ae6340247d181d91f7d) (ReplayFast.packedGroup 6 0xdc641f88cb2ae622c218dc3d9063622a2196c3d906360b941b888a905d20cb21b8c3d9098e5274892883f015e11cc27a87d90f560efcac185f106df5ef4458432d832622b218dc4ef0646003c010918b24324974aae80d108fe1224082883f10b622fc45880f70cdd02c61df91ca80c322d446780610162456c33f88b729761c1c17283d9098e13e43f28785061a22b2058c0b1119502ce03f90a28163148c28e860511b222dc2f884f1116e0f641918325086e3dbc824905301c603742018e8909120e94922838880c3221c45b88cf1cb22434be7937b049e5f2c03088d9119e396448680b11216237c26392d08163396448694e90fb24cdc4544061af963964308831b1b6211cc08a88ad0162075c46c85f50be60bac8f884fb1f863e9c3ec87db0fba20d40bd915d0f421e64ae980b307720edc24a815b0cee22c441d88b506e215f4030836f065a164a058c1150162248448b88a1098e018c158906481630454239831b0bea17cc17591f109f63f0c7d387d90fb61f7441a817b22ba1e843cc95d3016602c41dc83b7092a056c33b97cd113a226c41c857d06e2018497c832d06dd5f36158814100c622c26d8c8ad107e1a0c9d0955d112a0a946bc80e71b614deebe6937b11695f3e45a8e59121a5f3c45b57d181ee4eb2be7c5e926f65f3672c88b0af3311bc9d187ab2f315f2e33f944caf9322d4be3c32b116115f62be85330a5e0e9abe2d74912115f0e490959711c13b0e0838ec2af8317c446557bf8be219ec37b57bd9cb2232a761c5f11d663b0c41f57bb81f2513abdcc19f296549a62659268ac2f122c191832507060e140419616af6f148c293851d0a2a234abdac649033a3dc2bd9d1650dad5ec623e84dd0646003c010810508553ab607c8eac927f212c3248850925324a4324893eaf5f192448a45a7891656842d357ad87222472a5fc18d024648ea9bfd4bf26fe4e8a83dd07b124d5eae2ba9014af530654a599550af4f03e477c57a1af424462bd2cfb11d0e083c7f457a3919e05ac4434871864645a4820832b10e14d661c883d709aa54fc0509358aa0f103419284812a0d5e8622694bb25d91e8e47a8487033637bca3794b322320f5420088f111f6240c3d18900af3f10040ca85e6af3b552c34e9578af3713c40d04e79864645a4aa98e789d8703e445f458588ce161275ec5230a3a093c3044ebb9d863aec12f82631d795e663ec94c0af2f220c498894125ea245abcac19f11e95e4e05390cba19616c28bdc65322f5420e0c69082af230644841889c830319fc0c0977487f70feca0d578f89b65e3624292b49cb30ffca0d437186960f7472c814106e214cc158857ca86350c47b3578b864624c4a768944af1318f49ad4181a5c606048bc578785620c42bc2c323001e0084082954aaf0746f494d57818d065dd2bbfc6c12ef558e623696389eff11fc3418f7eaefb0684b3e4e41a52a4d4c720521385d2484abbdc4ef02c6327abbcc2dd0d820c8c00785270042145437681052a9619aabbbc00f00420434a7b4f93832e140a761cebb1d8609741308f92aeeb13a42428f7eaee7147400b9772ad7f07dcb5f56c1ad823c22bb9c24903a152260c99488a4331a0c277812f1efd399e25b84b108c5396623792189c93392472c82111ccd5dc6157934a9bd311e41578de8a7634ec40b4576f844e3e22b8fc4dd238d5bd616e82db0bc95a662a4852aacbb136c27f47d38fa61dbab24c21904a103b62d780eca1830d2c19590c0a76710a407b93b2a7ab15449ea561394b2296c1958a5ea4570a8c91555d1a38a50a2a85d67b08724c42a84c5f11edd532614a80f71d511fae4168c38834b06942ac87eaa98f3e1c76f54b18a420962841c1232105522617894c895c30464570544b8be25c62995c3e10be24caaa04d6551e890d3635d834ca51303dc94453fd82123b929f1cb5f1ecd4cc61a583df0be252c499853db81ee1344b0c539781ee4e5a9cfc34b27c54e5e33982a92d794e3615387bca64f1a0c90352c98d064e7a952c68704ae0a2a932d70f04aa5c52910d66716b904fe327813ea40f12149cf512987b6172c358914321e717c4b8c881ea1e311ac324965ca1cb0ad491650a78b96416a7b2c1952b653d8e15380fb25353c8e242922107f616648cb84d90d4a11747914f3f8f8e1eecb344e379c6e4c9c0a34f358c92587a796c3f71bdd3ca62da964926e53c9ea5e84349e4b13c42164f23870643142a794089e3f43949ed406d88d20cac1eb834b00d93c6614d92b29e2f055436d4f0d8b323c3278ac155275a44a40bc4f0d891a541422e86a507060e2c32f865d281105460a882d89e0b0a340f8c1f12a4d3c0e31b8e4c9d5f049cb0945878d02161c35546ad88c241c404186ad21451db626e840b29da197c8f986a522420c8c2a28049056e1164340867d2c3a14ac8e6876c9d4b0b7417783189d47137423f865f23fd01d603f923b00ea051c09094c68a1700b42854e8d83324e32720c017004204cc7bf4e3f8cfe5bd49fe87029c6f01241a04e35833656ca719c15508da4a926fec4d72c9537e633a80ff1bf137eea668f890dd537e626892c89bef067ca3c4df1832e462a6f7c19b2ddd37b6268944a9bd3055408a926486c705541b14de5880245a247bc4dd0d76429a27ec4fd0c0212ac9c7478981f653ea3b6d0d70dd1)) (q (ReplayFast.packedGroup 6 0x5c03086910646585448b857520865d94bc295508f2f1e5c49d86911c421a44b0a9057122d1e5e17588c3207a103415e90368ea30f741e0801700c222dc291851d120223fc3a889090c0a17c448086911c4223c4b0a90568ea3218434884e3252a237433a811f0f463884bc2884511e223eca3b834b080a476c9b743dd87ba0f0400b806111b24a544568593acde22a21eec3c1002e018423888b707ba0f8427d87d9279222b21eec6f5120221dc3eb87d91f8a5d721e0c061116e148c28e893d0c0a24f4348800f0a3a145412182492ee603840de85a31f8a380c44a432d915250dc46c413d8ce61e9200bc13d110e5d7c1968017116e018444387510b2606542308163081a1a4471094bb239e3f141e0890311ea2404ace88f08783058c34885270a2a0bc41e0866507ba3db2196c8870b2606542279674802f01844438751032a0cb40b1840d060a1a44191800f0a4e008428a8f5b2966041c1fd86651d6e3dc420a88d5002e212a196c8870b2600762309352802f0ad423c8323001e008400e801724521e5c872832d2c7a238a2c9c8870b26065490747a7856a0a744204593910e058c206875109de0184348868f08ca11ec2c9819523ea41cc422890311ba23ec48482e52455164e0308691110e13bc347847b0ea20c144438163081a164c0304751910e13bc030869102461d4409e8487257a1a3a09ec13d11851d46b9288868c1f1ebc4189330827b221c09e91d5032647dc030869107821d44a449581116e148c28e9353049e183c7e2905e8ea3149c28a94890cc90f068fa844f0e0a0f02337c91b0c92247a1eec52700420964ac086c105ba0b4a1e0c323001e0084082961b085d0ede07c931e827b221c456813d11b219bc382813d00c213bc34883dd08fa0edc0918750876f0c8c19283b723160f0492e43dd8cde04f427780610d220f7409184810ea306348c5868e87bb0f74458470589ba5dfa1eec8b700c20f74a7487e50f0a20fc15a83108cdf04f40308471116e19bc498892129821f6c2c19287110519be03088b70ce6003c010801d002e19bc382885d0552495a382d417117d19be23888f510c223ec9fb94c08b270edc1fdc9091262251444190e510a50ede29185270a3a145446988ad107e5c0c454436faf5e243a09ec3b70d8e5dec261806108e213dc3ee87cb027a4a5444096b310bd04f694a813d2e4a20fa09ec3fb0d8e5dec261806108e213dc3ee91e90f961f643d58323117e0dbc454906f236204f21b7c2ff02c61134227847d239e062c2f480af06dd0fee363977b0986018423884f70fba47a43ed8583076e4a541fd936f248623b21fdc3fb2e4a21121fdc6c72ef6130c030847109ee1f743e583b72e4a2144b1b8840878303440658384876f1b1cbbd84c305fe058c0308471116e4d4c38284610bd2062c05784f70fb21eaca4086c72ef6130c030847109ee1f748f4929509ba21a448d88e126de5c94424436f916e2434a3f83c10696242a196c67310421f8a09dc19f28c501860308887119e0dbc24284e9065a0fec2c989090cfe04ec1db459386de233c33785930e0f067cad9466f833e45e22c9c8cf22b60fec1b787a7128a250419185230a2a136449085df0b96067ca3795511ead0fee1b788cf07f61bd445b85230a3a067cad986052f823dba251c19f28dd0fee1b7832d119e22dc47a84a307b60f5c48083fb11e1128e196836f0b26136447d8405098621840aa88b709c6136c48186b111ea0e4425187bf10da20bc3d688cf0cde24041fd88f11c6a554c234975b108919be2f892e9087e4d222c9c593065a233c1b78485116e13fc281866f11f65b8420083fd108a240443088f125ea23d2337c36f03365e122c9c8cf0f4e0dba2bec46d09a21d342c197891eb90cb62be88cf06de13a4196955d116e164c30883b71242214c1ed866f07fa5e1430897968cdf214c308800f0a46008428a9595128a177c4419785020e172c07b8ef08b2713a4aae8323001e005c94a885312820fec9938921122e228404283d700c610048b495511c2d15f62be88cf06de0cb445b84e92aba003c00b883f11960fec9938401116a22c4042889507ae018c70f457d916e0bac1b788cf065a5e04088857d05d64f7442d440d89d20c9c20684db2ac915f62f887510eaa1ec441b931d0df610fc358958f07aa0f6caca891e865b0cb445443b7919e148c28e867f0c125132196c8cf065a23641db885a886f133c8bd43b78646148c293851d0a2a41dc3aa88372b2e234ca769555117d0cb6467836f090a13a4291851d0cfe51347208e350c1104ee71a8e4080c30184467813b11860cb41db97c5032a45e428a85231eca177c45b83230a3a475c3028941128a51bcbd48fad0b9641121dbc92123ae23d2196cf65116e148c28e86f50c0a22d47b2819522f2145429185df2f82232c85388d48277018446788b702760cb41db836f22f23d9446588d50773134c89443b7832a0dbe03088c2865b0cb40ca891c865b230c37a848522f2486448f88e12f860ba441b87852e0621245f69790863750943bf413b91b25d244674061919e018409d974911b104ee4678061116a22dc1ec84c707220cb418d867b29ce19ec19683d9098e138c2f883b708e6046427a813b0fb212643e3834b06dd0ede1b8846f07b2131c27a87d90f56560c0579741107d) (ReplayFast.packedGroup 6 0x230c00b832710c2221c42e886987e6567cab180af10c720fc23981152646216a42ec51d0a46005c193832510ba181c41c80d30795217645885150a46232c00b8327064a22d449e88d50bbe21742e583cb07a603447b5485d8bd2232c46188b52b5e1f7c40183e911aa172c630885c90c3005c42fc0c303260bc4a4e485da2b6233a2f6c8c3119622d41f384c710b624f445684f90fb242d4360977b110e41dc94a88a8883b232c2f68895002e0c8c30d8c610ae210744584853919e232c00b8325064e0f2c28e851529e222d471085a1209a22c2428c017064e0c9447988cb0b9622d240dc2eb103501e60c98078800300b400041a389964c8201bc03703450ede23383b6909f135c8a1484d82ea5e6a036c4cd00d9212e01b9754909311b4bad48478a725bc22c2c4c70b090ce629f83388ed316d43b4484580be379a420c46d2ea500d629e80349077132cb6946c989b650e22f7c6c90bdd20e6abb8016906f3ddc00b4835845254f211bc2372345208604c964e8ff7557c00b47b3aac2005a2bdc57b21a91e76272879c82ff11ac0bf47b1852e5892112c2dd044901be1ed806e8e9711d43a547af88f24db23d4c4cd17c11e9e23796ac8d0f0204a5345ef8d0e17ba3d2c2a92d851e8e26d947c8f2f011c0824339806e0ce2340c6810ac654123bac6c927151d467c49760834714fca4981a28e9f0114aa394a127c919be332945d2e35199601883a3014d013606480cd0099181670681db1f29169e2888f6888573fec77a825d20210fee3258d02878314eca81436f9d02414410a8faa865b483c23091ce820f01f49c2406183365a2a00bc5150a3a149c291832d11a6018400b885b020e0dbc456940707824a5446c43c1915a564c454436f865a148c293851d0a2a234c1b7810711590dbe0308017065a216c083836f2b260f04215929507f64b5c8af82b5127d10ae3d38841245a238a1e0c061002e216cac984d7020e0dbc1e081550646552cabc80f50c7a05b48af87430f9647a4ba88841252a214a1e0c1752efa23fa1b7c061002e0cb442d810706de23fc49c959311ca1e8c49d82eb2b990dbe03080172eca041e00b885b065a018445b810706de0f042154593824e1204746442b8a46149c28e851511a605540cc85930d22586c3eb87db227e0c8ca0b914d0d6249ec21589308b271a44b0d84e3127224ec26b86b10c9644bc6c0881f2f5a1de2215c48123310f0675e95e486df018400b832d10b620fc6f497b68277132c9d94107865a018434885270a2a041cbdc8664820f0184348810702763882083c3232af2005c42d8155065a018445b800f0042041c0ce977706de24ac47191e31262456408693a486df0c8cabc885b116e018400b832d020e5ddc271840508d60dbc1a583c111da19d408f87c70f764a1a1e0c061002e0cb442d88b72f6a041a1b7c46b02aa4afc48a4107864655e40078021020e0f04423836f121e03e40cf8eb487830c8cabc83c10cde0c14215800f064655e40108107109203e4bca8eb488570c8cabc891a87830c8cabc83c1085624ac6f4884a88570c8c195819f1eb10f060078021020e0c8c1e08649065621440cf8eac87830f5c34885230a2a24ac0cf83c10bbe24a4b0a923c8783067c2008f6086cb11ac20284e306963cfa196c061065a0d941e088ad1146103616e86c10d22149c28a85db280a1bac26e866a87830f041b2832d002e018445b885b081a093c47a440d82aa028420695732f620d842d3800f0042041c106930111fe249c42682dd01f238ba206c40d07b20f5c488440d8142083498081550646103421584dd19ca164c2d3892720f6201471e80f9033221322d3c5a72981164e05089110eea243a215c2dd014213541c886c10dde171c1d587a90e9254fa206c15511fe23c423887b30ff623ec26e891887830d9419688b709b646041e08f2526024b9c200886111ea23c405083d71cf10f0626d973886cb22dc0308017065a0f0421584db081a054c8c084012dc245a42c9860505d60d9442382b50ea10d961b2874f10911d464878e33108d1d3e19183d706ca4104195884a8c0b30ac48b88531262045415a92fa8b270f0419684012cba113426d86c1081a1454976921d057a51f42f186ee88574604434886307ae100443843c180c2005c1e088c30646164c4419417242a24c407a80f709ba10ac24088528b4f425ca9f459385d657aa1e0d2951186005c2c98060865b0cb449e83c10ea2005a196c8cb116e018400b83c10e9e148c28e860510b623644618691001e008423894a50fb21eac8c99331065a22c42d397b11d851d3e1e08061116e148c28e874f0c0a1e5c3d287af2a12220a3d7c01700c222dc3d78fcb02d51ebe26d8691001e0084bc281072ef2242442288fb0be203e475947a589b61a444808fcb2ef11e5e00b83050ea305ac030474f87825e821eec44d25d90f0600b806107820f743cb929511861d3c42f88e70d22003c0108e212eca585446f97851082041c2ba97a711c51d3e030801707ba1d44461840d02a61a4433a906d053a1d3c3e587a510ee483471088628f4b018400b95930ea11e8ea839671124d1e5e3cb83dd126610340a9875100c2250426d80170f46244c1b296e1109d1e8e49980610d2238823cbc5230a3a18143a883dd0782005c0308691116e1e5c2f8893b1c42))) (q (q (ReplayFast.packedGroup 6 0x23c6244838491cf15743148559019e239c1c98c25183e23b61f08f6091cf033c1168f508b43451c28384830b4123967f18e7f041e3ea23a2cc25183e0f8494242358a9a08d439e43ab89965b440b44361893e12843a283aa86a30d441b0846708da281a471c2af18892386b838fa504b63fe246fc47b2951177e2ef85a891bb1cfc21d97428e431c8405348d99f2a09747c548d583920a3a469c1091dd5233e07f80f7139d232e004932c9187097c7a248b788fe22da45fc119132d22de45486610d45205e238864b102e4f0245ac67f224122c607d8a80915b0abc07d864f1dc5220e4419202915315142a191c691471f64a5244bf897e12ac23f91210d5615745eb48a1855e52d244ec199247d226e0d08f50912b5cc45ae48878cfe12149ad88838a861aaa0a4d23302912206325924d104e209488887cb268d21de03e952890e30b941454185824606440c241bf808e06fa436c6ab2a0a12140d048699e3e0a3a431d56d262121861859185278a1e0a42ec1092635216e5f18bdf0be22f9a429cb7305da2b2241fc2e9189d20c625384b70ddd1fee6b78dd7082a373a3dbc40b27051bee2058451088e5514b2f803f07151b260198089074a5e4a2fbc40b08225ae22f6c03f2a89177e2a283848ab3189c293c5b50c11148e02094c287eb1b8c1fa451588161044b8644fb9ad204dc6a54449888e11220d1c39f034510762ac95112d4617da206c3ed22e21f8a1fac5492bfd0fbe28785110c0d0b3616682b91d750fb6234922e87970554ac54393872639f482083a3208d0e4e1c9905107423a1a1c9c39f074a3a021b8c30f22661bea166d2cb07263afc1348ee8840316cc10042cb8d0619fc1814201aa32433c10040ed859a0b2a029c05301d9068e42383690f1a1edc1f640ed810e03b20c0cb7509f505ee0b193ee8043005c00783f90042230c007817b0302233ca0d88b107c622d20c0c17b030222b400787fb11b20c9c00b8325079a00844618611116a0f8c1b880c32cfe221a0bdc00f0ff6236401088c3030222b400b8325064e0f3405788b5098e068c467847109ea1f640bd80c3110d068e00785270a2a148c28e81a311a622d419194ed283622fcbe390408347003c3fd88d90042230c0c088ad002e0c9419383cb0bd20f3405784eb0d62068c467941b116252dc3ec919302f6565c44388a9025e55747bf883f2c7222fa0d1c4c907e9060600787fb11b2005c1928327079617a401088c303020fbc46a84c90346233c1fac471232a4cca0d1c00f0ff623641f788d50d6200844618181002e0c9c19283cd0186221c1e585e9015e506c45894b70fb2464c37b84430346216a1f7c1810042230c0078323116a0fbc46794ed283622fc458832b1eaa4c640cc883f01f2216a1f7c00f116a005c1938325079a06047b080c7081a3a0442d80a11145060600b8327064a0f340618887001e02bc01088c30c2222d41f188b106e2506c08a88cf2d9a216a010c0210302067c4564181801e060400b83f5264a136445f885b09860084b4488d903362e2441f888701f25b9a0c0c017001e0fd4467818109b6595c45a88bf09fe121cae4883e8303005c007968911b2233c3398325064e0fd41e585e90a2a2354999882f1062160c3e58181117e19242358697116a15c40bc91771161060600b9657001d05e632496688043005c1928327001e0fd41e585e92d12236428a91470d92179c46788d5117e19cc999846b0c92133c41788310b061f2c20b86970ae245dcbe4400f916a214c20e8017004222c400788bf07ee45a2010c01706460c9c84580cb2c8d003e465800f11aa172c28a85230bbe0c8c9ec400f8bda107400b84eb0646136c35d8c9f02a6003c33f9595030253b4971977507de221c45f82e5022222c4266846902f20cac3a685832f12105a007c41d10a6232c28e8515119e003c45f885d2cba120c010485d90a6233c00788bf083a232c00b851d0a2a0fbc010c8b10b4215d4195885c801f10742f68323001e008423d954b020a216c49e81912ace22b44438bbb11512176191904290a7107400b885309b651e2429c85d119623542e5841d002e0fdc429485d883a005c1fb914690a30cac73d45ed906e10764658017064e148c192851d11862174456841d0c0e20e446c83cb015e030c1f98887116205ecb52441d9186005c2f680af0186221c43180170bda030c44388c310ba22b420e88cb064e0c9442d8851119e5e8c3eb80d10fbe0f2cb0b88030bd222c41f485750c41214600b84eb064653b4aae88bf2aaa22a22f6c85b0bda20fc465885d115a230c20e8851110e0c9c00b959f11621e9c3ec90b509d641dc454955d2a0e233cb3888be8bdb232c461841d10a2221c00b83272b3e22c43d387db227e17b442d84dd02aa49a445f48519186005c193959f116222d442d9725107e1c14b6388be883b235446588c3002e0c9c192841d110e030c3ca83d3079a22c42f483d510a252dc30fc7df1006187a20ec8b50a2a148c46588c311aa2174456886111620fa4a5b87df10061f6485a801709d60c9c19285cb0bbe21a443683d30bd2107430d88cf0af219fc44a887106560dac45f8e2508fe01f472048718b960c8c823486d802e02bc1e296652cc222a2434c01706460c9c19283cd07963d7c81f85e90196186c1b58e1c90c3005c193886890bb) (ReplayFast.packedGroup 6 0x12f4aa1418987f2030c6c2835b1cae18040c184bd193e11740c4824f03a502d60618d8507f206340918e570306062425e8c9f016a0d6c17884bd193e117430081d3ab4e5ba205ac07729c603a4a658e06810b030c042930f0246030c042930f08c2113c72b86290d56093442f808523163922042c85f010a030c6c2818d24ba038406d8247049a0b8c3608dc10bfe17ec31386292172496408480b52b56380c37440b585c6030c92e81d302ea1b943528e431cd238347dc8fd31d2e4054044855703c202d26e0c24705c6030c1fc824d1b0a528c1e783f10fce0ae42548395089611741ac863b1cf238ac6e08632898b131427b4e79a28a47fa0e9d52b03a61f9a72cc7a5054e0a944c54085835606c4042818d056e2362042c00d01860fe4277808501d208b4987845508be327c25484bb21ed0216006801510be030c126930f08c204bc0918085232e39267218f44916722cc7e78e49041e3e4272bc0c307f20f3c3f384bd2b690d6e06180232806555c1ad4e438f4a41a2720cce5299538f62408e2f88164b1c87b48f391e63fcc7c58269200123ce4798f9504c6406a2ecc5d929da479402492d527c9388602885572915387636082d69b0b0c9c6c24e17895212b404d4e03a9ea23624c9c99313713806a1d81bc9bcf0b743754dd7a81e2c326e7c5e916525e6459f4db1a3d2503a35ec29525650fb626683ec8cb7137435e865b0dd9080e2d982029b0b0c9464f80169b030f645554d6f80365502681c84122ae51a2672c019001602b260ac109056e305265fc26b1e211b8620597468c771b8c370863a993f0fe41e64c2581fe4a1c84d81728c7718ec8df4c15a39a49625f1c48d0b0e451465f837e97c3004c003810c97bf03fc268909d250d2f1e2408bc697af06e488f891689eb11c427a4bc789ba4bcc793971e886313742184bbf81fe03dc5024b7596ea3b247e882651f912dd65ba8ecb04ba3f325bac26b04be3b1a5b3c0f72829281e79391c68c4b16d431290fe85070a0ca6348d99daa2364762499784b63ffa4c0c48d0c7a480a4a2c11529f925060048ecc927f051449dc03b020924e6b11893904d209ac76249399dca09b47ca4933a0163b641368f8e926315449f8492b855e03dc23c93b092530e443d449278cea44e248fc5632a52247a490d72d06310f761ee9118923f049c97290a10b5124765d885751735246e48e891f12365bcc00594f4923f2474b938f030a2658348f7491d9e7a3ccc12d825f04ba3d3c7848f751d55246eb7995ed1e7a3c241338eaa9233395c25690cc90a7214c5b04917833201dc0a349158d8e453a489c6411049244693d86d6921f06548bc490da35e22ba485c68306fd242626b91bd2a9d240e36382d89203133c35882b50ce61924960941c91ff0c343bd878323264714a8548f59e3e0a3240cc29d10321a7a479c25b04be3ed2476c20b27ea059c260466f842a19ba473c461089a039c072814e9167392410982151ef904b6229812c915f122433f92d28ed3193c3fb475f89ae4c323a2d579240a43f22d0c0ff097f4a8484d940a82f70bfc0bd44218a7200cc19a43cb8a6a079c700428180a2076c03442018a1e54c2079c1e100dd02f604481db041e080203acf611eb60e84722406f804e1d7a026c0d301925cb431480cf00de094402682271ea1013602685450c52157403780cd2202033c03a85a1050202f4b338b6c817b599c7b083e116cd01d602685450c52157403785a52e5a033488080cf017a03cc03a43c798160d1657e8c3917f255545304075804201d4b338f4516c60a9c4c04281acce2daa079d667112501beb96804d0a8a18a406781f5047e178c6c2806f01e610b45e288ed177d03ce04980c080df024c061806f01822ee456f933b178d01be06180930a8a0b942cf806f068a01249c980c1085a2b7c4c8929f148d03060128e431e56083c787406f81860b2c03780c1079213ac010847f08c64d540058049272604cc1409121097e108404a82bd293101be00688ab110a4cec9aa88cc809b18a42ae806f078e0f241e584f1019a5354061804d06260924121809301e623c447d85a50a82392c47940f3862618a42ae8745221e392c34d404d819e01bc1e483c729aa030c026855d01e60e4c2a096eb047e178a079cc27180a4cec57b404d819e440403783c9079603341e394d511e201342ae862911f6239c079823f2cce2d92079c76911e90136037804d0c060f2406688f10796157401094ed01e618f48a288bb115e161445940f380de0f24a76855d0c52033447888fb01860b2c1bf80f291f7151c0fa85a481e70424166404d80de0f2406688f1019e00841e583c729aa030c314855d0c0e0c0c28885250b6a4b942d281f5047e23d4a768109017a0304026939b21ce04c407948f591ce309460a8bbd07d20dba479c39317791d162a381f50b450f2eb96806f07920f1c314855d019e02bc17280cd29aa030c3a28c0b15fa0f2c53048e7872616d4b9b4745a966451cb7796470a0a58d426d88e707261d12473cafb15ea2bfc57b8b012d2a2c0a3a2cc21134a30a4b418a5a80df18a42ae85710bd2033c05786090a2216843a28c43185e01bc61147458aba18a430485110ab217a4473874504a203240fa8393184a307c5de83e106dd1d162b880af019a092406485a30b4a0e4c24495e10e89)) (q (ReplayFast.packedGroup 6 0x121c0cd85730c8e2e241fb813d09b61402323d7650ae630846208c2d15f6386ca2c8a9c8ae75c9457d42a1806a04b403a9765257a2bea09ecb4b184213545a48def22520fdc59f412d902200d40968c390fae1f6485a84cb17ee19d414e82a120ee4bc45b48afb182e048c0c69732825b04b401a928115f504b64088035187230843eb87e50f0a04b495b8b68825b05543eb87db227e1f7c40187dd0f321f2c23884cb117222f41549215013e05bc07a8c412cb6598460b85e9027900d64d48c3d0c8e20442b980350f1e04b462082e9272d04b636084db02591e3e5dd8afa8c8f26a461e85730c8e5d7c5fb464797ee191c40846b586224a8ca9f4647a52a18fe620917f15f515ce4d48c3d1872204415a850da4e610a221fc7330e6a464c89f927b268504f61f385752416318421f92a8806b30f44d48c3b187e204409e8035056a14342b98195281115ce2b991372e062d2a2b9cc8125ae2c32286c2b517ee44dc57d8351832a007201ac075027a204401a8c3909be2fdc24c891c806b135c15a847928860d44610842907ce533c9788e610b961f6c323863f0ae6060489f87a122e61ac435a927b2cf224b4497803486a331ecb818d28806b14343c78034827b30fc09e8c3b184213c41a884c50fb645cc2e5884f133904f661e8c3f00ea267460489a90d6204f457d885baebe30e2408c0751811043e0ce831880eb297c1278075193e01d440882dd021e066418c82e51235043e03a8199021e0554408893d18421354177889d1cae2084124824309f21f6c89f953f12962f9a410c3e707c6339a408c07523aa2bec408810f10422f746204821a2b636145fb481180ea06641778e571021043e087807518721c0e0ce968a821f01d44108c3f00ea043c8ad8703119e475461084d5133230ec61085cb228e456c1fb885b0c16416c12185e49333348c5a28d2918f6240e2e5835a919f47544674703821e01d417781991cad043e4cc870300ea475408748cf833a2d1473e8d268e0701d44cc88cf0d8e0bcc69295d92bb612b416d87032bca1a149d289411c9a42e44814d258cd230846918d271a4a31ec32585cb052e405cb7a900693332664408c2ef18420c64b7a8669187630fc40891e6933301d4467c19d1871063e0c7918a90433f2c61c407580ea297a087cc3f1d2e2bea03ac24f021e01d426d893d033e37dc4cc40759352043c03a819f28de33a412188ce80eb043c410835f033e308403a8e45274e3d6c4cc83f7228e3d841b3839f2bf926663058f6f10b731044cc8c2c80eb0d7c0cf8c21013a028442d83f71ec201d41d1968e90b7182c7b7885b15b30b6c7a84821821e067c8ad911b104126662f88c3a922f19fca75954c904319a44108f711e8a0a8c56c48cf98421794b898f6a821f297c4d489172912093c61c8917127a233c61c8c21122e30ec1f382dd05de043c75280a101ce036c74049179352266448b8c3893332664762c193231526664cc89a8919f233c6204ec3897612f41694999933230e275fd173227e596275ec4a909761bb2759c47727e53ab68c48a049d2f055462091e317ed39f663d91891a5107c624686a9029a07c41474007851a001c00981d09023204461e4e7b8a4a008a73cc07f2afd395e093926485ef0bdc9a84e4985520c42003c48d0b0e4e840034e4396962c349148b489c370ba45fb4e07a7561e0a6e5cbbb17f5370694a8be4800f0744a9480071b952f966209407187d2d7e5dd8bf687a70f4c00b494b8fba1f2c3ed913f02aa132c5f28b5f08e2252a6c2c93d187e205c61e4c9fa3aa2bea63ed5d1104d2f762658155288a2f743588c3e923706647a9824912352f4e08a815524c50efe1f083be94031f6ca52499da52a31024cccafb08521f6c89f81550fd230fa4a5c6732225247621487d9216a2bec83b8c088fcf0a6c174847306161f9cb7f491795c22fda47fc5f129f1233e47f88cf161923fe70d8afa919f511494f4821821231f450094c915611f9e24995bc803b007490744998d8e04b222ec49908b904b60b184ef05fe4d4c09690888ca3045417586b12a46190c32882a70ef61df43bf9185226a42d4bae917323d210e433c815b02ba32dc8a19095253616bc027802925f11d0626d85048da324745d94497a05a3e6c10a8e6e81db2084076445d892e4d8a1fcc103122d0d6e35897b323190ce62f886b109a6172c1c897190f3e207c368430faa5a31520e9c2c51042130205ac47b2be65adc3a24085a7d20ce201cc24d03a600e405a80850326030c1fc8b8901b6091c313862d299a0f3c1f887e727ea112c22e830f17725364355835b20110c3e3558e592011074e01c8193016a021406183f91712074c12680db048e18a4b9594a3079e0fc417284bb27ea1d04725830f177122c615382a5129117fe46788b112a10c3e5ae82a5061e1e0c8e285ff06fa2f2447f899917a6018c94448ff91fe467c4ce45ff929629345258a4908e6466a0e9c039010a0fe406d863301c2091c12690b903a6392c5ae85fb9c2a3e8c0f3903083a74bcc1c98bbd031339dc81a82131fb900e604280c307f2395c2ff8189000e093412782470c4e18a485c81d10072391c02180e88073074c01c96c124410d6e3d290af194a0f8c66141d381d200f47258bb916ba0a9496f4189810a030c6c283f906b6062422f8c9f0976) (q (ReplayFast.packedGroup 6 0x3b86624906b0fca1e1495b908316e532e618282e91b222bc20f8c683024e07c2168c67b05a1207640e8cb9135648944b44cb9903a32e43c78afc986f3ccc146481d878e207461b89ab20d61f6c89f87d90f563c444cf925d254202bc24f88ff0186269a61bc3c7103a104c08480f91e2230dc65cd06b0fca1e141538310986f2fe492e82a70186182c61785f11dc120764d9881d1892300492e80af018641ac3ed913f0fb21eac61b82a725420f8465c9426903b03e414d8119103a3122356c59f0d5a5c8a45ecf3f11793d5e4f885a113cd2d0e4bf8b3d16664bd45a14f5592fe2cf476c8b329e8f2d44aaa8c86824b0494038814e917b282c4bf88bd138d3cfe79f8c8722822c5279fd08505362d44a0f8b148ea70bac3a94f3d85d603fc3a94f3388c615ac8a546db89a21b6a795d19326911b6e36d930b10813b3607f8ecc9e3f104c08480ff1d6d3616174873702aa42149758a08922b5c0c8c489151b093bd62bc939e976b066c2748b8911eb048c2468683234a5c3ca5f841101e223d24c0c98122f9266635390eb0d55218e26886532b32506226fc3c70826266424284df2ebe218c77a8127033640cc0a791a52476395c02f80f505ca3c7c3a98d3b1a2a2ed41bb8cfc9e3f2d5459d8adb06ee2cc277ac863078e315477a82eb1bda26c277ac99909be5d7c58188639332137cbaf8485078e13442098f1f024e066c819814f234a48ec02f80f51cae0b947958ef515fe05540b6873f216a464c4314ef5a34a03d4093814f00be3bd457b8af506ee2b22795c4d11e562d5c6878cf902aa4544a054f2b89a23cac0aa816d227e1df41864f2b967a2b741bb8b329e3f137c4cc8f2b1e3d106ea24841a9e573bd4358975f2c7225a278fc3c713661cee236873a89bf137c5ff83c709be3154788c0ff1de13c3e23697ba8e6f0ba439b897c9db3046414d92fa89bf266426884df1db23bd6329915e9db348a45fd8af117122fd48948bf289bf0f1c26f883f9776300226fcc0109be2c1495d82e501fe194c496970489bf300426f8a11107e1cda26fcc2b0b96137c4d94999878e266273ec97d05622b6a4ccc305133203fc2098ed91cfa1fdc31e890b02123adc0d08ee9819e497273ecc4709a2104c32986b10e7658e421c916705ca39f44d5499981fe3b64778899901fe3bc47748c849de30a44b804ee9886e2fe276ccc49123a3152765cc47135626048af4e7d8d065c2a6c2c97712fe25f4909896a8e6f03e423687368d9f1ac450584df0d9e3c621e3c3c7252a3614aaa8bfc9b0b0f1c6c28ecb1cf93a0616f94649cfb3a041e38e7d1dab48945804ecd8ca61d7a1bbc57906ed0fc630083f09d9715cc5804eab88c25cf274bcbfd20ee2c02740c3c718891ce61a583d70e7139f6b928d849c3746ec9504d85a52a361259cc0a1167136161e380ff2caa104c9fe4d8388261b3432995dc9a4b134493a91611091348e16f93f4993f41f412c4b099d563d1c20a8f4e93074bb42eb922692e74d4c17f8461265d221617f816305b113f6152829115950f1e1e384fd0d8e4e3c33f86292a0915f6442852a89fb0f1c4c184fd26a20b949ad863d11b913f62be86c7271e17a427e8f232e9225bc4b984c512e115f69a882e50afa03e4236867f1e46481c9ad863d10821f14379944f0cfe4d4c94a89e195962c249a08b0a8afb15f4a344983878e327c94a841302120c140ba81a128d603fcaaa8ea9054a260c33f919713c205549cc88238c7a208a64fd2952e922f725f3c291137d2f762098109060a06845bc896b01fe0a447544b7981f20a9c7544b7796f62ddcbcc8b7896d345d4b3d491588ce11b44bb44c581fe53ea1e3c4c5122a0f1a46ec15511b92a76a758a9c91bb4a8446e8822953b136c32e86e8922b104c48a499d8a36244248ac67f0d8e1c0454e91550cfe1b1c380848d26b61aac33689150a42267254ec50f0a2226767968608933324745ff48bd82aa22f21e3c4c5078e19fc24686a70c7a463a4cac4ad03050f1e26283052e4a104c94a83c692970c1420983c6925f03d43cd492d8ebe1df248ec0ff2929246eb418c849223148430448b985320c42262d7490989137e07c846d09a2513c39a913f22e6244204ac4df0129131626288b91349233e5dd89be917b0b9c97548b98f1e2bda440d7891e2d1e3e0aa80f908da13440b6874323d23d8a262c4c50f1e25a43efd2951776267a3c7c0f925c64a54172878f15e2046414d881d25f62bf457a83fd2b291e3e0aa928f253e42142be8bf88e6f0a6c39b944e898b1314581896901f211b4268878f24f64a5457f8af10b96513c3ccd3610dad1e3e3a191e9289e4a5457844c5898a1e3c4d889ab2d0e41dc3a6917326b626b431e95be8f1f42149df96830c8f0b949a844c58826119c26287db227e191c1f38aff1b0626b2323c41308ce13143ed913f0c8e25a457f878f1605191e2098467098a1f6c8b987a1227e360c4d6864713611e3e07c85cb24f60602323c5cb2b7e4eb420a96788c7f30f44d488110c8e18fc3c7929517ed191e61e89a9025a20443238c3918421f5c3ec87ab0f322fdc92e80af15c6110498280c318591e663ee91e908f2503a323c351132a13c46208c3f2e06216c5fb42a1854e4a2209ec4d701ee2202096cc3b006b30f401a8075102204b4150813c8ae70644961413daeca) (ReplayFast.packedGroup 6 0xc2231ac48d1d564e822c8c445244a0bac0aa848d0b221a0c46e92a110c618f489f86a90efa166c18582a517591646175955510c63212222c413088a075c2c88683232e242c31e800704a6463c2688b2b01fe0a942349420800f12342c381270d06001a2c8c445129641ac3f28785256d156e03f83ff21891116222868312164e8431e918f15a911161268f1115950e5e07a810686630154002800f078e0cc48aa8396881b0aec15f828a872f1034341890b232e18f41cb8155088a119c411890a8413053403880cb01aa01dc91990e704120e6404d4445aad633ca1cbc39716a110367a383972aaa30021cbc33101fe2cf49ce8b3307fe3c32198c48d08260cc43418127072e13a49938bd1121644ac2c8828d2bfe3cca1cbcb05072e489469a4397960a24743298396878701f43cd4397ac5a2372198cb051c6a0cc448e8f468663555464642cd969e5c0c58740d19e660a3a02ac00f000a0f1c209830501a20cc4bc781a1021201543419197072e0bac1e1863d27323a0435291f90b220cfc7858269059a24ca1e1c2eb11b90e5e182978f034201543419197082604241cb863d27323a04352837d23f2164419f8f0b16f206d44b243978826042418281a116f2463c4bb40558826042418281a117ba51ac02a9555137d0cc61cb8683232e19541cb8683232e0cc42ad4397872e1bcc2788bdc86630c142cd93990c7a0cc4341886d1e3d0cc619883978f1e55544e3433192fe3c6458a40d1801e00141e3844501a20cc41cb863512d21a0c83587dd23d203e41db863d25aa0f0c73e8b3115b6018c09c43c389a241ac3ed8583109203e48b9913f228605a41d2830509e206841e182b115a10f0e07c841302123aa21cbd06b0fca1e1427883970be625acbc38aca86630f1c0078005088a034419886830786121479186a70c7a10340aa82eb22be340c4f285a113dd1036268864512fa25c4206896e8c8b21043df88250fc62cc456d934116750f0e34183c305d626acb418e3305622eb21e1c3050342104c5a7897715aa03e436d82b11d5218f4a6892d516563f6c0318df286630f1c0078005088a03441988f2307860bac32286ff138a4abc4c646ffa312267a322d683210a38cc1588b8287870f0c39b91df2e060a644b243c393c225aa068c0d1078619148a089b28c8b24745ad40d181a21a0c2428f230d4e18f42ad81551e2e3d5a2adc97f15ba2cf49a08b32878713445d78b5114160ac40aa80f908da5e0a068c55b0de605540688f230c8a0b9c1e196328de72d4458a8f231ea919164e38b8518ee4d046384635a80e5d5c4d845f3a80e5d5c4e2455b89e222f2222c24d001d10661758afc86630cc41cb8b0f123626fa1cbc3c7122a3612198c2e905d62c3a068d63116a234d4b418a0a800b0344002431f854a2e1213ec291054a2dfa0d4c2e917f10346068974082af085471d40d1831a1234066937c818f235c01cc021004500160078f65000900ce35880ff22dd00160078033078e13442098039000a26ac233906b0fb6160c084805524ba462c06880c701fe106477b8e310742269202ac0ff20d61f6c89f87d9232645ac31e8e8124f605a48c88992800b003c019841301f20424002916b1d6e18f47408ee920d61f748f48f0f0fb644fc07c916b0c7a4a6402a939d2ab22f3202ad06b0fba47a47878bf2800b104c019810901f2001492e918b018e0a9c718864518460284216400580660f1c007803901f2308c00282a700aa18f442087c50e9205a40508247179d015623680f909a23a045e780a102d21d0c8f487bf02721064a05805f065231ac2cc848924364b52002c46d01f2139426884051e320464787829b0cf60ba476c8d250e661cd43798445063a14f41988777232644fc13c827d035205b493d863500aa156c0ac81570dfe001497c85f3063d00e61cb8a0b24d6119c07f8413021213444e3829113e24e744f392990c7a3e84a1083d904a600e44fd4397a4d6312423680ff082604242688c2b273a1c3463882a7253218f4955942107b2094c63c8039a5fe0e5c01c470d82323c3c14d8d2523d61cd41d08f7a8c8b0b7c76b44df871e0f3a019c3c709be207446389b101f21344623906b076e1f643ed9193227e160c424831d0a7a2ffc92e80c3054e509c32292a124f605a422181170226056401988d1186a1c3437b48c7918e24744d548c7903a23163589638903b315439d891d1415137e1e38f1109be285c69a86cf854e521226fc91d14161b3cb1c43c385360a644c7400f89be003c8aa881d078626b43c78afe903b137c00783c707864554aca84db2dc60fdc305881d0826042407f8eff0be22be43c789a6903b2d0c32ac1550f1e3d5a1e1c4df121e003a18dc0c32e81057e15380f92d7a0c2c221831a801f20741e384d10826313c62188c7001e119c83587d90fb61eac89f858301fe3c443fb8419244a05b40b48bfb0caa191457f849f02b2055c019925d02be02bc62188c5119226b415380c3284e30c4220811707861c3638685f322a5207640e83c711ea2d84770906b0fca1e1407f92b70fee4894564863d21f62bd49ce8af69dc33c449128af096c33cf457e48f598924894582415f824613bc246818d2b0a23d40af9450903b2074940881d078e3b8479f906b0fca1e1478892b721062d827acc2e524e13cfe788909124e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c31e915f18911f7e2868bbb1056321a399c0c715fa4a545dd8bf88a1b2eec6424117818e045c399850d0f1f1e3c32189b08f1f501c32189b28a1b14344b4473395fa1e3c08a87331a6a0bac9c6478f919e3b2c5054733ac5a37f208bc0c7028a045c399878f0fbd17d626585f48f1f191c94f4733822e2c0c39989790a1b0a9c2864733a52a1ccc31e813b12d11cce4b4847f08e610a43ed913f0f4245cc399878e822f045c623461d85ca592a08bcafd022e310c0aa861d0c7a308cadf88270e8e1fa44d5461dacc217a433f847f1846172c40493090c39202626b81550ffe202489f91730f0a05b4adf826b06211c3611f82e28beb0f9c27c87db227e1e848b9870c83030f8470388b8822f26acb148155022a045c89a4145818e00140a281810bea370457d461fa75a3c5489f843b140117d62fa861f177631fa30fd4070c3e1bfe5dd8c808c3f308433f97cb0bd218048cb881c8beb30842658b0d1c865f2c9a8860105ca21b459f44418c86281217ec10928e625d212bc2570c862eec4de4257961a1b3c4ba41819a4e2d1429b882b252a34a20a2c005018e1bfc61084cb088206042468127028a2d2469683e709f21f6c3f2913f0f0a4eb495b80f52e7a2e920a2c4410302049c2468c2109961a0c2fa94070c3e34bc17e91311cae0a3c12a82572e1220b407a8145021a4eb4024913f0fb613e41ea83d91042345c1a988f0905b21dc0a6461f89961a0c1f384f90fb645cc9a695be8beb30842658b4707ce172c27c87db0fca44fc8b987850dae4adc93d839715a5060661084cb0882060430f83e709f21f6c2fa913f2fa2280a2fac61f0bea2f9230fc64313fd17d6b3085e91842132c1f385cb0c3e13e20c0cc2116922d1c4ba83e70b9611cc21480f703024f5c3ed44418bea11046e54643822a5d8a2fac441168d14de5a28bbb18f511066108c3f18722fdc57d83e7235250a214dc29b226d0e6e07b89bc86930a9c43142fb85f621a216cc191230d034619e842e818f001406380d1032a243c7b294b31712308461f84d5187644a4616415985d25392068c0c7000a1104068815905b247cca76804908161374382839a85b305648f980f502c613bc16c82fb1de2267a0acc15909960d240919083031a4a0418d912502c2005c17285370bea21843588bfe8beb20b415288968a6f48a4148867b09960c2cb5e878301ea47148d384f708de306a1a4c34924d6267a1a4d229136105660ac9281135505660ac9083031a449413e82e506161dec8c990912b2e311a0acca0917ce477c4df4139895a054c94b411785362fe2089c6832241034600280c7118e058c09a844109de034416c82e5054e4702068c4290fb21eac220847f081613bc0898683025e0bec92e8463015e030c1a480d1186a4c1461440d18d0611fc20584290fb645cc5c5863d01a21a0c23f840b21f621a2089c7e717fe1f9c21487dd23d21f6c8b9913f0fb2464c358884f171614dcbb180f7054e1fa432181110886045c089843d02d204e40ac86f705ca009c2d7932f114e229497c80c30bea2fd2463c0c724d606a216cc47f08161b0426e865f098252ac76182d902a20b7c59648bda55a0d720d4c0f7054e06a4431d4750cab4614185844308724a2a220c8bd0882218c5fb4441917a308432a8bf724ba02bc06184408cab195445ec85b05d2308461c89a906361354616886d90da5c12431d2811351110621487d90f5630b4bb184412609216e07b8ef08cab216c63d40c7818e1954424c19529651bce20596b721b1195600297491881031e00297490caa031a2ecd1f30cbe137420584ef02c61b0437986ed0dd20b7c86b85d906751956366978b1892310420584dd23e653b4024865507370404091818d02c213bc0b186c106365b5c2608e7b073519568f980f50cbe137423f94ab10c6195442489c690db0f6470348638d0649e2063d749000a20ec0b18c411892218c940927106365b5c1728c2b1802048c0c694e302c25c143c191c509ee13e423783d919c6031c08091a690c749ac62489b3109310a423987dd23d2503c600484180960e1a411c3e709f21f6c89f87a122e6201240ecc2d2f32305a402d5bf0c7a1c362e5870d0dad1e3e5708bf28e6f0f3400b473387ce172c0c0870dacf249ec19491988dff001461c46f38d825d6232ac9b30536520a322c47f0cbe4a9a2d0c46f1345164686b85e082bf113c0c14055932a1402007c2a712f500160af80550336121c88c800f0b220bac0aa800f00aa001478888632542322489f90330efa4a745d9459180aa066c2439119001e00142c88b590662218a2c8c0550336003c0029281224a0b9478888631911057e00280ff001e13440af96e7135d057e00280ff0826042402a83050b22003c002833102bd1646baf90690b21057e0af897a8b2306547544055800a015476a85912502003c0028f1117f9164602a800f20d61f6c89f87d923261eac00292a1094246445fe925d015e26bc0618445854e30cca138441260a309a1e3c2e905d62c42103c207040a14ac011868d2a350cc61758b008613312c47f8c3280ab0014622400f800a0f1c6294005801e015471a8331001e001402a8445244a164422282eb02aa03fcaaa88dd254218f439f913f12163a0485a877d179e31cc9ee80a10b4210ec4028c6b0652166496a907104fa) (ReplayFast.packedGroup 6 0xc2c15c813384ba3cea08bcc391842044c341888d1116045c48593a117c6465c56985d516524f2c152901907c6403c7a29013074a03747344007921618f45f186832742049c246800704a60954b878c2109aa09c407a820882270d142658257022604cc99e820510362eec30f830b01ea0a9431a8b7c840b0d1412b81130dfe04ce246867f25c64e44b3695ad0bf217f400b88bb228a4a0c48686a305724294375411398422c3414881131696460c174830b09421df489f953f048e2b9a089c88b111a4e44b36890d1b9d032e00a80c7000a032c089820502660c1417e8251056f11fc32f86830d5247cca76804926a904ce09991f3056e53b41918049119604c432f84dd08fe52ac265864501ea1a0c16993ad227e1f6c27b843b2ca23c52169c871253d04ce8f982b729da0c8c02488cb0262587432f84dd08fe52ac32291f301ea1a0c099828b05ca0d244b441338d8225fc1538133233e2bbc17282df05a50816089820515fa19148f980f50ea60bf40aa8be92c5a0c343be913f2a7e342a17ec47f09ba197c34186a9115250bca76832323e617bc16f860d240a162c83a4205a3e653b4024961d0cbe137423f94ab15fa191417e865f09ba081217ed1f301ea1d4c0aa8a0b17d20a9c35a8d0a840b0b7c306821d1c39044e61d8c3915f64a540898c2109960f9c27c87db227e049c24693ad01ea46940b4c0e10299044e0898440822f0c140d082fc8197031c00a80050196045c0b491f301ea0814166c2eb0c3d0816265864523e603d41028bfb275a44fc3be87db256e13e43d38b8507c231c496c8c78840b132c8f980f5225905a60b48af123e603d477841698c8a2c12099d1f301ea0c443be913f02d2028459e41178c8a47cc07a8133022d05160aa91092d7904ce322835d2c6247cc07a81550266124c26a8dd518e504ce8968bf8822f2c3c7788b508197032c29b84cb1842045c0aa933d04ae372c40583e709f21f643ed90b5232644fc83b93dd1902044421e92b724f60e5c5be4117961a2d2c174811681974b8c1728345022e308426580cb1b95045e61084cb161a2d1c1f38e072e09044ebab89a8820f41d48f293e681970f9c27c87d9216a41dc5fb4015818e051408b8133020e0054065824d0996206ca0382eb06160a945b840cb9056311a00ac113002a0c7c12684cb024e055423f840b08c2202c18582a516e501de093838d285e11fc8d282cd029a059403b80d5019648cc1028e172d21118634182e5051e2dcc79982a51b710c7e00a8c48820f04cc0638145022e044c00a8599063e17cc230810701ea143218fc31f08c2156c2be81068b33051408b81330b3a16642f9c5f3280e17d22f9c27d25ae311a2ccc47f0b361aa431e915f0be90c7e624831f0b320a94429459d818e051408b8015107e04ca2ccd137180115f66438d3501ea135c896450d85d6187c33882eb02aa143426b91272621156e23084cb0b3a041c07a912d275a31c489f846f14010c7e265815510160c2c148831e86bb2eec6434133818e051408b813302262bf41ae8683024e11fc126855b13022c0a2adc40b060a0b941478ac91e660a94b548daa871b005c2758f7e86bb0054582418188fe19849674133818e051408b80150266031c1268b0503022c0c26586b109fa2182099cb0f169e48a45a84113802a04cc1ae81130c7a1e3c0aa838d22be0bac5048419822a0a9c89a438dac5a0e321aec0150266044c31e84190ab62c0c5c58827238a0d722adc4cb12fe4ecc5ad441992ee07565a880f7054e10644314133826607542ad8bbb0be5156e3218bbb138d0e365058dfd1a690756b18850d1bfa233a099c133071a07549148af0871b25fc3678b1486bb10a44b442cd80fe16649c4855a83ab2c4c3f3897c83032bc41748b04826725dc1668b50802b4a5400a8133030256b4265815526a20b94be586010bd219fc405830b232e0a945dd8b7683032fe40aa935105ca5be2099c0152b5a4d4417297cb0bfa17e43d98afd099613f41858783238a13dc2378af5115e1964330857c802b5f2c2fe86010f6619fc276847f08164a9c32c8661235a005400f813308c6465c1ae4117828a031c08b8733030207541c68c4d280e313a1c6c38d09963154175881b06190e3623f9407071a30aa0eac0c7028a045c39992950302372c23f81d50beb2eec5ff41d5871a2eec5f9418183022bfc0ea879b17a215c4093868308fe1e044cc85f5071a2c0a3cdcbd1024e1a0c23f840b0d02157c147828d057237223c0c90b0c7a01f43cd937701ea2c0c3af87de83ab07545ab8b5524522fea0eacb0308fe0e340ea45f5abce2cf45688b35256e17c43c0438d8996208a0eacb3d24522c2a0c0caff252a2c0c33f847f03aa06041c68661100601fc1f9960506a60e14090842721b6380a1c6c47f0bea2bda0c0c1d509960e3431e935105ca0c343be91732b7e06021c6c4cb08fe17d40c041d5916a200c03e867f09da132c23f83050b3e43b40ea82e510120e341c583d509f21f6c3f2913f0f4245cc3c288052e0a2c2a404c07d03f608fc34e92f31955075636381d503f608fc1718f2721a6491a401d35105ca2bc457a9705233a1e9a3efc7db0f4e2bd20c0cb0b166a060456847818f02200c31083e116691cce06381170e662bf409a87df10123b2c69a48098e66045c0638afd0fbe)) (q (ReplayFast.packedGroup 6 0x52c30880350552193c07f81091dc5061600282a90196001c339933f025a18fc0cd840124722bec243819b0a0212b4610818505ca568c61f414b8296136cb708536829714dc0a5853701960014003846109a24a1c92887bf09422094926806116a91186030812c8297121c0658005024606442b992bb05ca052c94387c50f0a11820a5c0051a62052c32580f5125a118229bc537000a032c003863f08d6134407f864f055250841298273036604249fd8ed71dc60b7c3718f25042a531a29bc0050196001c31f80ff0c9e0aa4286c1092bb913f62f886210ffa1eac8c9933083a71b0473b8e510dc63a1c10881d31cbd13dea1a82d488c341e400241a3860a3962016c02d0345111634188828883021c337443da23e1d42198c2150661108630b8d4c883b0784b5043d38d8e22121e5c02b07950f1e1d28420875b00b4423439bace200121cbc07515010e3e3eb8004800f1a44003438d89a60eb20e6cdcd03990d7626995c68693133c87842398a4608e2198c0870cc90cbe237937e859b518437542b180be0cba14dc0fb2c3109f6bb28b0284e315dc36840cb819652ca0c0c3b508390596979979c827b0ad42bb96af2f0d003e00282b50c9604f407b84a10ebe24244079344800b060400782b1000a0d2208bc10102c902ee2e79358800b001c0028c3d000e09c405d8007001e31444158b00801f212400740bb817609f408b8007135e2c046298c272496135430e41178176001c13e8331135e2c046138155251e13543a6913f022e05b213ed75f001d045e07b89ae817749bc00740b389d61a34aef400f822e0b3426580070536003c05d81270302120413e8331280e206c30f830b016603d415284dd029a01f45d942cd800e0a6c58040b38902187c07a80b323690a6e05d9281001d09f605d800704e34a5462940bb800e0a6c1ae83c7001e060424080bb04fa132c1668b111036187c18580f5054a2e0403e814d2712044434393dd04e231b2166c2cd06bb0a6c37a800f0302120400384ef0246058c0c6816106121a3cb6b94e301ea04040118ef111d10b4e0b186c705fe573c38286888537003c0c0800705360b4a1a4c00717762ff214dc48109de048c0b1818d2e4a0584184868f2dae538c4a1925a84e342d423788a28293048c0c681610291060600380051879003e00389af04e2001c0c0829b2eae003c198919e853706041388007169a0a9c0aa811505d644d20c0c181053509c600389af04e2497405780c3022e10a43ec87ab000e1112138c181000e314c42d8bfc83034a5408b800717fa1b3c4d740bb84e202ec08b829b000e132c198830d10362c0205dc181250209c40c08005000e04b40b18481024613bc3479741031a0c24b6b80bb29c604044668022868b0c9419383d2863f1b1c1804309824606340a542d3800e2ff4166c00717762c02138c271000e4a5413e84cb05620554981880b2e0a2ff213ec007169a2eec6414271ae4a06020bdc6c7110a348c0bd4181830209c408b800704fa2c04bab8c528563001c5804271800e26bc08b8181252a10a43ec90b5000e3a5a0c0c27d02c6045c158800709de0014096840b085206043ec827524ba1eac13880af0186137436084c1071e0c2462942b1800e1b1c18089af0303045c57081808537001c629427d800e26ba138c00708521f645fe925d015e030c6258c5318a230cc1f093748303001c5fe4117800e3112063d3810d51005633f81810cb209c2003c005018e001c00a8e35022d09c633f86c72c81045e2428de52f1e0a6c08b868325923c8c353863d15f60bac13e411785363794bc78271022e18f48af8c3e822f1bd408b8c3e85373794620829b1bca0354323964b13510a6e6f28afa84fb457c5018ba519d20454a3482b1210d045e96b8117137a4e641588b7c84e32c344ba97031691095e26c96e3041322dc3a24205833658ea0a2c4d92dc10056003801509b242b4065c0e722d1005600380c7000a051400a959522aa136c06a96e307ee308457d8155040a27fc0658ce6840b4a5410282eb2c96277c4f9834b23da487c3da84430eaa4f72102c155140a33ac065c11501ee0a9c4cd4015800e05148aa8005018e001c0a2820501aa032c99e80148197191c00ac0cb07360052102cc212b2a0fdc26d96e3161a2d1c4ba8b29167e046423b8205169619ec3ce4205965211dc9c885e91bae4a449d14145800a001c0a280c7040a13a40938683090a066c81991a52e1e10440788c36840b2bec94a93bb187e135c415964b14090516063800516be2bea08bc29b1d5a280a06ac4d51841032e14d89a8802b44b440989bc800f031c00a80cb000e11fc26e865f23e653b48fd927d0646012406a86831216060496a93c3182903568f980f501aa045c32282cd2e4223bc0894117a3e603d432f93990c8a13f408988912e022222089d4ed06463a8a06ad1f301ea197c9cc864504fa0354b18814523e603d4643912d09aa342a06ad4ed0646223c7514007802a032c063800502261a0c61c84cb1842045c102848d024e50bc48593a10b0e465c32b93cb000e0bac40d861f061603d415291a5029a227c07180d5237e0e4a003c113040a082434193a1285e045c0aa86cd2f162e9c15280068413242ca17848d2ace46ba102c1171872132c08983050342042494a844105d6206c7a88f531d6e) (ReplayFast.packedGroup 6 0x199407b864d82aa00141ce8c6509b65654bc796e307ee2fec62b8c5b18b213548f6864d02d919966c88dfc8cb3001407b855b073a318c23c8d9106c50dde1bb842c8c8f33c43a58bac823b047480682ad17590dde1218376873b055430093370e7e49ea1bbc17b005e0ddc792839d05c23f2cbdc816e8c030bb46ea439d9e4a136c2748005073a09d430084850d0612fc09388db1216557432b82df2df6371c9569074897f136c0aa800504ae5b8c4e785ff139212fc4e54601800e0014bb28c0e87870014603439d82960e748aa82d1ab2a0014bc789b513a60b441fb85f113990e761ce83c30c01190ebb28cc88c03121c88c43c383360e760a58175000a27544da829705be0bb4181900286ef00bc1ce86010785017e243819d2772017ca7b80f509461c0c8198d1119f634dc1bb8bb28c4303fc2688673013e193c5fd817f094631ba1e1c39d07863c92306c1270d064ee48958f0517a11806792819d15b10e760a5839d000e0ce42fc8155000a0b4c60445f98336461a104c4d904110e760a5800706721ac426b815509ce001403081451a5619a409687e31bbe03fc40f88270ef20dcc3a387c302e2107c1ce8ca48beb5d9465d428b857a0b0414545f388ea4ac2169c6532e8a4a8201ac2ed023900be01a82d3005e17cc57e803505a600bc2f9842d026a0b840b785f527a60b8480482ab055e08f45d545f585c204d402c82e101ee04d42fa85f902123b5a2fcc4dd05c203dc17881631dd65d3c8ee45f5855e2f520c2c135030917ce79282e1026a03dc29b81351e4a0b840b785f308f65d2c58045f385c20abc804402f806a0b4c017817a84af1a0c32f82568afb182c2f78efe805f00145dc857d2ebe00ba2f7cc0d0be2301a2cec295201115f607b813505be14dc804855b826a0abc83445378eda234a27bd0a909ed0b4e1698243085914c618b8f4489370aac14a8b7e830b061403a445daf7201d21e1d7b905b605ba17dc67327b50b4e01a82d302f600bc002813501ee052c17d8109078632f45c48f651966329c66583db0be24bd464c83fd0c163bca1e1c14b0d6258e41cdc00518110bee17d8338871f11dc3ce4339800a304217dc4d906722b5c3418485000a0bec5c48c0685f704bc20584e907620bea19cc14b09b23d940ea8ad7000a0e3c6478b8919220f6c19c438f971211dc35884d7000a0e3c62d8c9d281e172c3cc438f88ee1ac400285f123c20d2c62c936509364fca169c03504e600146698cd10543192c07b875f101e1cd49a34273800a303c99a8c1083530b8402ccbc102dd00d601a805904e606a401a805902f509ce01a89ab00b33c94139805884df19cc2f8826f06961172139cfcb000a4a34579426f8ce613942ba860f06964f420eac005181906ce92889ce80b325a400382e100b100d601a842c832f194c3278d3c831f194c3f1410fa2ca5efa01ac035021e26ac0bd818f15f9043e0cb81b305de0b6c08741b3a57a00ba0cbc0071be225a201ac197006a26ac0d4d1d515f9065e01a817b800a302a08ec64b023905be42e8074823b135c918409f852e4cfa01ac09f006a0014579811d000d052e0028c12827b4e1c766882e823b4aec1728191000a2fc46088c13181e4e1c4178ecd230e302201ac691006a067c16d97b90cd201d43278f4e806b1a440028007005e064401a409f85b601644b4819d1ea101660cb8f50806b52ccad8814a805f00145794007934200160028007006a00bc09a855a801f1a3446a4007813e047494a811d006a001c0078afc800f001c017813502de0012007c6c705fe058c02c800f09da00bc0028479056a0b4c370817b0622094c3bf91e9281e00bc00282b506221df43b8877f006a2fec07b82a1027a50f4137805f16fe15c40d981fa823b00bc01a81d524d604720c2c10901f23baa0b7c63f0c9e061208ec02f006a06a4624400f805e00d40078c46823712041e1409f871e1f943c28e49000900be00282a9005e49cc1c7402f800a0aa429b857d04e6027c1758155000a19cc01a91850616570cb5e964d09261ae435b877b0efa10ec08d811d01ea18f4bae95b9227e519c2aa816f0a6200bc04392230736248c49292f8813f0bac4158005006a24d449b87bd0876027c684457d8afa167413945d580fe5a9a2cecbbb0b3909ce01a8afd0a6e09cc00282a9071e1f943c2927105ca0c2a139c2730a6e00143398123006a008446082a9267e06340b087ea8b33192c3f142738a6e16641c787e50f0a00140ba92812e4a09cc600457da52a15f22cec03517f1166629b80352e4a31222bec035189115ce3588906877f17c41df4537800a14dc1c787e50f0a39222adc30502ea5df229bc035135513f64db832b1371035626880d488c30f7c2ba84fc88874f2cb2f86e8830b13440c2800486e711ac324841a853b261c4c44273853a0c2c7ac8b04830b03e415a916308864da20a5c191285900d60658005000e0c1401a839b2eca18fa01ac0050552032c00381850296184401a846b09a203fc327827328420dcc99f81b304a615d42bb84610a6e066c24384db0cea55243f08b9d2b4231c229bc10911b1118600281850296001c0658611006a4a1c3df882505524cfc33a83730aee15d423085370ab640cc56d95c115a1156e58995c1161514de0c892810ae651bc63844618196001c3348005030a))) (q (q (ReplayFast.packedGroup 6 0xb7417781990492049c16786c1049e08342408bc729c64ee403880cd1072439c16a93f50dc2362c0da8b6a806b311416e82492d2e4022019c05f006a3b1402c802f0032043c08e8155113a20ec095807501fe00cc1b98c251a1104ae44e8127033212049248e8d01ea04ac6998d070d6205cc927945a825719cc09581730e861d243e588290b32191a095cd0919ae17cc5cf40339a6600cc677411d913a2d3c5a68b2b08ea506495880750b262b5201ac05f00b200bc00c89ab23aa063c09e8075006a0474240820d032e04ac25584ad1cee4bcc9f8893127be144cb15842e832f08348048fa31cee09a412d8ce5207253d47fb411d805e016402f89ab23aa063c09e807509020064106811d049210f208ec05f005e01644d591d5031e04f403a84810626047209ec4d101fe065c33d809f05da04f46994197990a0dcc6414035805e016402f89ab23aa063c00c80a11a1231cc01a8d06823b0924b0081cd1f4a403408e81d91755063e02c8afc825712049798f27034d043e02c89aa80bf05ec02cc02f00320164095810f032e121c0ce805f230e18340ce918700ea083425187031e5a17940c7860b189a0c3c82d85cf1851063e07f81552832063c234881f104e464c3a3920102e631a202fc1552b1201d406a80ff09461c0c0d481b304ae344402f8cfb014232241f2832b28160bb433d83a884af1c0c25180ff0ce618843278c2502fe40cc5cb41b381fe4824a0c8373104e11a43a3817319b506a60d98d0d184a34da0cbc197041a5ee43838075021217940d480ff1df9065ebdc8196821f043c095cfcb04e5043e087958900ea083407f812b0c22179412b91d5167602842e78e871c823bf212bc20d0c22179403a80ff09a2067424386530b9a0dcc12b860d1dfa417480c869d1e06265c7d84257841a19a477d8e4123aa2ce4742412b825647543818b548257562403a80ff09a206743589419031e0dcc21c8469103e209c8c987470df20b9412b914712320f543838b37014217440954257833a24645a99463165d06ce07f84d128320dcc2348cf4821f083408781970e0e17940cf8f6b035306a450785d113d506a62e685cf13dd065e03a8669021203fc78081718ca650cc509410f88f613647c9896880b300bc00c8059021e05c48aa84bf05a105c608784db02aa00140b88197025a06a424387e12eca066c3218c97194a140407f85cf07ca1ea41fb8391196106a600289d5184a272a0cbc17109b600140cb82050fc25d943218ca5192e32c42e784d501420f941c8909923d9065e106847b02e2136c274800513a6272c2e780a10d8238bc73b847b09b65b8c7c28e870dc61d120b8c4db02aa00146f296e103662752087c155041a0014171810f02e217940c8819703520834171800505a6095c65e8ca701fe02847738e411ce1095e06a81550d621b5c1ad88270e8e095a169c19b20664b948d2970f200a3cdc0788f9d04b63fd212bc00518ba316407f81728353001408485ff1dcd065e2fc820d02aa0b8c0b885e5000a06440b28f9d13ae272c05081a902e6099c8024171800a38d46f289d705a6273a0a4c0f12995043e10682e3000a001cbb2819b199e3294a5980a11a5619a42fa8e751c824f3a02cc02f00320164003915502e200140878b25163a135c35894190ca6063c07f843908d2207c4138b1723261f0c37b841f065238d459085f1163601fcb23410f841a0b8c2428005176a38d441b8b890bca064408780a1029239c2087c005194e30846518c9d18b21ac4087818e832306442e685cf194d064666585d1194505c600282d915e5016600c800724de0514106800505c634ac33480591e9d05266b78ce51c82052202cc00503222c8c5929591163900be00c802f189205540a5805902e206748a383d5230e01d47e580ff0e0e128c79681971a76345467e8d210b9e24a20cbc0ff032e02840b985d106b9065e3298d0f2afa33720b8cfcb2b1201d40aa80ff032e1c0c0b88c2502e634f43a488292bad05c668a8d131a1e4a1c8b8920880b3052c12b8171142e0b7402c417182965a340aa84d706ee01d45df865302e21d2441495d713e10ddebdc814a84af052c12b8273af7205be16e816e84af28540a58a170c965ee43348bbf02123c020d4c5d10719061634e8fa282570d840b9402f829626cc8ea8b04803310b409583770032061409a802f0352311a017c02f06ee00640c28c4501ee04540aa88a10f821cd2095c02f06ee0064095818502aa135c35887e90e9220a436b82451886172c6114185af720b6c0c2412b805e0ddc00c8c4904ae04ac13990670c7a3c5c03a93d318a909cebdc80751e2e065c170818484af03dc08a813502aa04acbdc807508da4a843a191e924ea503c12b8c8d05c214da12bc2af052a322a095c73b08b90066017837702960e740bd8019026a04ac084825701ee001419c95952f1e0fdc2be4257800a1cec604412b8032001412b8c11026a006426c848502aa37f43f482e50e9220a409587e2803304d400280190c7e1a4c607401981ee045409a800504e6379432c82e5181e30341578673296a494c21f863d180e136446f800b003211ecb8f978508161b0416f82cf0de2590c9f24659822a05540028813092642043398c0e825718f446f94ab02565c521cec02f06ee00140a5865918be03dc1ce46598cb2) (ReplayFast.packedGroup 6 0x3e8c1b682d1071e40842a580a2817b18b42a08e3929e63efc7ee80bd206e470c11f90a48157523c8158e151f4600ac016823101923a74027813706be02ac81885fb070e01a4022854b0e2e02b42f187cf011e40dc2108fdc81573a74815802d015618b48e19037211a0ed454d83e7155104de016948f205638540558137151a0f9c549862d049a17ec51c438f8056547c1e542fba19240841d08369151900b601690351cee523c17d438d819e3d421bbc1e920110dce0ef900885f70bec815402da06a037c06480d720563a7470a802d27be08a441a8fdd206214bc30c836d0a5a3efc0f590bb20420e1c1cf8a8c805b38547d18037041a08447ee808f217202b481b8045005a40821aec6132a2500de7d18e15006e408416c8e1500560f043ad875d0e3a1f441ae85450a9e40c481c850920110d7670a936706be01a4027828181923a7201bcfa31c2a0da41cf82d9006d009e73b8e150a960d7c01380a39f463854106820f0bc63f7481b85bb21f253cc8308e9d0c2240c42fd85350aaa5ad4a43857e804f39dc12b8fa3004e028c39287590e360f2c818835d1d3a44041408fbe86bb3e8c73b82d92d690d6e2a6822b2ae90d0611583292e560e1a187c3a121790b461b383a10a6642f212bc089010e095c7ee4173a91e40aa0b2c54b26cd04de1b6836920621c2c810411d81c23d42055ca61023a51bc06d811d28de038473b811d28de02ac200902b22d209340678e9d2126296c1d183a1206a4084313862d270640dc2fd83b5147904760558401023a385406b81371ced0476055824d08020c3c08e8e7682af4a5452a413785a2296a055c0ab01c2039406680d7296651bc28391472056141473b844f02ae136c9878a23154604ac99d81648157385405596e328de0ff426d80cf01b640ac0b98e9d212639dc0278a5b074640d410e95fb1fba15641019036815702ac0b984db0d821bb479296e10dde1524a798fdd026e3e8c1078e7701b6037c282413784023854864869d11f640247759031026e4dac4a940ab9c2a08341ad8e7701b6037c06480ab043608c4a59902b1d3a0d047ee90352042022c1d687670b610d6e11f8e15291e0c3e6f782d1151a25540318a3a85f70e8c52d42d983c64022169c0bd1f7d0b468b4815720550a4e328912f24ce548a0abc3a30742055a139c30b2eba1dea12bd0f91d39089633d95c283a70f1485541cd83b62d720dad36b206106ce83f8a68835342cc66f83e519fd031e0638c48832f1fd44af418f945628b42ba8a20830b2af42f88aaa82ff2a1c324839682f70ee455541738bca043c81a416594fa2a24542839714f6172c1958157a06a597c810413d89a6450a095c19f1ea1043e0878a4f1542174455f410f821e3c942e78aa4821f17349f64105800a135426b8ca680830e442f883db09ca1f243d6882f2e2e0eea017c4d72ced006601a8059005e04d400c80f71dd6042446584dd0256043c02081052c3a03c4112411d81b63d42087c20d1cee043c08e412b80320164017813501ee3bac08480cb041a474c0028e770142328208ec20d206a1bac10a8184821f58247d1820f021d03767a681571e1103067328f8d042a401201ac0dd003200bc09a805901ee3bac01a88cb041a092408e8105037203c40958fa301823fda095c135020a064ca48411d841a01040238e771f4608541079035021f050c7ee40dd803200bc09a805901ee3bac01a820d000a331466393351986037466085cd0bca40d206ec00501ee3bac06e8135021211fc964859d18bd03765c782ab2011017e105802480b3016416e805e8183098c0da811c80bf0164017805f018201d439d8c468183102c00c802f00b2037402f820d05de03dc09a85310556043c341847f0d4e1aac222863d1d8a0474964831703ea07bc75b8d87050e474c21282c1057e1644060411d975a2b545d7815522d9043e01780590a62017c471802e81bb016416e8019005e016402f80dd021e0a546438c85161e1ac40aa962118e5043e298805881bb00bc02c805f01ba092424d40dd80b2064c7a240c78be230ba02fc0f7026a5ee4084819f1d6d0166017801900b205ec10682e300be02ee8bc80e72b29017e002805f01760abc60740bbaebe03dc09a8005017618fc23682fb1646055470d929a8177083417184db09d21b04002840b08f605946f296e3223245a47c283f701ba1d140e980a1194a323c65184611939017e0028cd12ebe2c9c49580a11951016600c802f02f6083417186cd01ee001402c9595121e0fdc20083fd00be046405d864d0cf62c8458b8b19071e2c6a05dc005164e32a465a8ccd1936055405d405f800a319c3268b0680b303dc09a855b1dca00d6065810880673cdc0dc8047028d00be02f8019041a00cc0878199091a00bc12780350d060bbc09392e527fe395c1478f3701ae102c5e0958d1e66445c28785e11a9100d60cc8249091a083401a8f891e6e47e40634035a36640247d1826904ce40e47818eea805f00cc02f810f091a01640178019006a1a0c1778127113a4ffc127828f00e31a0499c403584920b7424691d5041a2f5c01a83132c0207347d2900d03b209a45bf8293175a578c3f14035961e2b540da82931f2900ce02f8059005e0064019824f006a043c44e824900e201d462280ff09a219cc327817f267e2e641568ba880e3)) (q (ReplayFast.packedGroup 6 0x14474e80b720560db411b85810e2d02de00880df1cee095c70a81e100a21e1c037876306be1cbc05b83b1080501361248e151f7e00441e490f91fba013481b85b3019239dc12b82d0809b00442a08e15287e0f043128373078a08f4191804d112638fa1e4c0110a823efc70a8e9d079240dca47902b06e60ed402880112a321d8c39780b70116126ea798fdc879300442a082430bc50f062ae8558846f0044b5880691cee00ac11b8fa286cf08349b9432783d608ac86f824f0401086e1b3821a864b16d4885430fa28a3af2166c5690b6a181ca95824325c2179214fce93041e3a3a140ccc9000a2af2122cce119da34141eb8d18847b16d42ae90a50c120f24478421ba04638441b5901c835333540d4412982525b6a105c325064e1cda08ec5bb023905ce2dd8e00823b1b04476405b8cae0b3201bc549053d00b62ee89828023047401690c31f4600b408e8011006e15a402d823d04960e7488e405ba06a00b401b82d91cee08541054037849204740f79031206a00b40138005049a14dc81b8613004e001410d93f50192037c74e902b079e0ed46574011823a00b401b8011048e0a0201bd035206e016c01b81732062184c1278b6c82e704740168dc91b8e54dc127830f0486085a06cc2151ced016e0138005006e2d8a016c02d00b6184481a8dc91b8e04740f5850b02e640c2016c0d9049200b2105c027000a5a7206ccfdd206a3e8c108802d006e090c5ae40379f46082c08e402d9fba40d47d1821100b6009c002811d177208ec01690372a2e037c01b902a805b08443098615206240ac06c802d1c29016e122824900b5091608e805b048a093c1e08b6d0486126a285c5470a130c3ca9b449ba0124fac81881e91c2a55d424d85512e5e2faa1e0d0351fba083410991151ced091602d8fdd1f4640d4108811d048a082c5b64245848a2d74105d00903c60794105405b823a016c0f5805b206a3f7401380051f460844b4e420ba062549c70a405b8782047428485692a2e07440e7805d00b6402470a8027000a37246e385551722082c28545559c2a009c00286290c5640c481581e906da2e1c123926c8a130f047ee8027000a1424606450b83d240c2284d035004e00142848e7704264c4a284c83501be18ca1e0c027000a3f7481a8fa304222ee411d9009004e00141238b9103c6035c70a430f8ac6549402e850a850315a4284911c802315a400842178a1e1444a9a81d08417151c81741ed8fa610820c0c20d041504760c082490239060681a8027000a04740f68e77030207cc140418183da39dc7df8181206240d408e83c1042e40c481a81738c3205ca10bce15004e00142aa8fdd042e2ee4050830f02e51556013800504262ee412081d4878307b473b8027000a40d408e828185023e8a0f6c181206a047406b90310a5e3efc0eb80c91d3a15540f68619078107b62ab81ed0afe3f743f682d921ba544481b45559c2a0db41e04181804e001481a811d03ea3e8c0c085379cee0a0610a969c83033efc08e8181019207d47d181f91c2a40d40eb8e9d05023f7416c90370c2a0f0606f902a850308441e04181850204747df903503ae075431886292056060481b41d38aba074a299c7290e2d0f060ff8757078107560ea8a62839b00f4af6411d839a40d47df8e77023a14cc2aa8fa30a6e090c5ae8dfb0ab617345b8455b9cee009c1218b5d01422e822aac027000a0854018971b16ba1d6c121871d17222e3c2aa8e15019a039474e844120551556028806907d205ca2a2c0512d6114de013800516c504767df8373023a3852299c027000a073473b8247049e5b2224dd5751b6a15443524093a7ea182c88e80930935076e0dd81b90a2250ea0c5c1230315073629981cd05b2086c81a90370192037c74e902b27ea0ed430a83cf1861073629980c901be035c81a8fbf1fba3a748158e1503b6090c0e68fa3106a42ec818852f03c218649b581ec839b08440e641db9f7e009c00280d71c2a40d40ed8fa3045257d45dc86eb0321076e0ed8b628a6714cc16c821b004e40dc00280c901be093c74e902b27ea0ed41e78c068a6714cc41a80272062001406b824f1c2a0ddc5b145338a66091481a8fdd1f46084444a4533804e40d47ee8fa3000a08449894531981614b60028a608a17016c8174509a52a54aa27dc2d92bc9135e27d8da8897f1574305860707de16fc3e690e28937159c1e64461862a5b021b3c367203e0db4707436786ce0da4709441d883a40b21ddc3bb204911163d281a30556275221fc71b0ff1107e74d8e29042a3a3a20ecf9b04223f621ddcfd704223e621d4ca7b150e29f41cb961f14fd0e7e2ae85650d550e7694a87d4826304c414641818b5e06021a0cdc51b7610546b44003800602da187c41d0fde1e2c28592f320410bee10b85c11c010b662e080aa85a3071c3b083732a3104de02780b6817b44142b181ef035a150431685bb23925474a9b91450ee902ae10d940c805b440474e91030ed61d6416c83c0804f04740168e15004e08ac0518e77291e40ac17d835f0682408485d81f503d640c40798fbe8147153411585e3206e4f7c11b883501be3f7406481d703d640c481585b31d3a3efc30b8180804f38540168fa3291e40ac0558e7704ae028c81880bd06be009c810853f061d028e70a948f205602ac73b802d04ae) (q (ReplayFast.packedGroup 6 0xff40cd80b718562b0454c849b1226570205bc4f105a602dc104857d0acd028e33482d102fe028c3258a312eca10220bfc3c50599028e051946f02d60c92051c19b014616020bcc27d046d009eb72819529665d7c9af802718562ad421f92611531009eb728195296616cc2d884f10b7e009c0bf8178804f0654a5982a9071a0ba40138061155d16fe6108a7d086e29ba2d9c1952232113c0b084db0a0a52cc0b186c1089257e4a4d85b90dd116c65448a97158e2a9455982a92b5105ee0308f2d02f60a02268c305072e192423582d1225e209c3e19613082d0b364a88a8b059a0e5a11bc23715110ba60ca82e886c703dc1578362875f3adcbb68f7082e305c41d789e2881304244b184091e01133e9d7896082f3006453e8a89072e1334a248178864b0014510847506490c3e40a8a96828313440028cad01f22c1c32781192695028e05182030c7e159455a886b10de0502051c0a3099e192418781152ee10c3e50f830f146116be31f8ab08b3b2b0c0028cce8b332ab40028cb28b272c940028a2e8b23315c35e8c92864f11b42028a8515522a4c560832717f5142e33494330a1603fc771405989e20162248c49115610b4626782d08a6f172c29b4237846e25822c0c00512b20aa4013457f85be3c92014c005158e0a9c014457d82ea0ca21b8c6b1000a0dc41dc813d147a20a4152921086e3001454d8a3b0be20a941b84567800a288c1dc8a248a6714cc58c4565963a0014513455b962e0014510450b855e142a2abc109115915561578ca48a6f134ca0587a90f7e127441286d68a672c5c59196951639142e14b89c48923124456144e5995a41a225fc2971439126e15789628923257c4628ac4887f0a5c53c44218a22527a20dc5ef18251066695850c879722b44b043c99586257c07d8d82878b5d9450f434989c61e4a07cc11502aa134407c91bd24e90a262e584d3000a287432595c10cea0d244128289144e1f2c23a847909b21a641e287e1128d0f160028a6d0762063a1e0c005144629bc1d8c2e72b990d162f889568653001450d885510b20502104c00510ea21cc4ae81411455081624280050d620ec4511832912aa0d140cd83c1040a5a042f38a6f15362a341ea918d0cf617c41a5882f26c645cc24886d50c7a4e0410443b1800a04f440f91932b2e295400283b1129a0f060cd92e48763134c0028a1b10aa21641494373800a29a41b9839d86ee0e365c48005077229721a2c005154e25545118c2105d610dc2678345125e29ba194c005154e219c432814114450576194815b8f4245ccb3c414185d6050209ec5cb027905061498495083100a61758115000a21fc43e95c3226a0c2c21c86770cf2125424f84a102b605743bd877d0efe195485a93c92eba1e848f48cb7155a17a42f58141015e013c014908f25f22a5c2e48aa486ef001452d4373800a298a169c673003225441698a7c859b304416680f914ad0d16358959a864f0d2c272867b269e565a192c6b10ce6572c47e42e985d2240452f42e9800a2564b9a918b05d2253a191c00514350c3e00289471202289a169c64b0f5e134ca2342d189a63082166c46b0c92095e267841a847b00145344237856a00145638a2f022a57120bcca7d02f229ea118c00514c908760028a6684170bac50d42038c7e0e5a05ec47b09b2490205cc00514a902de002894c8147192436d408b952a018c4af406f800a28ca032c00514b1009e267864908d6561a008c04f0405000e1c68003009a094470a948f2056009c818836d1d3a013c0018011041a08ac7d185fb079654cc11b4027804e40dc70a8003009a0944008823100ca39da013d48f000601342ae8011214a50fc2da85410416009c00284bf0c1219fcacf954d11560c3a032c0110a8237246e3821d04563f7428482d31f45000e1c6804d1c2a009c0028e9d00063efc0f7903100ca40dca47902b0c2e0db41da8c95211a32ba032c0031f7e07bc81881eb1f4638540158e9d009e075c00885b50ad20c9430483b100de3f74045806520560db4034952f0e2d01be10e839c80cb009c06f8e77009a02f2001ce151d3a013c0eb8065206201bc81b9511291e1d8c815871d0e5e0db41da800300d101be74e804d1c2a009c0028011016e40ac0378fdd043a0b645dc80931cee03a40508973034204d400090210a9653ca037c36d0aae013c00890b700de1d8c73b80a30e3a3e8c0158068816f02dc74e40659c2a3a7402781d7009a07d47d1802b047a40ac12b9037076a54443b1871d0e5e019405c81351ea205d40d042578022095c7ee821d2385095e0fa8fa3002215040268027017a39dc11885e2847b07d47d180110a82013401380df1cee126c05ec005041e5a72026c24f009a0044124823d1fba02f488083271f4617ec06482431cee083c5ae40bd80220134124823d1fba02f470a825706ee40c212bc249009a37246e380110a82142211ec21d042e53ca05ece15009a092474e823d206e0d1405e9031009e095c815836d084210fc11b42578492090c5ae802701be39dc0e3c0a116c902f602780110a8238e41af80bd1fba022c0e3902b076a08dc2998136838f022c1af80df1cee5ad40e38718817b087405e41c78b66071a11ec249009a0b34008404d849e3efc124804d2062385411e80d3205607845b68b6b07ce2d9211ece1503c2) (ReplayFast.packedGroup 6 0x2c444bd80f7052a117420986530a1904fe16e80a2826b016405f80a301424fec22e40bf817e309c02c80a3026a01844d241358d26117205fc027017e028a087c135082619a42ab40a3841a0b8c26d978d00b200146078059004e083417184db0932028c050810f02aa001409f8bdf02ad04fe94a81351bca050431f410fa52a136c24c91812d12001458d8b23162e2c1c271810f0cea0a5c09a80f70232379409f863e82af01846f289ce821f01844b640bfa3ae2bda05ec0a300b102de1de8c5880db14cc5904059804e1b1c02c819f2f7201b426d82e1049e0f748bc8df71e521ba4a4d86090123143c4fe406d80b25ee40cf80270d8e01b4242867f0e0e4e3c8a383f7110e4d6c355866d229e2442036d7b900ea101425186c725ee475c04896d91e5a018426180b7017a11a4195810f02ae139c0368ac314ea2aac2e59159023e19c405f406d8c9e5a542ba806d1559055e51796951459043e5158bfb157a2f0c55480ed8cea047c1b240bd952e2a545368a930ca611acb3940b79542288c5378aa3151a2a6c14b8675023e0d22048d7b90cd201d425186c725ee042404880b712aa257c4ae943325de254a05bc8ad07920a5453a40918d8e128cbdc8075021219a40cf9689080259d422687010bd2024405b8954812322b45518a9505262aaa02cc0270d8e016426d96e12dc602f49c795950bd20fdc0488a7d05d229ec53f94fb0c8a0e5a048c059017a56541fb83d5004e1b1c9c785e909b65b8cb708645012225544a9895912ae0cac9d18469099a03b2048c05909b65b84b7180bd121e009c363938f0bd256541fb80910c8a043c9a882e50cfe121454e82df26e61ba431e87f314bd043e51189470ab628943c4856481db043c3d685c70b064d7437440bd804e024402c84db2dc60d34b709295017a2a1c6568a8514f6032c2ba81090bfe3b7205ec05909b65b8c0488027069a0d4494a96e1017a060c0ab811f01da032c0bc817b1562257c0bf8a9482f70b9c33a9477062220643d8819682f325741408375155d03b65508aa312aa03b4546415797f629b4bd58a7481db19d423c8575103102f651684bf031e4052048c0272d12016426d96e1256a113490e86c7088e13a497680ed0bfa17a420095951bca1eccb7192950afe0b7c15e82b908925cec004801b012218ec374863d086a0ea40c188b280b3009c363817b02ae02f49a8938f05ca17a402c811f14ce05e453e8a8505125b84796820509b229fc53d90c1072d0a264a880cb052a517c1cb417994b60a4408f84d32c5e298a05ec17b252a0d44144829b14ce29941d8816b150a066cae0817912a202f4412429b94fa2a941e08aa28513288c50f8a2f145a12fc1448a2a82f74a541a8840100c245a40bd848526a24c9495382e5098618f414d8307023e253414a934b14bd0c1e51785652826251a14dca6b143a253c3f98a7082f7042494a817b20d20f24558417b8cd24a54084817b14b6295433a829b05ce57341e58ab2853728bc2b2894709a60a6a0abc157004d09f6ae0871328fd05ee3488cad0bfe1062087c32b099a05ea02cc0591436007401340b792be25844ac89571e6a254a02cc195033e0c8c50f4029a8161ea43df849d0db1009e02c8a6900b209f40138029060e0c948a394b322f201d452d8327016e296c85684c32966451c1ea917907ee0c3c121810e864f0f5454b8a9307ee1ac409e90f3151d0c960cf8028860f009c3838028852745a403a810901f608da13ec4a30051087692e8c9e840b0ff46f7402980b2009c05d802883070a9c148894e805329a40148a56817f0e441a583d70f8e1e7c1d34029804e00a40cd80611e5a52cca3780bf030632e410e85bf04fa081405b8aae840b081403e8370843b2a9455f8a77145e2ab4b6f8a9683075b84253819b28de018424284e917a2242c09390332e7d02fe0308373043900a605f96a9129a0ca401440bf804e12142748b892dca06547b294b30a06129c256830705261a0c097818308c602fc45e429397120a4c5568a97157e056453b429397120a4c1c68327155d0c3e5568a97157e5a4c2f8817a860f009c7b28aa5073a2a82174c0f523e617fa169cdd11bb20e946af42cd87da502c13583068527255c1dc895c816f134c05b427d952210dc536417f88ee05fa014cabf005228ba139c413000a17fa11bc3d70656104ca7d8eed0bd24764b2f8632841300144e486930ab5009e013818589e20062051c0051809009e01380a282f70d2c84f40a3958a05ec051417f899a03ec19591fd1ec505ee26d96e112be5b8c0bd9169296610041fb8195030a28b40bf97b9150d05fe15382eb04e505ee54a895f15462ac408480fb06563bbc9e5965f1c55028e5518ac309a62b1405184a32f722a5455880b7865611a43299449082d028e56184d3158a21ec43c8a8702f6257c2488293296606545164027804e0b7401397b9004e01d433484a301462a9c5638a990c965a5420480611581028e25180750ce61344552830f0146018455f40a3899e2a92013c0270146136cb7096e3019602da0bcca7d072e287c44c8950816f02dc6158ab52b92258a05bc673016e29f41cb93af12a102de33982a9016e05e417591852b86128408a964d0c9e25620bcca2124c2289a05bca2322fe2552051c02702f2028c8b494b308f613641ea83f70802))))) (q (q (q (ReplayFast.packedGroup 6 0x74e0cb819385ba13c40c98ea4832f01d448e80791605064e0708002829709a4750412f913a3072091c89d15e901e603c9725002f005c0a5409f81fe4e7200bc079063604bc00288ab002e01e4091807903a60c6c03c94bf025e01e4002974124e24a0405782e5032e303c0c98833013e315a0e9c0790636082403c812f000a5d040e9807f015e065c603932b181a0ffc9bc4209841203d40978005032e4ae4601420980f2074e24683088247048c0c693b4832f04bc1cd414b825e052a0c9c005013e316a0c3ced31e7504f67a28f3b04ee3c82097d1d500f1044601084f6816331f409e40a3825e0bd4277847f0d064b2404ac0a3051d01ee23887d70c7a1c3c3ee407980f202c41048095032e01eca138111241e0bfc067932e812b5d24058407b800e01e605882f926a2093c03c820908e6064c21487dd241e47a4088940f15c62ff203cc20901620be49a88193292e5b7436384ef099613c40b1832d241e217ca4e95cf0bd2113c22a845f002e03b40578079012a08dc1228187067a01eca0083850aba074c30494b107a509165068a0f138251020c3c24504e20a5c33a96cf030e2792138c9e3065e27b2122c9f913ee27743258926846f2fec4e289c3137609f44dc4209863e02c2076c20907ce03b2104c9eb07c227a2058d26b01620014104847308521f748f48244841300144d080b1849e08dc10484290fba47a423980b1000a0916a078bf0846f02c40ea80b1041210a43ec87ab000a497405780c304060f0c1f0947f077e32a2104c005016226820c3c3e90aea3982058c1930996058c1788ec510be47d40c38111015e02c423980af085208246d887dc841310a43ec8bfb29fa30041df824916f502c64d689b3134e17c41f080b0840f5cbc804420587b6512a101c611083506a60eb8444833b009c8044183800a060a0cbd65509c905fe0d4824482f714bc1ae4179891617520b8c0750ac905b601387a282af009cb354151835e081a0a0c1e11c4104fe24a8360826b1b2c0a8410f923e54da07cc7050bb103b61ec89f481ab45942b940bd85d602f205bc2eb016d03465188005164d032e72f82151f0502fe58f8005145102f618680b78ef6206c85a9193092a124cab740b589922da2051c40b08fe3cca036c5cd01420f9c9ab4061804e14b202cc47d01a100a60128f6a804f00a4013915b00520b7401480592f7201d4251802723ae018436392f7014602d40368f2d1bde09241ea80bd016e33ec68f8ef5176502f6363840516a62f0c67a8bfb1a36139c07f846907da047c1a594fb0f7651c43e340b780520b6c013805900c200a405185cb2f7219a403a85e526e101b605a8029004e016436392f72f7201d48eb8061017a02dc509806d16b102f65a9806d141902de013802900b2018405185cb05b600a4bdc802700b2042405a8061014601d4251819f0bca3c948ac80a1089a141c07283d51e8205c205ac02700b2018401480a30d8e4bdcbdc80750946475c05b8f2d016a02f45e18bfb16aa33dc0768d1c817b02d40308029094609242d497b90cd201d4138864f20b102d601497b90cd202d205bc02700b200a436392f72f7219a403a8109016a22b428540b580525ee403a819f28d9028e61386c725ee5ee43348075094609242d48b9701462e8c63a82ad1bf1028e1fd9058813f19d404f406d8d26055a014c06100b2009c01484db00da565448791552dc60fdc32280a301aa4d441728005000e592c590856516364bd42ad40a3800a272c58c8881184101b6014926f0052016401380610196136cb7186c7000a04b4084827306a204d4104806d06564a5427284431db501b600280a3163100a602c80270d8e01840028105252a0d44036938f0bd202d4b708f2d040a37bc26c83d5180a02dc6048005017a172c32980ff0052300a05ec005192a131465740b7800a32f407f80be816b4d441728105019602f41cd8155000a09cc440816d136a4fe439f406d86a2001405a96e1040a37bc26c83d5025a01b4bb28cc9194a167464b80ff0a6d02d61a89295000a139405b812d22d213641fe80b501f20554087859d18c627547598c96821f0414087813f25ba00144eb847917a504fe00289cb1bd2329a087c005199637a44e940f9800a2c8c4b682a10b2502f6002896d0b262c1ca098564816f001420982730831028e00289cb01f237b415180b680db01b42c94061804e01840cf9675089a4562030c06100b2001401380bd09aa043c0518de5027e16bc4e785650c3a4d4209fc059014637940878027000a04d424292b509b64a54953863d1342001478b859328262c1a09ac005164627546f68f1701f20b94695924b20d1028e08780bd00b200140518bb9004e04fc09a979f0b5d04feba48026821f01640028691021e3794101410f80b259c40138059000a028c5dc80bd0d2204d4209810904e65a2458d896d0802043c8c082370ab5043e348810e826b104c08482730d8e001418084e50832136c8c085db0dd218f49e58edb065616444e440bf800a1664a7d8c988147009c051915b0146009c02c80bf027e04d40a080610d8e4bdcbdc8075135e055e07c8f17052a51ea0a0c15501425ee45ef8074826b028c0138059017e57942f491d72d1204d45a081412b12067403a946301fe53ec5974141804e028c8eb8059027e04d45ac86c725ee) (ReplayFast.packedGroup 6 0x1474093800f051e072c2b180c705be08da063c17904a102d644e801081670b7c0a88e1c80231a340938481081602cc11f81c9001e01f4ad08bc7051a039c06781fb0592157c2ae8dd31bba358c6a780111b3502ce0938481081602cc346851b02ee02d49708fcb033200bc1279249018e0a34b93828e818f182c2b58dc3018e310a05ac0b509ba5b840bb84810816049c059840302fe40aa05ac1771b9205dc0c784dd00b24f0c0d386dd0a3a147c47b80b5048e5b84097830f0816047471e8ff0831f1374ab4417785ba049c0c7856302ed063e0db8569031d06de0f88117036d07c60f8938901c249220f8c127020207c40dbc1b70d1a137418781270a3e147402c84810816399c231856f0396008c10481a70dd208bc9e18250841312cc25786e31a82039406b80cd0c66592404d41b78d1a049c240840b036e1b8c10484631b0e3774073863328ad082609381f18ada05da0e9cacd000a28620dbc4dd0a1e488c90281a680df01bc5b141939b72378c1348d94831f049c0bbc68d02970a3c15c828c827f01e4298413b8562387a097cbb906fa2d745268a4b14a2294c52484c707c60aca02cc4dd024e0162091c2a50552290208ad3c72a7d03dea9c8d9481b336546ed8d60816b197c485409582963aa2017c02f049e064a017c02f14ce00bc7628095136210a407b87db227e4eb45814095849200bc1278243033200cc44e80950b523d147b38f1303ca2dc204ac199024e0bbc72b8d870129022e1348f7080b31204190402f8d160164017807500b641ac3ed858322e606dc3298b8a80b32274017807500b6194c1918199005e016c03a82ef1cae194c2338257171603d441293930f9629941568a32805f093c762824300b2291c1248059016a00bc06c847d0d1616a42648123025e0aac80a8e5b031e022c08a412f84fa258a06cc059016a00bc121843d0d1613c409180d92ba9048e522894911f2290207ec60b0b890166124805881db4bcc5034059805e02d402c868b01d9016602c84f101b3038406c405985de02d4017824306323d1402c844d089e11f420680fd005253347894059887a1b347a28f1301fa1794014806d011e02ac8e980ad2bee016207ec5a91ece16ac0f28293041103b612180ed15da497c57740b5805e090c24080b5033222749ff85a927c5036618b8002816b12049ff81270d9a0bbc9528243090200bc0cc93b900c7035c019806300da52bc7b840a3a06a03647d1406d9e263dac10a8e4480c73d1401982691e2500be01780a301fa1a0c01791210c7a11fc964868b284601b409184c9016a1ac44b18a31148a2a6415580630229048e239846f12a503f6341802f224218f4345806d01fa091409d897e81fb508c3588b8b104e471421485a1016901b6177868308fe4b242c38127051e0664757402f9d8a0bdc1218325005e03f4076806d065103b60aa816f132101b617b832501fa055401784c90b9a01b40b780ed228627c2076c1550992138440f8827216a4714a529429087610cc21c83d502ee03b4057832713e103f601782f7064a090c19682f7048604fc195402f85ee0c941218123005e2f14177868301fa18f40f880f5069a4eb207ec0fd06921f6c0e9875e81fb1ac405a846f113a3062017c2ef0992090c097802f0c7a07c407a832f0d4203f2197c0b1177900be097824317961ac401787e3016a17ac40f84391e5504be17784c90b9a0cbcb1f91430c7a07c407a93ad227e1f6c279812e82472bfc1218adf05ee13242e6812309e61f6c8b9914316090d360aa812709921cfc89f8749216a464c3ed8829294a50a41a49143087610e423785d102ee4d2466c83b52bce34021a4d4a508de227467c43218206598a07ec24309e622745ec402f82aa132427086b1005e02c45c580b5103e209c21d8433087242d48c991c50e8e05dc3bc934928524eb404383b3064203f4390432f904e1d1c9d681d381ea074a196c97915d610a43ed8ebf166d0cae57780b115c904fe2e682f706562cf403680a107ce04fa195c573104e471421480b112e10ca60aa816f02aa0bdc50886b12c4227aa193d1930d624d243bc85e909bd0c965318325064e173453484c92286209c8e284f3113a2962193c243148d0c965318243148e173453484c92286209c8e293171299065e358819686472a642c28aa6840b0f6c10285f10ffa186a0dbc1b712c50c7e9c38bf886371374a154311a39a52b2187c48121b652f4af681a6861b253c03c89be8613124c30041cf8d02073a183cfb91c12078c7bc43018b1a485a17fcde11ba210546b842f983b23812156c2ad2c890bd65f0814c85e33ebc80a81e31c4509f64af82ad04f90ba60138318820f175c08342e180f2006216dc0271ea10af608483ae85470f9c553429d879a0f3c1ac911c8537291450c8a43146a28fc4818a3a852737a45b742899c4e386420a8dea8503144c12c427d8992257c238913b298909ce55e83e7154509c65d5805b148102563418094848b05540b789b2846f0b3caf7411588e6045438a931684130a744c541d3833249220aec3e70b9650a43ed913f22e64eb4369863d01ea057421740b187ce02c20cbc473016905be962842880b701d4912805b00ea03fc03c87f70c9e2c0202dc24f00ea065c16e81d302de0664121805b049200cc07f8eeb1c9a46ca0b7c16f032d)) (q (ReplayFast.packedGroup 6 0x5c0178bfb00b60034570897880b707540de802f17f602d402d80b3016a46240068a0e80b707540de802f17f602d4106805b23e601eca1b800d141901ee0ea81bd00b647cc0178bfb016a284469c807b244508360ea81bd005e2fec07a88bf002e08340068978841b07540de802f17f602d430f82ed016700345084011802202ca010c021016503b610680ec8487090c059432d841a470a049c20d0125076e10681da842f083410b432b841a3622194c20d0e790c9e1068bc682230444059407780ee02ca17ec2fd016500b601680b2828708340a14325841a43da191c20d1c810c8610688ec863f083488f431b841a418218cc20d21e90c5610685e2862708343b24311841a3e22187c20d27e10c1eb7d80b285f30834b6542f7841a4fd2179c20d086905b60b680b2838308340e042f1841a5822177c20d28c10ba61069602815302a405942e3841a56aa16fc20d27d50b6e10690b885a30834a6642c9841a1a72159c20d21750ac610690d2855b175c059429b841a418a115c22b016508be11780b2844f089c059428385be02ca114c229016508b611680b2843f087c0594219843202ca0ddc20d037506e610681b884a308341284247848e02ca120c241016508fe10685e4815b083405642018bba02ca0f8c20d0bc1079610682e2839708fc059410789b211ec01391f30cbe53b432d81cb036e1bac02486bf27ca041c19d414f829e02ca0e5c0272972198cabc41bd8046310a0b9c4db0de104ae12181730aa2362416e804d05ba04aa0b9c2432176379c2a681bd008e10c416e86c100ea05cc584831529ad05ce1218de70a9a05ca0e3c1cb04ba07c20ccc5c100bd0086010831a829f008418841078042041a098c021026100560108014805b00840164073804201ca0a4c02111ed051e01091d0824b008436140a9804202a206ec021239903560109144819700849134063804242a202fc0210a5500cebd28bef0422032a011c19f05b5003612481991ea20b7412781990066120400683f9024a090c11d85e5004500ce02f819900660ba402d814680bf018c12781e523aa0bbc02f97b900ea035452182d10535035625197b9033238dc121824f0bca009c6f780df01b9017e17782e500c6093c0f28243016628cc02f814900b62ea45d680d5063d017e121824f0bca0fe4006819909020494127805f0045018e8ad8199048602cc8ac93810d0a018a0a4ca4500b62eba0a3c1e516d50376127824903ca090c05980dd17623f045d040dd894609240f28243016603742e681c71ce103765d18b9b0b9e0284428403383ca28ca011c02104920664121803301ba035c0a38149090204049dc802321ce023c14186388293066406b814704860924019810d029204840a7848d0cd2515206ec199048602cc124803301b9079e2238455029d07960f2824f03ae06641218033021d079606b82a50332090c05981e51c8e03720f2c021054a093c121960328c2179410081e50b725a6475e41e5849e0d6c0728def03320a9418c80cd00fe035c0f2854903ce0b24a2a41e7854a03946f781990632033403f80d7049e090c05994d902fe0f3c17983ee83cb090c05985e329e60f3c0bf94d8821f075c0ef810f05e20ab40f281e71c190ab69498f94854b093c11d429396320014511428384861184059427f86be1692131ce79029a048409394f4812b02541318267197d098e7a1826d1e0d025604a8eb4813f009c0028263171e2e3404f8b8684fb39344794263804e00141318b8e83471e940d18b9284c7001461092251599022e7a2808b1e25095e7da820f1d1509167418faf041e3f9a11bc22903d654ea0efc3070c0a077c17c40c984ca3d0a02fc243062e03240dc80090376144411b805f016508ee0648243047609240ed423b862e090c0598025046d05460a8823b1fde099480b423b82a209ac12e8ffc846f0c5cb7a8f6a84133bf412e8ffe82a33bec768825f1dbd0326b7a823704920c5c1898027048602cc0a880c9293a575412180b3041213ec01442378626090c059903b11c23e9410882bf1fbd0826429802f16d507be0f7850883e33ae476082131c59072e0e5826104ce3e1c1088fc883970a0c1088ec904b63b1a0e4cd8d1b1e13020dbc027236d06c67e99019042639a20d6c0251ebd06ae1078f94831f11cc15394de82fb3cbc789820f1c8904f67898f3b04c63dc200fc01b000a215a00dc8ab001b05f416e802102fa090c05985290a4a06ac00f800d0036145c0d883130af604f4475824f0bc22fec2e68fff2032096c7d8413d82fa0c5c0d681b1027905f616781ab03623e8c7fb825b2e5105e6287870882ef1dec3c190b5238a48dc0be4151848602cc18b806c825f12348839504823b08ec72580b282330b9c57441178232504205bc0b72d35031eb6a8f12816710b4523807915be291c0028bb9005e2edc5238155000a2ee4059805b17822f248ad91e3179502d614a948c8167291c0598a471e4a001434d8bb8816701e421640839942001454f405987c20f9c60f401189ba589a007c0b500220d5428f851d0a3614640078bc700b20724041858f03f501661288589018d003e02c80110816120409392db0962045c05a800f09660d54346851d0a36143c26e82df016609fc25295151b7215bc2c795151bba0c3c6ca807f1a86515a007c3550d1a) (q (ReplayFast.packedGroup 6 0x26740bc86ab023604749ea82d6818319fc05b9169090a13fc255938f228e036c0cf8def0086009c44386ab073e438c47d81cb023a4a5416d80c129a6060c0c88ee704ce3e7205bc0430cfe121401380df01ce0ff41fb90ad09564e3c4ce81790d560e7c08d88fb0239010ebe584850c524e52012c23701ae08dc06d82370086102c20881e7021609240f382370452052c05b840b049a08840128074849308dc12484b508a2129c223824f0a0253540bf8d7c849f037c11bc40b029602dc61082490816431c169414b8296371a11ac1f504a1052e11a83f51b6e35c41358de0816f371c05b814b07ea102c12490c705fd052e05b82351b8d02de20584112d72102c12490c7016e129c1a084b7046e1bbc9ea40b7829608dc2058249218e103c208845308aa089c05b82bf057209646cc828f042607ac6ad8d51062210546ae414b846e102c12490c7081e104422984550bee1fec9ea82591062052c0f5976e846f376411b826503d6430c6cc8dc7044e0c7cbb78213049d099620584112d72102c12490c7046e0a54b8e81f304ca15441958dbb0486114c22a828d1aae0e946d48d9d1b2e0a6413b8270853328ec53e829914dd0a5611b8295044e355c11b8295044e135c12196f7081609248638dbb074a255400289ca852b5bdc2298455051a102c12490c7066e0a546d68d551a8e359c6d983a506d603ec4ed4295857a0a5416782c31aa50b3e12e82771ac90b0e2058249218e367c6a28da3074a0dac4ed42bd8816092486382bd058603ec12e84fd1b3d0b0e2058249218e35ac6b68d3f074a0dac63442bd881609248638d5b1aa203ec27e42378a4608a4021840b0492431c11b82f30ff508de11b80b781b602da11bc83508160924863845308aa36a41a08dbb1b3a36fc2a89611046e5bdc6a584d7051a365c1b58277136d09962058249218e0992124c7b704910a4678e8226850300145524271800a3162132c40b05fe30846ec8d57074a36ea127cd511aba09946a9424988a2111c1248389070a0cdc11380e71af5092622884472d7e03941c1407580ea273c002895882770b84106412b82560a0409d8317033e090c026835b1fe104ee095819f0275085e6c98d950981081e34a8fae827716ec10b85410a92092409d829105ba081a124c5bb006e085e121824f2dd904ee148824f127a04ac16e854b0a9215042a68243037643e412480e101ce085c1c3829d23ba05fc26e813b04e10a46148824285430afc479429f8012050a095c24302560a46127823e8257090c09585bb049e5bb42a4854b0522137403a800d05790a46095824f048616ecb76854923b904ae1278243047608fc1408ff1049204aa145c34512c50a0615280db124100960128f4084eb0a7c71441bb847e16e475e85492dd906e60048180801706e40dd800b0501088e0a18009044505869c892a7073e180c06a4129898e5c42039c161025201ca139c6c504e5082e1058a5683470aa40d141b387ae24a208bc46d022d046e0d7811a82e7009c0b94111859e0442031c1b3002d017e031912300bd082e002820b14d1073603c8a36835308ec0f241a3800a0a4453a4199950e01e466141359cc60974718406b80d6395208dc55d033102c600282a9054e257a054c1a9034501c6162813480af01c4121824700ae02a400b891d025a046c66880b11949046e92f96850c960a8463389d90fb61f743af87cb01ea594c08d8b9481532a1c92f8a8a80af4a5402b407184ea015e1218c0f102e2fc2009c1cb091a049c04d86830296004c9dc91a500ae00eca6182791e65004e34181270296072c24680e1029a091c0738bd100e254941ab801321d223c204dcf75039a053201cc01f015200e4067809a80af0b0c12a86370d06049c145814b081a123400f93b9234a5c3c02b803b084a1454330803905ce12bc11680cd01350b9e260856b0732017a0cbc02712a22a0c545819715110a8e0138005002a02fc4a380d1032e28ba13ccd751af2096c6bb4187830e3d12139c4ed0b7a4e3a099c1331e89094e0138ab9157648a45394225804e0c34914896282ef0b8452b4119800a04620a3c7572a01048e3718eba813f027c0804119802a286a080ca19002a28da05ec02715aa00545c740b9a44a308205bc22d004a02ac15f8511061e031a030c005024500560308015252a001405e8a68802b02e41488101002a02dc11e4101802a0a4408f8005004e089455d40af820200e200ac2a3000a009c00a80af156e0ec41418ab8815f0a8c141966f002a0a441738005060a1674264830b246a1e0c0bb846f238a02bc54a84f904e62a8c1f88d80802b01841738291023e0c2c3c191c50ef61ddc89a849509f2046400f923508ca0b9c08f8291087209e41298015000a298c1f3837682330b9c08f829106161dec3bb9235087209e412984650f06471489a849509f246841518283000a007c55981190c7a051c53183e718410a8e14882e7000a0c1403083210546079432291a114bd0a8e1488061016e0c8408f82e7000a0c1400f81e5226a0c2c8d084950f062ad48e2811309f20a8c00b432f800a258a190c0612cde08c200ac015028d0bb6bb783370d4908360c18951052a29aa09ac135064106f653487e714a902ce5638a770fce258203dce631c620994745405b88fe1bca017c4550641005e53181d5037a) (ReplayFast.packedGroup 6 0xafc004808b11e5002603882c7058a0aec17b801305e6154400482db0302422429080070cce19ac372844901d9004e17b8071058e0b1415d80990dca02142248013011e02aca4d92c70159004e15d80710132021437282f7058e0b1415f80d90dc2526c0c089411b4e004c02f409983ca01c611d82dd057e0c5c125831101320604057800d0cd2102c1638070815f232c063409985ba1444aff85a704960c4418b82c7057e01c613c80c7084a01c2045c061057e0c5c064806104860c7c125823a80c30aec0428061057e0324150808b043d0186150821f00c2022e14d816703c901ee610802701061da455140618542087c0ed822300f6027478e82c5057e0aec8618287049a039c06781a9072610c461080612ae2062c17c813a80f70a8415f93df00f502169a88006802736946c982611ae1001e04c80cf000e007c00980f9010a00348c5808a8133001c00f801301f20214006925d01170014059408582ee001a009c08b010a003401381090026001c1708ee5041a0a9c9bb895b12b2254c9ce895481170214009800705c2003408488b11dc90216009800705c200340848027015e0e5c042817905563b92042c00705c2009c00680af150641ac3ee91e9022e29ac9bb8a7b273a29f2009c00d000e0b844a682e1080d001e00680270342001c08480fb1d6d001e0038085004e00340d0810d03ca022c78980131d6e09b41518196811708bc7b590db0466087c7ad8e450d923cba042c0850236022a042c085011747cc3864085804e00340d0847f013253b4386400788fe104c013800d0342001c07a808b03ae006408d8f1301323d6ca7681e5045e02144258f6b07c60e941d5411b804e00340d08797008e03c479d811b05e6072a08dc8c31ee1022e0038013037e3dd43524013804e0034045827100263c0a045c027001a0684045410d88fe003432f84dd29da52ac86d813c800f009c00681a128e6003400340fd89e2010c00c40ef846a08aa075c44d2779035636081b681a3152405ec5bb03e1026e1fe834280c3034412c9570802700340138013019e0c5c92e81a080270a94030800d002502662138423295604f2030c2ed044d004e8c5802704e23c4c7a294ef017a09540f1893b1bfd003607580610132004c00681e480c3018404c86e30cbe123407581270136035400982bf0572395c06d803281d7035404c848d1e0653d4090825681ab018406a81cf01325dbc006806f03be03840c340d5801a0264030848d0d062f44093828d0026158c0f295292a4a197c17a409980c2242c246837f0d4a49fc33e8099037e09f204cc16927490186246806101321a9493f814d03ee24e204cc0ef01aa01840e6848d01d601f49c2812f2dee116c0fa81cb03ca036c37286e30dbe01c404c40ebaab603aa077c23b01ab18d4030c0d500c203bc12581e5048103be11d80d500c21c3206ac90b06fe1a9433e81f504f9018637286e301aa197c36f824f01de043402384b3097201840e540d58dca197c36f824f0cba1b8c0e6801f01aa009c356817103ea166c0fc8199080605fc07e811b039249dc13982b91b42096c6d7419989d60e5426081e701ce114406783cc81fb1ab4013840302fe046c1b7821901f9046e2e1811b039505c635686e50cbe123436f824f0cba1b8c0e6801f01aa009c355845308b213042e18395049a100c0bf828302370ca408d41018dce435a064c0c902023ad412e8f388203097c1358ea6817b02f408081d3002a2d9c4c240b384a60b8452b80b3037a0892068c005044102fe01380b90332005405f8a2d01a255ec0b84199846e2a1a05cc0050032066405c822881f717fc00280fa81933cc40648ea882cf060408ac8cb064e250207dc015128e03ec0b84103a5a2125418440af92a201e44e840999166150c13181c70ee5023606d802880c301c4019405f82ce02342608099006500e6141803880bb009c03081788077302c03c8a568073045413b88f301e200e45f0810d0076072c02e952503bd00e613b88f3022a00e4726851b0a26091c0e585a2807309dc479811501e200e4142808b127e077c02ec243039601ba01cc77511e60ae416082bf022a03c40c9828f0116102c121801f004e068409384810206583c2af846300ba02bc01c84a91152017a147c2b92316033c10e4277848e09da057c103015d09de9e681cb221909c60d08186822b24e42a1822f11b243443728306817302e40aa8114846f009c1cb82371515066654381991975068e12c81a30441099605f83e7052502c60588a87055e254212cc1a3150e0a5c5354237aaf62a0a110c237045106660028027033208845914257829a03848d5424f864608b208cc0270232302c52b861f15e50926215826b04be3b3a102c6b10b960812108c4c1042e09b46b8415182a22dd208dc8e50422085408d4237804e04b40aa922524a2330a114c027163e2c8c50f941702e108467278e7f04223972110d225198501c615d82bf00e107362468300833f095c7f640cb8b6a032a01ec03d1081060e065870082f307345c7415180f6084c0a8414b9f663fac1078e8882373e041098e4e82170dac3f8871d0a89030604780ac816f009c0604043890a010c05b80bb122d02de01380b70183136caf440b7a6b6010c33f8485004e02dc8b4914709fe033c06d84a9095612b49c780c12b3e)))) (q (q (ReplayFast.packedGroup 6 0xf3414e867f0896058405e41d38bce4e0a0e7c35300c9022e334808a82cf1a5c2e38166839b120c032418187aa0f940c041b38366001451240cb816e055c2a4921d01964bf2042c3770351000600080648047008c04241c980460992077c02301dd071e01183388153008c05440838046020a0e0c023041506fe0118202820b008c0824191804606420dec023059506ee0118d2a8343008c0d041b78046210a0dac023139906ce0118b1a8363008c4da41ab804627620d4c0231809068e0118c0a833f008c4d0419980462bca0cbc0230605064e0118c128317117c79941898046301a071c0e30025061e0d994fb0c261ce2010c4a9097603da007c00f004105ce118817283034edc032417d8d8203da0b5c02302d505ce0118c0e82cf18f40b9406580ca008c601406f804601ba01dc0230075049600f81670cfe04943554167ae921234021802302cd05e60118bf082ef008c12840d181b6004a05ec0d10b2e02f2023c0232d8a0f9c1f4804682e3008c29841698046004c42681690046005c11e8acf00dd05a603e80028257008c52b411581ba0452026c1d50047008c026801301b604ac0048242809b090c758804c8003000410d41678002226a0a8c00104e9053e00094da829b000420f4149800210720a3c001077504fe00081ba827b00040da401180020042010c001004104ee000814e8223000408841378002125a09ac0012bd104ce000814882630004247412f80025362091c00112cd04860008e52823b00047b9411b8002356208cc0011aad045e0008e6e822b0004376410f800239aa086c001204104060008fd481f7000480f40f980023eea07bc0010ddd03c6000902681db000473940d980023e8a064c0011f3d031e0008f96818b000408e40bf800236f205cc00105a902ce0008fbc8163000473640af800238ea056c0011f3102ae0008e90814f000478d40a380023a62050c0011d1d027e0008e28813300047eb4095800239da047c001206102360008fbe8117000481c408980023a72042c1a102f901ee0008f4880e300046e4406180023fc2001c00100050136000804c80bf000481b405d876a04da02bc369074253fcb5a4047800a2a3201ecc2f07b6308a01cc001206900ce000900880630004329902880530004815402780022412012c0011e9500760008df4802b0004375401380023d42006c0012df9002e0008e1480130004051400783120006005800104860024ba480068013003400980090016063400082430062089c12381cb021e0172009c00d0002090c0588009800200c40048e0d1fa608b41138e6900723e54044838f202900360008243004e04fc005c0010486002c04282e5023200041218027001600340d08085057204ca005c00b14360004121800b002a295a005c0010486009c29880050002015c12182830671000600482a503ca023400080130016007437182f101ee01c4479826905820ae46c98e510202021418d8207004a00140508ca4804b28b400a8a86803b004c00080f5011a0a940f286c10012007c0198f1d022a0c7c164804703d65d9c37484dd02125aec00e92950262239c1c980b900f5007615281e50d820004046800900660b2437484dd063e5d9c126800b0346004e000808d054a079400f8013031a042426e80f909320b84058800a80270a94000808d003a462c00382e104b2002e00481b11cd23f4c17881aa800300040148001011a00c4004800b01d218bc00985b92dda15340be401380020a9401e81e505821b8c37386c1002600941a7400b854a079401e82c10dc61b9c360800b0026070401280c50981002e2dc800b05a2153412696ec80170004046800902f9000615281e500021b8c01e80311272033c0f286e705720b04360802705a21534012824d2dda0bbc2dc90d7043a112422d950c80030a9401e82b9010a02340f28031001200cc78e8337019e039c1c98387011610c461082890002002c94a925d017e027c0f480608003002401983371e3a075c0d8805f00c20004153855481175dbc17986e5056242c40f590bf297900f604682a503ca1b040048095007a00cc04c976f036204d4045808f041102660048150807b009c37386e302460b8c0e0854d049a0cdc06780e7062a5bb401e85b9079e05fc04c4095854a079401486e3019100a60048028811b0254004808c812b0a940f294530dc602540c98238812b0a940f294530dc6036c04a4013802613041088de0813b039c01440998492404a047c2910012089c1098fe1066e3f9c9f087910e3e0dac0eb81eb0a8a3eda045c0310012382c1098e248063035cb8e80311cd23944133825b1c62398c078893f1c8901c6004819e806301c4117803101c23daa038c0712e3a02740048033054a07e4316825080e301c4b8e808b041e0384789408b80e200c4b8e822f01ca3ec482a80cd20a214d474f808b20b6545c7e381dd03fe051a045c1ed220501c6018971d013a00247f4822f01c205f2018d71d013a00242e38033019a03940188f831d2a3f9429d844107460cc439387110ba63faca8b8fb703b23f4a018c0e501c200c41d18f6080630224b8e8009013a171c01990cb2e3a002404e85c70066038405380311e25018682c826b1df1017e825826b1ddd002600482188027378c10b826d1ae50026004801306320182009c12b0013) (ReplayFast.packedGroup 6 0x1b2039c0b709b6065428283f70a4d01c60e7805d07a101b602c8500806b073c1e6402d8d9a00d2000c0010059003e03c800e80d7044c0834069800208fa033c00105590196000820080c70e2c03240618706019202fc38500c901761f9806480af162c03240538b2a0192028c48900c9012e0d88005129d011e0da800512ad00fe19781aa807b06dc002883c80670f7c137401b800204ea008c001005a04d2007c00f0996001400d81790332047c0aa80b5033e00440b984710fae19d4a1b8817052e1f643ed87dd032601243bb913f0f96137409993c10d3e013431e92550ae215dc0d3827b00de003400b81c303f500460028199001e05e400881930016040c02683e70109004600280b5033e12043228125009201340ae81a8801f003c024801102e6001492f929503250046019800f002200140248155007a4a540c986b102de067c0d4812708fe1a0c0aa840b00ee03d40e293ad086611bc39f93a900ca4b34003403d89e2000c0708012802301240aa8005252a064c35896210351003e0198001000a003c17e82b7033e2514037400f800a006c00086c1002205ccb4f800f033d00ce0028198805f2b5c03240258b3e0192011c673069615d423a860f26c64c543e586af02cd0086000816c802f012c2a994e1000208ac0be401580c6005a006c00d007e005403f9306802b003400a807f2ed5003601f800d00420d1c2a781091271008601080230702002c070804d002a01bc32f81730152581a011c00103950086bb5803f00020804a7085ed001a008432f8081015200ca010c47d295623ca006d0c90102436a000c0010042011c36080f70c5e00a2000c00d000200840118051029d008e00680010139003600680010042018406f80288003011c360802500020bdc0a18097089216ec87c8177035e039407081f3010201f4280802309de00bc03940218042002c032804d07ca0212012c04702f9008602396e300160134023803d004a033cacf813f00410096005805302ee013401e959f097a12ec25a835309d60f5404092d901d205cc189802502be0e12029c00b009a00f40618177004a4b640b940478952136c02983d50016013401e80472b3e1e541a980cf019a00940bb974d02e5011e032804707ca020a029c02901ca0002028c0db0359013e264818e8093071c533404589160192015c5610aba0f42012c04d003b05ac0e4400d86b60002005c2470013004c070800181a20002003ca5d000a0622000c00d0016001c4228009003a00940158051018e02840228049000204bc2a0836702960e841b48087009e0ed402e872d0e561cc43c6871b0e461ee419a833300ce02941f5853d076d0126003804500920092028c051008b0074004804480a3002402f8025001600ac0038151041e0034080853f108a015c097804981ce5da2015c01d21f2009400380cf2ed10096012809f019e02ba012c0250016001c006810f003a0024422800101620da42a0804f0232046c0bb81ef03ae0484034832d0e2e5484076401d8012002c0068007108a00e400e802b00020dbc1d683690f221c7c0248051029a013c02f806880a344040bb812103ae0144034404980720eb43c8871f06d20854024814d220205dc08e81d70a89012629c805f00ad00ae003806c804b039c057401d821e08540634009800e00240068024800f0034003801d004b18bc3168000803b02540058049001a007400080e70056029c07980248057003409e401d81de001e0058049001a001c01c800100560074029810f01f203cc07d405381a6014c1e387910e3e01ac05180ab03c21512035c3c70f221c7cb5a805f83ae05da029c06b022d0076073801c8057003400380010c5600e4024800b01b202f4086808f012a023402f810b02f5001e00380390092151c0fa82fb005618c404a808d00be00a4029807b011101268618049013a003416f8000809307ac006817705be18bc0004045800608fcb0580d4805707d40bb400d8056012412682b300e20114060800c80e3012412682b300560022024c02b009a012402280df01b6000c2f381d32b4a00e409882d9028e18640a440498056012400a802b007201342e785cd02fd01260158039009a17342e7817f1e3a00ac02480b7000501b6073806c809300ac062854f009a000c05d81730092182c1fb80928093031401c807101360dbc30a804881370ff404d8421037101c609b81310aea01661fe8064809303b410a80c880573c742a5802b2dda037406b807100b201340758049067a47cc032842102e615d412240eb805603740b0814127c90376015823e80c7018c00281be81af152c01594f280e3152c19f80dd00570164317862d0df600ac06b938300c100ae317862d0056023c038802900160db403280eb08fa09340c5838a80b3059402c80dd0c5e18b43a740dd847e05840a04059aa8e102c0b280450a96115c1ab835506f60de402c823f05d2058406e832480b300ac12681d0807b016401e417f850206420b0c4db00050506b718002803b50c400e402b80560194047800b06da00a206cc08f00160784046402b86be00043088247049a0acc04780d9001600ac04640d7853e551205ec35f219204f2015c5350056050203dc0cf002500061c380008047013403280d7019a039407081cb03f20094011806d00f615d417b817f02e6)) (q (ReplayFast.packedGroup 6 0x140118157016e18f42e380a7003e17a40084007800a000c0248001005e065400980230126034c01080050006065402a802f231601340208006800b000c26d8048800705c400d800301c600a2000c02d0002013c0074001800200240168171001605cc01d80910009002e00580c70fb205d4010805f002a1bf2005c09100924e442f492e305ca123406387e50f0a1f643d590b5002e00dc24f806f000e4ca40129394801301ac00440018016121c0288000801700d4006803d07ee00040cd8013000e00cc0104001809200d400e800d007e00040238019004e00e4015800b00961eb43da817327a6160c3c2804500e900f6024801d001a136c00485012b2a066c0b9803f008e009c03b40358092136c036819b00590036024800d039a0164b2e400d8092136cb70803d016e019c35d8065030617a42e3804302e6055c31e801d006a02bc03a880108f60032028c3f70011004e00980d4800b021c002404980260122022c005059a0212020c085018a001201dd66f000900e60608084806f2fb4002403581520212018d5b7000900ae0508084804f0e440424023856a001200ec0970109006e01d808480330bac0024017a0da0012004c085004e0022006c085000a025c15480aa80130214006803509520024017802300510026004800e801b0024061800e8013021400481cb00de003404b8095209e004c00680090396012400b81230031005e042800d012e033c7b0400d802600240e5806f0092073c00e8051001a015c00d80cd21be017400b81de8037004c02481cf00a2003401a84a9003e006a00ec0130056073c00481cb009205d40b9801d008a00c4006401d803a3d82018c1cf01c2033c03f80308057004c0154031810201c2015c1cd2cba0122013c0970051008e01d8170803300ac0454013810a00dc00983d5012e073401185068027021404f80390d9a01ec01b8013014616d42ac80730a92152c2a083f7006e55e400c8053010a00dc02180b102e5004e01b80130a9a15242a595791272006407a8031010a0fdc02c80cb000d004e04280050026054c256803709a6008cb3e81730086141401083f70d62001c00a8d7f0081008e0028023006d004e00280270d9a027401b80130047066c031802c8027001400986cd0b7616dc03c80372cfa05cc0218485017206f40cb80230d5213642d340278d9a01ec01380850ae200dc1fb8059000e0224064808e804f03c404280bf0d9a02742dd80990ae216b401b84e9004e134c04f80690456020c0fe87ff015a02cc3b7917300c21b5c18e853f0d66069201bc085013e1b3401c805b006e150403e80a30b7200a4042803b01360344617405b82e2021401b8571013e0f5406b4037810a0294352863d017a209c8e2805a802700dc0468012806f00dc027c18d002500de042809f00720214002802d02c61b3427880a5004e01ec03c803702220b9402740c7818e021206bc069100e471406340558186035c25e83f72d56015206bc3f70186057c02a40d5809245e40b940d3816e055c3a083dd0b8e18f41ea85e9014d02960b8803b09a605cc27a87db22e60292030c09f02b5016e063817080a7073c030402389d2121402d91492371006e00d805300ae0452005c0230015022e045800a80ef01dc0054015802a002a044c089001503460c0800a803b00740054087810e002a065c1870015020e041800a8193081400540018002002a063c1290015016e02d800a8083010400540038006002a019c033001503160ac800a81835b7c00540bdab7e002a040c081001501fe03f800a816b183c00540b1ad2a002a03ec07d001502be630800a81571904005407b80f6002a054d2ef0015029e5ed800a814b5704005407980f2002a051d50f001502868f6800a813f172c005409da1de002a04dc3db0015025e1f2800a812b15e400540938aea002a034c6230015009e0058069004d01ce039800a8037048c32b80570035024694a804c811f010c010408d832a05c2030c1cd00c1022e308827e802b184400a40898c225372043c61102d1020e30881ee80b7184402d40698c2201a2001c6110005020630890e080ff18442ef407d8c225cda03dc6112bf501e630895f080e71844303406b81ce004a022c045039a0682000c0010515017e00081c0809b000452a402d80022532010c00114d100660008a5e801f000450d40058256000600281a9001e000400f802100d605cc23d8005005a00640ca804d019659741728059033e066423a8362809b0614007401980320084007800109b211ec2f3913d00da0f541fb805e805b003c0a280008043003c00084d908f613a40248105010a006402685cb004205ccae08039104e1bccaf987470271008600784f1008600b200cc00f1bca00060108001009a003c00280fd02e604b494387bf104a57040d44001801e13c40108019008601240ab8091025a003c0218173016e007c00084db000a5b84039819f0d260662010c00f09e2001407e80190d8e00840dd808a80ef17c4011405f800e0e44026800f000a064c00a91e1009245e4011817280ab065428084a901860f3422f8054801f00140d480050346003c01dc3e70017002c026400f800a068c01d800f102100ee00281a30076066426584f90fb644fc07f93ac80bb073c02e805e80c70a9c0ce400d80c20034031406d839a) (q (ReplayFast.packedGroup 1 0x240038001000a002c0498673006220343e580b503660064add400b8006002c02440058092000c002800b817605ca002c093003a008400080030092) (ReplayFast.packedGroup 0 0x1ac02480032cba00040e680028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31967 : (runProg 6 (evenMask 217) (s31967,get4 s31967 0) p31967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h72 h78 h87 h88 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u90 := (R u26 Z1307 26)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R (R Z7732 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1067 u29 29),Z5044,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u72 Z2095 72),(R (R Z5531 u23 23) u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2821,Z6786,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z186 72),(R Z4184 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1398,(R Z5151 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2272 107),Z5697,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),(R (R Z7026 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z489,Z4576,Z489,Z489⟩,⟨Z1617,(R (R Z5232 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2483,(R Z5819 u102 102),Z2483,Z2483⟩,⟨(R Z3258 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z756,(R (R Z4938 u23 23) u87 87),Z756,Z756⟩,⟨Z1879,Z5360,Z1879,Z1879⟩,⟨Z2652,(R Z6285 u16 16),Z2652,Z2652⟩,⟨Z3617,Z7417,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1127,(R Z5064 u78 78),Z1127,Z1127⟩,⟨Z2198,(R (R (R Z5560 u23 23) u87 87) u102 102),Z2198,Z2198⟩,⟨(R (R Z2865 u24 24) u64 64),Z6875,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z267,Z4312,Z267,Z267⟩,⟨Z1422,(R (R Z5168 u78 78) u102 102),Z1422,Z1422⟩,⟨(R u45 Z2311 45),(R Z5763 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),(R Z7173 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4648 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5273,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z5852,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4969 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1956,(R Z5393 u102 102),Z1956,Z1956⟩,⟨Z2675,Z6510,Z2675,Z2675⟩,⟨Z3672,(R Z7459 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R (R Z7822 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1240 88),(R Z5085 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2223 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2950 26),(R Z6927 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4402 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1498 93),(R Z5189 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z5779,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7198,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4720,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1779 u102 102),Z5295,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2549 113),Z5972,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R (R Z7358 u16 16) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z934 u90 90),Z4998,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2021,(R (R Z5425 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z6588 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3712,(R (R Z7545 u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z156,(R Z4152 u78 78),Z156,Z156⟩,⟨(R u26 Z1315 26),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2240 107),Z5668,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,Z6988,Z2986,Z2986⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z4484 u102 102),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1560,Z5210,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5798,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3193,(R Z7254 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u109 Z659 109),(R Z4919 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1840,(R (R Z5328 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z999,Z5024,Z999,Z999⟩,⟨Z2057,Z5494,Z2057,Z2057⟩,⟨Z2782,(R (R Z6710 u64 64) u128 128),Z2782,Z2782⟩,⟨Z3762,(R (R Z7617 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),Z5049,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5545 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2836 u87 87),(R (R Z6805 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1408 u92 92),(R Z5155 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z5705,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3042 107),(R (R Z7035 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4588,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5249,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5830 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R (R Z7298 u16 16) u30 30),Z3263,Z3263⟩⟩,⟨⟨Z775,Z4948,Z775,Z775⟩,⟨Z1887,(R Z5374 u102 102),Z1887,Z1887⟩,⟨Z2660,(R Z6312 u92 92),Z2660,Z2660⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7785 u30 30),(R u1 Z37 1)⟩,⟨(R u88 Z1133 88),(R Z5068 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2202,(R (R (R Z5564 u23 23) u87 87) u102 102),Z2202,Z2202⟩,⟨(R u88 Z2873 88),(R Z6892 u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4376 u23 23) u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u26 Z1426 26),(R Z5174 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2315 109),(R Z5767 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3102 u92 92),(R (R Z7178 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z551 107),Z4680,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,Z5279,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z5856,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,(R Z7327 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4973 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1965,Z5408,Z1965,Z1965⟩,⟨Z2679,(R (R Z6534 u30 30) u92 92),Z2679,Z2679⟩,⟨Z3679,Z7475,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u102 102),(R (R Z7831 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5093 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2227 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,(R Z6936 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4407 u23 23) u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1503 93),(R (R Z5194 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2332 45),Z5783,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7217 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z613,(R Z4905 u78 78),Z613,Z613⟩,⟨Z1784,Z5301,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z5992 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R (R Z7364 u16 16) u30 30),Z3458,Z3458⟩⟩,⟨⟨Z971,Z5012,Z971,Z971⟩,⟨Z2041,(R (R Z5429 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2746,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2746,Z2746⟩,⟨Z3718,(R Z7578 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4160 u78 78) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1322 26),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2244 43),(R Z5672 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2995 u90 90),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u72 Z401 72),Z4502,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1579,Z5217,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5805,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3205 u128 128),(R Z7263 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4923 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1850,(R (R Z5334 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6198 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R Z7393 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z1009,(R Z5029 u102 102),Z1009,Z1009⟩,⟨Z2066,Z5502,Z2066,Z2066⟩,⟨Z2787,(R Z6732 u16 16),Z2787,Z2787⟩,⟨Z3773,(R (R Z7629 u64 64) u128 128),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7757 u92 92),(R u65 Z24 65)⟩,⟨Z1102,Z5053,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5549 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z6850 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z227 65),Z4250,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1414 26),(R Z5159 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2299 45),Z5754,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R Z7086 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5255,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z5835 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z7305 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z810,(R (R Z4952 u23 23) u87 87),Z810,Z810⟩,⟨(R u45 Z1892 45),Z5378,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,Z6332,Z2665,Z2665⟩,⟨Z3641,(R Z7449 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u88 Z1137 88),(R Z5072 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2206,(R (R Z5568 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u88 Z2885 88),(R (R Z6916 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z315,(R (R Z4388 u23 23) u87 87),Z315,Z315⟩,⟨Z1430,(R Z5180 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z5771,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R Z7184 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z558 107),Z4692,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z5862,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3390,(R (R Z7343 u16 16) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4977 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,Z5413,Z1996,Z1996⟩,⟨(R u49 Z2688 49),(R Z6548 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3684,(R (R Z7485 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R (R Z7839 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5099 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2232 107),(R (R Z5584 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2964 26),(R (R Z6945 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4413 u23 23) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u93 Z1514 93),(R Z5200 u102 102),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2336 45),Z5787,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),Z7244,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4911 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1807,Z5306,Z1807,Z1807⟩,⟨(R u113 Z2557 113),Z6034,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R Z985 u87 87),Z5016,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2047,Z5453,Z2047,Z2047⟩,⟨Z2754,(R (R Z6650 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3733,(R Z7595 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4168 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5132 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2248 43),Z5679,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R Z7005 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1601 93),(R (R Z5223 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,Z5809,Z2435,Z2435⟩,⟨Z3209,Z7279,Z3209,Z3209⟩⟩,⟨⟨(R Z696 u30 30),(R Z4929 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1859,(R (R Z5338 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2628,(R (R Z6230 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3564,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1025,(R Z5035 u102 102),Z1025,Z1025⟩,⟨Z2081,(R (R Z5522 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2795,(R Z6766 u16 16),Z2795,Z2795⟩,⟨Z3799,(R Z7695 u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z28 65)⟩,⟨(R u88 Z1123 88),(R Z5057 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2177,(R (R Z5555 u23 23) u87 87),Z2177,Z2177⟩,⟨Z2852,(R (R Z6868 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z239 65),Z4274,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1418,(R Z5164 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2307 45),Z5759,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3074 u64 64),(R Z7140 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4624 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5269 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),Z5843,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7310 u16 16) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u72 Z820 72),Z4961,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u109 Z1936 109),Z5385,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2671,(R (R Z6446 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3654,(R Z7455 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3910,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1141,(R Z5079 u78 78),Z1141,Z1141⟩,⟨(R u43 Z2213 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4397 u23 23) u87 87),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u93 Z1493 93),(R Z5185 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),Z7189,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4704,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1756,(R Z5289 u102 102),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z5870,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3436,(R Z7351 u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z930 u90 90),(R Z4994 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2015,(R (R Z5421 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2713 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3696,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z7848 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2236 107),(R Z5664 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,(R Z6961 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4420 u23 23) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1518 93),Z5205,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2356 109),(R Z5792 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3183 u30 30),(R Z7249 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4915 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1827 107),Z5310,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z6068 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,(R Z7381 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z991,Z5020,Z991,Z991⟩,⟨Z2051,Z5480,Z2051,Z2051⟩,⟨Z2771,(R (R Z6698 u64 64) u128 128),Z2771,Z2771⟩,⟨Z3758,(R Z7600 u30 30),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4177 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1383,(R Z5137 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2252 43),Z5692,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),Z7016,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z472,Z4563,Z472,Z472⟩,⟨Z1608,(R (R Z5228 u23 23) u87 87),Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),Z5813,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4933,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1864,(R Z5355 u102 102),Z1864,Z1864⟩,⟨Z2647,(R (R Z6256 u16 16) u92 92),Z2647,Z2647⟩,⟨Z3613,(R (R Z7410 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u88 Z1034 88),Z5040,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u72 Z2085 72),(R (R Z5527 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2815,(R Z6774 u16 16),Z2815,Z2815⟩,⟨Z3821,(R (R Z7711 u64 64) u128 128),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R (R Z7733 u30 30) u92 92),(R u1 Z4 1)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5045,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z2096 u102 102),(R (R Z5542 u23 23) u87 87),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2827,Z6790,Z2827,Z2827⟩⟩,⟨⟨Z187,(R Z4188 u78 78),Z187,Z187⟩,⟨Z1399,(R Z5152 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2273 107),Z5699,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3035 107),(R (R Z7030 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z500,Z4584,Z500,Z500⟩,⟨(R Z1623 u87 87),(R (R Z5233 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2484 u128 128),(R Z5825 u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3260 u128 128),(R Z7293 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,Z4940,Z772,Z772⟩,⟨Z1884,Z5361,Z1884,Z1884⟩,⟨Z2653,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2653,Z2653⟩,⟨Z3618,(R (R Z7422 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7782 u30 30),(R u65 Z34 65)⟩,⟨Z1128,(R (R Z5065 u78 78) u102 102),Z1128,Z1128⟩,⟨Z2199,(R (R (R Z5561 u23 23) u87 87) u102 102),Z2199,Z2199⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4316 u23 23) u87 87),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1423,(R (R Z5169 u78 78) u102 102),Z1423,Z1423⟩,⟨(R u45 Z2312 45),(R Z5764 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3099 u128 128),(R Z7174 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4673,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5274,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z5853,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R (R Z7322 u16 16) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4970 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,(R Z5395 u102 102),Z1959,Z1959⟩,⟨Z2676,Z6514,Z2676,Z2676⟩,⟨Z3674,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R (R Z7826 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5086 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u43 Z2224 43),(R (R Z5577 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2953 26),(R Z6928 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4404 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1499 93),(R Z5190 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5780,Z2329,Z2329⟩,⟨(R u109 Z3143 109),Z7200,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4726,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1780 u102 102),Z5297,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2550 113),Z5976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R (R Z7360 u16 16) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z936,Z4999,Z936,Z936⟩,⟨Z2022,(R (R Z5426 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z6592 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3713,Z7552,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R Z4156 u78 78),Z161,Z161⟩,⟨(R u26 Z1316 26),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2241 107),Z5669,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2989,(R (R Z6991 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z397 72),Z4492,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5213,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5801,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3202,(R Z7255 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4920 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1841,(R (R Z5330 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R Z7388 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z1003,Z5026,Z1003,Z1003⟩,⟨Z2060,Z5495,Z2060,Z2060⟩,⟨(R Z2783 u102 102),(R (R Z6712 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3763,Z7619,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7746 u92 92),(R u65 Z21 65)⟩,⟨(R Z1091 u87 87),Z5050,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5546 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),(R (R Z6817 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4230,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1409 u92 92),(R Z5156 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),Z5706,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3044 107),(R (R Z7036 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4592 u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5250 u102 102),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R Z5831 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,(R Z7300 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z776,Z4949,Z776,Z776⟩,⟨Z1888,Z5375,Z1888,Z1888⟩,⟨Z2662,(R Z6316 u30 30),Z2662,Z2662⟩,⟨Z3633,(R (R Z7443 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u88 Z1134 88),(R Z5069 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2203,(R (R (R Z5565 u23 23) u87 87) u102 102),Z2203,Z2203⟩,⟨(R u88 Z2876 88),(R Z6901 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4382 u23 23) u87 87),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u26 Z1427 26),(R Z5175 u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2316 109),Z5768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7179 u16 16) u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4688,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,Z5280,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z5857,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,(R Z7328 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4974 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1967,Z5409,Z1967,Z1967⟩,⟨Z2680,(R (R Z6536 u30 30) u92 92),Z2680,Z2680⟩,⟨Z3680,(R (R Z7478 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R (R Z7832 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u88 Z1245 88),(R (R Z5094 u78 78) u102 102),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2228 107),(R (R Z5581 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u26 Z2959 26),(R Z6937 u30 30),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4408 u23 23) u87 87),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1506 93),Z5196,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2333 45),Z5784,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7225,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4906 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1789 43),Z5302,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z5994 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R (R Z7365 u16 16) u30 30),Z3460,Z3460⟩⟩,⟨⟨Z982,(R Z5013 u102 102),Z982,Z982⟩,⟨Z2043,(R (R Z5430 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2748,(R (R Z6626 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3719,Z7584,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,(R Z4165 u78 78),Z165,Z165⟩,⟨(R u26 Z1323 26),(R Z5128 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2245 43),Z5675,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2996 u90 90),(R Z7002 u30 30),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨Z1582,Z5218,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5806,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3206 u128 128),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4925,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1853,(R (R Z5335 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6206,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5032 u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2071 u8 8),Z5503,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2789,(R (R Z6763 u64 64) u128 128),Z2789,Z2789⟩,⟨Z3774,(R (R Z7631 u64 64) u128 128),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z25 65)⟩,⟨Z1105,Z5054,Z1105,Z1105⟩,⟨Z2155,(R (R Z5550 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2841,(R Z6851 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4258 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1415 26),(R Z5161 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2300 45),Z5755,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3056,(R Z7098 u30 30),Z3056,Z3056⟩⟩,⟨⟨(R u43 Z516 43),Z4608,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u88 Z1653 88),Z5256,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2508 113),(R Z5836 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u72 Z811 72),Z4954,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1913,Z5379,Z1913,Z1913⟩,⟨Z2666,(R (R Z6346 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3651,(R Z7451 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z7791 u30 30),(R u1 Z42 1)⟩,⟨Z1138,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1138,Z1138⟩,⟨(R u43 Z2210 43),(R (R Z5569 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2887 u128 128),(R Z6917 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z318,(R (R (R Z4390 u23 23) u87 87) u102 102),Z318,Z318⟩,⟨Z1431,(R Z5181 u78 78),Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z5772,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3111 45),(R Z7185 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z559,Z4696,Z559,Z559⟩,⟨Z1753,Z5284,Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z5866,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R (R Z7344 u16 16) u30 30),Z3432,Z3432⟩⟩,⟨⟨Z883,(R (R Z4978 u23 23) u87 87),Z883,Z883⟩,⟨Z1999,Z5415,Z1999,Z1999⟩,⟨(R u49 Z2694 49),(R Z6550 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3686,(R (R Z7487 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4120,(R (R Z7841 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1254,(R Z5101 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R (R Z5585 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2965 26),(R Z6950 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4414 u23 23) u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1515 93),Z5202,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2337 45),Z5788,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7246,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z618,(R Z4912 u78 78),Z618,Z618⟩,⟨(R u107 Z1815 107),Z5307,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6058,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z986,Z5017,Z986,Z986⟩,⟨Z2048,Z5476,Z2048,Z2048⟩,⟨Z2757,(R (R Z6672 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3735,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4173 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5133 u78 78),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2249 43),(R Z5682 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),(R Z7006 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z455,(R Z4558 u102 102),Z455,Z455⟩,⟨(R u93 Z1602 93),(R (R Z5225 u23 23) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2456 u64 64),Z5810,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3210 u128 128),Z7280,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4930,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1861,(R (R Z5339 u23 23) u87 87),Z1861,Z1861⟩,⟨Z2633,(R (R Z6232 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3569,(R Z7402 u30 30),Z3569,Z3569⟩⟩,⟨⟨(R u88 Z1027 88),Z5036,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u72 Z2082 72),(R (R (R Z5524 u23 23) u87 87) u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2801,(R (R Z6769 u16 16) u92 92),Z2801,Z2801⟩,⟨Z3800,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2178,(R (R Z5557 u23 23) u87 87),Z2178,Z2178⟩,⟨(R Z2861 u64 64),Z6869,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z244,Z4280,Z244,Z244⟩,⟨Z1419,(R (R Z5165 u78 78) u102 102),Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z5760,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3075 u64 64),(R Z7141 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4628 u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1678,Z5270,Z1678,Z1678⟩,⟨(R u113 Z2512 113),Z5847,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,(R (R Z7311 u16 16) u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u72 Z821 72),Z4963,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1939 u102 102),Z5388,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2672,(R (R Z6448 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3656,(R Z7456 u30 30),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3918 u23 23) u87 87),(R (R Z7814 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1146,(R (R Z5080 u78 78) u102 102),Z1146,Z1146⟩,⟨(R u43 Z2214 43),(R (R Z5573 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R (R Z6923 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4398 u23 23) u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1494 93),(R Z5186 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z5776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),Z7191,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4708,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1771,(R Z5290 u102 102),Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z5871,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R Z931 u90 90),Z4995,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2017,(R (R Z5422 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z6574 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,(R Z7532 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7850 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u26 Z1309 26),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2237 107),Z5665,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R Z6962 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4474,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u93 Z1547 93),Z5206,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2358 109),(R Z5793 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7250 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4916 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1828 107),Z5312,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),Z6074,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z992,(R Z5021 u102 102),Z992,Z992⟩,⟨Z2052,(R Z5483 u102 102),Z2052,Z2052⟩,⟨Z2775,(R (R Z6700 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3759,(R Z7601 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4179 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1384,(R Z5148 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2269 107),Z5693,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),Z7018,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z475 26),Z4568,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1610 93),(R (R Z5229 u23 23) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5814,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z7288,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4934,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1866,Z5356,Z1866,Z1866⟩,⟨Z2648,(R (R Z6258 u16 16) u30 30),Z2648,Z2648⟩,⟨Z3614,Z7412,Z3614,Z3614⟩⟩,⟨⟨(R Z1039 u92 92),Z5041,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2092,(R (R Z5528 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2816,(R Z6775 u16 16),Z2816,Z2816⟩,⟨Z3825,Z7721,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R (R Z7737 u30 30) u92 92),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R (R Z6792 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z191,(R (R Z4198 u23 23) u87 87),Z191,Z191⟩,⟨Z1401,(R Z5153 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2274 107),Z5700,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3037 107),Z7032,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4585,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1625,(R (R Z5234 u23 23) u87 87),Z1625,Z1625⟩,⟨(R Z2485 u128 128),(R Z5828 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3261 u128 128),(R Z7294 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z773,Z4942,Z773,Z773⟩,⟨Z1885,Z5362,Z1885,Z1885⟩,⟨Z2654,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2654,Z2654⟩,⟨Z3619,(R Z7434 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7783 u30 30),Z35⟩,⟨Z1131,(R Z5066 u78 78),Z1131,Z1131⟩,⟨Z2200,(R (R (R Z5562 u23 23) u87 87) u102 102),Z2200,Z2200⟩,⟨Z2867,(R (R Z6880 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4373 u23 23) u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u26 Z1424 26),(R (R Z5170 u78 78) u102 102),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2313 109),(R Z5765 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7175 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4675,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5275,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z5854,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R (R Z7323 u16 16) u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4971 u23 23) u87 87) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z5406,Z1962,Z1962⟩,⟨Z2677,(R (R Z6530 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3675,(R (R Z7467 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,Z7827,(R u65 Z68 65)⟩,⟨(R u88 Z1242 88),(R Z5087 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2225 43),(R (R Z5578 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2956 26),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4405 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1500 93),(R Z5191 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2330 45),Z5781,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R (R Z7201 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨Z1781,Z5298,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z5986,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R Z959 u23 23),Z5000,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2032,(R (R Z5427 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2731,(R Z6594 u30 30),Z2731,Z2731⟩,⟨Z3715,Z7558,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4157 u78 78) u102 102),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1317 26),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨Z2993,(R (R Z6992 u30 30) u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4496,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1572,(R Z5214 u102 102),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5802,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3203,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4921,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,(R (R (R Z5332 u23 23) u87 87) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6178,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R Z7390 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z1004,Z5027,Z1004,Z1004⟩,⟨Z2061,Z5496,Z2061,Z2061⟩,⟨(R Z2784 u102 102),(R Z6715 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3764,(R (R Z7622 u64 64) u128 128),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z22 65)⟩,⟨Z1095,Z5051,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5547 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),Z4232,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1410 u92 92),(R (R Z5157 u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),Z5707,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3045 107),(R Z7054 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4596,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5252,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5833 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z7301 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u72 Z808 72),Z4950,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1889,Z5376,Z1889,Z1889⟩,⟨Z2663,Z6326,Z2663,Z2663⟩,⟨Z3635,(R (R Z7444 u30 30) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7787 u30 30),(R u1 Z39 1)⟩,⟨(R u88 Z1135 88),(R Z5070 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2204,(R (R Z5566 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u88 Z2879 88),Z6902,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4384 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1428 26),(R Z5176 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2317 109),Z5769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7181 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4689,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1743,Z5281,Z1743,Z1743⟩,⟨Z2522,Z5858,Z2522,Z2522⟩,⟨Z3385,(R Z7330 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4975 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1968,Z5410,Z1968,Z1968⟩,⟨Z2681,(R Z6542 u92 92),Z2681,Z2681⟩,⟨Z3682,Z7480,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,Z4104,Z7833,Z87⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5097 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2229 107),(R (R Z5582 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2961 26),Z6939,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4410 u23 23) u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1507 93),Z5198,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2334 45),Z5785,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R Z7238 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1792 43),Z5304,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z7366 u16 16) u30 30),Z3462,Z3462⟩⟩,⟨⟨(R Z983 u87 87),Z5014,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2044,Z5445,Z2044,Z2044⟩,⟨Z2749,(R (R Z6628 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3722,Z7586,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4166 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u26 Z1327 26),(R Z5129 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2246 43),Z5677,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2997 u90 90),(R Z7003 u30 30),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4508,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,Z5219,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5807,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3207 u128 128),Z7272,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4927,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1856,(R (R Z5336 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6214,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R Z7395 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u88 Z1021 88),(R Z5033 u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2072 u8 8),Z5505,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2790,(R Z6764 u16 16),Z2790,Z2790⟩,⟨Z3793,(R (R Z7632 u64 64) u128 128),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z26 65)⟩,⟨Z1114,Z5055,Z1114,Z1114⟩,⟨Z2175,(R (R (R Z5551 u23 23) u87 87) u102 102),Z2175,Z2175⟩,⟨Z2843,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4260 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1416 26),(R Z5162 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2301 45),Z5757,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,(R (R Z7106 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z519 43),Z4616,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u88 Z1659 88),Z5257,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2509 113),(R Z5837 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R Z7307 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u72 Z812 72),(R Z4958 u102 102),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u109 Z1930 109),Z5381,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,(R (R Z6348 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3652,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1139,(R Z5076 u78 78),Z1139,Z1139⟩,⟨(R u43 Z2211 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u49 Z2902 49),(R Z6918 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z4392 u23 23) u87 87) u102 102),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1432,(R Z5182 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2322 109),Z5773,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R Z7186 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z565,Z4701,Z565,Z565⟩,⟨Z1754,(R Z5285 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z5868,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,(R Z7348 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u26 Z894 26),Z4992,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2006,Z5417,Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R Z6552 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,(R (R Z7488 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R Z7845 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2234 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2966 26),(R (R Z6958 u64 64) u128 128),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4416 u23 23) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u93 Z1516 93),Z5203,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2338 45),(R Z5789 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4913 u78 78) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1818 107),Z5308,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6062 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R Z7377 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R Z988 u87 87),Z5018,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2049,Z5477,Z2049,Z2049⟩,⟨Z2762,(R (R Z6688 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3737,(R Z7598 u30 30),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z176,(R Z4175 u78 78),Z176,Z176⟩,⟨Z1360,(R Z5135 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2250 43),(R Z5685 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R Z7007 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z459,(R Z4560 u102 102),Z459,Z459⟩,⟨Z1604,(R (R Z5226 u23 23) u87 87),Z1604,Z1604⟩,⟨(R Z2457 u16 16),Z5811,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3211,Z7281,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨Z1862,Z5353,Z1862,Z1862⟩,⟨Z2645,(R Z6236 u16 16),Z2645,Z2645⟩,⟨Z3570,Z7405,Z3570,Z3570⟩⟩,⟨⟨(R u88 Z1028 88),Z5038,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2083,(R (R Z5525 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2804,(R (R Z6770 u16 16) u30 30),Z2804,Z2804⟩,⟨Z3817,(R Z7701 u30 30),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7776 u30 30),(R u65 Z30 65)⟩,⟨(R u88 Z1125 88),(R Z5061 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2179,(R (R Z5558 u23 23) u87 87),Z2179,Z2179⟩,⟨(R (R Z2862 u24 24) u64 64),Z6870,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z247,(R Z4284 u102 102),Z247,Z247⟩,⟨Z1420,(R (R Z5166 u78 78) u102 102),Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R Z5761 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3076,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u43 Z530 43),(R Z4632 u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5271,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z5848,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R Z7316 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z822,Z4965,Z822,Z822⟩,⟨Z1950,Z5389,Z1950,Z1950⟩,⟨Z2673,(R Z6498 u30 30),Z2673,Z2673⟩,⟨Z3661,(R Z7457 u30 30),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u78 78),(R (R Z7816 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1238 88),(R Z5081 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u43 Z2221 43),(R (R Z5574 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R Z6925 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4399 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1495 93),(R Z5187 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z5777,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),(R Z7192 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4712,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1772,(R Z5291 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z5872,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z932,Z4996,Z932,Z932⟩,⟨Z2018,(R (R (R Z5423 u23 23) u87 87) u102 102),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z6578 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R Z7533 u30 30),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4142 u78 78),(R (R Z7851 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u26 Z1310 26),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2238 107),Z5666,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2983,Z6965,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z394 72),Z4476,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u93 Z1549 93),Z5207,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2361 109),(R Z5795 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3189,(R Z7252 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u45 Z633 45),(R Z4917 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1833,(R (R Z5313 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6094,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,(R Z7383 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z993,Z5022,Z993,Z993⟩,⟨Z2054,(R Z5487 u102 102),Z2054,Z2054⟩,⟨Z2778,(R (R Z6708 u64 64) u128 128),Z2778,Z2778⟩,⟨Z3760,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4181 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1385,(R (R Z5149 u78 78) u102 102),Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z5695,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R (R Z7021 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u26 Z476 26),Z4570,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1611 93),(R (R Z5230 u23 23) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2479,Z5816,Z2479,Z2479⟩,⟨(R Z3236 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4935,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,Z5357,Z1875,Z1875⟩,⟨Z2650,(R Z6270 u16 16),Z2650,Z2650⟩,⟨Z3615,(R Z7413 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1064 u23 23) u29 29),Z5042,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u72 Z2093 72),(R (R Z5529 u23 23) u87 87),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2818,(R Z6777 u16 16),Z2818,Z2818⟩,⟨Z3826,Z7728,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R (R Z7739 u30 30) u92 92),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5048,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5544 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2835 u87 87),Z6803,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4200 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1407 u92 92),(R Z5154 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2275 107),Z5701,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3041 107),(R (R Z7033 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4587,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5248,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2486 u128 128),(R Z5829 u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3262 u128 128),(R (R Z7297 u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z774,Z4943,Z774,Z774⟩,⟨Z1886,Z5373,Z1886,Z1886⟩,⟨Z2659,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3620,Z7440,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7784 u30 30),(R u1 Z36 1)⟩,⟨(R u88 Z1132 88),(R Z5067 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2201,(R (R (R Z5563 u23 23) u87 87) u102 102),Z2201,Z2201⟩,⟨(R u88 Z2870 88),(R (R Z6883 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4375 u23 23) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1425 26),(R (R Z5171 u78 78) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2314 109),(R Z5766 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7177 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4676,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5276,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z5855,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3380,(R Z7325 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4972 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,Z5407,Z1964,Z1964⟩,⟨Z2678,(R (R Z6532 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3677,Z7474,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R (R Z7829 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2226 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,Z6935,Z2957,Z2957⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4406 u23 23) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u93 Z1501 93),(R Z5192 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7216,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4904 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1782 u102 102),Z5299,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2552 113),(R Z5990 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R Z7363 u16 16) u30 30),Z3456,Z3456⟩⟩,⟨⟨Z960,Z5001,Z960,Z960⟩,⟨Z2038,(R (R Z5428 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2734,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2734,Z2734⟩,⟨Z3716,(R (R Z7563 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4159 u78 78) u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u26 Z1321 26),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2243 43),Z5671,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2994 u90 90),(R Z6997 u92 92),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4500,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1578,Z5216,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5803,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3204,(R Z7261 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4922,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1849,(R (R Z5333 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z6194 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z1005,Z5028,Z1005,Z1005⟩,⟨Z2063,Z5498,Z2063,Z2063⟩,⟨(R Z2786 u102 102),Z6724,(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3767,(R (R Z7626 u64 64) u128 128),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z23 65)⟩,⟨Z1101,Z5052,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5548 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),(R Z6849 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),(R Z5158 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),(R Z5753 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3047,(R Z7073 u30 30),Z3047,Z3047⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4600,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5253,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5834 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R Z7303 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z809,Z4951,Z809,Z809⟩,⟨Z1890,Z5377,Z1890,Z1890⟩,⟨Z2664,Z6328,Z2664,Z2664⟩,⟨Z3639,(R Z7445 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7788 u30 30),(R u1 Z40 1)⟩,⟨(R u88 Z1136 88),(R Z5071 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2205,(R (R Z5567 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u88 Z2882 88),(R Z6908 u30 30),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z300,(R (R Z4386 u23 23) u87 87),Z300,Z300⟩,⟨(R u26 Z1429 26),(R Z5179 u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2319 109),Z5770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z7183 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z557 107),Z4691,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1744,Z5282,Z1744,Z1744⟩,⟨(R u49 Z2523 49),Z5859,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3388,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4976 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1969,Z5411,Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6546 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R (R Z7482 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4108,(R (R Z7836 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5098 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2230 107),(R (R Z5583 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2962 26),Z6940,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z4412 u23 23) u87 87),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u93 Z1513 93),Z5199,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2335 45),Z5786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3163,Z7242,Z3163,Z3163⟩⟩,⟨⟨(R Z616 u92 92),(R Z4909 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u43 Z1793 43),Z5305,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R (R Z7368 u16 16) u30 30),Z3463,Z3463⟩⟩,⟨⟨(R Z984 u87 87),Z5015,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2046,Z5449,Z2046,Z2046⟩,⟨Z2750,Z6638,Z2750,Z2750⟩,⟨Z3724,(R Z7593 u92 92),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4167 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5130 u78 78) u102 102),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u43 Z2247 43),Z5678,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2998 u90 90),(R Z7004 u30 30),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1599 93),Z5221,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5808,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3208 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4928,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1858,(R (R Z5337 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2626,Z6218,Z2626,Z2626⟩,⟨Z3525,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5034 u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2080,Z5507,Z2080,Z2080⟩,⟨Z2793,(R Z6765 u16 16),Z2793,Z2793⟩,⟨Z3794,(R Z7693 u92 92),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7764 u92 92),(R u65 Z27 65)⟩,⟨(R u88 Z1122 88),Z5056,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2176,(R (R Z5553 u23 23) u87 87),Z2176,Z2176⟩,⟨Z2846,Z6863,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z237 65),Z4266,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1417 26),(R Z5163 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2306 45),Z5758,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7136 u64 64) u92 92) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4620,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u88 Z1665 88),Z5268,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2510 113),Z5839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7309 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z813,Z4960,Z813,Z813⟩,⟨(R u109 Z1931 109),(R Z5382 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2669,(R Z6366 u30 30),Z2669,Z2669⟩,⟨Z3653,(R Z7454 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1140,(R Z5078 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R (R Z5571 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z6919 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4396 u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1433,(R Z5184 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z579,Z4703,Z579,Z579⟩,⟨Z1755,(R Z5288 u102 102),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z5869,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,(R Z7349 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z906,Z4993,Z906,Z906⟩,⟨Z2012,(R (R Z5419 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u113 Z2712 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3691,(R (R Z7500 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7847 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2235 107),Z5663,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,Z6960,Z2973,Z2973⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4418 u23 23) u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1517 93),Z5204,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2339 45),(R Z5791 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7248 u30 30) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4914 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1819 107),Z5309,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6066 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R Z7379 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z989,Z5019,Z989,Z989⟩,⟨Z2050,Z5478,Z2050,Z2050⟩,⟨Z2769,Z6694,Z2769,Z2769⟩,⟨Z3756,(R Z7599 u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4176 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1362,(R Z5136 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2251 43),(R Z5686 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u26 Z471 26),Z4561,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1605,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),Z5812,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4932,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1863,Z5354,Z1863,Z1863⟩,⟨Z2646,(R Z6252 u16 16),Z2646,Z2646⟩,⟨Z3572,Z7408,Z3572,Z3572⟩⟩,⟨⟨Z1031,Z5039,Z1031,Z1031⟩,⟨(R u72 Z2084 72),(R (R Z5526 u23 23) u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2810 u23 23),(R Z6773 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3818,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7777 u30 30),(R u65 Z31 65)⟩,⟨Z1126,(R Z5063 u78 78),Z1126,Z1126⟩,⟨Z2180,(R (R (R Z5559 u23 23) u87 87) u102 102),Z2180,Z2180⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z256,Z4292,Z256,Z256⟩,⟨Z1421,(R (R Z5167 u78 78) u102 102),Z1421,Z1421⟩,⟨(R u45 Z2310 45),(R Z5762 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4644 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5272,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),Z5850,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7318 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4967 u23 23) u87 87),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1955,(R Z5392 u102 102),Z1955,Z1955⟩,⟨Z2674,Z6506,Z2674,Z2674⟩,⟨Z3671,(R Z7458 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4068 u23 23) u87 87),Z7819,(R u65 Z65 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5084 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u43 Z2222 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2947,(R Z6926 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4400 u23 23) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1497 93),(R Z5188 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2327 109),Z5778,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),(R Z7193 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z589,Z4716,Z589,Z589⟩,⟨(R Z1778 u102 102),Z5292,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2532 49),Z5962,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R (R Z7357 u16 16) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z933 u90 90),Z4997,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2020,(R (R Z5424 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z6582 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4144 u78 78),(R (R Z7852 u64 64) u128 128),Z141⟩,⟨(R u26 Z1311 26),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2239 107),Z5667,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2984,(R (R Z6970 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4480,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1554 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5797,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3191,(R Z7253 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u109 Z657 109),(R Z4918 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z5324,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R Z7384 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z997,Z5023,Z997,Z997⟩,⟨Z2055,Z5488,Z2055,Z2055⟩,⟨(R Z2781 u102 102),(R (R Z6709 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3761,(R (R Z7611 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4183 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1397,(R Z5150 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z5696,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),Z7023,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u26 Z478 26),Z4572,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1614 93),(R (R Z5231 u23 23) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2482 u128 128),(R Z5818 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3237,(R (R Z7291 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4936,Z750,Z750⟩,⟨Z1877,Z5358,Z1877,Z1877⟩,⟨Z2651,(R Z6281 u16 16),Z2651,Z2651⟩,⟨Z3616,(R Z7414 u30 30),Z3616,Z3616⟩⟩,⟨⟨(R Z1065 u23 23),Z5043,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u72 Z2094 72),(R (R Z5530 u23 23) u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2819,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2819,Z2819⟩,⟨Z3827,(R (R Z7729 u64 64) u128 128),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31967 ok31967)
