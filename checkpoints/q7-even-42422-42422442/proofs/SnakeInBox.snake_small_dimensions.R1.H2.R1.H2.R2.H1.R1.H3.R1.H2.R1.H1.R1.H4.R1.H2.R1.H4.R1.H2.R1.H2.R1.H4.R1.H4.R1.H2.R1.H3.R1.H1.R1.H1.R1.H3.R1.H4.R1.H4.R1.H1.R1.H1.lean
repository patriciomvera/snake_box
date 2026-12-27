import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s36823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440943) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 138552290541646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1044923084010487822) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 134151828045866) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900799099506311300) (lf 3506545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2886000655) (lf 122607359000612) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573321) (lf 97866467393556) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788374734) (lf 8560172059089269456956) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059469) (lf 13423108168) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460757) (lf 765699906710355976) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 12617777212) (lf 8120967257) (lf 8120967257)) (lf 9298276040563618513108)) (node (node (lf 12416458889) (lf 1135030259721961500) (lf 12416458889) (lf 12416458889)) (node (lf 1630403) (lf 1044923083876270092) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 8781695104366632828964) (lf 123709622460577) (lf 123709622460577)) (lf 139104127525053))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 139654889193596) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027366541) (lf 11812323342) (lf 14027366541) (lf 14027366541)) (node (lf 16846266603) (lf 1044938479454978108) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 16107577488) (lf 116010826203192) (lf 16107577488) (lf 16107577488)) (node (lf 8855446076609906933904) (lf 96768030408740) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107185) (lf 134153170223166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844690577) (lf 17046986878) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512784544167936022) (lf 90169080578056) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007699) (lf 7674593222366639472676) (lf 1007699) (lf 1007699)) (lf 2039929)) (node (node (lf 1269899) (lf 11543085096) (lf 1269899) (lf 1269899)) (node (lf 15369543813) (lf 7010510422517748121612) (lf 15369543813) (lf 15369543813)) (node (lf 1892547) (lf 1098975077242667046) (lf 1892547) (lf 1892547)) (lf 1148555360443678942))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 116010289053710) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 765699907515662356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 1062977067220303976) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 855787288863948860) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 1062940782262845478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691)) (node (node (lf 46732801187861) (lf 109960827043856) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845873323) (lf 1044931879700856840) (lf 16845873323) (lf 16845873323)) (node (lf 1728667) (lf 855780697230000164) (lf 1728667) (lf 1728667)) (lf 1121531563521933496)) (node (node (lf 88521357615247) (lf 1135030259721961512) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120453641) (lf 936845488912203788) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 122607493185586) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 90169885884436) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 114361155321906) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394321764490) (lf 878296495940796446) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101716973740181) (lf 15973736558) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777815) (lf 129754184548460) (lf 1777815) (lf 1777815)) (lf 112434676557187076642734132)) (node (node (lf 1302679) (lf 138546786926620) (lf 1302679) (lf 1302679)) (node (lf 68723570745373) (lf 8781695088973470040072) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 8707691955289546227748) (lf 16980353237) (lf 16980353237)) (lf 17114816747)) (node (node (lf 352291) (lf 136351522422836) (lf 352291) (lf 352291)) (node (lf 119311039013061) (lf 104463000387596) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 97867943788586) (lf 16040911047) (lf 16040911047)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 11208507526) (lf 136353669906516) (lf 11208507526) (lf 11208507526)) (node (lf 1925323) (lf 90169483231246) (lf 1925323) (lf 1925323)) (node (lf 136904835899593) (lf 1062947380406353970) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 7449436175) (lf 950373881590972452) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573265) (lf 101165002326036) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 8781587031169715273788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773263) (lf 13825065027) (lf 97317584773263) (lf 97317584773263)) (node (lf 9002839869819446395028) (lf 846764700003172360) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885013) (lf 13154648132) (lf 16711885013) (lf 16711885013)) (lf 9298262528114529304756)) (node (node (lf 828750302433935496) (lf 10603528222) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 46734143692805) (lf 6125057699778824273932) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714698912) (lf 134151425392676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548160517701820))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 122607358771208) (lf 1400875) (lf 1400875)) (node (lf 15906611397) (lf 107761669537806) (lf 15906611397) (lf 15906611397)) (node (lf 16040943819) (lf 12617908284) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 127557510234216) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 1044925284241702948) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 8781695128555888640080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252833928) (lf 1144024269602144328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7010510420318724866056) (lf 8120639529) (lf 8120639529)) (node (lf 1007643) (lf 792727003911766052) (lf 1007643) (lf 1007643)) (lf 13872496543863466033208)) (node (node (lf 10478020865789331144716) (lf 13825065000) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6912811079) (lf 6789167508031340363788) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 101166210285606) (lf 1925283) (lf 1925283)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 116009215361044) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 1044923084413141012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 1071986465498316908) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794823) (lf 1335324) (lf 43432789794823) (lf 43432789794823)) (node (lf 33538930286613) (lf 14161510460) (lf 33538930286613) (lf 33538930286613)) (node (lf 729159) (lf 828755800662409258) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 14295408787) (lf 131951059927056) (lf 14295408787) (lf 14295408787)) (node (lf 12013887643) (lf 11812274184) (lf 12013887643) (lf 12013887643)) (node (lf 9224371956932425629850) (lf 1062946280089419812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121530463204868280)) (node (node (lf 105014032031887) (lf 113261241024556) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874249) (lf 1098975075497836556) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 801737502104109098) (lf 15906676933) (lf 15906676933)) (lf 3408145))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 116011228725310) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192783) (lf 792727002838024212) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 134152364916786) (lf 8523735143) (lf 8523735143))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 6051162634893771505672) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827015) (lf 855781796473192498) (lf 1827015) (lf 1827015)) (lf 139104664576213)) (node (node (lf 10805764245) (lf 13422362652) (lf 10805764245) (lf 10805764245)) (node (lf 139100905971885) (lf 134149546344456) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 7674692301558441803812) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 1400995) (lf 9150539922645040398388) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 127552744914956) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 8560136020396645777450) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 136354475212896) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027415749) (lf 792727002435371022) (lf 14027415749) (lf 14027415749)) (node (lf 1080992019110461640) (lf 936849889374634040) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 1360147563424301070) (lf 116010289250342) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 14027399313) (lf 107762072190996) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488510992464) (lf 127555966140476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97316510998665) (lf 15033720928) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825623079) (lf 10738532360) (lf 3825623079) (lf 3825623079)) (node (lf 1843417) (lf 1099005863165591656) (lf 1843417) (lf 1843417)) (lf 991351)) (node (node (lf 972878685320429704) (lf 109961766567966) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14295834821) (lf 6789140486433576091660) (lf 14295834821) (lf 14295834821)) (node (lf 106994141370981130044981282) (lf 801737501835673638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 122606285062156) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472298791108) (lf 8781695092272004923406) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9224444023324234301610) (lf 1044942877501489220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 130856045117550) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 11007164452) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 134154378182736) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1144046259834699888) (lf 12013723795) (lf 12013723795)) (node (lf 12819341491) (lf 792727002032717832) (lf 12819341491) (lf 12819341491)) (node (lf 2056413) (lf 7010528450110397169700) (lf 2056413) (lf 2056413)) (lf 136905775554793)) (node (node (lf 85837127663780156267462668) (lf 16643981352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512007) (lf 8560054939110678544396) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 8707718977986822127654) (lf 7315726437) (lf 7315726437)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 116010289102868) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 792723704303091732) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 16376004724) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365063) (lf 109964249595932) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 14161576004) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 1062942981286101034) (lf 974919) (lf 974919)) (lf 68727597867093)) (node (node (lf 14295670933) (lf 10603446300) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065187482) (lf 7231970428395444469768) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321693) (lf 6789203550022498926628) (lf 6510321693) (lf 6510321693)) (lf 8389615723)) (node (node (lf 8191210140627843072142) (lf 136350985551916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527523827993837576) (lf 6936804511016068513804) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 882802295396925482) (lf 15369543845) (lf 15369543845)) (lf 3227925))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 134154579869812) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 846773496901500948) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 104465953177656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1224988445433233416) (lf 11543085091) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916265447589) (lf 8707493781512778776584) (lf 103916265447589) (lf 103916265447589)) (node (lf 1630359) (lf 855785095008075832) (lf 1630359) (lf 1630359)) (lf 139104933028053)) (node (node (lf 12416458903) (lf 16107044892) (lf 12416458903) (lf 12416458903)) (node (lf 1040447) (lf 6051198665889813790732) (lf 1040447) (lf 1040447)) (node (lf 2089183) (lf 103365099356196) (lf 2089183) (lf 2089183)) (lf 14020088513050675216444)) (node (node (lf 88255274414894044227608610) (lf 131954818023496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035209) (lf 720657313769357326) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 107763548586026) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 138554572243056) (lf 31338833174537) (lf 31338833174537)) (node (lf 13624713357) (lf 936845489046421518) (lf 13624713357) (lf 13624713357)) (node (lf 7449976939) (lf 12349472824) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 11879678096) (lf 116010289283114) (lf 11879678096) (lf 11879678096)) (node (lf 132506252353737) (lf 130851816718356) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 134153036005436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 114910844559501) (lf 16644333688) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228276247) (lf 6936714436824497684488) (lf 4228276247) (lf 4228276247)) (node (lf 761931) (lf 16375873652) (lf 761931) (lf 761931)) (lf 16712130791)) (node (node (lf 10671579283) (lf 131951999451166) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 8560027917512914272268) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 936845490657034278) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1062972117002059788) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970471896088716) (lf 130851414065166) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930605) (lf 1062963873080770640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864371) (lf 14161428530) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 828753601639153702) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367650955440) (lf 130857722298476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190509587) (lf 86871082516496) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685041835) (lf 828759097586679816) (lf 12685041835) (lf 12685041835)) (node (lf 2056415) (lf 93469494558756) (lf 2056415) (lf 2056415)) (lf 136905641238713)) (node (node (lf 10551960982613777399830) (lf 1080977167783411752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 828759097855115276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 8707800042780114944038) (lf 7315693605) (lf 7315693605)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 122606553661476) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 7010501419716539875348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484269) (lf 101167015591986) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955783) (lf 131954482479132) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 15571083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 101166882226232) (lf 1777875) (lf 1777875)) (lf 68727329169461)) (node (node (lf 188435) (lf 113254932480028) (lf 188435) (lf 188435)) (node (lf 1548349) (lf 8560145008904202862600) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 9002812838871671652388) (lf 15101305045) (lf 15101305045)) (lf 16980599027)) (node (node (lf 123705863954577) (lf 113261777895476) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514274869385) (lf 8707709956493916209164) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1071953479746830378) (lf 16577798375) (lf 16577798375)) (lf 3440925))) (node (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486540) (lf 1826976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 6789203541226405904404) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452495) (lf 129754720993336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023080250834952) (lf 1144021519279570988) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025317) (lf 6124985639985762959368) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 882808891795603516) (lf 6510288981) (lf 6510288981)) (lf 136905641074869)) (node (node (lf 14563942549) (lf 1080977167783411740) (lf 14563942549) (lf 14563942549)) (node (lf 17047216286) (lf 96767761809420) (lf 17047216286) (lf 17047216286)) (node (lf 12986944728738600517712) (lf 8560226089090658467876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105067245757)) (node (node (lf 125906229502117) (lf 116562057658446) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 747685508603494414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 8707908131370195288106) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162411))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 139651802185806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7181295691) (lf 1062937482520002574) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 828760199782662194) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 7449436199) (lf 828752496960143396) (lf 7449436199) (lf 7449436199)) (node (lf 132505178595529) (lf 6936804515414115024916) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788341966) (lf 107764756545596) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992841) (lf 13423370312) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 96767761776648) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 936853186835775550) (lf 8120901705) (lf 8120901705)) (lf 9298276040563618513076)) (node (node (lf 14563942537) (lf 1135039055815114780) (lf 14563942537) (lf 14563942537)) (node (lf 1663171) (lf 1062937482385784844) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 127554355527716) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703836))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 950349690455752712) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611409) (lf 6936777490517815869454) (lf 15906611409) (lf 15906611409)) (node (lf 15906726091) (lf 1062952877964492860) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 131953275011216) (lf 116011094638652) (lf 131953275011216) (lf 131953275011216)) (node (lf 696403) (lf 801730904363253796) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 114362363281476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674566190327676371080) (lf 17047249022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 6272640657369000624136) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 8707610890496253411364) (lf 679963) (lf 679963)) (lf 66528306077753)) (node (node (lf 33537051025429) (lf 12080021544) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670170696942895236) (lf 91268860657676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 11812519974) (lf 1892515) (lf 1892515)) (lf 1148555360443547838))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 1004417075643023374) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 96767761874964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1071984266475061352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080514063) (lf 9664225296) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412517) (lf 950373883201585212) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 11141382182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332147)) (node (node (lf 10182836931262867980292) (lf 113259361976336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819259563) (lf 1062946278210371592) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 882802294994272292) (lf 2056395) (lf 2056395)) (lf 1121531563521802424)) (node (node (lf 88521357582479) (lf 1144046255204073512) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729796874309) (lf 1044931879969292300) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477)) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 122607895838776) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 792724803814735892) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 127555295051826) (lf 7584211023) (lf 7584211023))) (node (node (lf 927828394321764486) (lf 10940039198) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702591025331) (lf 16376291444) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728711) (lf 134152231059572) (lf 1728711) (lf 1728711)) (lf 139104933028083)) (node (node (lf 1237127) (lf 139646432772124) (lf 1237127) (lf 1237127)) (node (lf 12685058221) (lf 127552476479496) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 8781478931584518651940) (lf 2072797) (lf 2072797)) (lf 2089211)) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 107761535320076) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 8707691958588081111082) (lf 16040911015) (lf 16040911015)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 15436406946) (lf 138552693194836) (lf 15436406946) (lf 15436406946)) (node (lf 1663115) (lf 792724803412082702) (lf 1663115) (lf 1663115)) (node (lf 136905372803273) (lf 1098976177425383474) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 4228177935) (lf 1062972118612672548) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595473) (lf 9002857866071852417044) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946257) (lf 114361826410556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817679) (lf 13826023502) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857884217955877012) (lf 936836692550746120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777877) (lf 1044949473497514064) (lf 1777877) (lf 1777877)) (lf 9298276040562678857908)) (node (node (lf 972865490509791368) (lf 1144001175226744862) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953940559313576148996) (lf 6272631652368769122316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976446263456) (lf 792727004045983782) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 9335178535360133824700))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 14161084424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14832672909) (lf 8781587005880947834894) (lf 14832672909) (lf 14832672909)) (node (lf 16040943787) (lf 1062953977476120638) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 3539325) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16308936883) (lf 127558315540584) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 1062939682751217700) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 127557308317776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 8707610875103090622472) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 6567806592340562624548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 113643491687329514818043960)) (node (node (lf 10478164980977407000588) (lf 14227767336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528711) (lf 6936741460621285212172) (lf 4899528711) (lf 4899528711)) (node (lf 1990851) (lf 7674692302657953431590) (lf 1990851) (lf 1990851)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 122606285127700) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131405666967751) (lf 10738630676) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 1099008063262589036) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301854223) (lf 548892) (lf 5301854223) (lf 5301854223)) (node (lf 64325524332597) (lf 14966816828) (lf 64325524332597) (lf 64325524332597)) (node (lf 974937) (lf 846770199171924010) (lf 974937) (lf 974937)) (lf 9224480056519836713138)) (node (node (lf 117110136283283) (lf 136349106503696) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845791403) (lf 8560090965708674318344) (lf 16845791403) (lf 16845791403)) (node (lf 1810525) (lf 1071953479344177188) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 8191075032088930599054) (lf 116559775957036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 11812306956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 828759099868381226) (lf 15906676901) (lf 15906676901)) (lf 3457297))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304007577741) (lf 127558315409512) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412305) (lf 93468420816916) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 8560136028093227171896) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 327715) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 6272523563778688778248) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 1044932980823097394) (lf 2023647) (lf 2023647)) (lf 139104664576181)) (node (node (lf 10134659209) (lf 13825064988) (lf 10134659209) (lf 10134659209)) (node (lf 138551150149804) (lf 792711609138135052) (lf 138551150149804) (lf 138551150149804)) (node (lf 778271) (lf 8560136017098110894116) (lf 778271) (lf 778271)) (lf 68727329366077)) (node (node (lf 1466531) (lf 113263120072776) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 129751768203276) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8707709972986590625834) (lf 1908841) (lf 1908841)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 138553498501216) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513099) (lf 93468018163726) (lf 15906513099) (lf 15906513099)) (node (lf 1117020816129425608) (lf 1044936280431722552) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 1360147564766478350) (lf 122607359016998) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 16175079633) (lf 114359142055956) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171752) (lf 8781713131959281877052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114908697043081) (lf 15033983072) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228325415) (lf 6272631650169745866760) (lf 4228325415) (lf 4228325415)) (node (lf 16711885001) (lf 15570567272) (lf 16711885001) (lf 16711885001)) (lf 1040503)) (node (node (lf 972878685320413320) (lf 113260301500446) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15369576645) (lf 6936714439023520940044) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 828759099599945766) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 1004392886252634124) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990906280788394124) (lf 127552879132686) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941613) (lf 1062957276011003972) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3441023) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286643) (lf 134154580000884) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 765703206855852070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 129757942218856) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 1144052856904466556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341483) (lf 6936741458422261956616) (lf 12819341483) (lf 12819341483)) (node (lf 1810587) (lf 7674611236765148987428) (lf 1810587) (lf 1810587)) (lf 136905775554745)) (node (node (lf 10478164998020038557708) (lf 16912449576) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15503843527) (lf 8707628891700623392780) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 104464745218086) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 14161182740) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 6567779561946705330196) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177901) (lf 6936804531906789441586) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431687) (lf 116559171977244) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661720085) (lf 14161674320) (lf 33538661720085) (lf 33538661720085)) (node (lf 581655) (lf 1098971778305130538) (lf 581655) (lf 581655)) (lf 68727597867061)) (node (node (lf 117110136283269) (lf 927828389891653660) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004373065121946) (lf 7674692286165279014920) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369941) (lf 6936777502612443775012) (lf 8389369941) (lf 8389369941)) (lf 8523833459)) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877768) (lf 8707691942095406694412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 936845490925469738) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 134155385176180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843385361) (lf 1044931880506163220) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 8560226100085774745656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389073414974177288) (lf 11544059948) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 76974940848136) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023575) (lf 1044936279357980728) (lf 2023575) (lf 2023575)) (lf 139104933028021)) (node (node (lf 12416376969) (lf 16643981340) (lf 12416376969) (lf 12416376969)) (node (lf 8523341855) (lf 81373255860236) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 8560145024297365651492) (lf 1826975) (lf 1826975)) (lf 14020088513050138345532)) (node (node (lf 88255274378863047984037892) (lf 136352864600136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 6936642382528994508814) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 8707800044979138199594) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 139654083887216) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463885) (lf 1044931880103510030) (lf 15906463885) (lf 15906463885)) (node (lf 7315742795) (lf 855787295105073212) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107577516) (lf 1062972119015325738) (lf 16107577516) (lf 16107577516)) (node (lf 123709085524113) (lf 134150351650836) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792527921232) (lf 8781587032269226901566) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 97317584773257) (lf 16644595832) (lf 97317584773257) (lf 97317584773257)) (node (lf 11437512784544570687526) (lf 7010501413119470108680) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007709) (lf 6272640672762163413028) (lf 1007709) (lf 1007709)) (lf 17114783987)) (node (node (lf 10671579275) (lf 136350046027806) (lf 10671579275) (lf 10671579275)) (node (lf 125907571875973) (lf 8707601870102859120652) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 1044931881714122790) (lf 1876131) (lf 1876131)) (lf 140204578889967))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 14161117196) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298741900) (lf 134149948997646) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13429734148749317144620) (lf 1071971072335528016) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611021453) (lf 1597475) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834789) (lf 14966734898) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 846768000148668454) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085497268139327664) (lf 134156257230956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46732801122323) (lf 9664004112) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685041819) (lf 846773496096194568) (lf 12685041819) (lf 12685041819)) (node (lf 1826971) (lf 801737501701455908) (lf 1826971) (lf 1826971)) (lf 136905641107641)) (node (node (lf 10551960982613777399822) (lf 1144027563506122792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 846773496364630028) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8781587019075087368230) (lf 7852564549) (lf 7852564549)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 122606687879206) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 7674584206371291693076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 9002857882564526833714) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 711647915559436422) (lf 138551552344092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 15839420524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827033) (lf 103365905481788) (lf 1827033) (lf 1827033)) (lf 112434676557187077582389300)) (node (node (lf 253975) (lf 116553870016540) (lf 253975) (lf 253975)) (node (lf 33538661785629) (lf 104462731952136) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843421) (lf 97867541135396) (lf 1843421) (lf 1843421)) (lf 16980599019)) (node (node (lf 15100813457) (lf 116560312827956) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035271) (lf 8781496932788888633356) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1098975077511102506) (lf 15638257863) (lf 15638257863)) (lf 3473693))) (node (node (node (lf 110510650499205) (lf 3441009) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 950350791846445092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 6936777493816350752788) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017742) (lf 134152767569976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 81372987424776) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 1044938478381236284) (lf 5973385289) (lf 5973385289)) (lf 139104664461525)) (node (node (lf 12416360585) (lf 1144027563506122780) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 801728703997820940) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 8707800041680603316260) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139105067180221)) (node (node (lf 125905692565637) (lf 123159127523406) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 96767761825806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 127554758180906) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244331))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 10738581518) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803301) (lf 846774598292176946) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (node (lf 4228210703) (lf 950363985986175012) (lf 4228210703) (lf 4228210703)) (node (lf 114912858284177) (lf 7674674278363839266836) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144045712696983758) (lf 8560226102284798001212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015049) (lf 13825064995) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 801728703729385480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 1071961175657136190) (lf 15101272277) (lf 15101272277)) (lf 9298276040563618382004)) (node (node (lf 14564139169) (lf 1144046255204073500) (lf 14564139169) (lf 14564139169)) (node (lf 1613893) (lf 1098966279404814348) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 129753378816036) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054703804))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 950350789967396872) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771213) (lf 101164599672846) (lf 14832771213) (lf 14832771213)) (node (lf 15906726059) (lf 1071960077219250236) (lf 15906726059) (lf 15906726059))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 116011631509572) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 828752502127525924) (lf 942163) (lf 942163)) (node (lf 132507192074417) (lf 130855037943876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638247921714299016) (lf 954873085252239432) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3825639465) (lf 792724803009429512) (lf 3825639465) (lf 3825639465)) (node (lf 1007691) (lf 8781397866791225835556) (lf 1007691) (lf 1007691)) (lf 13872496543863466164312)) (node (node (lf 33537050976269) (lf 954862082686615592) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 792727002301153292) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8560090982201348735014) (lf 1990891) (lf 1990891)) (lf 1148555359906676926))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 14161133582) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 801728704534691860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 1099005864239333480) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789811215) (lf 13087408144) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 1004417078730031164) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 96768433061930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515)) (node (node (lf 10182981059645083369476) (lf 116557896908816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819194011) (lf 1071953477465128968) (lf 12819194011) (lf 12819194011)) (node (lf 1663131) (lf 936845490522816548) (lf 1663131) (lf 1663131)) (lf 9187586568371679461560)) (node (node (lf 105014166282383) (lf 98967589650476) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 1062946278478807052) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 116011094507580) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 8560036929110215540756) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 129754318340146) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995749) (lf 16376389748) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023635) (lf 1441952) (lf 2023635) (lf 2023635)) (lf 136905641320661)) (node (node (lf 10671546515) (lf 11543085084) (lf 10671546515) (lf 10671546515)) (node (lf 16980091061) (lf 129751499767816) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 9002839860469435924516) (lf 794719) (lf 794719)) (lf 2056435)) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 8707800028486463782924) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 101166478721066) (lf 16577781927) (lf 16577781927)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 139652204838996) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 8560036925811680657422) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 11946819634) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 7449600039) (lf 14161313828) (lf 7449600039) (lf 7449600039)) (node (lf 15101206729) (lf 103364025614356) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 8707908141265799938108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559503) (lf 14228414548) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424645268) (lf 1044923083607834632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 13959954512) (lf 15101272265) (lf 15101272265)) (lf 2023543)) (node (node (lf 972878685320429716) (lf 94568603549726) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 97926681115941660810297348) (lf 792723703766220812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 8560054953404329705510) (lf 876645) (lf 876645)) (lf 1139544861982818492))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 14966390792) (lf 11611234443) (lf 11611234443)) (node (lf 15906414733) (lf 9002947934765865107470) (lf 15906414733) (lf 15906414733)) (node (lf 16846250155) (lf 12752126014) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 129756533489772) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 1071946882005975076) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 129756331606096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 1144030866671910996) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 8781397851398063046664) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 6789167521225479897124) (lf 1810643) (lf 1810643)) (lf 13872496543862660726840)) (node (node (lf 10478164998020038606868) (lf 15033172008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893181639) (lf 7010528436916257636364) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 103365233573926) (lf 1990819) (lf 1990819)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 950349691261059092) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 6125057704176870785044) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 15839133804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87420906365067) (lf 1597468) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 14161526846) (lf 31339638464533) (lf 31339638464533)) (node (lf 729111) (lf 882798996190953514) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (node (lf 855787295240175770) (lf 8781478916191355863048) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1098975077108449316) (lf 6510321749) (lf 6510321749)) (lf 8523849851)) (node (node (lf 8191210140627843104918) (lf 123156845821996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 8707664920497642422284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 846773498377895978) (lf 16443547845) (lf 16443547845)) (lf 3490065))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 129756533358700) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 801737500627714068) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 9002857885863061717048) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898505) (lf 1335336) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 792710509358055432) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826967) (lf 11946688562) (lf 1826967) (lf 1826967)) (lf 134706483601589)) (node (node (lf 12416376981) (lf 14227767324) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 8707709969688055742500) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 130851279847436) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454243881) (lf 103365502009386) (lf 62129454243881) (lf 62129454243881)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 139653010145376) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415693) (lf 828759097989333006) (lf 14027415693) (lf 14027415693)) (node (lf 1117024664621465800) (lf 1062950678941237304) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567259275278) (lf 950373881725190182) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 15101206673) (lf 127553281785876) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 129754989428796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97317584773261) (lf 16107462768) (lf 97317584773261) (lf 97317584773261)) (node (lf 4228325399) (lf 792723703497785352) (lf 4228325399) (lf 4228325399)) (node (lf 1777865) (lf 15839002732) (lf 1777865) (lf 1777865)) (lf 16712130803)) (node (node (lf 1269787) (lf 116558836432926) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 7010501415318493364236) (lf 13490495621) (lf 13490495621)) (node (lf 1925349) (lf 846773498109460518) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1004396184787566604) (lf 1417261) (lf 1417261)) (node (lf 1062963874826322060) (lf 8781713106670514438158) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727060930667) (lf 13154779204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579237) (lf 1728688) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 96768164626470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 130857453863016) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 9663905808) (lf 1220629) (lf 1220629)) (node (lf 12819341467) (lf 8560054936911655288840) (lf 12819341467) (lf 12819341467)) (node (lf 1827027) (lf 8560054952304818077732) (lf 1827027) (lf 1827027)) (lf 136905775456441)) (node (node (lf 1302559) (lf 17046683688) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 93467883945996) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059301) (lf 14966489108) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 6789140490831622602772) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 7674674294856513683506) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299813) (lf 14966980688) (lf 64325524299813) (lf 64325524299813)) (node (lf 974871) (lf 11409817642) (lf 974871) (lf 974871)) (lf 66528305913909)) (node (node (lf 954862087049461892) (lf 327708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126003272882405530) (lf 8560136001704948105224) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 7674647265562168016932) (lf 6241820701) (lf 6241820701)) (lf 8523833451)) (node (node (lf 10805829777) (lf 139649520484396) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527527676485861384) (lf 101164465455116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1044931881982558250) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 9731907719) (lf 3285391) (lf 9731907719) (lf 9731907719)) (node (lf 8707709976289488486564) (lf 1310803) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 1062946279015677972) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735759) (lf 114361557975096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023080250851340) (lf 11543273516) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859493557) (lf 792711608869699592) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002143725928598) (lf 1098979474886524984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641205973)) (node (node (lf 10805747849) (lf 16912449564) (lf 10805747849) (lf 10805747849)) (node (lf 8523341855) (lf 738678309214519308) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 8707718976887310499876) (lf 1843297) (lf 1843297)) (lf 14020088509751603462204)) (node (node (lf 88255274414894044026257412) (lf 138551887888456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443769540) (lf 81373390077966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 8781587021274110623786) (lf 62129453998121) (lf 62129453998121)) (lf 3326245)))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 138555109113976) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832771269) (lf 1062946278613024782) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 882808892869345340) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 14161362986) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178546321) (lf 747687708834709540) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 114361960628286) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817673) (lf 16912769148) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544570687510) (lf 8707601867903835865096) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761883) (lf 792724804888477732) (lf 761883) (lf 761883)) (lf 17114783975)) (node (node (lf 1302683) (lf 138549069316126) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 90169349013516) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 1062946280223637542) (lf 1925351) (lf 1925351)) (lf 140204578824383))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 14966423564) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 738678309751390228) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 1098992670099800144) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988677) (lf 107212047613968) (lf 11610988677) (lf 11610988677)) (node (lf 33538661834773) (lf 1044936275599712312) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 855775199403425830) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 134156391448686) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 94567664025616) (lf 29139004465157) (lf 29139004465157)) (node (lf 16845873331) (lf 882802293115224072) (lf 16845873331) (lf 16845873331)) (node (lf 1728715) (lf 828759099465728036) (lf 1728715) (lf 1728715)) (lf 136904835801273)) (node (node (lf 10551960982613777367054) (lf 1117009263874179112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453701) (lf 855780695619387404) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 14161412256) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125265038) (lf 8707601874500905631764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 103366038880306) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 139651063988252) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 15839518828) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777863) (lf 114361021759568) (lf 1777863) (lf 1777863)) (lf 112434528969722038816768052)) (node (node (lf 188423) (lf 123151745089564) (lf 188423) (lf 188423)) (node (lf 68723570810925) (lf 8560226073697495678984) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 6936804524210208047140) (lf 16980386013) (lf 16980386013)) (lf 2072827)) (node (node (lf 123156108132496) (lf 123157382692916) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 11812552746) (lf 15638257831) (lf 15638257831)) (lf 3490077))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1004396186398179364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 7674647256766074994708) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374758) (lf 104466221613116) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520417992845) (lf 13087703092) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 738678308946083848) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901717) (lf 1062952876890751036) (lf 8120901717) (lf 8120901717)) (lf 139104664461493)) (node (node (lf 14563844233) (lf 1080980466318344220) (lf 14563844233) (lf 14563844233)) (node (lf 565315) (lf 828750301762093068) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 114360215797796) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664527037)) (node (node (lf 810742502000967812) (lf 131955220676686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8560262142083443769480) (lf 801728704132038670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 129753781469226) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457325))))) (node (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 335911) (lf 131955623329876) (lf 335911) (lf 335911)) (node (lf 1695947) (lf 6936714440123032567822) (lf 1695947) (lf 1695947)) (node (lf 132506789388489) (lf 1044932981896839218) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 7449600043) (lf 1004407181514620964) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353743) (lf 9002839851673342902292) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 8707800054874742849596) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 13825761358) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 828750301493657608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368585) (lf 12751994942) (lf 14564368585) (lf 14564368585)) (lf 9150688575524852891828)) (node (node (lf 14564139145) (lf 1144052852273938460) (lf 14564139145) (lf 14564139145)) (node (lf 55531042054213) (lf 10738565132) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 130852890460196) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054572732))) (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 116010289004552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906513037) (lf 103363622961166) (lf 15906513037) (lf 15906513037)) (node (lf 16846282987) (lf 1098981674983522364) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920812058490978322) (lf 116012436815952) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1745107) (lf 846766900637040676) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 134153572876356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850312) (lf 1135017070347386952) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 6567788562548890320904) (lf 8120639541) (lf 8120639541)) (node (lf 614427) (lf 91270471270436) (lf 614427) (lf 614427)) (lf 13872496543863466164280)) (node (node (lf 51131384569869) (lf 13422362664) (lf 51131384569869) (lf 51131384569869)) (node (lf 5302198343) (lf 6567806579146423091212) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 8781478932684030279718) (lf 1925315) (lf 1925315)) (lf 1148553160883421374))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 14966439950) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 828750302298963988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 15570698344) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301739535) (lf 286748) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 1044938474622967868) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002017000365523092) (lf 801734202898137130) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880243)) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (node (lf 16845889707) (lf 1098975075229401096) (lf 16845889707) (lf 16845889707)) (node (lf 2056347) (lf 1044931881579905060) (lf 2056347) (lf 2056347)) (lf 1121531562716496056)) (node (node (lf 87421577519247) (lf 109962706092076) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 1071953477733564428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413)) (lf 3375377))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 122608164274236) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523123217) (lf 91269397528596) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 130853829984306) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 900809546275553310) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 720652915320127496) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728663) (lf 828760198708920370) (lf 1728663) (lf 1728663)) (lf 136905641320629)) (node (node (lf 10671546503) (lf 12080021532) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 130851011411976) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 101166076067876) (lf 778319) (lf 778319)) (lf 2056427)) (node (node (lf 1368227) (lf 7822320306140008218676) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 114358605185036) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 7674692304856976687146) (lf 15503777959) (lf 15503777959)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 131956428636256) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893197963) (lf 91268994875406) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465828) (lf 846777896827060280) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 7449403407) (lf 14966620196) (lf 7449403407) (lf 7449403407)) (node (lf 16174948553) (lf 104463537258516) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 8781695117560772362300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 14228676692) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228325427) (lf 1098966279136378888) (lf 4228325427) (lf 4228325427)) (node (lf 16711950553) (lf 1062977066146562152) (lf 16711950553) (lf 16711950553)) (lf 8523817079)) (node (node (lf 972878684649324680) (lf 98966650126366) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953940565910645915652) (lf 6567779557548658819084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942183) (lf 93469628776486) (lf 942183) (lf 942183)) (lf 2089087))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 950337596096102412) (lf 15772000427) (lf 15772000427)) (node (lf 15906611341) (lf 8707908115977032499214) (lf 15906611341) (lf 15906611341)) (node (lf 15772246187) (lf 936856486444400708) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3383707) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1089970077883973778) (lf 129757338796140) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1744981) (lf 1098968479770247204) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 130855843250256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 12013707411) (lf 12013707411)) (node (lf 16644513972) (lf 91268592222216) (lf 16644513972) (lf 16644513972)) (node (lf 1810635) (lf 6936741473815424745508) (lf 1810635) (lf 1810635)) (lf 13872496542763149099064)) (node (node (lf 10478164998020038606860) (lf 16107044904) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 7674611223571009454092) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 8560145025396877279270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1004392886789505044) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 6272631656766815633428) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517101) (lf 15973351534) (lf 16980517101) (lf 16980517101))) (node (node (lf 113809185431691) (lf 109962102112284) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 14966833214) (lf 64325255864357) (lf 64325255864357)) (node (lf 778263) (lf 1044928582776586282) (lf 778263) (lf 778263)) (lf 68727329415253)) (node (node (lf 14295408773) (lf 139647641436176) (lf 14295408773) (lf 14295408773)) (node (lf 1126004373065187498) (lf 101164197019656) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389402717) (lf 11812503588) (lf 8389402717) (lf 8389402717)) (lf 8389615731)) (node (node (lf 8191210140627843104910) (lf 131952938975276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754491495030974873608) (lf 97865930522636) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 855780697632653354) (lf 16443547813) (lf 16443547813)) (lf 3522833))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884133) (lf 129757338665068) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 828759098391986196) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 103366441533496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361882121) (lf 548904) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 6936606350433440595976) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 846777895753318456) (lf 2023623) (lf 2023623)) (lf 139104933028069)) (node (node (lf 10805764233) (lf 15033171996) (lf 10805764233) (lf 10805764233)) (node (lf 516127) (lf 720657313635139596) (lf 516127) (lf 516127)) (node (lf 1827023) (lf 9002857874867945439268) (lf 1827023) (lf 1827023)) (lf 14020088513050675347516)) (node (node (lf 29140078370853) (lf 123158724870216) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 134149814779916) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500755017) (lf 8707718980185845383210) (lf 66527500755017) (lf 66527500755017)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 136355548954736) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463941) (lf 846773496498847758) (lf 15906463941) (lf 15906463941)) (node (lf 1117024664621449416) (lf 1098979475960266808) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833297) (lf 14161330214) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 129752305074196) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662171728) (lf 130854501072956) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114909770817677) (lf 16107724912) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228276263) (lf 6789140484234552836104) (lf 4228276263) (lf 4228276263)) (node (lf 2040025) (lf 15973220462) (lf 2040025) (lf 2040025)) (lf 17114800375)) (node (node (lf 2080612379) (lf 123155906297886) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 7674584201973245181964) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 855780697364217894) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 116010289037324) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472298791052) (lf 129751902421006) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930661) (lf 1044949474571255888) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 1826992) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 801732003874881574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 134155988795496) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29139004465171) (lf 1008885487810871312) (lf 29139004465171) (lf 29139004465171)) (node (lf 16845889725) (lf 93467615510536) (lf 16845889725) (lf 16845889725)) (node (lf 1827019) (lf 8707628904894762926116) (lf 1827019) (lf 1827019)) (lf 136905641238745)) (node (node (lf 10551960965571011592206) (lf 1135017065582231592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 801737500090843148) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 8560226090190170095654) (lf 7315693637) (lf 7315693637)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 116009483894820) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 6936714443421567451156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 9002839868166017318962) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299797) (lf 15570985064) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038938879508502) (lf 97868347342898) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329300565)) (node (node (lf 1237015) (lf 109955994943516) (lf 1237015) (lf 1237015)) (node (lf 1126004372394033306) (lf 103363220307976) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389369885) (lf 8707664933691781955620) (lf 8389369885) (lf 8389369885)) (lf 17114833147)) (node (node (lf 15100813471) (lf 109963242962996) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147973) (lf 7674692288364302270476) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1062946280492073002) (lf 16040927463) (lf 16040927463)) (lf 3391773))) (node (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 8707655931444491223180) (lf 1728672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 11812372500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203773485263) (lf 127555697705016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023080250851336) (lf 13087637548) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973625493) (lf 720657313366704136) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 12349341752) (lf 1777753) (lf 1777753)) (lf 136905641205941)) (node (node (lf 12416458901) (lf 17046683676) (lf 12416458901) (lf 12416458901)) (node (lf 17114325151) (lf 765699906978791436) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 104464611000356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105067245805)) (node (node (lf 99517413499013) (lf 139651399532616) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 738678309348737038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 114360618450986) (lf 66527500509225) (lf 66527500509225)) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 139654620758136) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513093) (lf 1071953477867782158) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 936852088397889596) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 131953275011216) (lf 14966669354) (lf 131953275011216) (lf 131953275011216)) (node (lf 132506252353681) (lf 765702107344224292) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 127556100358206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559497) (lf 16913031292) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512784544570589206) (lf 8781388844198808289288) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 680011) (lf 7010510435711887654948) (lf 680011) (lf 680011)) (lf 1144050661371822310)) (node (node (lf 1269907) (lf 139648580960286) (lf 1269907) (lf 1269907)) (node (lf 14295801989) (lf 792724803277864972) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 1071953479478394918) (lf 1990887) (lf 1990887)) (lf 140204310388927))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 950340894765252622) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 747685509006147604) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 13960085584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774698310208405636) (lf 9663963152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524299827) (lf 14966784056) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406084) (lf 1044926383753330726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 111830139851395719213236274)) (node (node (lf 46731190509573) (lf 98965710602256) (lf 46731190509573) (lf 46731190509573)) (node (lf 12684976283) (lf 936845488643768328) (lf 12684976283) (lf 12684976283)) (node (lf 2056403) (lf 846773497975242788) (lf 2056403) (lf 2056403)) (lf 1121531563521933528)) (node (node (lf 86441664369572064459407374) (lf 1117015860944044072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 40136939708425) (lf 882802293383659532) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 8781695105466144456742) (lf 15906709733) (lf 15906709733)) (lf 3195149))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 116010423418930) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 9002749779680795328532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 104465550524466) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927820697673220230) (lf 107212987236382) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 15973638254) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023641) (lf 127555161292904) (lf 2023641) (lf 2023641)) (lf 112434676543674628493180980)) (node (node (lf 1237139) (lf 136347495235612) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 114358336749576) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810645) (lf 7674674287159932289060) (lf 1810645) (lf 1810645)) (lf 17114816755)) (node (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 8707718963693170966540) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 8707664936990316838954) (lf 16577847527) (lf 16577847527)) (lf 3522845))) (node (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 4228210727) (lf 116010289233956) (lf 4228210727) (lf 4228210727)) (node (lf 14027448465) (lf 9002812830075578630164) (lf 14027448465) (lf 14027448465)) (node (lf 1080995317913796814) (lf 7674728343549600366652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015053) (lf 1144021519816441908) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 747685508200841224) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 1098981673909780540) (lf 6510288969) (lf 6510288969)) (lf 139104664330421)) (node (node (lf 14564139157) (lf 1135023662652096540) (lf 14564139157) (lf 14564139157)) (node (lf 1614019) (lf 846764700271607820) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 8707908128071660404772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139104664395965)) (node (node (lf 1026919682631049378) (lf 136353267253326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8560262142083443753096) (lf 936836692953399310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 130853293113386) (lf 136905372803303) (lf 136905372803303)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p36823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b63278497086d41ae3ab87a2a0d31bfc2b08786a0cf065c832c56b20c940a62b58373205141962a8857b10a222bc3f0906386de3b12830c40708ad417e28085510af53f3e2b68fcea0bb1e4c7f6857aa0b7127c2c450598ae63e6a82bc16120ab15cc1bb8ecca0a7054426150518a06413e2f8872c9fbf15a41ba8fde8aef13fc2378576a09b12ac2a4504b8bba1842824cec30045411e245845ca08b1d347f150438c0a40fc2d750418ad21c4c818503f8c7e1d6c3c1503d8b8a07fa814c74d20523b1281dc4ff08e215e281cc561098540de33086989ef3129c7bc47eb90321faa677ccef19fe0b3c65350358ab612542c2503380fe1842818c3710f2540be16a8d5aa05b2254408502b8e321c542d75029869e3f8a813c75d0f0d409633a84569feb3fd43f05023889e19fa810c7610ebe16ba80fc4ab0ebe1b2a80ec5710ec60ddc3d4501b81aa116280cc4a70abe130a80bc4a7098540561c884bea02711fc2038432a02316fc32d500f813a06ba806c4a7097d402e42d8858a013118c71f50078802157c2a44fd98ae207547ec50058aba1e1a7dbc6051f6d3d7e2eb85bf1ebd400e2b580c30379400624985829fff1b9c37b85ae9ffb1c5c2b886e30dde1d5c7fe4fbd89463ef27fec7a11ff719b433885ae9ff315947638851115e1f847624ff78a2e06327e1c5691f853fd645788509f8715ec42888af0fc222b47e14fe18ada3f827f9c19b1fe303340e54815903220527f7c5130c161d1a7e2cfc510793fb64288feb915e22b27f4c74d1d8e214445788ad1fc53f9e3ae8fe58ac6193c3c44fcb82823f2a7f1c5690e260dcc3c94fe18a1215642c34fdf8cc21e527eec7131f8d3f6e2b68fbe9fb30ddc7cd4fd7875a0ff27eacee50ee13f4e45288a29fa3229c41f84b69f9f156c2c34fcd9dca3b1a41fc895107d3f2e2aa8fc9894613e425b8eed1d8d3f1e2b4874d1f3e1e4c4518fc5914a22c27e1c1b909aa1e4a7e0c83d114a1f8a7dfc50f1f513ef625b883f112a1f640d64fbb8bae1e827dcc7710af63b9677288a29f6f1c5c2b885ff0b5e1d8433687a09f6b129c37a86290b5d3ece29487709f631b343b84faf8dc61bbc2d747e990b61fa27d6cee703593eae45287d69f5315742c34fa789e61d0a7d2c7291f47216442d88989f4315c438b87a29f3f1d343b84f9d8fc222bc3ea4f9b82c23b3278ac56d1e293e66284874283e700dc0f94f978abe0e4426045e7811a3c622f2c5e70bca13d27cac62b0cf9083e0f385e7041d3d760f3820b065e1c647ae4f93811a02fa7c8c4f107ed3e3e2df860e9f1b17043074f8b8b860f5c3094f8981fe02fa7c3c5e30cf93e1635585bf0bba183a7c1c5cd0e053e0630f827a9eff17747a04f7d80ba13d22c0c4dd09be16027bdc5d70cf93de62ac84c29eef024c119438f86fa0e3a7bac1eb05c61b141574823909e208a7b9c41b085e15227b8c3af07f93dbe3be836a9edb10ac2a44f6b8762008a7b4c0e705413d9e04380ac871b0df4258838c9ecb141c27a4f638b8218427b0c049097a05527afc69d0c21083e032820e9ebb179c27a47418e82137c3a44865911a21927adc61f0cb53d660d0819f00451efe44f87be9eaf169433e4f3580be3cd27aac19f06a13d4e2e5865a9ea322344374f4f86fa16ec258838e9e9b079402382fd04093d2e21484170a91202644e88088f1b150c21b47858f0a14c43c64f498bae18427a3c5d70c1d3d16410888990ea22223d6c12b10421eb43e981449e870794021826d03f93d0602f820c90e7115427a47b18f6221ca79fc0871e2e08aa79ec1e5009617441014f3b8702018422a85e10771188e31086230a913ce630f867c9e6f1b14381443b83ca3cdc10085930b2a10ea79bc00700123cd6106859d04653cce31282329e631fe43de4f2f86fe012c2e883a28ff322743fc443b841a00441194435887614bc21a4f2d881610da795c51507f93ca60568f2790e21f0e42787c29e4b1f04791c88d103d3c860f2804b0ba2080278fc86f1e3b22343f74f1b8b7200cc0fa4f198c5608ca78bc63b0ff222744354f158ab214142c24f138f8e3c4645787e09e1f170c3064f0d8b921e0a071c4d70fca225442440e181c200440714f0b9d761a2475e4f0981321522783c6c50b821c02782c0950a9116062b685810f42150c22b4f03912e20a643f88288c2f005c00385cd0745185630b85930c293c062b6850f0b0d3bfe2b6847b080e116277ec08d04a202fa1ebc3e707ae13d277dc62b0cfd18b631682329df318a433d4ef786aa3bd63b387650b5d3bce76981d307ff066c0114211875e0ec410843f987fe13741fc46298c52189c2a44ef18a2a063a777c51503213bb64298eeb914a20f2774c555096a06ac41f88950fb13b9e3eb8ee5914a214a3d9c7b310693b7e286856d09023b7c2978582899f135426787929dc715bc1d6840708f21162770c3ad08b93b7e1d6856d0902116276ec7630f493b6e2b6848d0ab6160a76cc40708611a0e5928b3904362d02340c6830b3a1a0276bc51703213b563c9834f8fd2216c45b41938c5e15220c4c19309c206221a6c34f0a8e0d32769c1650332074a768c5c10c193b3e32286550b5d3b360ce81cc9d971a343458e8c9d930cbc0c64ec78aca13e42a6857a9d8b056c0dc4ec38116023c2a44ec1825e0aba75fc1df03e5) (ReplayFast.packedGroup 6 0x3efa81ec1e52079448637987428eb704d480b47598eb61d642d7511f88fe10c288ec895104d43b687687408fbf20643ef511b82c2075403f818aa0e71574839511985ea0c040c651178e5a223c88ac8af0ad222b43c951138ada3ea2888cfa30e59443e23a84ff00da17d41e980f70d320e941d380c10cba13d44e4853d08bd44364e7893d08ea15d44e384a109fe01b42fa83d301ee1a641d280c10cba117a7e1cfc3099a132c76a510b8de644261968740a0b715b40ec905aa03715cc1d68485203532d61038cb4901f142c40751078172008a25ac4a3096941c68388892a20b01b407c510389ea176c30850df80da2d22868c5110aba40062b6900090231f9444a8811216143162f98e469fe317d47234fbf874e0f4a14ad0df0aba15b44d08511052a3efc864858303b6271424982a30ada3efc0ed893d0a223b6c4e3806d169205d47f88c770282272a14ad0df13a20a5428189c710f7144476d42959342437c4e890c50a2215742b68295032e15ac3ae910313aa3ea42c181db08c20ca43888493139e434419783650f0e1e2436686330e56223c44988af112a1f8443d8ec50d2a0db432e8edca1a30a8c8688e12a207268414a90df13a2065c38790c50652439c3f088af111e1cb2880c13521ff14247f850fd8e8e176c27a4fbd82823ef2875d0eb0e7d43de38b8742a1d71a741988784a1bf0a544e690df032e1d7428b90eb115e1f8487b50fb80d201fc07b893ca1f305040d650eb8aa21f544288ec71396129c37890eaa1ef15ac8738ec513aa0db47d050f588de11a44e390f39dc62722878c2c5057e06b23d7c005109e1eba407c6ff101d3c660f48f18a0eb129c2b09074a1df06842058548a1db1a743c250eb8ac21e1c261835921d304d40d650e78ad60dcc76250e5844a2c8286fd0df1399438e38883290e5943861978188a1bf274414a90d98aa2065c2b590d921bb214486dc8af0fc2418e2b59062a1b314042bd5025875a409286bc3f7218313c40c54295852a43044c650d59f561f22420c85b1081434e72390d19db61852867c8190f9d43365b08b1f042e2cb2865c8af105943263ae83650de61e1a863c039017d42fe2b4870f217d3cce0f48f32a18b15742f985f7139e41cc4e350c386e242c2860c55d211315b40eb9088a17f198434c87971fd621da14ac2951319290639f901f1f6d0a565208294a17b14a428d81ac9fe3129c7f850bb899a132c18f50b9894613f40a086d50aaa12da80ac4a7202942de2538f96a16b17dc281806d074e119c1e94a99808a02fa520ca4106ca27144d0875d06ee3e844e8832b065e0ddc0ce857302c23e6c0ea81d311e6268414c8207216e364a43ec87f10f929064ea89cd14822a627d3c4e11f4d2a660ce857302c23e6c0e981d51531362e2b18ab18c9e1e0a550c7190bfe1cfa54cc8f3216e42ea520c365033a0ccc4d0820711e615cc0b08aa113a2145c85a8299217207146d1820b0bca178c5208ab105122a62605cd8b18160a246cf50b38ac61e0a550c1611342081c4e2832513aa1c4c47985730e420cbc85982991542364c7d2820b1396142c2f250b382c22684103832511e615cc0ea81cb01a208246d44295852a42cc4c644bf872e12fa859c75d06ee06741a8835303d615c40ce837702c2074c04982330c563b72829c5630a910a5614a89d4a0730cb4379878521661d0a7f8c6f12071203e253856120a50c6e0b0857303aa072c0c8818d019a0c6a14ac80f131a274414a8323033a23cc4d08325040e271428b86f31fe20a646d1820b0e3217743a246839b36089434150b38c9218fc8154ff182c215cc0ea8ff121650a564e682950eba06741a9857311e605847cd81d303aa024c79a90bb86e2268414c8a27840e365a14ac9a1033a15cc47985690eba0db4389820702c2158c85a893d053242e40e28a27139219ac23580c70529289e7718407138e15240368aa10302289a85cc573039632d485bc05f041142d60b089a1040e15cc47981d5039603441048cc2906b158c3c44295906a0a52859c8f311ee0c8c1928191031a271418dc14721010a5618d831f054a134c1aa8447045220dc14a88079032201a41ac5691026204442d8895106a22cc22285250f31203e4ea880f134142c6103831ea15f0a4c770c8b5100721fc401480f939a26340ce85510a0215a43ae857b10a222bc4078ee106a20a943878329040e0dc418d4ee190b2216c44c8851115e22b4407819d0ae623cc387856906da1e5c32e866b0cc20ca410389c9139e1cb418d85f7054a271c1aa84831dc20eb40498457081a08ca856c4a720a54256394909511453b562b48ed4a157420c39450a98e9a4292853c1530296008a852c35f0da63ee2851c5610f1542862038548a13f151421c509d8292008a84dc3dd09e9426637485ae9f4b140476386d51f4941762b2854f0e9a417284bc1410aaa1b547de5095914a2242849c7dd10b622a276aced503714246285818ca0d715c4835508f89461b4425b508d8ada4222845c44f01c142262888586a10f142c80c508580fe3bba841ceeb1121420603c807500453f1e3878fc69f731594280854f1f7141fe457880ea0fb3fac447507b915e211426b50798e361c742d750778a523f8a83ac50b098541c644a9070a0e715b424c850d0b0541c642a857aa0df22d4419c87f1065)) (q (ReplayFast.packedGroup 6 0x263449e8197036e031406090f283471a440a089c5065a04d44e789cd09f2274c2ab85650af6217440c87cf10a622944518851115e22b44ea874d0e92068c416877083470cb409a81a5034640a44c681d5108a11d449e4749831a05848a64691939e273427c89d30aae15942bd885910b6220442988a5107a1f5c42888af115a1f8425184b70d9a1b644e2882d065a1c5c3a285eb0d22263482b81d5203a24f432e84750d311a463b185710aca155c0cb815b1d8a06b40db836d0ed603043d490f50d2103ce4e6829513a6130c4e580f30629186e7a8881e81e7186c0a089c5065a04d430584f90aae1594289857b10ba20643e78853114a228c41e84a311e623dc3a38741228613cc27584ef0e1a1b344ea8fe9031e4174259874d131a01a403f807d00ee0db41c28771127a3bcc1fa81a501821184079461b8c1613e42ab85650a2615ec42988a5107a128c25b86cd0db227141968748862b130c28b89cb062a271c27d84c3052a274c800861b03ae26340cb8827138a21ae36c9144904f26844e381db127a01b415181d7131a15b4196902913aa1c5c3a38743156a2d242e0816f2205186e4e58fcf062914ae251855706be3f4218ac29513a6130c4e389cd062a273c2ab84fb2282217440c87cf10aa2254413885910b6220442888af115a1f844d0852b105a15c438b861b110644fa348c65d0d2120b64e989cd0aca27543a69031224d14ae14a89d30986271c4e68315139e155c27d914110a62294451885d10321f3c42a8895104e216442d8881107a1f5c42888af105a1f8423789a10aca128c25b84b302820e144e2852b0ae21c5c3b1861b10d61dc43ba85290a4a18cc0d7809d086a220c4c681dd02b606e423f836d13921ea41d3865d0881220e0b081d5221e24f2435c4c3065a04d40d281a3108a418c4c6484d8b8a184230dd057227d14ae4e98557138e13ec4e689cf2282214c452883d094612dc0a089c5065a04d4451885d10321f3c42a8895104e216442d888110a222bc426846f0aca27543a68771034a068c29584010c364534422c16103aa063c49e87ef80d203e230dc9c7139e11bc0c48a791a1a2e1c089910c862b0a544e984c3138e273427d8557062a275438b9136862b27344d082950986271c27d89d30aae15942bd885d10321f3c42a8895104e214c45288a3107a214445788ad11062134422868711e223d43a687ef062a1b3430d914d064615942b98161033a075449e847100da41842f5874501ee1c34060879306da074a30dc74d0aca3fa4389898d0f2615cc7cd43158e9a13ec25185570ee212dc259876d03460e1c295861b0c7621ac44e885f0e261e4c18783150d7e135c1d485908fdf0a544e9874d139a130c4e384fb0aae15942bd8855112a209c42888af115a1fbc36686d9138a0cb48a4914d0aca271c4d0857303aa24f4238806d20c217ac3a290318e1a40c2830c4fb07a60e9426883a70f22272432e847d20c14526196874d0aca298c7f48713131a1e4c7cdc36d1f351fbe14a89d30e9a27344d084c309f6155c2b2857b10ba20643e78853114a228c41e8851115e213434384a311e223cc3b884b709661db41af81a3034a04d409f8387138a14ac30d863b10de22343f781f52292453c49e84712209453e0ea914d9fd226328a4c32d19ea2df40c48ca50dee00e41004fd18ee205047e84f5d959226847ae9147840e36b28a1c717065a1d0c3a386e71f6d44de2b885650ec61e843d1867506ee27244c684630196065c0ad85791fea06da893c6cd0db21d0c19689c493a317cc87144f7819a034401144c393a20a544e985571342130c27b85110a2a27344e385f72285130e8a391270986076c15191491396129c2ac91371f2e40541c88175091a452e1fc83f70b82176c30751379342273c4e885f3226d452689384c303ae26340cb89d11342451c4e785f32291130e4e889a1228e273c2f99127098615c48a58f15206a0a8c66f848d0c29452e2619057131a065c4e889a1228e273c2f989cb229313f487190db111d451e89390018ab640028a2c55706be3ef2893d1271399450e89491418aca15ea893c9a1052a27441949126a27f263489ec19720c5449e4e985010aae15942bd885910b6226489389cb0e221ca436686d3138a44ee0a89018a273127403f818b226b13c41fe51278a0215942ab86d10af6216442d889921a70ca4838c7110e51130e4e889d50e1e0a544e985690aae268426184f70a22142c28a89cd1396271c36885f720e21c92261c9d5224e27342619127139a15b414a89d313a227542ab89a1139e17cc89a89cb0ab2161c0ed82a321a544de30a8e46a26b1c3c3a68569094613f43688725111e224445788a5115a20f4451879109661db432f83850c662724899c407225b156c23d8430898727444d08329052a274c2b6912d139615642618503138e12642c281d72265130e2ac84a70e1e0a544e9874d0ad242544e2815109861b34394888f115e22b43c9836d225e44ce4c69131832e40a2897c56d03ae3e6a84ac70f0e9a155c1af86d3212a1dc2896c70f0e9a15a42ab84a309fa1b44394888f112222bc452884d107a228c25b84b30ee21db40d183850c6614ac200855b092610c2895c8910e4944a642c885b1132438a893c9d513a21404387829513a644961b8905c8d2b18cc34a512388c6) (q (ReplayFast.packedGroup 6 0x150c21c51ab8eba1e0a8d4c377234f1d8c3d151a58f461e841b6865d037a11148d1c8330fcd46863ac8548a33f1d742a4519d8e9a1e428cdc4d50e51466601f80390869465e218804507452a662188089153146562ae8582a32710c421a840b2323010405f518f881216ba8c6d0b90daa42aa8c5c5250f2146267888feb20ef41dc8735187881a19bc22b51858e9a460e3878790a3030d2c2a447ab89460ff41fc83a5070a1eac77584b2a2ff167c380517d81263c62452c7e5106222928bdc70f0f2545e63358796a2ef0e1421a475b8d9a1d6a8bac3ad08b145ce55087590f0d45c62058432a2df1c3c82e516d874e110a8b5c4090a9145a63f481bca2cf143c2c1516589ba160a8b1c19d03a545862a686d11d8e3bb4259515f8ef615228aec5512282065c8adc8511e2206da8acc64f0d75455e25a91559dd6214c8a051538a9a1b5487a5151888e41bc3ca514f896a3bac8a6c8530af145263d98880a28b04b40e55127a24e1ea28a1c165004544fe387913b8e9a1e4a89cc19d039544de85e8770a24f1974223511b8bd61d12887d0830965443620384568e17198c22347058e16165c38251038a1e162a87dc527088543d62bc8eed096d43ce0b28132a187178c10650618c5219fa82fc7570f49411e3d78848a0871fa445b903b8cc21e5a81ac50d0b05405680a8724a06315642828582a04b141c85b501f80961744102501589a20f2a7f9c855054d3f463ab87a09f93207c3d04fbd8a4a1dca7ddc6610f213dde7bb80a89f6b101c22c4fa98cc20dc43cb4f9b8c6610da7cbc55b0b053dfe3a68fde9eef00143e04f5d875a0fd22c3c5590b0d3cfe02b805b80b6116279ac03b007e130278dc05b09e93bce1ce900c91e7182c4794ee98e261e42479c39107f122be3728fb4914b159c47947e18a161f8244fc5b71e7d227628b9142912b15547de47ad85721eb2449c5731de522362518ee8910f145489c48858e26430a43fc54d1f9120b616b882c90eb120c812486d8ade411a2b2c565207507ce2de81f290d3159482f486183d23cd242dc5b7071d20660ef8f1a8aff075c4a841bb8ad606ea153c5650afd078e0f182a684570784115438b86fa0e2a0f8c1df03e107d60ef81f48887159c22144b7894612da259c4a3096515f62b2857c8f2715a43c941bf8ad606fa0dbc56b036d06f62b581bc8f2b15a43ca47918ad21e423ccc5690f3111262b38448888f159c22344418ace1102222c5670889203640c880c908f216c42347cd90b61f323eec85b0fb920ae42d882a800b223400247d1911a1f423dbc88d0f6d207644f881c90bf227c43647fd90fe1ff23e5c87f0f951fde43f87f68d7f225435f44d7912a135a427c8951125212e452884a8fff22bc3ff4817902e21a2412c81710491ee642787b88fa721d43e94591913a164235fc8870d7d212e44286be8b23217c2c8484990c2164226bc84909ad211e42584d68f57211c26b40058f5600122bbc5650aed3d460ad81b98ad606e22bcc5650af13d3e17181318d8a04c41574f418a0e157c80a4edd82c207323cbc5690f2d12fe2b084be904f15c44134edb8ada40d2769c51522353b362b88fa89d8b00d47a74ec183d23dda559c1e71e81179e0f485e68423079c10849d58bc63bea316c1e90c59274e2b88edc840b0794102420383ca080a1d1c37f07451b2e25586ca826712b409941ff83ca07fa100c1e5040107f60f281fc8b1315b42c445878ada161a2c2c56d0b09160e2b68582841b079c106420b83ce082a104c1e70411131e25384c68983129c26044c5894e131222cc56f08b1162e2b6858a87730e041dc423383d208ca22dc56f08b5115e2b7845688bb15bc22e445f8ade117a3d4c5710f511e862b887a08f4b15c43d242af83d60aba4e7c1eb1d8107462b981d0839715cc0e549cd8ae63b320e6c5730399073e2b981ce8f4715c43d147a78ae21e9a0d1c50d0345272e3ab8fa093931c6c80f49c783ce3dfa21dc24d087527162b98ed2931b057c0c5493d8e861d045508715208523de289860b0e89074e2b981d291eb0ebc27a48f3836e149c22148f1875a12141fe48ad880e10da451c60b0e7d220e3eb802290b312441fb483d8b821c042cf860e897f129c37d84be904f1c747dd481f8df61ba47fd44c38c7e41e2079c9a1052a130c079881f107a209a422c56f075a13d2413c509094e209c4e286f902a21d0c3a084c509e60fac7784827904e274a41ec29513a6130c19689c506be0dac40f80f30a12129c68081771f2d20b616882d91ab9207e4e3881f098603cc284882d138a1be489d482d852a274c4d0882785620d7c1b583251cdd207e40f8171052a274c261832d138a0d7c1b580f30a12209c4c68197205227542b88f5c904f06044d081d5127a01b45ab481f852a274c261832d138a0d7c1b58d008fc306340c8814921011f5e2b98ff28f9f0f7c27a43158802027421b40f389860c5407985131db51d262588ab28d230e142bdc633086914ae36c852a834715b42ad848d0b0903ce18a89cd0aca0a544e984c3139613e42ab85130af6214445787e101e61a4409a8141138a0cb43a481a3139e217440c87cf0fae26340ee819700fe3bc40ab836f03711f5e2b8813511e623dc0b081d5031e24f403e807708ea43ec06083771de51d262618513031a06240ab816100fe) (ReplayFast.packedGroup 6 0x2e6e5cd823d048634da5cdcbb3046e2e6a995c2411d0d4ca607f811908b14c9e34e8f8ea60f172c9838200a64b172c10050f589f243d2991d0cf10b9355e1948d56a64311ec2c1531f97ba08e46f6531d8b9e07fa98ac6d526294c6e5bb823716e934be1238d2ea633010c0fe53179d864642786c5610df63c348064ee79dce06ba8a6cfab22994c5685c81411086203416d53138586326a943c2b519614446943872ca1b7081c6d44ddf843a34726abc5010be644448a04d2b8aa22f360cb8ba7a3d6436c3ea4b8f974e2e3c11d823917992e3e6ab8241171d2e9e6ef8d2b048e2e9a704cdc91c1208ec69d531180320552987cec31f9202fa986d30d261e35641688c52a61f0b3c1668c7ea61b395c63c82d91aa12ede9868bb6a12f13f484b530d847234ea985c5cb03fd4c260208154a60f003400790788367178c55941a9835214740d953058bb21c7a981c50122814c062b086490df61e0a97fc4450a3215e297ec0d901ae008a97dc6cd1e814be602384c6a5ef011c02584c0a5eb165433f52f3841a1c742f187a8a5e30db432e89d2a4fb056c388850106e649f4977d24b228113de3c484f70f0d45662479158a5db0d840d752eb8a9e15e2974c1eb03d20d32973c7e710661f942b580c5074e135c28f8442a5cb149422052e38d8a4b862e38702a5bf14c42998352a46b0dcc91a9214a5bb1fa490a52db875a113c1fe52d98bca083296bc3b508b13f26020804509810ffe0b283fe89ef1d5c2618fc887ff13dc0e7c16503a2073c0b383fea51b010c94652d58112037a40bc8170fe94b4e0cb92d1a1ba3b1a91bc15b032e0dcc91b81b8a59f150c21852cd833a073a965cf1122794b2627084f107f54b1e1da80d308b14b162d2870682cb06640b281cca5871b6443f51558a9a4552960c85522814afe15f831ca57b48641c552bb893a04a2879c19921e54ae686e9140a56f158c95752b58bfa01c43dc8866a56706642a44f7580163dd28c6c4fd23194ac606180f4a55f19643c4514382ce450a952c55b25494ab629481b0a557056c1d3836f249d4836906872ca1571b4485552a98a1a126c2c552a78ca21e12952c4950b1142ae85584b2a49f032c6edd24f037d2f265e482391bb54a8e78e87c0a5434a849518dcd04862e92951c23704722eea950cd3f171a08f4694529f846e08ec711529d808e4a6e2e78204a533146c8a052978e264a563cb8fed0af14a4e1f683db09e94a462ed85d909e94a3e2a684b6a4af170492b527b846e3772817d27b251e40bc72e528f857e0b0c6b8527b9b1249ec74c5115a22a15e2946c5cb04e20812945cadd0ed62b92944c729250f3e8c2bc52858d8e273a941c00904654a062438588a4ff097c799527d8a3a146c76a527b857639a293cc22f0b5d205640a88b8a36713f43688553236549de1e38d08a4eb0eb424183fca4e711d42be52718aa249be28091fea4db1e8c3d2871b09863fec37e8784a4d7193c76c52698cea4432918c15b2461445688a8850a4cf1d5c7f24eed9dda42e2932c5630c9e10c2931cf11242949863688728a4bf144c30583f4a4bb48543f488b706e61c4c81d4fc183723f0425b525b808602fa92cc093004521860498860a4af16fc3c252558e9a14aa2c8c5911035494e24883f89ea718947a952518a1e4002927d1a3088d49360468232a4974624428524988fa116a923c3830a9149168058ec6a48701b407b5241870a10ca801c375200548fe0638446a47b15342bc523b8cea115a91ccf1110a2159291bcff51d8d48d61a78796a24b1c4c89252338bae4082820c74d208148c61b79002a45f40843d0462f8c5e0264119522d902640b43f49077916641da915c043040948a63878728a44f171c912c61f0b5d488e4248823071548863b18350a37b03148de84449f771d347dd521f818a06da90dd21b040148761b78e70a437001c1065219904a1fd290bc6790cee16ba908c7a10f4619741b69211088d48560cb90e6a373197c3a68feb23721e54060836d03a1484e0cb81b89f9f14447e751f18966420c39243d3909e447426b872d07a6055c19191f0a42320dc3f581baa41f1c94906c8471131482e0ad90450e26135c45951c1a38206da904c5c11da2481e2cf8702a40b056c0db52038a22400244dc7eb113548068f591ff9dce45028fec899201645028fdc6c30e0547e60b18080a3ef022405f51f5909e1ca28f9c4ef07f947c60348190a3db0eb422b47598eb21e0a7f9d1ed1fe547be1939070a26f3eac7e99136a02b157c80c84c10d9a0e1480a51ed909e447480a51eb832e06b28f4d00b0af9130e32484c2a3cf1c5436551e589be13cc0c551e389e606328f0c545086d477e2e683a2a3bb034c0115155a2aa12da8edc3a30b9210da8ecc5f721c5475e2b1864f2355475636691d38c9e158c8e8c75d06ca1e2a76cc47d1db1473e38b874692cb18cc34d40f381e625928e6c75723971c5c3d051c989ba13c40c751c78e2644ea8e2c157036d1c2e1d3870aa38713cc0c851c189a6110a8dfc65f088e111426991bd8a4e06da8ddc3f7070a12d28dccfeb21961d3432f879109a2111a2c3c5050b0d46de28684990b15464e1c286cd201942de28385610c9e123c85b83912325207e40f86b0a36b175c33f51b3a15612da8d8c44120de1e428d7c48322e90f3688e83cca35b)))) (q (q (ReplayFast.packedGroup 6 0x8128eec0cf23b950b61168352a8573cf41fc54298b9e080aa13c48b08b550967889230a0ef1f9483b5423876a117aa10c7570f11507e2b783ad1ec950760f78d708c87190c2d7541b844a03daa0cc0c52421505e3a69114a82b173c38152c58b2a4b12a09c1e5060950462f583fca81f14a40dd540d9e223fac0dd852922f5502e6a4929f1bad5026a0486d30da2276aa04c9e30daa282aa03c381095213d2a02c0b1016e008a4c6c50b02922632887c4fd221d500e154813382be04ca719ce1d1a86091471951e389be478aa00c16300cd4ffe98581ff0b9e1e0a5adcb5b1d3e088c6bb50c189ba43029fec3b100cd235602b80390101234e46988d500451c9e39384cb0e5d443e887872ea7f7058c03b818aa2eb12148ba53f98e360aba9adc52122f54d46244858509ba138422c85450395454e12393508e570ca43954d578e22355a827c4ff209d26ee2809152937326ec4dc4fa98e263ea287ac54d21e947ae168935aa2c313e48b046bf8aa247aa252c4a50d7d212e252884aa7d315c49f453c18b9a4f02993c5d7264d4c862ad9320a7ef00f40fe48758ae221d20f9c1df03e5216e018885a8d931b1c2d2859f0cfe1b243d4514f89f215348a753c38a0a4f0a94ec3032539459e2ae9166897f141c25f506986ca41a29fac4fd27d948060a09200a7e715dc237885710fa1a6a9f8c71d0e3640847fd87a49ecb129c7b253ef88c60e9c22053ed90d614a42955053833a15cc3ae9052a7d707540b081910fae4202900c54d09f248029f4c4a90702145c38b84f4a19b0dfc1c085a10b32141c866512d86fe0e0c89653e78a0a156480653df8706169c1c085a109124f7a9f2c37f0706156c24a8430a19b183c1fa4b6196c2433410e82231a494f8e24893cea7c30dfc2d585990a16130480681510e054f7e33e8456a7bb4c3464382b518bd36fe33e845e9b03151c3c44b6196c236fc10a8d80a59312749e74baba5923bba5cbcb9717554f6e26a81b8a7b3125c93253d781862daa9eac1ed172609145cd4345868a152270acdcb047638529e9c75d0f113f062aa8fc0a7a311f4932c37f070649929e7c37f070201fc28a83f6a79b122c1c1838124750da632883690f094f2e58a8b411a8e08546cd525f86fe0e0492f53c98a1213027e0c141032e3f029e3c16109e94f162418f5ca787156426053c1897a0e8a3bac5d70c4e16ba3b7c76f0a361dd29dfc6390d2d3b362888ecca77b154497753bb832e3f0a9dcc57d1fea06ea9dbc54f2497492c2be51798fd622e48bc53b5874610c29d9d38914514ec64d889ab0da226ca90dc5dd0b8a486a9d7c2eb06a14eb650f866b13fd4eae3128233002208229d4ca6714de091452c53a783d607a41aa527f811a49fa9d2c6310b5d4e8e0888298a7431674119532580864c929cfc59504012a6e27c92ee9517171453ec043040128e608781dc946b29f451a823b147129f611c8247153528ce5198a7d04822a2a9b6ca9f047228f2523cab714f24dec9b68109148d4e7608480e083c71af40f1539b848e2b729ccc5c527294e5e3df80a8a72b00f410053938f721fca540c3f10101029605281f494532a04514822315554e461758354a71f28843358a00a71b178c105538b85561b2a9c4c5dd04154e1602f8208a6db4db49c28acea70f186431d538586e215c42b9899f0ade15c40658a02a7070164106538180b208229bfc059251717741064a93a5162b2a4e1ca811556085c54949bb8ade15c44dd406f8fe61ee403749b98ade15c44e1866b137126ee33189baa6fb13fc4f649bb8cc226ea052d2a301494dee2b6857303b94de62a884ff25dd3f0e3a68fc2a6ef0de41a8537580b2430a9b5c56f0ae64daa9b9c0e701c14dc62b785710d014dbe2e985fca6db15c42b98378a6d703ec070498b86e20dbc4c553698c8e16ba9b3c1970aa206aa9b2c2df031d4d8e3a387430bfe3ffa91ec4f924794d862b7857126bf1a1c340535d8a2e1d1a9adc2c9059a35ba9acd3590442087c5ac53599ae6089458d4f2580620e2c79280a6a6af00a475f535580ca017c22c53538c4a094c76053518b724d349a7cf1f0c75408e30f85e30d3e408a9a6c02f1d7d31e69a68c7905a635429a6c2bd057631529a5c5112693076c76d53478cd61e5272ac3a708c6110a6aac66308d21112642c6c5055d316e62d8c851abe0b0472a4c7d859a0adc69d4c5b98b631f41668d5498b70ad415b8c5aa68b312c65882cd19ed4d0e6498d7d059a39d29a0c5090ac21bc480646738ce60ecc22b533f8abe101c23e864b073a10c28d0c56323414cf61f585c3007e0e8a99dc5bf0b8e1cfa99cc4ff08c615e299bc12d0122008a99ac4ff25d54cce27f82a6a663017c979472b8e2217dc395532f8a1601e40a7818aa65b13fc2379114a63f2eec69f82471c4537ae43e88569bbf003400d80be964b17242e68784962b2c541118217164936966d28e28962b377c58a4da59a9e090c5e54d6d8b9e0be43834d379c42351c11b8dd49a5f38845e182431a8d2f662b186550f112d2e5868cbf042a32a2593cb4b0446085c5934b4b9b4a08545a54bb3976634e45da82431bd92ece5d9823d046e2e725d9d31f1ae12e5e5cb8d6904722f5a5cbc23d046e2e5a5d5cde7175e090c6994b9397662f645d5823b17252f661208d2e97672f646b682391bd5) (q (ReplayFast.packedGroup 6 0x47c4447907b077a34323d5c4fd0da2154c03f85150f5541163408d1694eb221c53a8197033e13f436885531d8e458442983851f563bac7e994cf211e2e1c0d2876f0c6610d42489094910f29d49a5819f09fa128c24b9253238a221c3889045111e47644d6504582b615ac7f5907b208a0e941d3926914294aee0d28b86910f125c0cb86d10aa6221c7635253892e067c27e86d10aa615ac03f851502b61c443d5c7ab0bd61c94a568891026a50ba8e2ca752696509a53ad34b12de067c53a89690da2154c2b5815b0e2242ac2fb8954a15713f4251872523e2223c44c907b20160ef42bc4a75a69625bc0cf807f0da242aa443d16110a60e147d58fd3299e10d43198653299a1dba0cfc56b2696067c502896d0a02153c0cb949110a2214c42a8f111f56213ca678887140e29d48e289ed08de343423f89f9074e50fa8e2d34b140a1404248807f0a2a34340918469018227e40db88f102ae13542f5908506461cb2443d34b033e25b40cb8a050a9e1404a4888531f56533c42a884f110e27b48ec89aa910f214c7d5851529c24aec09a94f4833f1c840cf8887212b532c390861513e2515c4d348878922494a0cfd34b0e4215ac24b9253033e155ca138503110e47144ee86d306be0c9c84a815b0e2247bc50a888f11223f4c3b8852120f60e941d39269a4d227ea8e2c887238a067a443d34b0e42125c929819f284e140c0a894dd135a5394443871129dd537628194c4a8f3447442785030e4e1c9419184d128f1509e0cb94e313dd067e390849724a6157c9f084a7269625bc46485010a9e1c444b494dd12ce1b4c19391ef2512223c2318feb12d653a42b784070cea1d8c2a49427221a06840cf806109e24cbc01154dd8e221404a6e8955292b223c19494eca4a740940a7815124a551a6329829704f9494e7a09253292a1704a3454f98ade101c99f86731dea1524a60d2c71eb15256285855f094e40941c8807f292a05241fb84e91ed63b0c20594c0a9ef0dd40dd54f5a99a1afaa56d0c103120fdc19194aca9e70ca42f9871129e3438ca77c88f29db41fc85854eb92e217cc4aa54e9a08a25da902c0c1240942ae38890ab29a30ca44aa498d931a008a858c15b06de42c2443d1d921c627bc2f58886a38b1404a48885110a621547888fab109e155c0cb8721065e53a403f9085238a5342a74d4df29cf275c8ec89a2a9cb0ca44d6481182b60dbc4089062a9c7140486e9490a9c3214c7d588511e22155c0cb807f29a2062c8e2c0c12389537e36991eea9bb05444aa90e323b217ac4438968a9b711941d380cb2291536641b87eb036d535e14b80f29f6b11fc7da54cf813a02eca6754d586ea27daa69c49d07f9534624e81270246027414b94cf835e53361b080f2a9971c8430a8d13299317c42fb89aea98f1404a62d49129434b2c428543f8e22056c83d51b38b3a196a86bd4c5113142ae28a854f0a0246cc8559289026a0e1423090d6a27f0caca504fc5a27e3f14a1f54c5a0165292a61c39f086552a61ae94a8a98312441c884329efb01847be54bf80ae008a930c4fd24c1476628191d8a97b125c0945403833e500a8edd1db086552ee28c81aea973125478a539f8086023412b939f046552de0598122a96b11c407b4f139e2606eaa59c497086952c6a248f27840e330a376cf270c751b2e37686ca8d231a443b754af880e11fc21b54898a225222a56c385221d15ee04e857aa957038460251498cc64522a54c6390edd3cd61cc8f351f924bdc02645818b0219d4243852f0a62115ca53c4ef0f4152962809490a87f154ca1f54a39e7a10d2a50c5f70e4d494e1c8807f24a5527e2718548a93b10442a4514b9e820e4403f84912295526e23d8584a9333cf413b54979eb215221e6c3cd10a9524e38285430a6247ec1ce9492a92b150c2988f41072247eca49c5c7086152462a79140a91f153c944c5012511452634c9149088d466e266919a8897112c27a4f8389823e0c80b548da12606ba828c49d0d751cbe2f88503109e1cbc2689050a91721f43ed5489893e162aa43c32f210952162f985f1134d520e19489a6a9030ca44d7547f864e24faa3ec16315c151ee5e58b4901d230828fac32323e951e61e8947780d2062295dc2972575397e72f8c8f058235daa3ac6fd0dd616ba8f8c4fd23e151ce2f98726a8e33bd42a44f798a0a3de27b5c3811ed54a0632e8456a3271efc3da472f909e4474397919307953c4e78980f48b0319d424392810b02160a306c5bf0c1951be3688770a8db0de41a946fb8df6405aa13c675284d51ae2cd94698b5a1c0a903c593240d519e73682d31ac931e663c8d5d1ca60b0464154658b32168430754638b4216ac38f9406a8c34a443064dbf8b420e042d383831b7d517e2cd85a30c1d5176044945b80ae036a95dc07f257551665478a5505822aeaa2bc5f31a2551562fb806d16c5514e2ca859d0c1d514617b944f808e080a18ed22d06e60c72a26c61519e542fe2f890bea8971b1c38f54498412082c03185e4a88f223c7b2cfeb1f512b861d88f64937326e4570544583ca07a413954438be23aaaa20ce0f057a380a170c12f05c20abaa1fc4fd211d50f62e58202a8771dac7594443818a110aa1cc5950b4a1c02a1bc5cf286b098c53e543389b61522a0ac6c5282950c636690f4a85f3bac84742058b96) (ReplayFast.packedGroup 6 0xf0430b8721103e01e403486490a060eec0cf8563269636dc541861529922c5c237884710263bb4a714a838782185c6db881f00f219241dd819f0ac6125c3278d79086a150c541933d1e7a0e8c2e6878b06ce03cc62d85f713563bb44aa4c5b8a06316c6af8ca9048e343a6dbc81f0c2e1924281819f013a02ec0798a831abe25542fb8c5a9abf065c2a8835b1dce450262dc56b12da153436a815b0e2242aa541c50307761c844b389a329fe0ca42fb920e9027204c4aa484793b63b1c83f885508fe44747df89d8903f0f0430b86490a060eec0cf85630e4215ac197881f18b604d40b58db70c2a5324541815b108d316e0cf85630c92140c30b83c10e420cbc40f850b00f215ac0c690190982055c0af86cd285232141bf838518b653246af884698b7125c6bc84070816316a40fce73026a05ac40f4e7380f202ec0fe80fb022602cc285818d20321304278815f190a0dfc20c845918b7420447d890708c6316a6dbc3bb0e42125c3278d7924ca10d4203840b0fc20e742d188fb11da241c30985f70656118c739481f813a02cc40f88cd11921f826bcc56320d9357ea3c855125810f3623183cd26711eae28187271e060f421e0d34b07821eaa685c46f16b92c5e58b897096bb065c2a890dd0af12c5e4ef8eed140d2af623794dc95071c841978503077615448a08cf310a621547d5884f0d7e539c16591ee908f1c8419794c907761854281935b12e2259c3888327113211bc7398abd108e11fc1d3896a902725b436a923d1f4644fa1e0c6492996067c24b864f0c2e19241dd85630e420cbc0c48135078210d421b80492782150c55843c18e420cbc281856b013a02ec05c881f12ce4d6c4aa80f303fa07bc195888f02b61c4458b8d5f15060f0483d46fd96ba35e410a8db68c2f1924281934b0c2e26b438885f7065253c230bc61700d2067c324850307761c8437e88130c2a53242a8914110aa213c88e90e108de342c7df847f0e5747644d446fd80f2203c1dd8563092e193c395843507461bf48e8472b892e499432785030ac602cc89a855122822154427940323a24204366872b11d944d624b92651192504230bd34b0c2e1eae32487ab1359185e32485030c2e419c40950e1a3b226ba83fc3bb1a16476c2378463080e27f2409c19f101e19244b689710a9a15dc42a884f26b5185e0cf880f0c920eec2b181b5092e193c4098123086a10dc203840b01ca185c8e84813833e1c4432786490a06158c04e88130aa2207c8a091d1026a215436691f50311204e0cf880f12da15340ad87110c9e19242b1856b12aa17dc40990aa94eb11644fd48298be24fca40fc55123fe4d9a409c6cd23a11926409881f092219243908a749027207c248851500fe204c324934b0ad641fc89a8a0f140a056c27e8555105204d44d684fd09461c442f990e090534d2c03f8711031226b41918828a26b41fc0cb881f00fe124440987210a0215448a0885110a63c447d59135026a4d9c04e9205024544d603f851529da12449f193fb031643040ab83fd07ee06dca2f8395018252dc011507f903e01fc28a819f0922204c9a5856b29ca25c44b7854d02b641fc09a871109fa128c4b8895529d6438619489d1241a22441d28eeb237541fe27e88c9269625bc03f851529da12449f193fb218225541fb89d1072a2264011900b24d248f4234896a9f2311a44f548138c921c8424b881f102629d628a807f065e438484284f102be0fdc1ca81549027207c28a807f033e125c3278649269615ac4098a751f222854502837302b613f483f89ac9f231c4428a807f033e158c28085512282474442a86cd109e1ca439283230bd644d48424a758eae221c9338a7506020622324c7210a1619248a5881fa69627bc280906712d11926285819f101e1c8424b864900fe0e441fb84f1290d1926390819f0c924d2c4f789f70a0253ea324c887092e4994327850b101e158c197864900fe0e447c890848c932404324881ea093139c0b19048aa0f0ecc27a4eed9dda3b1aa82c34f037d540e948860eaa0301241fb54ffa77a2792a7ec6cd23dd53ee9de8968a9eb27247fd5411a80642028e1c4df23854d6e8ec8954a0ff0ca4442907f26b6223c1d2941121c541962809064a9df1c4419490b0a9db057c0a3818aa9d3197c4b54813833e539427e84a30ad625a403f8515093a056c3888955065242c483f8813111e211c39683a528215396407896ca9c728144d585511aad53863ab930127e1532e1dd94caa7e34fc43d154dd88c627f2a67c23b19955336097804702a93b46413860d1da21e0aa56c049278152561238ce0a8af11bc153535b8e1e204c816884711664d6a8fec5f71a25445e38791170e5a146c8fe51178e1e445aa1fc56301761964a57542f808e07f2324c757104e184c32485c10f05483e3ab920f1a260d9441392570c25509e5888cb1042a330aa01c147280549a60678ee2a4a71c841974f358a2a053c79a520f865e33da874d0e9202d47c63878fa4a38b3fd443450a39bd61a6284ac6cd1ef1423e37f90a294eb362c17a8fe4910f1d5c6c548298be653c23d5c711292a47621dec82910ad067e9a5819f142643644ba419f8ad6067c25186d109fa4d2c4438a75141e056c38883bd08fe12444fd89ef074e17c490743bda69613f4368855309461eac4f785f10e4a))) (q (ReplayFast.packedGroup 6 0x19d483c922eaae7170c309557183b64232ab7c5151ed6008c03b83f6a60303542459300a6a3015c96a51f989124d428b8c16303aa03440e54f3580fe14542af8391204a124479a83f702923dac0599170a37706348fc8188863b1c4c18e4145828a46ec1c7556daada0b341608e58aadb322415a8c80aad704ac0a15569842a368aab3cc4b058233b2ab2d5652ace318415e8d5aaacf0b4c15d8c80aacb35c464682c11cb9558e5ab83c71d05558617789ceaabf004c00c80deaabb197caa2515b832e456c2be555b832e3fe2888c50122215566a249400a7674ecca24514d8a0215448a686beaaaf14048ae53b9832e4ee2aaad32301e93ec67d88f78aaa71d8c850840709ca10dc22787a6aaa30ddc0ce91a713a613cc8be81d2a87b50f413c81fc9f4714042f885771f461c9299bc191031a015c01d9336aa9f00f4aa6c5c504050c7e269831ea2bf12b425381548f031e048af554b9c8e1a3471f530182c21f5c0e581270332420284cc561260242643c1544f8606513aaa4c051004a03a403855358b6217541e4868f0bf9516e85c814110861f7c0d453af8012037a98fd31f2a694cc60ce8763203a45f41a952f385fa4eba0b3d2f32662059c0e950ad8a1642b2736c0fb0112008c879945a9caf39b46ac8e5b058e395a736d5491ade0ad4736554985660aec6b25547a9c62ae2aa2d0cb1fd6549a84ac1352129550e285855f1f0555061038292aa7f19d48e6553d88ae116c1da80daaa77145c3a155398e124f24381553785f250a262acc55058a359298fd537178a090c98f5537848a091c5dd55359a922e34124931eaa671d5c802481fa1963c4440f4f5d88f23d72a98c5610eae1e0aa97cc9b1cf60b346c4552d894e12ac384552b83ae54a60b09138aa4f111c22284d123154d4606a935103b214bc299845909e2072a3f4d5270f2622cc45b84d70fd2148c0df55278a52148407181bea0df1e5c8378448aa4b06f40dd84d309aa149c294844920de1e62a91c7630f41548601285b12a3f0f1c1c5420584b20812a8ec05d00c205fc27a484990923ea2643c0e725fe27bc2398a0e9907320c64382d518a9127e24f9102aa370cb418dc31b03324faaa8cc6251d813ff62a89140910f3ff44435517891e182c32786b09dcf432c7888ee690271f9c40988330992111aa8ac54f0af90a9e87d8851054d544e00a801b01b53bce37a85091de54d460ec9350a51f13e494748d581f623521e9c50307a540562819014aa1f11b434c530f894e4c3a973c46725cd482e2b4920a913f078444f54d9915e3d02a5bc54f0ac918c62048630a81f1bc47a04b478ed62d1a9f9c2ed1db31b14384444386ea110a58bc3750cc24fca28ec4070eba4e9c327847d296e3b643c585cd162d133e0ad8ed488873c44a0784ce854f0314235950f054e147428c84c90376468c221540f8186503a739c0c529b211123d4c0c508d6543c2be836d10a21ea478890cb0cba39caa88d33d007e0e8c2e68744a66711c4999550f88d615f487d8850aa1b194c2478436aa17180ca84c3af07e94fce42893db9e223fac3ca87970a524f6a801c5f527e5133e7f58f1106ea133c80154ff8db252a2a7dc0eb0af953c6428857c9feb48c47fa857ca9db180c3a354eb8b8e1c22a73c74d0ee553960658e54a2d30dd48b454e3895a12ac15751698e9a4d1c8b488b7099a402ca485169a68e22dc0659168a9bb0ecc22c5423880e508a7c8c0cb13512af67c88abd13e13e462378f909dab1c4c76a53fb8c721dca8f4c509203121268f488b68daf13e49fd46cf8d9e1b5c42454cb86ea4d1aa5bc7670cde521aa4fc017003a0e0406d8458a1f7432c78880c5037a06ec26990faa90f15bc203847d293e4432a38c60728e151e603480f6a8e318042d7544d8816026a923c4a9248d504e11e8ddca82319d485553fb8d9a4a3a9e0c94108d627aa97fd2ff128211d44f853678bc219fa9adcd391b0a09045ce531588e2118c4a152ff88e211bc4a452c18a9e3e7a924c64f091e10c2907c4ab0e0d212e4259046a40b07aca0951ff929a203c4a251f580ee3bc28e0c47f237f101c22d51bd8cb21e2a772cee50ee546ee3e98820a30f101ca4f845ea297198c71d513f8c723a5289ac29f15694386203847d086d4376034818ea157101c9244a75894e15bc203847d0ce629d2850c56f2141420e8658f110a5214948e0507f873e130276cc56f080e11f43398ed90c961904423506d818a46fa826ce8b0ed63ab2781c4ef00cd39ce7398f029f7f20744314f0388d646f2773c0c5237a39ce26984469b6f18e434d4d5f8da21c9262dc40708f247b258bc56f0ce6211a541d42510a129d699f947090eb11f420386730ade0eb48c388470c960e4c76c48478b5e3bd4826481f818a4702409c7e71e2220cc42892fe8f57101c23e923a8c93123c1fe4617880e21d21e0c117022a1aea0cfc721033e4d2c2b186490776185c1e080691026244c48889dd135a17dc195881f0f5605ac0bd896f108e1f842058d7928991eae9a589ad065617dc4b787ab108f281436a90b921061c9a3d5d34b135a17dc2b1850b2032130436683850f560e9c4fd84071af2532a40fd34b135a0cac2fb8911122601a405d80b3022603ec4b780f321020d6c0f79315140a142c0a4901909821b341c284190f560e941d38a749027) (q (ReplayFast.packedGroup 6 0x1b6c37081fd03fe00f42e28baa8db718ccb1c8c9f0f5a0eec4f38ccd0b6e2ddc66982352c56332c0218a8b05961dac10081fd199e33142c987230dbe31041758cc70d7a1b6c4458823062232cc1c5802b27062c0236fca8b199e00d436f4b77846a58dc2e786e10402010cb15438d806a0e32370c6e105fa00d462049e7ac72327c4dbc2351e41216e2af90ac9043218c40e951e8dc30bf417f8c4119a61b841c647ad90b62c04b1c8c9f0c6608d47908ccd00561eb466785c5207a2a2c100962b008e0bfc6208cd30dc23b123d6c85b160258e464f82351e42333431983c70f5a011c94e81fd19a60bf417b8ccb19921dac1128785136d1eb642d8b012c72327c11a8f21199a0f1c0158cc50c66310436f962b16ee54843d6800b0dc24c740ff8cd30b2e12c44108889858a0abc663482193ce157c97c46e185fe1b823d6cf21199a07f4b1486e199a612c43d646df9e4233342db8043286e07f466982b109620e3441088890f5a332c3b586e10dbe1c8c35e8cc905be331a3d6c2e505e2331c3d68cc8aa3f00aca8f485b90b63312b20c03509624fde3d68ec490b758e464f8235007a18cc9fb93950b9e17446698ccd2c7e58ac5bb82e505fa0bc442d563f822258eab1ec011017d58ee5cd80be83c704ac0f14f8981123e22b1cc23b19a958de11a931cac5758ac5bf8b77047e2e0a653cc9f195608fc65354cfac6e0914a67563799a208dc67e485b9882331c66484b100621eb442d563589de1cfab19c73f0e2a0abab18d631193e090c6655631847a08e4653562f8b4a1c22b16cccf047a33eab15d62b19a208f467e562b84920904665562985fe4a6aa5dc0c5032e028c07a87c70f92207c7d594baac4f076c0cf56259e421312b11c1511ef1549e3f588b90fce20cc062865f2a4d3f7eaf6834f1fbd486690c81f2a5f3012c97c562183ba05848b1561fa28613d285dc3a708ce111a417c82f10623bac81690bb096d45463359150ab23564491e561d88023952520c7171481586e389918aac33140423196191caa432c4198851116a15e428d917aac33140438785250a324452b0bc70f23155856991857cac2740b485d4e6d80ae00e4736518ba67219ac42890cb1fd6462c9f756118aa2583e05195eaa2ab1b448aa560d86da582e38b91a6a3030d248c056098a5206bab03c6f923d158162ad847b0865580e233916cac0315842a447598a2215742c186f12682575ca9d87410e32170c20f8758abff3c4490955fd83b63f6aafdc19d02c207540e655f98a2e0cb40c755f782c2075489c55f58ac61964ac255f38ac6461aaf8c0c72a89546e28b951aabdf076c2c5548da91a3e7aaf6c0c329ed57aeaaa857ca5db028c97655e9814603e2af3c5930bae1c2439f55e582be3fdaaf1c51307f957862278680aa071714a81544f8b9e513aa8fc5b32a3d37d60ce876306ee0d4a1efc4e909ba13c4271929107be184237ecdf5050236ea0f6c1ed1a42087437e41ed83da088c37e55df96ce3ad41e38ea4abbb118c75755db8abe0e4421855d99d2e37b41418dacabaf161c0bb8f78abab198c14955d382be051cac955d1a54209ce13980f2ab9f4fa449155cd86be4b027d9cfb3035d572e0f581e906ad57260b081caa293031c8a455c791fa0c9c48d4095812a037aae2cb7901d22c0aae1c3c71e493c6e0b18f1aab8351fc4a540a5848e16e405255bf848234a28d9c59323654d9ea048a1d14121b644f0504989ea18a49b34ecb82be4122749c407221a54f427181a121413a3e2ec929107ae0e8c28486149d133a247658e850d123a1a744ce891d1e1a3c749529f822a03fc0e54d3f9a7e4a7c6e655bd9f3a43e29f5ce6f1ae2084c6d6514582c206449f581052289519e352875ea877158c7614ed5a8763ada729c15b032e3b52641ce990e463a42416cc83105a519a6a8c2d51aa10afe15f8e569abb357415c82cf1aa535766ae82c31ca556ee03b807d285b008c7ac942cab7319bc8f64ddb874e119c0628ddaa8571274305942b279543e62aa90f8ab6f11b477355b583ae162aad9c6a30ebd479e2d7860f1dea1b9c15591e6a73b07149ce55b1830a05c427a55af84c24fdaad6c5b9048e4d32ad5c6d31cf556a61948810a937156ca4d53fb8aae0d849fd55a78ac64322ad2c3252161493e1d3924eab4705540c74acd959a51246d950398a2e40e2ad0cf6510a1567e1bb89caa2df14048b7559d81960774602559b83ae415aaccd16b0b5d565e032820cab2b1c5c8d44fb78e2e548a3afcfb70ebe472aac9c32d1fed5646aa28850ab1f19849ed558d82c601dc777558b9d2a35c4ac4c23b1bd9561e32895858eba0d9c3c455838c9616ba1e6c4ff074e0f32ac0c5bf0e8155fe05a80bd0045488e1be9222a74b1c5c3d34f45895212ac29e853f274916ee2dd8f44aafb0f141c5458b8a22162a7a2c4b1071a3d1437046dd89620e347a286dc88ef1a2c21f8476aaf716743085579848a2062abbc0871e3f1874115420f8ca610d2031c20f041a018c27a4e5b8d563e3a6b7cf1f03e935661038bf898ff065c4084b9b802200240404b939ab22e4c5cd82d5057631fa6acce5b1ab235bc1628d529ab30af416b8d589cb7314c62b82bf18bd2e6e5c98c7b0586322a5c9c2d905a60b0472d4b8b97262e6c124823f171555d6345938687db1cf41f68614a45f) (ReplayFast.packedGroup 6 0x23863b1963b12160dfc2d3801d0b42005c8e5820d0cfe039410788e90d4252cc08a88e101963012470c01d0b4e08cc4708073180523a62d085a70ec6472c33f8497125e58ecb05836d0aea234c48593e902ae23a4b1f900911a158fe9098f1110a24ce448148e9a01223a2b1dc90b2b2a248c389857511a6462c9f189029dcf4f8c4684cc186fe0e0c24a855b0865300e6688cc10502300c07f8ce093cf15440cb846b018a204c77389e6a8cb14541bf838128ca0fd2b1cc0bb0cb558ae3688ebcac4707540b09084aac336145f582391bf955560628c3a953f08ec54f420f892e02ec10753e18abe4f82a90c50b0ac21302a67c48f0ca6576aa3bc6d1121d511e0ec94b8a7ab4f0c94e93e6a49f198c927512b8ee23f4c895530d818e03da498c0df03a524a62318469125224bc4984d6588c611a4468892f11b131566b2930d05720b0c62a4d5188c65642673c4ff08c62d725c5d3d51715249e72b89271aa23572493ce570596357246bc2cd19cd234ea2388d70aae1554469492586fe24949a08926a88f153c2a8854d004149de0b093e88933126492f492f893a497a496d2771a2524ae1bf892d268224ca469c37f125e4d04495402186fe003c010801d002e234c9a088daa48f1d749235265892649929eec50b0981491e2b9819d248d45562809154a77715649f04d65a61a4f7415b82c11ac9448e2b6850f280d329ea678ca6912b13ec36c889497a70dd49dd4ba989fe448a03dc07b02512e465c88ba904762f4aa18d5550af136062998d80a7ef198c50153f384c22bda326c5612019190e326864285fb011c17e81fca75f143c39f4be39d0632440d28be2a74b173c9f953a3849a4e526afc4fb0be2357a97cd5370e7d4b960aa8007275d4ace02b8b9b01bd42460a890909fdb3fb498147238e464a6e1bf9340a4d75244265913a8e47142439152458ca61ada364c6c9055d48fe1038dc4a467511c4e851738ac6428284ec4690cbe5642764c50b0fae067476491712139444e92288b69f3b07647e74f4d8de21e1a768c29f17953a4e28891129bb71d5c7684d1187fa0fe41ca8f6a99d70e9c232865f25ca460a671c2131c2533661a795ec99af11ec7494cd38d02393a666c5450861332e1d2923e999305448124cc783ae3f3a65fc1512c0d32de0a691c89967143c9904c7f8d9a588a621c65f2a4e0314a924c418e261e5a24fc1d9093d2eae97384d70a46487a5c2d2f725352df60e280e096f740c49f385c307c6124c3084b77832e1afc7ce81b896eb12b49594b6f8e2a54ea0c9c19306ad2c3e2b1926a961b11f421a49e98aa627a2585c6c52ac12c1e65f822119392c1638c85ff0e8d2bde17f931c95cf1c6438a86bb244e1ae253ac47128611e9627987572aa206741bb8fd922c637d43d2835706ca19d4aaf93f893d313ec25b49e7836e21442668578937b124421b49a58e2e4e9491987a28ebf1c5c3af935c911715c49c694490a7e472a444c1db093d1eb62af8a748e474d043788561164a45ca0bfc17f02da13d236ec71318fd1b6e0cb886a8bf34c2c98e87848b1f065c6ed44f78a064b9a1c6c5610eae13da178c6e51ff504ae2df869d0cb502460e480912a7a0382039d639196204ac4db8d08804f009c039412b8db60904b1c82350b1e0e340958cb105e240f47a18b80825758e465885f9071a163c36d824102562e04a3b82fd1e8504ae2fc802b0b1e16dc36d8241046a17147a6814516de40f415882ff05ca2e140958b7a828b08d4545412b896204ac0a245f9871a163c36d82412c7208d436e85f90e462b9c5458b0c8e4708d49cc803d19be33ccb1495af1a220bf41728c492c8233aa36ec88919422dd49d18afc871b163c1c286db048258e411a838d07760f1c1e187230dba1eb4444c2f11e8607f401e8ae68f5b32845ba87ad05311c8e3918ca116ea2bf43d680412c751c8e023929d05fa1c8c5bc8b0319ba044c05f8425003205540be900c8e470bf494e80472b5e2b9c58587ad017e109400c81550dc3142c80646dd871a0f1c1dd858f0db60904b1c86dd187a2bdc6238b6f188600f4ad7811101020b9402c8c45062230fa36ed63919620e341e3858f070a1b6c12086dd2c6e1b8425887231e862de2391c6e10bd656bc583872305a222243a089e89113157c26346e199c656bc58746dd871a0f1c1dd858f0db6090411a82ff0dba338c58786e117091b761c683c707761b6c12082350dba2c1c66c8b7d0dc300f4b1f46dd8962163c1728035071a0f0c1e383bb0db6090436e86e127ee2dea370c7230962010c3d69641160a02048dd805902c63fdc28586e1196d1eb6088811916151b76258803527ee335a1c6c58f0db60904b1c82350dba32845bc80431e8658a415882fd05e2338c621838d19b11b762c785f9070a18cc11a86dd1e860bf417882990dbf04440c4438d8e460e3236ec4350532125c14d45f9ac7232c22c7c6df0db50e3601a85b7071a16ec36e88230c72163c43385f88dc3086c4de46df847e340236dd6390c6608d464f87ad0776279c66686db19921b84b158043198a1b7c0fe82f718811b8636d8cc913ce33343d69639193e08d4178963719a60bc40fe81ff000e002c023803d0b26165c2e28c411602333c25888890dc208741068cb28dc33d044d246db93ce33342db87ad077658e464f82350646))))) (q (q (q (ReplayFast.packedGroup 6 0x395222fc38100424ed4645867508bd435e28086d321ae47baae7c177172550f6a1e95d09a1713fc68555cd9e2221447fe55b98b8610c2ad1c4ef0f4d56760058080aafb15442b25579851e36b2aaac7051d31549e840818aa69f17841dc51978a163e0a54ac05f25b11d6e2ab874b0a623eac7e981ad0eb61dc2544cf3d0b9e54e253dc0472a99289623d8407232e22b2511ca25151229ec1f2821d1445289610b8223152a0f945124d6f8b7235bc31d48198b724d3c40c54f7838a042c0ee54f18a7a14b421c54bf86c603ca913c4ab0952489aa5cc4e709b2063aa4fc53d0871522679880a8a8d31fe478f5463894e12b427384d92b4551762da82170baa17f2a2bc11f022609da912c5d7095612a42df9224a8671a84a03c61f0cfd4fb6020915ea3d71df48f551db8a7a129c29691daa7cb00e425484ad011252fa9f1c4d9286511de07684769b9b4f8c6e68ba5047e2eea6e6c249048237329f1cbc51bae08f47114fdf832e1d347ef51eb8b8e54b272bc5930b2a19f26aecdc71d6e08745b44c8b802e007406d4c5f89de1e7c22b44518ade138c2288548905b20b462f91eb18ae0b3c64542bf857e357472b49279262077215fc2bf124d3e0633e8f951f01317e41691eb058e0b2c62f539d838a04240ee851126424e722c6c51126410d1e2c6822a868b0d1c1a24839804a03bc0384477a7b20f14791883908ed40361e1900c9b972ee469e82391b9548860ce9220a7bf485c8e645bb806a16ea052c02f01494cc61bb9330a2b715448ad451d8ac6147288bc501222d403601b900c910f4d5c44353d98b6e55f29e8c241113d0e3e2de838e9ea709647a953af8e2e4eba0f1c2c503c504ae30f812aa79b03eca2e53c985a655e2206c40d2b714af61c192bc9b7f36fc01053bba7be00829dcc03d2a6d2a2e1318a8aa64b09c49924ef38abe3bca9dad3cd004144b68968020a6af4f44010451da7a21472836c46d20d9461e2b79186863b056c18e489f8c3a227a989c0bb28d149262b19248a57b527c010526589fe515a1c7c037071d37ae34c8deb2479497e38c85dd26b9467e0cb92eca2d3056c5bb5123807247da86ec039011a044c05f507f95ee5892806c5bd257a07ca759ceb31b0a088c5b25009808e0bdc0fe4f7788e618ea774c5b91d7d384e6cd92a32b59366e01780eb0151364e16082c51b11351e2af907e967336646a282171c6d1a0e59c86831b262ce66a38b39043a384a6a3c21b04322d02671cd9b19c634f410d8d469b3734746c982211b35338e10b8ce29dcf15cc2a484e703993b6e2ca962e9acb4c4c63041cf83d2002400e8093039d33062dc935698872e7c5e3828f16d5300e6ce8e49051e307246bc2c111ad2fe668b8d0d0d16345254dc99d132a1b444cd4933a972156c0d193b4925315449dc490ba0aa13cc80e40c9810a03247bb458f83b6522227bc4f90a5503960aa802302c61f82050c555014204fc0d540218b1e056c48580210b1e23344948913121600842c780e5036a1c842d5801d0b32005c9dd87012c4e037448f890f118a1b44aaa44998b4e166424c40e589ee499407249318a224652072c01d0b1e06d400b84f701ca242c9ec81b52b391ebeafa80f289ef24c42c780211216244c3d781950e22056c27b934b118913de90f887b09ee240a498c9170b1e0084280890b08d22d74466492f814603d2495c5f30d3124a60659556924b138476d4831906222cc67546658cd655122c7c8e50cca163c01085730e420584285946291771584923458f92160084332858f124616ac39085990e02169c2d0890f123e1b44342866b1d792226b1092cc8ccb0ddc0ce801d002e05847ec89308b1f0e0c254905282b319ac8c2402182b200844724499a7ca58e466040219236008448588bb12461c5cb0595230cca448c1b6865d0932055c44488cd1206163c46248bb8042156c45d48df819630aa45dc91b0042143c2c1849512162314062801702b2007406e8021123649443c7890b0b4e168448b867b0cbe30e23d7c56d070612a42ae919e8ccf11b462146659236169c2d087170cfe548a2b3c46d2a4d0f360398ce082b30f3401081d702b100860108912879b008448d89130713156c0ec8f0086f75514a7842a7818257da0aec0c12a8905660b0801d002e0572010c91b02b200844624159923615d4010815903ba0a9a18cc57d2be22142153c017004200740ac80dd12161684063820d17f20a9c10388de854f242c235836f054d0566010890b003a005c0b0815902bb037c89c4159870612a4829891f02c2573c235857511a615f44298fd310a23fac2b9851702c2501c386837f0e9a1e4c3c8836d0cbe588448b80c111f20564466890f0abe403447481510d9a573447e415988d613e4251874d0aea234c2be88511fd61e4433386650f26432c42a85170ace0dec46688bb12064fb41d38e5511fa41ec202832d063205640ae8389229e0f34252c13521b90e261c383890f5e411c36784a491ff197c77448f9891e497a470c0cb29ed008647085751216234c49788f91aca23741b9871300421d3488a84ff1dcd00862ba88d31536008247cc92f11c224a449289331256158c86495f511fe23e41ad9200924b065c1b993bd1ff213fc9f18924925324bc2ba88d311c2242c8b4892902b6032c8ad492fac762392474c55f2791) (ReplayFast.packedGroup 6 0x433c43e80f301ee1a641b180690bd6488443ad5f916161d12402d5a7052520062a8890d121e2654a8d8bb68f330cb428b8551121a243c4ca889d033a546c506894506e21c4c3cc8a0b238e417445b84ff201627b42be848f0c1611ac4fc8875081a4f141c996848f33158c379893c85271e6414947b38ca61eca149c995141656545068371238e22d445b880320160a4c4a293332a2a27b423589f918b63b8c32e80c12a8226aa149d595141a0a4c4ed47b39b420a5c10780bb066652623ccc75d0ac6145c4ca89db0ae6567c50695f5052603cc4ed89ab05324ffc10381ef14fe512468e42938e260dc4afb89ab01820354192820713f219ac14988051002200c3d9902d116a22143cc84d30a4a11225dbd6951289182624b966c837306e430448f193b6282c86b8a088c13436450441b9976e06e42a8890d121e227489e8a071e2221442be857708ea11a44f6894513f201fc4788c5b0bae182433b91e683732edc0dc83651c0506e60dc8fe71c0506e60cb8a07141a0dd433093db10a23ff426684cb208606e2701ca0d17a6282a5dbcbb71c06276cb0681971ea21f94788902d10a23ff426595a51355380e0cb8a0d2052282a6d0c20f1e7a4c4a5dbc75d2d260d9c6d0969713b60d9c07981b506f20db41ac81970aa2056c7a88b770fc6380c5db4da1ad32276c4e5856301e628341ba93ff1aee07bc4d54bb78eba158c4e591cd06660cc41b3938d05364ffc4d58bb7171a081c162877d1b415a660da8379121a221ab49cfe72d265a5e4e58a0724ba2832b4aca0710922832b49cfe70eba158c0da8379284257d414d829527fe5a466d2968fa4fe3522b36c64f1af21aec6c584092cd92f4e2a88bd2a20f02cc883568da5da14a49fd568b884209f2324c0690c915a267b288a0ad0f3ea4503484988ea2122b42d02b0a5e14c43398fff271616bab41c0a303515a06051835b035d563e1ba958ea20b21748679104acff223c8f7567d832e57b228fc5210a3d59ee03f88f0a0730d9481c51b18e9a59ea28fc51f236159ee1ba80cb22a159e628881d702c2062a228c55b2141025603084e30a92114404a5219a4320e3a72cc0432a99378e5ab8d7104463a426e4cbdd1d2a09046f64d6181aa57da696d27b19c52e466968de3172208e46b0479f9ba6351411b8e1e8e3f1e7c360871e85730ae472c8d5b059e39a2114c2291c1134f668c82d918950ae615c8d67058639ea5dbcbb71b9108a669e82b704514f4668a8b8719aa4f446844dd1846e374295ac0530baa4ad22f4c4dd09be17a2b3bc75d06a9504e7149413179531b61c18c6caceb14bc299809aace714cc1aa566fa71237746d1827f1c5949ee6a7927b26fe38641098da2a817353c93dcb49043e38626a4ce2924f6353a69fc3810706115c0104d299a7e502c6a4823f1a51502e69f824528153d561548f54ac6b18ac342544189ba58d2702d283040131be35b85d70d7531b61c0966f004131a66368c6918dd31b6a208c6998d20b2415b8e0498d331c41598c6c845331a41148c50ac03129cb00566f89161162b1cc013000e055270ac3cd011a525269ece151a7956fe2858b84a92b3284a4a8b789ef7101c3394b858ac2407c5c2864c9c570b445ea4dd7acde353a5d2c61f0d3a3dea5c6cdd7171a091cadf4b8d971a08ec5d24d419c563502ab6d56d2c723182701cfab201d31f663e967318de0b047015673859a0ad46364c7d9a7a31f462856718032002c05f566f9bba08e45e556659c9a091c5e5526fa4de06ba715ce2b0476373a988c009262108a61149664acdb17fc7d7566b85b231baa97d52f2cd359a416782d118c159a664482d91acd599e2e7922aaccb3854166966398d208ec63a517f8146516a679c59322fd33a61888ce899730be498e4b0799e62c1c65c4cf3acc633cc1098ca8acc7085c10d8ca495ff2bf410b8afe85230304114829095072a0ca5252af88ea1a6a7abc15b22b533d62a38533255d33be2cf8f56995f33bc65782d505963292657ccf5058e32bab30c75d237b158c8de565f8fd622e47d451f582c647d2b2ec763104d596e1b8916ea7e31d8c9f848f18a2a23c2a82c4850cfd4b9622b84590cba0304a828798a4d7557c97251058146441288fc407223d3e960c78e17831205840ee4e138ec60d5a6ebcd491bae08e45e24e0ba5ee07f26f7cfeb201649aa15cc2b5057236226bac2330c5e06842a44d31864e34c405189451f4a251a698c96f1f4a25b25efc2471c252eb6096836502a92e565ef8bad1a6209045ca4bad848e08ec5d64bdf97be35d411c8dee9a5b2e4412082471a5934ee70b8d3b1c160ad46a64d3b859e0ae469d4e179c2e34f41618e028df7158437d51278e1a134489348a38a261c5c451565989ca18a481551378aae44da890c517065a4482910c3772441595e1769428a70f1a249c356558b6e00c41c556538126037a66eccdd160603b45fd565184ca3c82b27c5b504463afab26c563086d4b5607f92d499a314241d14b8380e62e0c66882391955592e2af90a0ac93142427a56478abe22b2307c5c50c1d591623a8d0cac87144c1fb5641a3ee001c96a55ff8faa1334aff52e7a5ce487ab1fc653017610dab1dc47f08ad58e66b382b71ab558be30a8e909513513c544562589f221aa441d1711105573eae782beaaab4d9caaa55f1818e)) (q (ReplayFast.packedGroup 6 0x41fa6cdc2471b3554d610e9534ac9f1d8cb5555f38052593a9c5c7652715448e07d9122a82b0bb4a0a53d980564f62338c50b2dd91036241840c8cdb19c43368675004216baa9fd1cd0cda19c4a9f80211f5d56ee086908a9d1f4ba4add4acf8b263a3a566cacf15991fa62b487e8926712544994ecb89da3b2a6cdc0851b3522561af88948123151404841ed80d207b2ae2c56f2be5467e2ab919e97f757145fd42f5a15a0bd484856fb8d8a465ab7cd02506023d02976cfab25d95bde0d0840b108d4f5680f93d4adeb028c76856f3855243ca0a9c1531a8d42567d58fd3035a42543b756df8a0a4d22959c451076a3d627d8c5571f563f4c9598fb0ab0719acac1563f8c9e575e24795cba9c2576aab7d0f32a4d3cb624b8f2c86f711ac335837aa9c3102c8128391091e0524ab748bb833a1d8c1bb95cb11765382a93c16103aa1f5ca934ffb854238a2669c66119a5228e37888a295631bc455846f58e2e1bd43728ffa96f7143c5508b7b2bae1d027fdcffb1f6d54c677a81930b5d45b67ac96dea1331bc4aeb8f990e821c645bd444188e60e9c8b6844101d21a241e7503fa6821bc41bf88a38a122a842b0903f0c9e1d7484c43d7a68243fc3788509094e15c438b91cd2a6243dc39f816d07ae3d7a178c7171f6e228c17886f58a121bd4302873ea393125cb1f50ed80fe182c8e490ecade3182c87656ef8cea3edab76c14f1a8d5bae1d69642add3557c4e256a78cd65a9ab73c6a71d155b963669018adc719d48e556e180c21154b2956df894e3bcc2af95999dea5662479c48f11e545ae38c902b1dea45aab6ec4a70a4e1004b6dc75b0a91541e85087671dea40aca8356d987321312a6cc5e11e76157ca6c50e98a66065487456d7829204cab6ac2811b595b4e22c8020872f0e5c262550b8922542a9b1c6230cb5129625280f0a56704d40d45121a80657dc0ce80d1274e076c0b087d723f200848408023029a59e236bceeb0dae362a876c07f093a578a864c653092e0a5c989820f0d6a182c797463f8eba1bcc196912122160d94864860521da1e14299863f0d524e9c69f902aa36f40ac9b14295abea0a5224fc16103ae422429981cb2b6a121c8db849f24d64accb3c56d1813a194c5864d518cd635429e2c60b27895b3e1338298ad9b182c28993c4ad970a3c6054e03abee380ca8d52358e2648d277cc5e11df15516236892f0cbe55143e356c982c601d40c856c78e26197c91a50138ac6404a8c7d369086a10dc1c9918eab7b56f4af64a258ab62892b62c4fb01c55b0e23d910cab2f13d42f29596a237446c34d56bb82825aeab60d5a11d8d3d8e3a18f630e8d5afe2df904a81c71c4c2b4921502b6038ab5ec28319a94a9e1b392a69d9f158c76783a108615aee36c9136a48711cc92156a18d5a0a7a6b7c0371add4da632b9368a4db49b4b50905ea423032c1d38465242123c623288f0ad6b46a4b5a96aead73156cb5bc47b115949b63b1926cad6b1c7477d56b382125ab2b58c3631be95abe1bb89d2ad5b46a41bb84f322c55aae1bb819d06ad5aa60cb9238ad4f031caa056a5882a10942a456a38302340272cc2751cb209e28ddc1dd2375117e1c1845ead4319d40104fd59faa5242b4fc5952d3d5a4e2cf9692ad3f4c8433f569da042472a3f7c135034a1fbcafc569ba42e0382841c1dd19c903260649082ad3315040e55697a1261dba961c141258535560638d54ad27169433f56858cb242ca8e0c0d523813ed606a8fb4acdb17d434c566187924ad2b10c50f26914fbe33193eea4db0d949364925924a2822b06c6632b07031c85d551581a2019aa4cc19719b30dd466c505586ee2222492cfbd124a331c4ca4925a27a1f9481694ef1355226e44d913c888b07644929054862b198c23680c70d2e111407a863306293ef60dc8a0490f31a5c43b887921963f4c7de8444a90f13fc5ae5333875e1a12940cfeb208149ce3a087150e1148e606283a708ce4842895c55706be1b4c89552298bae1d1a66cccd9207547463468e20a29306a486a80f8a17f22849fd505d8aae4fec84992eca08717c41d391489feb11cc85f4fa388ea3fd2701c0d5004136e63668fa29a6315449394d1d8a62150c2194bb7892e194c107933d0d7506e60dc896c91e3032c3854293a47257b20dcc1b90525200632095828f33101c23e928085270a4c3cc8551140e28246ab89aa8f330a4c3cc8551132a28240ce85011002282c8928a0d0ec63f641bb894502ce21a442a884f11e225144d591d9040e27b430b848f13f211ac6cc8dab06c60a62478ca0910d221544278a0b0a020d8407986531356476410390d313da1dac30b848f13f211ac6dc48018e2214040ce890f121a158c1b2864f24ce14748e88a0d13f21b341b8866b23161e5c94a89ed116611ac28a884f128a48a4191831a8f3323c43cc8551100124f66ee8d4f04763932400c575132a276c5038a090e220c9c4008a0d20ae3f641bb9621128a030423a92892bd61b3469880f3100b0d9cb3048018a023ea4459884f13a226aa3ccc8f1132a1e6450695f50f4b1e948d4479994121c44280819d0eba158c2a88371228221447f587970cba19aca4389f885270a4c3cc8805065a145c2a88575121a243c4ca8a071002282ca8d816106ee1c5c4a287a7111211d432e80c12a2a57ac42e88570146) (q (ReplayFast.packedGroup 6 0x5b7c2b390d10ffa44644ef89e10a0a21ec99089d70a3e27623fec56721a2146c2829321129625244a1887b2dfe250228dc1972312133c3ea851b2d01159e89d85668f9304bc9844567a69608d41b595550a223e5c11a836b27aa19c418e8d7101462f7421380bf1d2a0234ac4449f8ace467a18ec197205225320cac1b1052a0c740ca849f1fb6459cafe81d708c224e44c78995014615540a081a90fb21f6c41f87cb10fa49444cc80f9091a11ec4c8899309f6197c25a83c72a1d127e0ca849f131e26744ca874d24aa4acc26584fb114226447f587910cba49444cc865f18b6264a24fd34b24a2075c287855b29361614230849e832b06543ac8fdb03ae238a0cac23506d61f244ce874d1fc2076c49c899d0ab2129c2b6823524a23bcc0ca89988f9315640eb8f00893f075c0b0823506d61f24051952b2c82127a3e4c94d128625243a691b9217d065631c905d032a4d8c74a431d852a0c740d8449faa3a1ff218ec49f063a1f2474947fd8d022f6a3e4c1d703b6263c4cd893922fe265224fc31d046a0dac9b3870519fe075c4c7899b133a4fd44ca431d863a161a1e9c94b128625041e98948863b144411a81d703b6266c49c80a3063a434443d932113322644b7f8992863b266c4c7855906d626742ab874d1fba1b4c3b8836d11521f740d481af026a065418e91971ef21b0c1a841b1852a127c0d88a14892719c4aeb424b832e031449787c70f92207c7d585192d0106c60cb892109261ff40d8875922ce57f45068461129e15540d787db0f964ac20d8c7fd092627940cb823514420dac2ab824b141a05040d887df115653fc9288a1a849728842ac824b1e011ff60519092849714442b68197046a076c4a780a3233e1f6c3ef87fd1156494450d86392952417412586cd059e1d2c7bc970902ee2f42249c9e5143e124c0cb8a1f2c4e253c84b8a0d0ada144411a875d2e124004b7a4493832e2794b13894f212e28342ac80a30a22248c490856d046a28841b585570da6467cb4b87df143622ac3b8876f0e9618ccb848671092643845eb95cb1406119c4fb449f93ca0a5424f8a1483a34cdc0e8449f933e075c7d8849f1fb6286c5108587141a53fc36c8141115221044f481a313ed3ec60eb8a1f0b0e3ec2675ca031dc627da418c55f295d1106338916c863b142cb7d9016852b110414a80f3063a20c48ce8a1519d6283c50289dd032e43e4ac787d4906320c48ce48158e263ea440a95a4906343fc09a8a15032e133c8c487d521790c7622089dd052a065c5088831052a11045088a1513ba0c9c0cb84cf23120c7428d87d5217a43c409a906d0a0640944f7519d942644c450a44418f5e1102267c373099d44664f09627127d43a60ed909712951d6694d87589ce3065c73890f8a0db4624b3f4b7b8e1e2dea738d1890fa9110622082948e531c445bd44418882278c89889e48ccf110c3ea44419ce21ca489d851120da11048988a1906e6199c9908a00a0db44c448f891d143a0dcc91a90e90cba19ac88c8a008e531ca49289093136a3da4672887b0302437c4fb4e71a0da39c489dd251227539c6738906c88830dcc9a584409ce3576c8988a1d06e60c9c738506da0da576c90e4729ad6e1ca289dd13124ba2862849d34b129d41b619289b48acf424c89d44d58ace197c90f906d09aa20cc45a919cad6f0c9c50f55db836a0de2394c1971442287c7d886d30e22418c3f187e5226e213c09a8729204a140c4fb551d8cc219ac4fe5409880e576a1a9cef506a523fe7f588fe88835c644a54295852a1102675c3671fcd20c684b8a048a3f11cc67543d38e1e197c1e983a70a3d0f4e38785690be220c41d383d2a5671b6489dc5571f3d446625386710f5a5b0c2a392b28883110450989dd1222265c4898a150aae0dc42b98161238e22c40ce8fd31f3e1b3436986d91422281428b84a7223244e42af8f4123d23bcca83916b09ea1d0ca8e873f0bb60ee288cca130db2281425386d31422145c366819d0ae6244c488855f23d23bcc0bb916b0e8543a638894091f623f1c5058b7b13c53f1e2ab8fc69f631c444f28a0d16f70c9c8c64441a23215b4663899d133e263c4cd87130a22155c1b8874d227622c445988b51f563f4cb5d911d10661dcc7cf89950c661b342ac8fb10dc243a45bd809d070a5b744cc934b1e825adc49c89910882264a24fc1d70b0e127a88cc7212e2e075c2c3940922315c5e4ce899f2e2e263ab8cc94d127e253c7eec5570da63f72b8bc5570da60dc47ee4f319e66091c7264f1f9e623c7ab8ac6cd0da242b449257139e4252ca971d2e32ad941f60ee8cf6a0771c3c81d907d13a15c4608a811103155c3e70682c11a9d534e03f94d2ae1b1eb44a24c6d804203546368dbeae172cec0748c16894b028c25281a8931b4cbc4c657098abe4c3ab83c2dd21e55c162af8924ae0719d4b748c84ad675acc82b54bd852e02eca5e5701890e24c2b3cc1352cf15bfe2328ceb8be233aa890c75d06ca4482b7ec37724d95a5e31c9697233d5bb62009602a08711b48214c2d985a30ac67994390cfd5aae4008430a23314440b081d71a32340488c8704a70f1414990802099d7197c34c887721963fac67551778be2391a1a9d27906a50f2e8bb83ca9e5b02cc796471f8bbe1c7a83fc5b1270d11de015847697bf02145ef42fd85fa) (ReplayFast.packedGroup 6 0x38a49a98c2724fe2f749c081df9d222d5c6f180e925020f24ab1841f1d1504ee6b8828d02763a442da81df1bda0e3c6d682170b7a2f747b392a3269916f6213842d201a3a2a1c7ce9705124e1461341df9ae221841468e971c524d4c61393ab2af104ee09d8ded2bb2261474b413b9c520a3474b9353184e25e49bf9578800b3c8c78e81df06fa16f41c7800503ea04ec0bd8c8c92f30a346b888611c521aac31290110ac607a42df8acb16ae268410a904b1b5a316c2ee80212dee3cca430c28d1d2e38a411a826b04a6194c5ee8ded1ece1f0478e82892bb2309c4e38e912be62d5c35ec10505410a3674b8e291d2a0a3411a86bd10c237b411d8d71272a164c9c195d890c308d44309395087616546d68ec12609164610d8e6f20120b7c2c88c8c90c33a546b88247263a2f7235ec28d046a3a5c74a86191c522d5c43089791bda07841208bdd00862a2c74885b10ba63c8474195631d8a00ac9118225286e07f47378e9905be1af472e497996ae3a54714843b1b5a25e474885b10d1208747628fbf17ba4dbc3179016a6df009410e855f083a3cbc74583bb01de4ad280bce29087636b45648acb068a405a4bcce29087636b45458f21086a1abc982810d053921865ab828d046a3a5c74a8e291ae216e41238bdd10c236b410a89791d223b147dfcfbf260925e674b821500a63a54146823b1bda091c5ee8235260a38a4013cfbf01fe02344bc80269f7f01147c440279d163a5474193d9078a20948c887bb004e32324bcc0ff0d5e0a7a430ce95051a35c411d8ded048e2f742dc82351d2e4e247488de30d1221846138ec508423a2c8df86b112f13b165ab8fbf1d050a3674b8e951c523b24748907f10de3c8c9b7828d16ae4e046d695d910e34e8c12685cf0ba2268474c8e8304363b14737900919190a369b78e9720fe21c43e1886f1e4621945648acb2a3e3a0c9f58dad2a6a3a2caec828d0822107430753eb9c5210ec7908ded04c62f74043802501594dbe74b907f10e21f0c4378f1d1c5235c4af98b5726de37b41448c271ece4f545ee4f67805e3d9a9eac05725aa316c46a536fa0fe21bc78e8d712be62d5c714936f1b5a085cad6828f17ba309c1289122a6df35c4af9938116ad4d8e128924c8b23397476286bd0b214cdeaba80370c37186c1c5531d822200e477e4ec99d2e3b249c48dac9d9338a4147828d184e3b2473e4985938e2612806d00d1d054c5e11a8200a60b0a3c61352b3a246309a958c2570bcd2a061f88a80a55b0eec040529b86223972940c025010a55248c980a6a43b172c702503d9dc619fa7dfd5632a3e3efc8bf460f868a39f22ddc769109a40f430782011e420eec15887210de6011c7418e990b7632328cec7bd010e51a288cc1091a012a063519118822700e40898a80a3131a3c74543ed9ae22d5c5648acb1bc6085410f86af1b5a39bc1f69448a2ff1a249b750f1a1e218ea016c0870c3a323431d802d1e5145e62e58265272945b6126917ca2b303bc792513b87860e2a88cc5d7109943c630e8deca1d30f0c2d98f24a1a316c4ae14f31810e02147988deca17f42bc74550bd823634024bcc43f12f142be0908d00a12709946f1504b96ae35c46f182150b7e412c6d6506d842e3a4282ec6c72609018e39a8062a0530a046135017851a39f27f0d4d513213ec610389ac9e634d4c6134ed1889e3bea764d39d1a013a4e1b98a149ce353a44bb4cff9b5a0a3c74b4cfdaac63a42669c55d28412f461298bd092f719844bd4bdb97b6030c065894297b724e4063899297a30a246f64b85a73a309a4c2c289184d25ee4c2866312f52dee9ba8dac93d324d4062896a915725cc368896c907739bc6b893eb043e4dd45ab4815acc631423fec55729191f7e0398cfc8a3708d414f42958e9a5a249fd424b846a353c5e58f311bad06c631c874d0ee64a044504195832a0a540d8824b0a36265c3ae83730fbe283c4ee881513591f7e4ee82351b164c744d681ef06f235da333c47f080e5304850458586ea45e4470451b849606540d8829502c2146c3338585135a1c4c82c91391ac20db406089fb040e19ac3c8d0af0f2d161633389dd140a05045bd8a11128e028c2aa85730ac608d43ae905906da1c4c3c88585053e2ad45e5931718ed1e4641d88431fd61f7c95687928ccf2774502814103aa251c051945b035228443ea87d91fd620fc0ea8555046a1d742c28fa9141d16166c586cd096e13ec4f7860b0acf0a648ac451b832a05841258913122219c42b3851b0fae161487f8149004606748b84585922624440b08ec88a370a5411a81950a16092c5c284a70362414c28d829f080e334c5074567852a06540ea8947014608d4285824b170a15cc3ae851b2e123b4228dc64f128e028c2538573046a1d748299709081610245ce8beb047608cc5da424b83620654509874d13ba092c50292552566132c27d88a113de3fac3c8865d18b619ac4fd424b832a0a5411a836b13ba142c2af89ad1c1650720cac1b1052a06542b3824b22ce143c11a9251269211ec2c2851b13be24fc4ec80c52a89146e28d8e71128916167ed93d50eb243fc37881eb11f605dc15c424b8ace1ff49a5819721a224942aa824b22320f4e0518667035d092e492855d032e22ac2888925032e068ca4d858508c20f4c84b824b13fd22aeade90e88ffb)))) (q (q (ReplayFast.packedGroup 6 0x1bcc2fc4027804e1cd41468dad1d2e11dc128829c8e6b1cd46d68ded01fe40a239ac027054100de31485df0f3619ea013c037051a36b474b802708ef03fc9824027851a3a5c74a808d04a2496c05f8d71008a00e42dc8e8316ae08540298ec51d221abc7458477004e309a01bd5d90d4a3a5401b8e908d7b10647b6463b8a26578c7eb93328c1f3ca483f45fd8bfa3a041e48b508bfb0f0c1e28b548b23164474645d38b7a354c15b8c568b7b0ad41668c7a87bf0f7c7434201841608242c98007040116ee2ea85b50bf6205c9a640118412082c00893a08b2335ac11d8de88847129cb2443f389be51221efcde7047635a21c7c62b23690e2eb858bba8203040435d437d915625d2145c59f2bcd089697c874683e717147a341f18ae6587a0f1d14303a507862ef8684815f301c61182c117e502ae17c8a88800302ac00080ae83bf139429f87a08277009403840a7aa4235b2031c0810a2e3c6a02ac5dd0e7a018a016c0e701b500ae0f48ef4800b38a409d80050d42187c016917904ca172c5ab865b00aa3a44015821d040236b400390c2805738a409d80050d4200b413285cb0c3e196c02a8e9122f22d5c9928bdd1e6200940158dad00a6077c20f8e8b01de0f24053919300e1077e714813b000a00b413291790d42172c30f865b00aa3a449928bdd1e623a0cab185b31e4a039c14f40558bae16ea016c13b1c5200143508ac9159635c4016883b00aa2d5c9ba8dad042e3a442df83df1ebe4c9c1f98735039305cc27a40ad84723d9a02acd710c3e1a8403482151bc6412c6d685d7138e40f2016cd71000a04ec714802d16ae02b474580551bda07245ee802f04723d9c3e08f1d1d7e07cc2da8e831d220fac7af41c9a6ea36b4814826b22450156002813b1c522b24565825326a649fc7998055184e2f740418563085203ac0958e8321d23a42056c005027638a45648acb083e109c2118e8317ba01546f682391ece4a8c0f940558c3e1a841298d750eba1d8c72b865a805b38a4034802d1b5a01546f682810716309a02ac005027638a45648acb03d2094c9a9927f1e6618bc6138bdd003a025c0ef85bf0bae4684095402d80d204ec0028e290bc650cc203802d26aa0832016ce29000a04ec2f194330d42109c811847917ba309cb5f81de800b04ec7148e95000a3a442d8803717ba015405681e116ae4dd46d6821b1cde072474584350d1e174479093a328a208d40168dec839304ec71481e103922d5a0f0c0ad02760014748821d271a36b2056c0551c5204ec74a80051d2200dc2d880ad16ae4dd401e8dad0baa072474584350d1e174479093a3046a37b430e82810c76309c437810500ae219404083bb0bf90726353811f054102b6714813b1d2a0014748803717ba16c401280ad1b5a0724745868f01de59820e4c0051d2202b46d68e2902763a5401b8bdd15922b2c0e48c27010a03a48688e8308221074140828b0c1e37b20e4ce2902761a9c74a80051d2200dc5ee802500aa2b2456595bb2bc245b46f685d30f823c8ca8f827f1d0639f4208841d03921e742a440ada71a04ea02ac0051d2204ec6b880551bc6085c5bd40559c5204ec74a80051d2200dc5ee802f048e56b43f987c31ece02b40578ded010a309c02a8e8b01de2d5c6809375273a36b40c08e7d062639ba02ac6a72b763b44af085df235100de2d8828d1bda078430e80371ae2010c1318055286e07f47908e991d060df40f18b5726ea36b42ea859083c73c8474182252a3e39bc40d900905be202464681e31cb9015601b8d7104c60a346f6805516ae4dd46d682812565015601b8d7104c6010c0158dad051a37b41408f89184d00ae03485e3036608347908c27009e3a0cab1951f005620943dd807101ce03b4b73829c806f0a346f6861d047600dc5ab93751b5a085c9ba8dad0baa0a346f6823b0c3a16c41408c2700ae4b542278e8b0d1e18ec4378f1d10ca3ba40f885fb00663234193817b1cdd00de2d895f30fe61fd441187b12a3e18ec741868f08423a2a002ce95027638a435285d7271236b41c78bdd000a21344308e29027617143db8ded0482021c0128f1f0ba5001601b8e2902764e246d6838f0d4a35c410a8b57000a37b413d8281184e041414e4005a71236b401b8d71042a2d5c714813b071e2f740178e95048e20ec2eb86a51df61af46138ee300aa021430880ad0b861f040028e82806f38a409d93891b5a0e3c5ee85d70d4a3a5401b8d710b8a21343db8ded0b7a21865ab8a8107d610d22dec053004a16f43e085d28f6f09343158e048ba7021c12080ac8b7b0eec79187b72caa20e474183e31d1500de714813b271236b41c78bdd0bae1a9474a8247005e56b43f987c31ece02bc0568ded010a3bec613844f2c8e3a2c21a80ef267a2d5a002c03700090e3e1468ded20520a346f6838b9a024e7413f8e7c851b18ac9b1413b9d923a44714828d027645e45ab8265264a3c845ee8e832ac63cc42d98f2522b2039cb508e8a82770a3474b8e291ae204ec7648e91071636b42de8c2726a637b411c8bdd084e10b41c78e8b1d06208c34683c310ce51722dec38b19fd0e3e2da8427085a3a2c741803722750e2e74b8ec91d22174c6b885b502760a34714838f1bda08e45ee8427085a3a2c741868d006e0f0c1c5882310ce0a242fe8c2727aa378a1c7cec9051a) (q (ReplayFast.packedGroup 6 0x56c91c8527234904de064855b0a22160c2309321200255c443d896912d627a44bb8b33074e111c41b87eb06ea5492064c55b2112254204fc5112642156c2c1846120024224ab8887b0e42127c28f809f1bb62dec06489410be257d4070829f17b6306a064c0c9093e027c433851f0ab614442c1846126424004ab8887b0ada0d640cb875716f61c846ed95f501e6028ca5d89d913d6425c2f88b51124903261b2809f90ce147c0cb849f0ab614442c1846126424224ab8887b06b22dfc4d0836b046a027c4a08943127e230c45f894d28fe22540648944813f065c2b587210e5e28044ec89eb120a2424574855727ea1b4c28185f112f2056c38889250e4e44ac7d58aeb226e223c290874f0ea206bc31b8137027a41ec04f83a90756411a397cb5311420314452819713ea275c2ab86d3064e1dc43b785250e5d26865bf851f0ab61444990957110f626844a089430be2536a4d0cb7f0a3e219c2ad85110b061184990887b06b252fca5d8a01134227aa5bfc51f0ab614442c1846126424004ab8887b16f725244f889fd16ab03144524b51a61e0a7c5e1451f8a2240042ad9089133221ec4c89321132655c48218938893f219c2ba8359032a219c43d855b2ae2422428890012642147c0cb849f1286253c3878584893f2d54433887b0ab655c4844851120024c8428f858308c20d941ac94bf16a2280c5008acb093d2d460628b512a8a28825aac8670aea0d640ca851126424004433855b2ae2252443d90890a3e0d9450d835914322b2c24f94be8a3f24e44c889931332147c4cf48a5874e140c2b5815b0e222eac45248678ab61444ab8893510f625a480089712642219a5a9d0fb25e256da5a8d19f21aa24ba4d0c5f113412cce738897096330de41ab4b0385fe4e643a24af1828e04ca577c3a525c92bae2ab909493a3274449d48ff88f6101c92048398e9a20e447f887695d30c9c4ec4acb8e425c524d0d19f291636da4c2c5f11c8925f6a8e93f6914f2c0c66f82231941207e1b9899c8dab252c4a286d5127d1cbe236881f111e466c4be872681931b4c0cb85570be21194393872f111e22443ec88a7226e06bc3b8813d026e03224bec6891ce525e63f188910e4e466c2f8899113d6065c90f4871a2fa4b32433d04312d50a561b1829501e521861ca96429073197c23693be904711b4aae43ed81de2daa0acc159128501c62a9946e80a32ba4578823b15d50016714800522320a82002ce2905362d5c1f68e8b10723a441e48e29184e208c0288005046a09946b88de32be64e4c03848399c520a6c0028c2704a637b49c496d487db2d5c7148c27104600141f688390546424c49d43ed96ae38a40028c2710460fb474b883917a20a8a41cd0af1c510fb6714800510c20a8c49d826507d9208e00280ed01d2208a309c3bb0c25208e5ee84271d1501c6002883900e22f7401493251ae117f62fe882290cb187c7c348638c4a096490e481d903a2bba430c61f0bae54147af485f81f64d42426c92512f920ee2b88344904b3a4c4cb48239d0a2d4c1e38e7e903b2ccc11c8b1890371424372873e902f0e041c196d28feb18943fa480987d600fc30891db02d62b3a3fac75d1ae9130e2618fd08fe7171cac04065ac622dfa002c00500ca1fcc21d8e2880cb38a4002938d00c910fe1238bdc80cb3a5c00287f31ae23a5440487f51d2a3a5c30c89af00ca1ac421f80f304a2454c5ee443f846a091c14c811917b9019674b89c725161abc61380651d16117421f89a8901300149c493811bc51fd634493891d211fce7148005271a37b474b8d01050e0a245c28e7c814f54dc025944f014d1f3e72b86811dc63d223dfc0072c791a8e11a8232853b1a8c14e47bb89e63c0a3dcc3911e1d1ed6046825724b51e76131922a8e6f379c9958bd68c7b1d5c95b45fb9982205ca9a45d584c6496a14ec5d71da101be014806f198100160028e2883e700f4a14413b8e621cdc3e78062817f08d405f402782664202012c533199900160138dad17ba451c09d800503e63a542fd8d7101ce26bc4d6829d046a09346f680870502309c0828b57004a17549cb87b4853b03cc14e8639136517ee01795ad0fe61ee44d789ad0baa2d5c082811f184e2f7c74545d581ce014c038846f217d07ce1508005804e2f7474a8005052e03cc12397131ae10016343813b0e42451c0138bdd1b5a3a540f98d710fea1eec74885d50b6217ec431885f103a24ec2d88005014621c487841f38d0e1c8412385bb1d221abc30589ad12763a2c23889a68277451c0138bdd1b5a3a5431e879d054226bc09d8b5703e6047c8c48e908277009407389b1103604ec3da87bf103a59547418f21046a09346f6808701511e7631e9147004e2f746d68e951ae256b43f987b91012039c4d8881b0f3a04ee029813a90370eeca64962e90130a8431ed147004e2f7474a863d1ae2202414b971290133a540138bdd228e18f46b889b10fea1eecb51803d1b5a39bc641965725351fd65ee8b57000a24ec05180ef13423a2c12686a72bb118f63438005048e56b42dc87f50f6226b44d891530c7a1d443b48fb9214a1b349d8885b13451e7685e8b5683e717140f9879c8f771a942e2879da74657623cdc1ff03fa1654941478d8a12144c79747358a621e322fcc531235911de29991e083a705840e9429d8f0a) (ReplayFast.packedGroup 6 0x367c62d866313f50a8e15183631366054c38b857105360bf410393891b450a8e1b180f302a61c5c1968517054615c41ac829b0eb20b943a286cd0df20bf44aa836f05d10bf628b832d0e8a0bfc44a88bf19c50ba60cb82e91ff2281a174c6390ede3f340dc42e58ae20a8c0a9871706c61d6414d80f3065a17ac9c482e50df20bfc696952312aa197417e42e5a71217ac2b882a302a61c5c1b18759053603cc17287a70cba04ac17482fd12aa0dbc51342fd832e0bf49688a0685fb18e40dc8ec710ae21f434942e986c60a6c079851705fa22ac19c836f1a810b961b180f306b20db419888ab05ca25c44b682e911210b96196851706b2065c17283091606063c0ab92131e22214476381b891570cb428b815105fa0c223acc29b0a9e03cc1968517133225444c486390eb2400c4c8807f11561a0c44a88bf89ce5122455c9891332081c14d93891b3a04ac62d8d9f0cc6264a174c5291ff10b9e27c937c85cb04d40a891691ff225b2151c16102a6145c196871724ee2294a8d836306ee40748b180f3054645f4b2782e705d20b94afc8745224604ac5c648a583d607a4b274895865a145c3a2830105fe57e49c08ce2912707a492c88929123153431c8ee51d8d22362a78fd489a7101c26947f788d2198c6f5415382a652fa113c32923b217dc03688970fee089a179ced305e6588a41cd1d91365092e390824b297d201e0ea81610a16054484897072a4d1f6624b924482a7054c50e824b82a6027c3ec824b142625d42a8850120aa253406080a3286211c4235847513ea280430b8a188fb3054c04f8a1312ea43644ce41538fb2054c4b947d98fb2415c403482983120c8ca4747d9900e027c0ea9055018206743b187d9294a214486581530ae224d4414896d094e157cb7c90a10a9225a4b76896a9053529442a884f0a021b448698954900f1f640a98359294a2144788895120c614a43edcfb90d9a216c45547d982a60b7604f896e84975acc1254153813e155c16e8a1102a6266c7ec894b20aa028c25b80c1142e57ac235847113fe185c4f9415385ba246c48c809f14221d8c0ad87d912964b4c50484a70a165be40a9855f13e6199c27f87db13fd1f660cb84b7233e285c3ea8f11036e487c060941113fd134e33a84d318be548a16ec2350ec615c404f835905ba1f647ec819d20aa03044038839105206e241cd4a510a63f4c7758fab10a2432c2ab946f0a52149439781af013a1a44247847d128239544a14807846a1d8c3ec819d013e3f642b889470146201c5028829894e0544285855f20321524174862f2c9d201e04f855706b213f436888071f563f4c7d948079122434c4d647d985ba1f6440388291071219e366885b153520e61ac94a510aa213c24b88392df226448ec8988907352944298fd31dd63eac2ab8a9b132a3ee43488529201d20a686c87d8900f1f641ac94a510a63eaca63893901461cbc0d48529026a3ee4366908715351f6604f8997227a1f9481694ef13591a4627e86d10d2212ca16ec2350fb23f640b091a92d5a554426f829f2c9e0b7417382e5031e448c6eb47d98aae0d6440387d921b2266431c88291322238ca5288531fa61dbc79a8a9a8fb31f64403c09f06b2283c4cb8639227a1f8c7e9876f15961b442af8a048497092c82b47db81964572125c2352d5a554407e80cd0496593a3ecd0d90eb3266425b893884970b941254751814649ba25bc557096d1d3e1948e188e5f155ca5292ed10a51b6e1948e768d2b141cb6c46378c723b94a52455580e6345228fc2851bb90e5e283839689a719d4ad187aa896f34c44298fab1fa65a3224fc9d9018e24fa1dfc0a316f10eae24d95ee8753498c3ea4137842e2cba064c6af0e81027e09b80c9013e144499090010ab64224ab8887b0ec60ea44a089391292250c4a581970e2e48421d4c1370ec6032404f85112642156c8449571075227fc4c9960b2396065c0ad8bdb06da19740db87e7100655044d443a990f6156c84485112642032409b87630b061184ab8856d06b20ea438b960b17b60cd41d58197297648e4a0c80f309a61324afa8363234a27d44eb84010db6152425389ec875704dc3b183a923961974b05836d0ab64224ab8851126422f6c43d8991217620dc403954113110ea643d855b211214448009321013e032409b87630752160c230835913e6266c0cb94bb16a6056c91c80f30faa1c3438d95f506c64b9c50e84fb0aae24940d681352a850ea650b899913e227f438b96a8827b26644f889fd032e04f209bc0c9013e156c288858308c24c84ab8887b026e0ea44a08943129e23044a583a7236225343ac894509465b121d4c0c9026e065c04f855b0a22160c230932110f60d641d48a0313fe27ac48383ab140257d41b2875901e627644fc80a30946050427d9149111a0efc07143ab8a224c8480080c9075227f45018fdf026d0ea606481370ab614442c184610aea0d64a5d80f306c6065209ed5832346238209bc0c9013e156c288858308c24c8480090892ae221ec2ba8359127226444cd88e3132626644cf865f026e57d43ae83650eb203cc4c78995014615540a084fb229206a43ec87db107e21f425b84b50d9a0f1c34a90b2826f267c1ac899d032a20e4a5f40c9813e1444990855b0b061184ab8887b019204dc4b9893512d225ac4f487170ec6))) (q (ReplayFast.packedGroup 6 0x7941834d6980463daca8a4d538aee11bc2fa90a2937705044dd45658aa211c4882856499ff4a1c6764ceb8c2a1454a814cdf82762c1a666c6891c7533062b993852d325122641d2bb189523d638c88f498f7308c0794c5f89be1c6c7c14c578c3a3c5c1154c2386b65a0a603c4a72c951b26b7486c88ca3154442446098ca20a5c24b80bb0e6a18225f9c60b20a12f462b18fb509c642825dbc4852dd52eae23785f122212e1614b93b502a6194c05d820f092e1aec63794452ae60e4c1bb93f096ff5a1c5064b7b8bd64aba5aed12512392d4e63688c496a3449450e4b17990639ba581c0c708d65842485c361294a215442788531fa614042a886d10eda41fc3924871921621c46fa497d8d0e25f22ddc2170b751f6e1c187da95d7027c748476fa6ae1dba574c1531edd1f6614b87d88b7b0b1c2de4ae782a60652565c5b122fd2ac628a94d29533144ca85481b8e2a206a513c80f2b7d26860a9908e8617054c185430d82a60c32183c153060d0c160a9830486d7054c1b5497982a647aa484c15327d9230e0a995ae917f027ca9948ab82a6481244ac1531e8522462b7950690f313948b548678b263b3a42dc73115cd20a60ea9144900f054ca3647db8ce253823b7c6712c7d1d6e10e92b483271d9c0c9475989d65962397c2cf2cd51a4638c90fc896f075498044a58ac22ac21e9c09f1cf90d961b896a686c70d7cb5d409589d20252184c297176d0bd6770954085e702f4449415386ca054a151c40708f23b8c54c88ac8497203c50341b18c16442a0d4c40708fe52bc963910682a7027c0a981a91425054e0d881a902a628820d8c24b03520d641b180f312ea26742a8819703620f4c4a641b1835225d4125899d032e0dd42a881b10546287438793030b0a214450093db281a122c32e80c1237d0a8e0d48975049626741ba832d035206c41ac9169026a43b49bc89f4849706a41ac824b06c603cc4ba8a1d0aa21c3c1b882f305462532179c24b0352287438789750aa20bcc6b089f523162802151c0a305464c0a125c1a906b20d8c079891f123a25d4a8d871306e22534051855105463b1c12542a390a2214c7f58fab2c121e4a125ccbf141506a60d4824b02a6027c50a41a98496027c4b7824b013e06a450882a3140a0544285809f14220d641b896e51f8d0a8e1ac86d106e23f1a0d4c24b035212dc04f913112dd06a612594bf0362027c4b7832d0a2e2444489831b128e028c2ab8161046a0d641b891c7116222d47d58fd30f9612940d48f9f0182031c09a86cd111227ec0c78331080e11f4184845909de2c0a0e8c16103a23b72125c15304960bd44cf854f03620d641b18921124603cc4bb81970546287ca52872f10a2214c4a790cb1f563bac7e986bf035e04d404e84970d222834253850b0abe40643ad86712df21b3433389f71f72280c29294e48547054c12582f505450c6665f8a0c85eb1d341ac831905ea1f6c4b942f597a60bd218cc2f517a63fa465f896c85eb1d34125835905ea266c4338fb885eb32fc174899484970d8c17a815306b203cc4bb824b129e0c6450f94a50e5e214c2948fd31f7201c4366885b14190c6628b832d01e6028c0b08cbf141a3b1c429885d1f56433c0d481352bf201a407995e9094a11ac23880c119d5092e4918921280605840ce917103aa0bcc6b0951b100e1f5c12589f71406287c506802308c61c44368814d10510bd631b81510a161d341ac82f52dca3ee217ac63702a61d6417a819d0a9e06c448d891912965be43d689f313fe4eb4238831885eb05840ea855f05e91d6665f863785d206e203dc297016e01ea28fd6651a9d134e4508def11510a565da82471a7101ee24e807a8363027c0d88a130362054c04f8295142912de04f8996853f14cc84f429583620b7404f81b1052a283a0d8c1530362288414f81b1143226744ba84b7143a2c5c43444b7997e282c180cb171d8d0a7e0a981b1144206c450c81b1096e2874280870f12ea0d8c2a8866101e60c0414f894d1c9e11d40519295179650c42f3851e8603247448f88072bee35840608300896f247c48e89752a361544424894c8603282c17ed09d1401092e3eb8c6d210106c6125815303620bf41808999226225c2180c15304960bf43a681b10a9e0d64180836301e618e4a7388a11fd63f8c4a8430182a6092c14a82fd83620a8e4cf8977032e32fc9688a0c83630a8c0d88cbf05d2281a0d8c54f06b206c2174c4f922490a8e1518a1a84970ba40a982fd0e9a0c04280824b12e24ef44cc424b8e9a153c1ac836304950c064b9899b05ff0dcc72942fd86b2287c4bb8a1b0a020d8c7fe80f310a618e47e9876f0da22b2c2af81b885d3054c1748359142e286c4b885010e9a2234368970515950ba60a9854f06b20a8c0d8c363036203ca172d68929cd0a8e2a7835912ee0d8c0798639096e253cafb8d6105e6030455e8a0312fa21e2125c63701e5054e125809f0546054c5088911122622720a9c2a3013e054c28b832d0e2e54ec65f8fef06020b9417491bb276a227447188c912020b9c5ae846108c6134c48342e9801a003c44e42e58e2e0cb47f7851702c249dc0c6818f113a075400a800d01010a8e125809f054628444d682e506c61c5c2b8829b05f90b9604f82a3141e0d8c0798a130c723ec414d93891b3a46cc2df812b0c22) (q (ReplayFast.packedGroup 6 0x29c387814d063e250c8c58940863f05840ea8882814f15442db870f0eba158c18f918b0ac60084a01875d033a054c0b0894303aa1f5c8b890812a4e441c1b8818927c626a481d89fd0c9e52f48e980f30c5e1bac0538b8a863f1c3c0109403033a25044f595f72a4e0dc433580c127c61e5ca4189a7080222cc103906f205a0c7a2dbc9ff2c3627ca18dc0710ed20c6c46291ff20725b044a4413f89f215d484e865f08d2030494a836d111103e62a895a10aed01c607c80711442287c09f90d713c904fe038813f02a2186c03880f902b2288450f94a510aa213c88e813f0b6e280c0a8850b033a11c449190150f5a17c450d45b782a216dc30dd02513ed16de50f90b5136904fe0388a2101f2287ca528855109e140450686d121a626d2038c07102b203e42a885b7143a1c3c434837b10a228047f583710c361e5c09f89f48c3715441bd8a01123e06741b88ff50f5a28622dbc07102b203e4b2d819d0aa20dec4ff85b713e633247a084792926301a2dbc4ff16a10ba62f580f1891e3442038c0f902b215440788071143a1c3c434837b10a228047f583710f2e04fe32e8c5a80e30eec2a8874d05d21c3ca52885110a63fac7e99185037245848aa86d100e204fc3b6890b0b6e186a174c2e9141103c607c81590aa20b9c8a08855109e03c450e883913e903c62a8857505ce450442e90cf10aa213c4298fd310a23fac073874d0c921c3c8b7918506da222406081b922c2455403886d112160694392886f1e46547c078464985ce2d420acc0f902b21924491879389a6253a324c15901f22d4c26986488ee733243ed44d3833a05840ea87d7265e1f848b8802328060cba0acc0f902c215445a98159143e253c5068319033a07543eb917114061c4439489e5028e500c4fb90810046118c0a68ded0311056626981591ac219264a5965b129905660dc8159143a25340a3872913c50566889815889a70b9c2698d61224a2532269c55109a628744fa96171401134e0ac91130371056626981591295134eafd849386da471a18ccd61129d06ae3888d5e81f303e432883190356248c51089e5033a0d7c9618a0d0f5a280c25389230a2e05842b984930c9227da249c55108d615f442890cb10a6031c253819d0ae6395429384010abe5b6a0d5c31901f219440ce8493035606e4269891f0f59134e0ce851709a61eb231bc4ff2249134e1bf912509fe4f1448141ab8aa213e4763885110a63fac7d58eeb05d2278c0a08c23096a03cc1c283710e261e4c29496d10355124e18c80f90ca2154431b849306f62802249c551101a0dec3a680210aa227641af8371224a134c27f877313d618cc249480d86f627e231bc55106f613de4ec92c314010c6607c86510a2e05842a88b53063228844a789e503aa57dcafd8d610c6e0d7c4da8cc101820db45018a0d064a081c0a084f70db21494947882f1caa210c4fb880d00fe0b6ca1581ef29ad0c665a980f90ca20c6446a819d1ac25c3246ac4f91ac224fc92a894c86332d4c07c86510a2e05842b98551063223d40ea8943128a129c46a48f58632145c0b085730aa206e4253863712862356389918b1282192647a8dee8c6f06748b881610fae44e482c8d69265e1f844c688d5004605ec08290f306620d0ca1e43198632075449f92c312990c660b0905922720db40608319140219ac38989b30acb0bd43cb431982c244e4060905906da13e43a6925513b219ac9a382f5134503e65f986510c6e500c49183190aca32fc4fb8a0d2afa4c8c07c45658a2e182c93a807d00ee008c06b840f235d03e6a01815313ee11c444880f88633192418c40f988e226d40368565040e03cc07c90ab08fa194c9c68e531b55224649181610182036406b8023029a51e4afc46499d8e21748678a0308d6192444889f68c9311ac763885d219e214c775832d0a2e058432486cd251e04d4afc806926191926305846b11ee13bc324930c912326d43f7c06d261918de65f94030aa218dc50583711d8e444c389837b0f2e2174500865d219e42ac48f81610182036406b8023029a57e4034807d296a27d21bdc0c706f5194628b87ef16f606740b085730ca2286c4918a2113ca34c423a92c310a2283486584a70abe3bcc43c8891084625f46658a028ca32dec3f78e5d0ca2277c50c835f06e2449426992c109fe1b347a089f08ca319445bd4e5d8aa221245bfca0713be4b0c50c4b7b8fde15445bd894d129e24fc4a4874d06be13dc4a28371238e1c4c458932d1fa6250497d877096f7145c0b081d51ac233043408b7b143626d44be923e96f71a040ea951d1a2d1fbe5f98cbf0aa21fbc27c96948fdf2fcc18d8cbf02a605842a8914110a2217442b8feb219e21f45bf8e5d1436288423a8ffb0fde21fc366876b16f6442272ed1251f5228625f9c31b197e25144a682e9129d0c6e196851718da0c6a14bc29717e5394e04e81a5086a0e148a747db8a2a1dbc247855f07223d043ed84332926533cb844def891e157c1c88f410fb61b94b554ded864644442fb89b49bd74c549e04de9929627cc50f89ff275a11c406395909bcf3b4c0a892532c4535a6769814900fe4b240b081d5265e142c3eb8d68828f01fc769851502c207543eb814d028e35a26f1c469120e3cd26dbc72913b135a66608d689b3b5214a6489f09adb11ac4fe4d6b83d6) (ReplayFast.packedGroup 6 0x415406084751a622174867892f01e6215c43e88531f56214486588a5027e1c5c80e865d06ee567c28b81610ae6057407b869900d206e42f584f70366355422386c90a4e0e94910964f09ea0fec1ac825521f2288c4d1415d81f6035c23a80e70aea415438b901d0a2e05842b98f3b094213d41508aa6827f1c5c80e816127d2054ca01832d244237d499882ab027e4bf490b814d03ee1bdc186413f865a145c77d96530bae015c43a40d781f602842a88921141a286c32884f908ea1d742bc88531f56035c4f28141054e43d407986cd2d09035e09f80fb0142248432886f302a61d74491819d02ba035c501415d960605668de80f2827f02844908651065a500c07d8a1b08ea154427c857910ae21f442e90cf10a2432c3ae819d0a2e27dcb068a0302b2224409f41598de617ac3a284e522e504fe3ae84750d321974ae240fb8a2e02840b0813f2b3e248c490894f063257dc0ea951b1406330407d89b5040e05744fb80a7143611a40ac415d936a2794501846302b257d424b80f3285e07bc690415994361a044be8dbb021a367a09fd595014224840ac40f98c1657d42b340a7833a15cc03f96f109c61822050c19d01f20284053813f01ce05743ae876f216e0d9c9d3415d814e028407c878f00e207940f390251e820544a3588f30c1605ec0ba8b0711d904fe05380a101f204fca07876f1182379c48c413f814e028407c878f02b22474460807f1da6054447d90a911e62462053c0a101f214540b0815d014e028407c878f02c201c448e89151a6204fc428941f1fd61c347dd40a7814203e4053851502c205760ce85730eba58043c790251e82301c204840b2bea4a74340951d01e608cc6c38dff04722fb4727929f2e11029e05080f90f1e05642d185a91182245433e8d611bc625f42488eae8143029c07380f9033a06e476388511fd605743ae8563014242840d8864f0a3a0d9c15141b181ce57d489a40a18372029c76388511fd6214c775815d10aa213c7d584f901f20eec2a8837b120a06c44ff870f217227641b8884922f61e5c4fe85290eaa1d4c33491d301421b3425987250b66488a0d8c551014e0dec0dc8ec710a23fac429815d0ac63eac07c831f0362561c17389d8863f1544053837b109227f2173c0f3054f0504611415d89f21e3c038891d0e9a14ac47d815309264ba2053c0f9033a1e3c0b080a703d6168c006801f03d216a4460890d03aa35847699085120e1a140aa82fb0cd6054c1969677123258ac48e40f982ba03e4253878f080e414c03889010c6e247207cc0f902ba0a9c2b192470eba067485084e3095a0c7c2a882e702c2127c8c391630cba0db494b449f818257d418d431f880e158c2ba846108e2321c22c8901161e193c97e804511590a9e173878f16ba01c20aec0f90aa20dec07c80e71bd604fc0ae82a70eba129440785510afa215442788531f5605844f589ff13b213fc387831f22c60db48f791150d9a14a4402968101e50c7e40789d90aa215f442a884f01820c6ca7e880486371544b0780f2854f154407c880d01f215441bd855101f2039c6f5857d10a61e3c42890cb1f5604fc0ae82a71bd22154427872b13d50a9e32785630eba039c6f585511fca18fcac38359216603cc36680a321ea06bc0a08527093e275c72a89d882bb15d407c80e7094237ac3c786812a3a3aba09fc5510f1e01c41bd890681f306743c780f9027e35845a988c10f5a029a09fc551027e241c48088c108c64ce4afb88510182199209fc13f004203e43c78551014e228c269894b1282585c4a1413f8f1e056448389011182247423183a72bf657dc3a6836d0182454207cc13f1ac203e209fc78f0aa22af409f89071202230448a93392bee25f40ae8850827f04fc1538abd0aea0c6c3ae850b094e00840b0857309a63c344a089490942252ca309442863704fc33882a70042067487f8149063e03e64a080f912910a9e55e878f02c215440ac89071202230448a891d267207548dc8850827f1e3c0538907121a230448a82a72139029e053813f0b6e358418d45b7928a24fc36a8fca86370c6c2b2c32f2c450c6e18d894b128a24fc6f589ba86371544afb95fb01820db40dc85b71b6e586439489d6827f029c038819d0eba04fc6b08b53128a24fc18d80d7875a158c23c8ee32142036406b84ad004601f4430431b828235843ae819d1282158c85080f912922c3c6c594ad14a504fe03880a70636250c3358945127e05043ae85510e260dc409f879712921b5c458431b86360084038819d0a2e029c0b0857303aa57dcafd80fb00fe3304060836d037204d42b2909d09f201fc2a884910cd61c4c3cb88b1116a3bac40184b5070a0fe43059541135d15964d482070aca2a5c304c60b0ac61244a8b86290c7515964fe951d05eb0bd47d4431b8aa20c6c03880a70eba145c0b081d52bee57ec66080c106da06e42b282e70aa235442b1802113b226a438982070c3618249ff8d2703de03ca30dcabd2a3a4a522b2c9eb134e19ac38985648637250cb0d894081f7145c0b081d52bee57ecab7952703160cc41a1800b020a03eca1e40a780e20c6c0538d61129614046b08371033a054c49d903b0c3519262f591168c3714744a440a780e20c6c01080a7028e252c4a1870f0ed247fc1b8866b22261e5a053c021280606742a882e70b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac80c41b1886249fc219415d832e15443a692c10ffa223445088a9099a3c4480594fb036d053665182b7194904fe1c88f4115321244372918e8273004cace40fb85964afa078c1531ea9035e33592948143082465a4071a89e07cc0c4404f8be61b6a01ac035033a013c0388763180d01c605080fb006a013c0ce892312421eb2027c04f006a03ec06b85730aa215d407880e700e2229445d9055018204e4235857d10a2432c09f815d0ee605320aec03500e21d8c0ce84a70ae6401a0a6ce5513ae435c4fa413f8aa203c409c846b0afa2144865857501ce01c482a80c1006a03ec3b188a5033a129c06b85730abe1dcc2a4961d13e504e6038803501f622ec02780d713fe276486b8a0080e303c4073819d006a03ec06b80a10ae6248450f8071140621a43ae960110a2100486595f10ee627da078c021009e00d407d80d7014203c445d8fd9129a252c86b893e81e324843c9404f806a03ec407807102ba00d440780710aea3f6482a81531bea03049108763033a15cc02780f110d221448658139027e06c40a681f72ca506c625389a7200e580a09fc03501e20544285813e829b15cc01a880f00e23f64452857520aa03040b08377009e04e4235940302a637d4049802124420aac0ce81510d2a0e5c0118ae10e3a0d4c18d413f90d2215442785012dca434a09cc9a9006a203c03880f110d221544278fd9114a03ec06b857323b21dcc4f540f1809e054c01a880f00e248841558df50aea3f6482a88a501ae15444ff80f108d65852027c035101e01c42ba8fd920aa03043b1819d114a03ec06b85731296250c4348851219604fc3b98940806b03ec01a804f02721d5c0ce87a506ee3f64b5792a706ce5c0c1a84139809e035c0508a1f141a3bb44f2404f806a03ec09c8035014226d405080d701f6013c4348855109e14048ea90d282732294b7e404f943e2464b7e403581f601c40ae8071009e035c01a9367036215d47ec905501821d8c1bb813913b6435c505413990d221748678855109e214c77588512196140403890b909ee278c235912724c21c94a0d89a2809f00d406b8a09143a4b0c4f0403580e203ec0ae81b90aea01c47ec905502a637d4b29857500e23f6482a8057009e0a9c0b0823310d2215442788512196214c28081531bea024c91082a5280606c4060876306ee035c151912705ce26cc9d888ef11d645848aa82e30e4a00d41c381390bde0532173c86910aa4474427850100e2229407d8161216a0b8c4fa90e30a2a0ba2171d15524c204d41918ef129050a9e119886910aa213c28081b108d606e4151ca010da2434c4d4423380e2054c91082ab1bea06c42ba8fd920aa229406b8a091d8e217486780f181ae27fc23580210126500c06080fb2ca6015c18d822f13621fbc4f9851528e203c20d8c0711fb2035c4a58945129a140443486d110aa213c869893a82bb19d43d584ef2039053672a85250806101442540718142248403840fb81f603e43b1819d180e03e48d4871d2d5e05347ec8377033a3bec3648e12829b03ec07c8763033a054c6fa8c072d6903ee06b89250362285c07d8eed13bd03ee06b81b1142e03e438881532442500c48b892509f205843b185751fb241541bb819d114a15448a08855109e057497e8167029a03ec28a807d031e52044d782a105be2c5439640fb81f205742ba80d71fb2415449281b102c2154427c914110aa213c11981531bea500c07d80c125fe0a8c18d415d8aea03e47ec9055036203ec06089fd08d6057418d4233942e1c4450c948124c106c607c85751fb2415406080fb08ea035c49284f90aa215e442e90cf125e03cc1bb819d03620a9c11980f50ac6196404e9552846708cc22796ae854f06c407c85751fb2415406080fb08ea035c49284f90aa215e442e90cf125e03cc1bb82a70362035c49284f901f2154407d84750af2214486585751fb24154060876306ee4d9c38284f721ea3a84b579127028206cc4f08dc706264a22153c3670d924882119d3670e0a3ac20d8c0f90aea3f6482a80c101f611d406b892509f215442bc885d219e24bc07988a502a6500cb5881b102ba0eb406c8515045e1d8c1bb816123525abc22794651d1e224c83c839b07ed07de17782e323e906c607c83770ec615d47ec90550182058407d847501ae249427c85510af22174867892f01e606740b396b12806215442781b103ee08cc151c0d906ee06742b18659248e0bccaa9423386ee46a4b57870d089e3a746de82330626413a119c9f5062649820fbc0f90aea3f6482a80d7124a030407d847509f215442bc885d219e27cc07b806d136106c607c85751fb2415406080fb08ea13e42a8857910ba433c49780f302bb5ad4b58413f894e401c72a40fb81f2035c7ec894b10d22154427850113a2252207cc0a11436035c50f85511aae26d206bc0a101f6039c06b959512462484038875d0c7e228c4f28a0d028203e46c58a7513ed035e0ce80fb01ce05842b9857501ae04fc9f4871720aa229480e94d9084504fe06b80fb0142248450d8651101e1bc487f89e5026a34c44298fab100a31ea06bc0fb01ce15d406b959f20aa229409f8b7f01f6039c06b857520aa1c5c80e865d0182145c0b0857308ea34c442e8857219e21f40ae845508a6113c27a852d01ea1a5c04e8f9a82bb15d407d80e701ae) (ReplayFast.packedGroup 6 0x2bc46481e503d600d41af88e302b60dbc5bb81352ad9079e4768323015e232401a831911c5007e2d5891911f602bc0f2801f001a07ac464803511c6056c1d4890d02aa13e40a081e70b7a24844e5836d16ee12a47e045bd919213e401a93bd11c50ea646480af006a238c2d5891911f607940f586f107ae16f41d4892083cf00d4471815b03ca079c0f590ff188a30fc61e890d05860c5c27c8fc08b5702bc43588e30b562474057850111f607940f588c91dda21a4486885310aa3eac42794fd0b7b41d409a86bf06b240ba2d5c8fb21ae02ba263d539098d168666a8cb104722e1a254c3590d9a573a24cccb119da0b0c68c40db843a2c4a057c4a903ca07ac48888fb013e16ac46088c90b42126447195cf015e24c42308197013e07a40f592e92cee0db47a887e701861f2c4978cf501e502be46488e3032e230447d85ad03ca006c2cd81eb002a2474381835f0aae582c1b68f510fc63eac0d680db026a030c05745ab922223ec0ed8498895323ec488809f03d207ac46484a911c620bc1af891d0b4f0674b3b45a18b4e23ea254c4a91232248446485a111f61d4c48e819506b61eba254c8c911f6244404f81e503d616acae78fdb095116ae2d0815b119223ec48886cd0b5624347e084fb10f624022d5c8c911f61bc425445a783ae12662c3809f03ca007c00681eb02aa12645c945a183d207ac488809f06da0d322cccd931ac90ace15985d289530b9c48e44a583d20794a2292a101e509d613a8d2901e512662d6859b0e123f6c38344878b264bd21c0c531259d0dfe00781e924b10a8e1da80d32801087e98581fd008609e2010cb2d1b4e087c692401786b60652007c00f0702158400b924711c9005e0da8381095200841bf82a3119a005c0cf84992025005e2cc89170702003c2b084a9002e0dfc462880f0dc21b34ae387110b423b34489855109490a8e46681b50b32121c15145a1801e4e1c0ee44878b32245c25489230e1e003c1c0856106fe121c9dd890312261b842a88db88b334d5c1c04487801e005c2de8020870714149904381802e4f84007c381001e247a1c0c381002e51dc48d4381870216ac00b8599001e1c040108383090e34fc89686a11ca10e0e1c085ab002e166400787010b4e1684896838310f6196c30689030952245c13589848703244c00b800f0b56166438084a9119a247c487803507023bb447e8d1922aa054c0ee84991d3206945f744a9802e246a1c0c913001e005c0dc891f0da2246a007c8cd0042003c1c0890f0ac61c34896838308f63bfc32c84a923ed1c36489803525a62392254c5890933045c07e8816802f12a400b802108fe1c348b384988e1b005c010847f1a7e12a42d385a1102e19f406083811f6a244c48b88cd11ca4fa49e78157120611bc8ad44a9a4a2005c9da89231226005c9da8c6d11ca23345e99357123d117e1228d4e84f3373413c80f2870700841bf83832c0900767148ddd047e393200bc0170042169c1c085a111d6007433e96c3122600d4424401d8702145c010856f095223ac0b084f50e1a494448988eb006a224a00bc0210702007400b927708be036c77f88d3118a245c4898fa311c9212646988dd117a212446c4893a6ae23e446e88bd11a2236c1b8847109fe224a475c021054611f495e48d5884e3e5a13dc27b171603ca45dc7571e9922a6ab38cb0914730ec3b58c368ccb081c33248a18d9a1dac88d48938a9e505a448d4cb069f0d3ca9243d987b20fa427a488dab1622346c2823f1a71223611b82451bf9220e4d38955131226b44d8846f229921d6488886b806a2322430c1e924f121765b182151b81212e5478ad9044628b2421d54b1c9d096e12d924c907320e471b8e410d16390a41cc8390d1e1a347244839999a38e20f6c1ed16bd20be01a8194901b2bcc5ce822317d1201651a8a328ffb25dc1ba89508fc34db454747db951e4e6c51e47d79942091467047c3849239323d5c23d1b9d1e4e1678d188edf024c317862d0a911db6253855f0172525a3b4d31f1f2634a20dbc2ed036d0196b18931b00c91d566588d15048e2e1a3a9c35f1fb904fe05d855f027d1cb6696938128151cae2af86e08e3b25844c382f5130516f624290cc8593101cb1d42b398f216f416482b318a51bae38c92288db7030c06389528daf142c79e92f728521b8236ad425111d1b2692f820a8d3311e4a044695acbe48c2334d51319165a6a332cda9165e087c69346518d1e388231fc7150e8518ee93987468c6f2b8c56884b114a5186e1648c9a8c133bd47ac802306a20ab41a945ef861a04bc18345b78e821a0c0f98ce28b67512486d45a38e32144ca764579864a0c622b3cd831cee087c5b1452b8652081c7d483712466584c45942f586e2198417a40718a2e01c43a087432a9e470a293c35915cd13de38895a8899b309460782131811129623a9288893f21acaff90f88927081c113445397da069464c44478f860002202c45908b60ecc7ca440384164e24a2485930e3254b439f4401969255a46a7439b883e5a2a1cbd079234d0e1e2cb82ae85c31b1c170431f841608242cf8013055d0c6e5f5876b17dd0c660cb8811227a132cae642f3a89232f2174c74d1fc61c4c459902d21610b9e1af819485c74e049d942a7937e00d44af42a3991636fa119c2af057d07de974942c836f)) (q (ReplayFast.packedGroup 6 0x448a5c5d43f01e52dfe11a967096f708d48084b719f0203ca5aec2352c812d4ea2b80f296a308d486e46438c8603ca59bc2352a31083e10780f2965b08d4b144af7846a2bda3d2c2350f4904ae11a812a95d308d45744b13846a3e22587c23527292c1e11a901e960708d49154af3ab0a03ca573c23526612b8611a95508c5f08d43174ad9a62603ca47cc8f901e50da61b480f295a308d490d4a99846a4e6254bc23522f929d611a8f1894a308d49834a41846a4c2a32dc2352539179e11a85e68c5b08d431646478c8e03ca137c26f01e509c613880f284cb0994079426984d203ca130c26101e509b613680f286cf0d9c079425784ae03ca131c26301e5099e13380f284d709ac079425f84be03ca05ec0bd01e5096612c80f284ab0954079424d849a03ca129c25301e5094612880f2845f08bc079424f849e03ca05ac0b501e507fe11a81fe83fb08d40fe4299846a0a6214dc2350535194e32980f284fb09f4079427784ee03ca32bc65701e507ee0fd80f283f307e4079436b846a196a116c23506d502c605880f2816f02dc079413d845a03ca083ca0f020e144450d89710ab6422443d93210279196632c80f2909b25c44ef8587802e1eba083c1071292588450741079292041c50781db141e21342c340bb817603ca426ca17033e44844cc4587941e285c0cf89df133225c439494471099041e5078a191292285c50d81db033e161c2c58999225e54ac1b681072cf23f122c3c587109928f68c889092622157c7614a358222431a519cb57166e08f45794a23970e092468a49f99c8208fc6ea48599e424c2c98c885893a301cc655408b811657223ebc7d719b50c5e62c8c53062e31323b6c62b0b5d003e007876c90c3003c430413f801e04fa304c00f0c112726007956e938b003cabf49bf801e4bf21cbc00f072d051e007814683ef003c0fb44d3801e134a0e8c00f03a106a600781a88987003c261402b801e00aa333c00f0ccd07c600781f083c7003c0f149bb801e5a724d2c00f236d1106007844086a7003c1a9498d801e56624c2c00f2a610bc600782f08deb003c37a4867801e219a4c1c00f26d121e6007887892bf003c8834953801e53d2400c00f100124c6007902a8eb3003c3ac492f801e4fc242dc00f10b5248e00793de81cb003c0724643801e190a25bc00f096d247e00789a4871b003c1c6475f801e1d7a48dc00f23b9245e00794749227003c8a1490f801e2902486c00f28cd242e0078eca920b003cad94829801e20a2481c00f23cd23f60078e6c91f7003c9174847801e211a3d6c00f0f5923e600794048eeb003c3ba48f5801e4682477c00f1eb10ffe00783fe91d7003c90b489d801e2272474c00f1ffd2396007908091bb003c7d748db801e429a457c00f115d2366007907891af003c81048d3801e3bd2468c00f1ded16be00785ae8047003c01148cd801e125c2af84a729f10a56ab0935b04760a52462c98b1c5922f619983310451224e4498d7f046e37e2449c245047e34d22b3c567112608841118b4e912743946b348838a2e470c0c481912a76057c7b0486b8872046421848598bf24ffa013c00f02f6009a424c4f109c2216200bc2b1002d0d761ae897482d305a4416481b877618423a9c00f09da139c02e8f591e0a008a0b4c169195d18fe55e89ef13f6119450741798c7e1d4c0bc836b04de054c971463f8c7e129c0bc836b04de55b419d833d11d23d2c55f8a8f059a29523f9c9c5190905363f988d702991fce6228c47056a30f23a9c17906d609bca97463f82f20dac13781532a5e55b412ec5c71db105e61b5826f04d2054c04f8359026a18fc12e851702fa05e428a870528160ae44d7833120b2220a12ec63f04ba0dac13781530ea6206c3f9863a9037054c382928505711e4e2cf89ce8ea70dac13782690c7e054c12e87470e0a1d4a31fc63f04ba0dac137826902a6206c4e785a28c7f0dac13781530c7e4b8438dc9cf057118fe1b5826f04d221241b5864704de195c2af8153003e0ae419d863f082e1caa31fc00f0eca167c4238793157d12ee0ee84bb19ed0976007825d0bae187c31f8153003e16fc67785ae8c7f003c12e85d702a6007c2df861f0b5e3bd438d863f0f465a4c19a8331180e1c144e4463f801e09742eb8153003e16fc30f85af0e3654ec007825d0bae054c00f85bf0c3e18fc2d748498d8a168a19bd2ff190e251a12ec25d066e18fe362836b04de09a42d1cd4f1c320ad470644bb83ba33fa19bc25d0b3e16fc3088f8f0a2618fa12ec36b04de054c4e782b9001e0dac0a9801f26d21764137825d04d225e497094eb0976548c2d1927b2cde0cdc19a8c07135e054c04f835906f215cc417854912ba25644ab841312f6577240bcabf151e0ad455d47938f26152457182cf15191e4e54782cf15c91d4e6a78e19059e39423a4ccf70f2632c20f3cdcb03ce34ec16882cf139e3142397caa50e922942386cd8904722fba306cbe91b0608e46fd41c7a59a3b9c0e389cc89b7136c27587428ba7098c790416582ca0cc487945bd971a372c3be81e70e5e0b4462844a9801e46cc32d85a90c3e5a7221fc43f1ae22e741248d84887f12a421f8e948953091425445ab996208dc66a44a984862faa1d4cc4f18ba09045b84319813e40120f3cbc91a9902be01d9500803f079c00f891d11f6) (q (ReplayFast.packedGroup 6 0xbf40cb86ff035e276c7d5940f10a655f44eb46738c4e0bf2180c153027e24fc18082fd0ce627843a88a8313c51d460a9867313c20c0417e813f127e0d6422983670aa2065c3a846738602054c09f809f0ce6278c1b385a70e97146c84146738e2e054c09f893f06020bf43b1854f0f522764b718fa313bd0c060a98626827f054c09f89e1032b114c01a90d905f904fe0a9813f13ca114c01a82fd003e0c044ef8195207e19ca0cac1530602277c09f89e508a600d417e867302a6276c27c84a3027e2794229803505fa038c1d296f113ae0e9c0ca430182a604fc4f28453006a0bf43a5830113b51d2e0a9813f13ca114c01a82fd032e15441ac874b1f8645a488089e28e97054c09f89e508a600d41ba82fc827f582c0a984530e96276c01a82fd02b6145c00f835906da0cc45bb813f0dea243a3a5c453006a4b4c17e413f826a114c0a983d7045a00d417e8509094e1d8c00f813f0abe351c33389d7157a521a0cac19513b11bfe27c8035277a0bf2339cbd313c5189e01a8966852f11ac231893f13ae194c14b45a7803e221a229c15312cd0bf60a9898e838f30640748bc08363172c1b541a995c237d20c9ce4b1c7a1a3c72240f983262fca078c0cd036203e429381a9038e11fc06a84071f6a4b1c80d84f10766101433e80f10c3e189c46d85330abe072c79784350176045400e41c78352033434041a99f3a033407d81b101f228540e3852703523a5c1b080bb08a6513c75e876b1d72099472741c78cba197c8e089fa8363033407d81b10cba47044bd41b78b96332a0d8c0cd033a07540b081cb01aa41120d4c0cd01f63e740d882f71302261c0d485330abe25fc0ea81610396030406a82fc83533e740d880cd05ee261c07d81e50cc2071c05d80b30172244c2d386730d02395c23f84071f6a4b1c80d911f03522c0c26e81b68ce7393c58981152271169e2b985cb19960dac56f819d0c45071e7ce81b1019a0bdc4c380fb0cc207940e38bed0b4e08b474b8249047a3ae47a98dfe8b4f261c3308bed1c9e039c132824d00023ae48ce8dfe838f1a0472b8cef1f6a52bc1d98ccb130506c67ce81c712de06c42c389dc8363071c4b785270362158c3ae85a6838f071c2b188590f5d071e0d8856302a61bfc3398659017630f40e387848dff054c3a585a78f0e0bb42d34673806a19cc4b980cd0dfd06de0db8f2e8dff158c4db89550dfe404c992911e8dff25dc07d8b3312d6460c23488b510fa24aa339c1e51c05071e2a185630eee1bfc21c89bd1e5d06c63d78563019a18bc3ae819d20a62f44273868103621e1c3c48ac90cb649fc07d8adf14a628ec0d2897a836318bc0a98333160e458c0e3810b03610f3648981ca861325b407c8a04829724c421140f18166066ca2640cdabee03340a58653189a03c42b18309045a04242179412861303c40a58429085e190432985cb0ab614c406a849703fe23345878153008e04a435586a114a1052e0a5830901fa26dca594309829626dc24b814b086a03fc35b8a9707990bde01a8a128297033406881e5041e012c01180f10abe3cbc2e880bb29ae158c06a8f3d02a60bdc50d827902962e14a6b84970fb231bcb1a414b91ee313c315893081e319cc51e8ca3041e150c79e80f12de607140a5830918b128f6339800b119a125c4db9317086a171407f86ba919b172c98b86528ce7035406680d1092e0794011895f0ce6011c025803d119a10241078435189a29040a98b75147a1aac084905b14a32f3c52887a0979f0fe45e7896b12d225dc33595de979f00d46418be319f627bc1e18e8a947b125c0f280d112be0334011804b041e28f421a4b758d42504a51eca4102a60334626941294370c0c9d290f291b715cc5ba867383ca008c4af8672919b150c29880430ce7012c21941b783ca236c0db90f285ef0bdc16f90f289172f3c5b982c517dd092e63b8e0d058a39420cac153003e101c2b1864f1af206a405c875d095a199a007c55f267e122c20392c70ce615bc46988cd001e530a083c4ad2abe11340f840fb820e277c4b880fb14320d7c0ca897101f6286450d80f917a6266207dc10713be25c450d875d0e26092c07c8999032e056c873837324fa1f8c3f28a171f5640b44268a0709f23f0407d90f8909b158487f86f1026a1e1c1ac916884972134083c971143628f44cc8ccd020e065c1b98ff9049533364b88a3d1332286c66692dd116d333650d8a190e9a28f44cc8fe3143528f64b880f9020d08d611a8a3c946b08d451a4cb9846a32e242cc23510b1332e11a8f5a895308d4254421f846a087a430c23526311dbe11a876e81e72184079413f827e03ca657c2351c151da611a8768994b543407946098c1203ca4e2c9c501e5328e8e480f287370e6c0794297852e03ca0fbc1f701e501ee03d80f290e308d44384b85970a03ca3ecc7d901e5328611a91b2991708d4863479b846a1e6a643c2351bbd1efe11a87be8feb08d43fa4a7d846a29f2100c2350401004611a80108c7b18f40794c7b846a50ba513c235144d31b611a919098bb08d4b84435386a603ca62cd4bd01e5260e4c180f298a74a9c0794c4fa19203ca626c2351e65311e11a8e04988b39640794c3fad0a03ca61ed2b701e530966d080f286130c2407947b38f6603ca611c2352ccd302611a925a97e708d46ba4bc9846a) (ReplayFast.packedGroup 6 0x14b426c804304e22714136807707f6295c77895372a9a1e2cafc8ac90c6e2b8c56d876b124a25fa52bc25704da150429f84a7095a4e449844a498a7a138c29684d9086210cc1fb83f5153209c23a8c75119fe172ca1a8a5c8ea3295c532813f121208b43a88a4906720b640398a710efa29b2532cd1119ea2bf45324d11939a33fe3da807314d933d693f8a9c99db2a34547854899d317bc3468e250486352a2f7ce1f0486351215fc82d0bde04bc15f829697270c2c5c98296999f1cf49e34beb82a24f725f2c5c723f63dca416c30d105a0a5a4edc9db19f527365368a57048a29920e7c9cd039e244a189c31319d12b6627384e3095a2b62270c4dd09c2019a1efc3df17ca08fc1228d3297cb37cc11b8d7a96032f9411e8df295fb08dc52b40478b96011c98b49dbac5a333c5c08237264a32a2449c09f0aba4f4a2c8c8930b211f0e11f8bea870f039c05f41fd83fa07fc0058386840b313400482048d5338a43e18bca8c4f16ac68045a7960208dc57e458f843e5742222c6af0d5209f214bc13f052e3f9c4f14297a40627744b38035131e11145e9829713c9111667689e10a02111409f8627131e48c493e8f1113ca2144933949113c5111649f858f088a263c4ed89e512ce277414b90d913c10a5e2b88967027e169cb77960b0a2e27641b689a30806032c1038dad1252305414b444593b627944b3893f006a11144ee49db93b633b690189dc93b7259c09f801f006a263c5e989e319da276c391927d13c133b64b38035246e263a666c223151923766808d15048a32c2374c50d264112fe8e690f70dd619dc46e440987223d0492484bf0dd210242d744cf82b6133a3f7c4670fdd317e236930c971b1c5c62f4b5588ce2d521aec35b06b91c2e232870a801b165c00648bb95d205e23b6c1e90ed90a8e03a82a29157158445d4891971a09da43ccd6b003d219e455801e8ad307ac36285ae8a471d5c7d0953f121e472c38b90ea81cb007c0724353a5d20d4a290c4eb10f10a2e2ef828a801b003443344d7819619ac44844cf89ae148c29084ce89af15a438984d720ed09f698f827c994714c4b39431d92720c7449a4c8f953a2a8c11f8aac9653085c5944c83936e233421a4c1586c20d6c4f142e785620b9a1a7c3750cd60d3c3cb4ad980ce008a107c20f1e5e2b625dccec318112da653f8aa3048a2ab25b2cb5716d21dac5b24af5977230540758e10863b0c744a7426f80ae0dfa134c62f14ea54f20e3c1c716be09bc57a41c7838e09a24d2c32d1349320601a895498e723bc1aa4c5992e600d45084aab95522aac2a4476d8bae1db2438c37710e116f608d810f0b7930fe4a38035126903e619f80f89013170c4044b778eae30fa34cc13f21ae1a644b98035298a316234cc13f21ae13fc4f984f9141205e44b98b770d3227fa5bbc13f006a31640cb962506b20dbc0ad90d716ee282409a902519ce27ca62cd0d7133501be4aa89b3131244c44da405380a601ba62bd44f03e6063a627c11b021e09da60cc17902a6007c47c802304ee042404d4bfb990a2c2caf24be3810e315a530ca5914c60ad45304be199fe33da47bc95511ee26cc4c48bd313691c766bb871d1d3d2f3e28b873e9763060450d4ae191b2548a1f6c3ed19c52b7e49d80e117f51cee71a83c31c7d1c766d985bb17c10fb60bd93ca85cb0b9410b8c730582381a172cd910582318a171d56d027d09be0758aec838f03b40e3426987da30620bcc65302f106162cc813e82f32ec439d871d02f209bc134813f15c206040c281d505c62b7c0a9877d0b8e565479b42e38c6604fc0a9809f06b220bc56f877d0b8e3cdc198888905c603041724bb18e3a09bc1348b8594be04fa5bac13f0efa1662581cd83192a0b6475b48c59a7223146354ae18e761c740bc826f027e073450d48c585b238020e6cf4f06760cc40e6473b82f209a439d818119c91cee38e817904de09a40a988c508020c7c09f81530b3251643be897928921cec2858704918b1c741378269027e297c0bc826902a62b843be85c71e6e1ccc19891a711892b8638e826f04d204fc56fcd4f18ee0b647284abd92aa05044d548a7914e25761ac88f712aa34ac4c4471d82f205dc1348ce485cb03ec04f83590e3a258c4ae854f05c92aee09f81531576551a161cd4f1ca20b0c70649b99b0e399c1618ebc8a6b4dc44dc42e38802100c29a82e295772a341618ae282f304fc1b38178950f12c47de4a8582a60cba225c56f08952a0e55d8a8f05862b9252fd70f18ed29460a7804c930f166424cc177093116662cc8d5b130e39a251ecea11aee0b646474a1b9a7a32c24c3c2d9190125ee19b897b18b6260646d8d6d129125ee5078c5b11b524ae04f88da91ef027c4d648db91b627ec236894691b711d42348942910f04fc1ac920103711f663728f408f53265c4c9846913311e1604f863e8ea3295c52482c114bd1bfe04f89468ce7296452582c114c1114e454813e86032544394899a848f0c0469a824717610c0611d824117310bf60a48022835f2a1454394491a3d04fe0a9809f027e27720cac0cb2a8105762a98f9e827f054c339815312ce054c0d789e30a9e06544f0830113ca04fc49f835902ba065c36686ff13b63d048f489d7026a3eb4abe41af82a606544f0830113ca04fc49f835908a60d9c01a85510146)))) (q (q (ReplayFast.packedGroup 6 0x1b7e14c81150dbd121693483ad090a007c05782a300450c9e19389728e1b47c44b746ff813e25bc37dc69912e91bce04f8a110d3228722fcc18f02363fda2f7c20712b90d7614b89de860b30541ae8966853b0c1414e89de848f152467682d914a5036e12380da8bab04fc04f89971336254477689948ba71d7485940978046025c78445879c9a393c3458e3e8ad716ec6614561aa5e04fa07cc75d06660ce407c4553987a19642fc4527803e008a26ac1e503d209d2267c6f30ba5128e3868e00874f13cc26f8c8b18da063a18ec553221d05662f78bc080e701cc4a6893513b20d7c49c8197063a251c0ee962521ae25144a583a702b204d44a3894d0aae252489e8f1110a215dc8128940874f251c4ec89391a5624d218ec9d91272056c49a819700e625341af855701c60ac4139894b2b821c442ad8fcf063a04d45d3431d929a24d41af80e304e6252c4ec8939032e425c4a284a7013e15ac1588571232e4f0c7bc8b8d0b3e480c81287b91292250418e85030be256c456383a524190c764a4894b128248242f88e6a82b3038c82b87632dc63edc5ed80e112764e346ac4073926a276449c815912961c4415895c101c61d5c460831d128a0e9c1ac809f0dfe0d9c0ee92710aa21afc09a90250a16289c83a89410df61df45d5807312920ccc49743a78ac2276449c894b02b624d40718757074e484c3f2884f0f0e1b3425185030a02250443d8946894741c44a543d78c3e23621d3c9d906de24e218ec159129624d438882b12b8246320acc0e30eae09cc4e5894706da0f5c4a284f9126a27640a0893902b645a47e0835906b61b340ac40e381c6251c4a789d9127217544ec893901c6251c49a8551063a25144a780671182149c9259235129a1974391897a863b038c4a384f90a9a253c97789e481c70c7407185871289038e49a89d91272253c0718cb312860e9c4a090732d8e25221d3c0e31966250c4ec8939129e13ec1d384ce81c7128c4ec8939126a253c4a584fd246a038c32e83a513c625041d384d493c724d44ec893920e6278c4a449e593b224e24f1d25d129d161e2ba8935063a203c2c3893e863b276418e44d786ea135a4ecccc7187d1356b618942870721ec1c189d912ce156414b89df211255c4532898f127e09cc84c819713ca13544f14a6593c2275c1c189d90ab24224ab8898f16aa24fa52bc47108d625a47ae896a94930a741828296937730140758b86934b2fa45ce8217174524de1978232903f207c5104233857e08cc14b48d5852e321414e48ab91b21e82313c1dd0c4d1d863b08d8d042a2cd23b0c223042e2c8a379c6f31b5e08545ac46f384462ca2375c223042e2caa17dc74705f61cfa2e9c5d31ae51b9e1968e172bf11b9610e8c9c8ba7347c10e8b1a8b1f29f40468c6d105912a628b89a48917090c51d4325864a0c9c4d8444b83ba105664089ac8607360c693821d16410b164da8989276e26ca039c073170629bc62e42478916090475d8e65058a325a06dcde118d60b14700406780ce253a028c30300a2091c12080db1a350e3e6c38dff04722fb2181cd231afe087458e405197322e2410e805085675a4c384429d856631e2139d2032c420a842ad82730a1e027c2c18ab5053a09d413e85712c1610541a2429d9f6e143c38b829d0e8e2ad42c18f01060605c42254303926e143c38b829d0e8e0be4139841324065a4c544429d860624dc2e785d30e72143c2c182730826480c38b809f151258dc622859f13763d8c1c7829d1dbd0c0e49b87390ba6173c373809f0a1e09cc2c18303095259742d744a98b3a1d844dd8a810eda09e4021890b031d104e04f8cd284e732cc139850f11a909ce287855b0b06163c04f84a90dca09cc209883b2c151b963b1855b0dca143c38b87472406472c41394068dcb24dc17c809f0dd622ac3728a888dd7143c49b82f909521c5c99d85d32406027c31e94eb0c8e167c33f89ba8b1f077c28789370ba6489c3758717267612a432c832d2a5912a62878717267624dc901809f0ae212a42ae86f311aa163c3fa8205146f28dc551824314fd11264198448926f21ec9d792030a1e1d8c8e588272d3e3d222e9c1e903ca143c04f85d3094a1b6646a82748ba7143c9a492030541057636c815c86e7015c011406780ce04fc1ac8935006a174c49b8939129a48041b98945220245a249bc067126a00d449c85d5a4fa252a2e9c067126a149e01a91311271019e04f878f0a4e24da023c26d008e019c0888b9b0ba9019e02380430ba652e4a3182eb00cd011e13684a71e5e53c413280470ba645e4a5c49bd822a146a430c5410a7a026c56c406784c6010c0f285410a7e12b427184e712120d544de843b011a16540118b0f1626019a2e9c5d3112a098c43082df00864c5c2ca89bd8a8214fc9b183548ba726f42e98a4104c926f62a0853f02a60b7c2e9886306a9174e29684a704da3cbca4f426d956a09b44db853d0a5a59442e989bc89b32a74647842d09b126f64de8ca5054125fe51b8aa304922ab23c5c153154509b6136878b10c21e2c136853d0a5a290421c478b84da292424784910a7a14b43c5843902a6146c2e584d9153a1894623478b9492109c0a9826d091e124428d939f191d18de54e84d9946e08f4551426d8a7a14b4136843904ca2ad2136c1e50a7e129c25684e309ce) (q (ReplayFast.packedGroup 6 0xccca9181e7112202dc0a680fd02d63b6c81e41e782761c5c9ae80db0b8201c43b1882720661844116826703ce08a41cc8a50845301c40f3800b02761c5c9ae8763104e036c2e0861102a61b24a918517027e0acc242956c83cf04ec38b935d01b617040388763104e40cc308822d02a6548c0a6810902d63b8c159416b82761c5c9ae8763104e054c00f80db0b82247c19983352a4615c403896d7115e51f42978c18829b054c7778883109104ee03880db0a2e054c364813b029a08a40b581e714da14c42998b1884530d9c12a824f066657ec696806e83cf053409d83670d9201c406d851702a605ac53685cf27e61b5c1bc966f0c7505ae0bc8153003e04fc13b82e3026a20a44ae8665189e2f820a6c13b017601c209dc07101b6145c09f81532c6e08b4378877f0efa1bbc371816b0276079c1148909029908a636f822883cf054c00f825b01f208c427384ad121223940c7413b81b6054cb1b813a82d7036c038822d0efa054cb1b815d02d618bc6bc416b8a2e01c40a980db2c6e08b43be801f027e22445c88b8f056e0ad41d4882906f20c3c5ca415d8536147a0a6c51702a6007c984815f025a1a444c6413b902e04fa038c517058a2c1410580db013e145c0388fa5289e04fc04f844b097501c60a980db03e604ec28b82c5160a4e0c171803b22be05d40b58071027e0a641b3814d11ee298466f414d82a6036c0f98517058a2c149c182e30076457c0ba816b013e15cc66f84148277054c06d81f3027e04ec1b38c7d02ea057209dc15301b607cc09f956d058a054c06d801f02763fbc247885a8277054c01d915f02ea05ac28b82c5160a4e0c06d81f300e2020402b9139029a04ec2db806e829b298409f4071858a036c28b8153003e04fc04f87172a7e473c486875f120a19d48d487b903ba0384038814d03ce3372162c0db013e145c1708fa5289e0b12225c66508290e9e2d1813e85c3054c06d81f3058b04fc04f84bb05421cb420a41e7807605ac06d81530ae21c5c9ae85c12a5a04ea0aec13f18fa08b43be872281b7057406d81e7027e061624c82b882bb036c0f3818481b7079c06d851702a60ce4198960b02ba1d045e796330e320b84009820d058a112cafd822d02f204fc51e898b074e313c50d444b85c2027c09c88c108960e9e09f83a716050b160a9815d179e1c6428b9633002608343a082e10662079c162813f013e2c0c1dc9059030210541d3c3031aba0b641118afa858b054c0ae8bcf0e32145cb198013041a1d04170944101b60cc4b0581e7027e027cafd807f11820ff45818a3d08c2048458a82c51049057606d83312c16054ca71822d02f2145c0ae80fb074e273c2cb859f0b4a1c54308874302ee05b4422867f17f229e494943a7827e079c1988a3d067223140a9831f04fe319c69382d91b8d0a1e04f88250aa23f841438d5282bb036c11683a729ae1c6c0a983312c16079c1ac83b9105e057238dc153063e036c198960b0676079c28b89cf0e2a1d0c0bb817b1dba509c47b43b9827e027c0ee8a1a874f0ce4198966e83cf036c0f383312c16054ca71822d04aa098479e889502f2145c1d380e70e36553c53d954d28f6131400582af0b3e1c543a1884d0d0e182c2de857302c2333c1dc8f3b0d6d2136184879b813e420a38dc3a701ce036c0f383312c1608b413081531e7a145c04f8741179e0b84262871b21060c261ac8153105e027c184471b82a63cf40f383a701ce036c198960b045a095444a817906b21a1c2de882f110d16f604f81dd27a10e9e06d822d02f222540a98f3d04c2095412541e781b608b4130815303ce29ec3a0817719c9092e7268bcb1c6a07f46ee41e781b608b413081e683fb00c404394892aed079e125813e81b7054c0f3836703fa1e6c44a813f02a6290463d80da83cf475c09f836703ce07bc14d8d4e83cf1d740f3813f013e0d644d683a72c16250c4aa89892402262c42689aa874f04fc198898683cf145c0a9813f2a761d047d3871503ce29ec38d41e7827e054c8f1818f2a9e315419c82af06ce16f400c83a70532079a547c17517c1019e03381c528f50aa615480229513480c28d4a8184922bb24fccdd3047e387a328c65113f208fc3478dd28ca3194470f4a7396d6304411e8c1694e3374c11e8bc094d70c2c00f4a5b96f2336c11e8cc49463338466d824916f1270617594cc9303068c79747ab9c361eac5de496192c200d44e048db9c9635341228e268b77296c5358a590b7628c2375cb4b16c21a243758caa80a307bc02848319302236c5074579827e0d64900822d0af205e44d580bb1061221e116815302ba1eccafd415d813e30fc0ce897712de25d40a9801f027e0d6482088b11fa605744b6897712ea153c1bd87ad12d5005e00b85d48e1b011c5dc430981f60c244b796c112ed17563868972802f04fc00b88870ba91b863708bac94df054c37087c894db145c0b08c5694cb535c35d44098a0e10241c886012a11298e08a855493cb0684761854901320a524f1c4a7241d277e09f881715ba2a3c19c8a9e929f4c24096917324d5250e04f841485fb081c20a414f829e0bf23d1c153025e0cc49fc87a2889b08545a643b980c24a4c22683b891830b848f247b980e604fa391d4951c2a31b2386c13f013e25b43868976859f15cc09f809f03ba29cc52c82cf14c5) (ReplayFast.packedGroup 6 0x4c19c94e31616006428b804d045a01bc0bc805306461ce4033818b00fe2d4c53280fb00e225444bb82e912e901c66838fe1050e17d46fd4067845a05e403394d7078209da033c22d02f2313c07d8eb316b6212c96c93cb06060424090876103da09fc142868f1819014e642815f1616145c5fd8c4f031d013606d8153004e006404f804d0e7207745fd404d81b6054c01383312c1632140af800b29c62c2c00c8517013e07745fd818b0e6604e4422805301f629e4495804d1a19014e0a98027063e1a1c116817901b6054c01383312c1600640378c85001650a419c833d29c60cec0298267138602da029c09f0032077411680db02a6009c642800b28521c842dd80db02a6009c00c809f03ba2fec3998c8502be538c28b8b0b031604e4116817906720f642de401981b6009c28b8153003e15cc0b0805300e2019c5858c8529c60cc43f980130032002c0b292d9045a05e405387330e7206040f880ab2abe041c22a86b0816f09dcb5286ba8157027c15084010829029e03380db02a6009c1988517190a2c2caca8071013e3e9409c80a71db2173418496cd2dd1029e0b080db0ae6054c01394e3190a145c34880130d8a007c220406780ce01c601380db02a607540e68bfa80cf036c0a9802700a6018e3be8153190a0d9c19c829916fe2242029d6571eea29b2013c15301b6014c2e781ff04aa07cca2793f3112a009c038851706ce018c053879b02c25654033818a814f0d5c0ce879a80c714c436180aa80a704fc03188a900a604fc03180db00e21ce41b3851702a651642018027013e06040ee80b70829018e029836700e2029c031868702ee32c45c380db0e72145c0a9872114f2344c201856a80c701c40318177004e04fc1508a5e816f04fc1818b2701ae0b0410b8c9480c7009c1508453014e014c0bc8277004e036c0388739026a05ec03180b727960ccc82c895c816f145c0a983670805029e02980db00e21ce413380b70202029c09a817b114d040605b805304ce036c03887390e66145c0a9857306ce100c04f84150ae6054c00f813f27960fb401c88fd21e60b94ae48a7f03363c6c01140b780e205dc053c05304ce2e12029c02700e2029c0bb8052814f036c116877d004e0a64a4a80db045a1df40138299027e385463688a880c715cc2b78a2915bd014e14c8b84809b426c031402782a6039c06d8027112a3cf42e781ff27e609540bc824a804f01c428b8153003e014c4e4804d06f2036c053806f045a009c39c813f28b2397c20193cb0606093c3b0827f01ad01360538071045a009c28b8153003e014c4e480db0e6604fc04f83590ae2582ca91836d066a1974099812d11f2040402685cd2a5a02dc4d689b3131225540cb849f115215e44d595b107324d3a05bc0db00e2014c0138153003e145c4e48739111602da096c517111608b406d873902c60a8c0c5812d2796535c084812127fa1e140f6412d82a6582c1b6857101b61ccc00f813f013e0d644d689b3131225540cb849f1f2206ec4d589a910261bd4a3e87848203014c0a9960b066a04cc19980710a2e222c053822d02f2009c00f89c901b61ce404f88f91122535c08080c1273a246c086818b218202dcaf18157135a26244aa878522b504060538071045a05e40a9960b0666014c19a8133003e23e444894d700460db428b888b01b61ccca918571004e272439c809f10c2026cb3a840f209205c40918461016e26b44c489551f2224a205bc13f016e0c0c1608b2681af2c9c1608c6504462be2013c51702a6007c02989c9014e036c038873303e601e403a817311de04cc013822d02f223e409e889129ae041404d96750a7a14dc2a1840f06ae41243d0837880a7029c038817b01b6513c09a87390e66145c029888b2352257405bc5ef06062cbc1118dc080a708b40b6817b02ee036ca2787390a2e014c06d806f02f605dca2787390a2e054c4258403284d014e0bc80e702a60d64afd95f71ac2330419980b70d0220bc5998d871b8a2d9c75c8b6100a502dea6b81011121029e0a9801f01b602dca9f80710de2145c09f83672c6e035c4e4812d157a029a096c323027e07bc096813b0282283436e899482770de43fe8207035d04b61bc8a4d149e512418b40d782a6036c1b39637003e54fc3be87390de20c8c366813f06b204d40bd816d2c72082405381ef07da0b6c40587dd1082035c0ce95fb253e0ccc02840d7813e0d641bc84cf0ffa209435f928f1329029e0a9801f01b6027c4d6953f0de20d644ae95fb1ac2029c417836d12ae258c4ad895909fe1c4c2a6846301ad02de06d87790efa1dfc37880710e72054c00f80b701f60d9cb1b813b2c72057414d820912124c2402083ed025a199c29a86812d4a20e209dc13f0536297a05bc0db0dc61bbc03887330a2e054c00f8571239a272c491877d0efe054c00f833506660d9cb1b829b1122382405b904902c6057c4af40b7912204fc4848815058229fa038c0db0a2e054c00f813f027615c438b935d0b82247c3b19523066a0ccc41380710de21dfc3be84bf06ce54fc8309637053612b44489309117901c6038813b0e2e4d740a9801f01b6170448f822d0f6601c409d80db0e2e4d742e081530ec6209c28b8611206602dc79e884918ad02de09d871726ba036c2e080710ec6209c8198611045a05e40a9801f123e))) (q (ReplayFast.packedGroup 6 0x1df43f0817102a6007c0a78ae111b22aeca1985e102fd053e06b80fb029b1a044be838e81cb02a411680d7052a1df40cd813f025a59a2054c22d0ac6054c42c40178152005c06b8153013e0d640ee937b00160394417814d045a06743ae8157029e17520abc0a9013e0774005815306b203944178327027d053e513850b2c020a543be84170c9905361b3815306b202a404f81dd01ca20bc16e815306b202a404f81dd01ca20bc00586fa8273177ca2540e58152027c0ee80b18ec6058404580d72c9e46a43d184df025a063a054c0170116035c5c38cd516221ee40748c050152168465881791a2a55dc3fd8f1d2b5a57cca1389c71a2502a66728261011f0a64672401781522254047800b011604fc0a98a7714f202c48f28189218222a419181cd1e9e0cc427a81390a161c1400b8366816302c453c80d702ae1552054c895011e02a4058c26719c902a644a808f02a608b45bf87510eba42cc20d842d20a61cac98483b8811f023c133809f03ba022c05481772816250a054c08f0152027c0ee937b0016054c05884a70abe4f74210841906ce0674a4985488163054c1b387048153023c133809f03ba002c054812d011604fc04f940b02ca2584ad582a681530d9c047d37b013e077409f8153045a06743ae8563046a023c2cc8783054a106caa38780811f4dec04f81dd033a002c0a696cf03dd022e0f9817502ba04b409f874902ba04b404781f302ea04fc04f808b03ce12ea045c0a903e605d40588089011502c60f9817502a6007c0be812d03a20cd405481f302ea054c00f800b011e2424ae48057029e1c143bc894e811f02a40f98175011e057401c812d027e054c05880e5025e2f820f9c1f3011e04b405482671c3107ce0ae80a9011e099c6a780a9011e099c09f82cd18ed023e0ae80a9025a04fc0a981fd03e607bc088822d146a277c0d0875d011e50ec2b1823519da0b3452941f3815207cc088810f19c907ce0ae80a9025a07cc11681570efa0b3a0f9c15d025a07cc09f41fd82ba02a409680d7027e2afc6f28d67047639e470c811102ae07ce45d952e82af054c116877b046902a609680a902a607f401e942917de07cc0ab41fd815204b45ea813f173a0b345b981f382ea2e1a0f7c0d7127906be01c808906e50616088829882e3035c6eb8184815304b40ae813f01522a3cab640a982e20d9c05481af00161b140ba815302d7550c3824165827e250c19586f2815306bc0b8816b015205740a9809f02ca07bc01d812f1ec2055483e84af1a2634246588221243107be9a2813e83cf04fc585934482cb06bc0a98c85161605920d7c15d027e06bc0bd8bb0835f057409f952f02ea1d220cdc0d7094505c604e815d01ae375c054829882d702a40ae809d01ae05ac14c8dd682d702a40ae809d01ae05e413b816b0d4a0a820b5c0a902e2015c0b5803f07d602020b5c0d7013a05e40ae827703361abc0b5419b81ae02740bc815d04ee02a4150417181ae05c49bf81af033637fc1478d8e835f035c6098c390506303a0cdc0d7013a05e40ae827701520a84357868703360a24757419b8c3a0a246c385b90dda366a0b8c17901ae37f475c8289186d02a60b8815d013a035c0548dd70472046c65840a982e202a40ae809d01ae05e413b8105186e0a2475c93750502370a0c2c17904ed05c6054815d013a035c6fe81791bae046c2d040a982ba027406b863311220a54082811f29ae05c40548d39182637dc2dc8bdf1b361f143d895751bfe4dd46c782171bf6170c1f58f488153021c0ae80d7013a18cc14a8f1f02ba035c04e8633052a313c07380a9005e32c20b8c15d01ae02743198891020a0a54627817101ae0274319829501ce07f466a417181ae37c4614828905023a949ba8db482bb054c79e803d2852230c04f817102ea060470c818302ba13147288a8718ed05c64618ce482d705e404e843482bb04fc75382d11921055e09f8e2b16e505360a9877d12f22f920a0ca0f006a25c209dc9b9027d035e0a9800b065e035c19c8255049e0e9a096c00b1509036e06d8e4681f304fc5728ced05b2295206bc0d715d204b206bc12d06820cfc0a9862f01ae2cb42e780090d46169400587030e0e1dfc9f18cae81af18bc1a0833f06660ce407c8153003e04fc116877f00164f8c06b93630b2a16742d292c513c626147e48efd10d6045425e867281af08b4005877f0c5e0d0419f833902a61f6cb0092c50d464c4409f945901ae279207cc12d15d204b457b851f025a03e40a9800b258a096a07cc22d094e1dfc55b80f8825b04b412a822d02a604b412a8341040a42ca09cd1e5234d04b619c813f020f06142cc41018c560e5a06dce4d0d12393a06bc13f016f2ae454682c114a502ae19289a306522782053cc9719321a2464a407185360992037ce1f23a23892033c4df23e5018e63a8c71048a3142029c8930a1e018c9a4805280c7109c8b34053a406027c02986ef03fe146c6d240538eba0c62028c62506d501361218302804f39ec16b8c888033158441640138e6e2c04124823f175d002e00c802701b6145c09f815316163214a7183390662004c005815f2c1650a402686f10efa018c1b380530bf21ce4b888b95100a4b644c581ef00a2046c4e84053827e027c6a088150ffa05047de404d81b6054c0138c85001650a4198960b02be) (q (ReplayFast.packedGroup 6 0x3a0a171c00b1c390b860058cf885bb002c3c442db80163a5a13dc00b04f509d6005827485a3002c56242cf80162b0a166c00b19190b160058ac08587002c56442c18016299a15fc00b06a10ade0058e20856b002c6ca42b38016387a153c00b1b550a8e0058bd6852b002c65d428780162c22142c00b16750a06005835484ff002c1a642778016383a134c00b17b9099e0058e8a84c3002c748425b80163a6212ac00b184d093e0058d00847f2d0c11f8b3084972a045a141cd801625fa04fc00b013e37220cfcdf7047a2f9a032cc1d047e3042029c0532b4e01920cdc9ef006a25a20bec03513f5019600587af1a92092c12782550f5e019448a89190336002c5d98427085a044408a83f9254a24440be819f08de239c01a88ce8337019412a945e80cb002c125824f0c8a09540298a470f5e158c3ae8787122e2ecc0e68427083610b403280b9022204547b9817d254a23bc1db825b1f0a066c1fb863e84b705f41fc863e849f002c12a827504f61ebc4de800b049d095600587af0c9e2232124c40729b9019605c932909c6199a029c00b0496014c12487af111a2ecc6a4864f023203fc08a841b02fa03ec952806506b625bc237846912d245d44b5424b8016092c3d7888d0c9e146a029c00b0ac6409c00587af0ac61d7441a8bd904aa014c5d98d49084e106c2c49053022a249a12ac7af00160a5c11986271766352403281150b55093e65387ae839b073454e424b82f21eba002c00b000909263d781790016499c14d87ae80cb002c0328004848f045411dc00b176508e60058df480cb044408d8064846f255491a89b483d707ac53542358c6216ba119c967006a2772118c3eb267a581c30a422da8062392114c00b2d21082600596910ca508166fd823d17d107fe71f8e35078a2d220fecc590652105200ec00b0d524ac400e41f380162d5a0f7c00b1c51078e005906d1ae107460058dac8353002c6b840bf86ee078a048c00b045e024491040a3877652b2048c5c10ad1023e0058e9480c7002c3b1857103a206a40478063017e07cc048827d146e18942ad8bf2812307440d4808f00c602fc04881f303de002c5dd8e230146480c4a68639129107ce3b1800b2ba209e40f980e117b629ca0f9c581036e156c66b4091801602fc031808f035207443b18361129a2674051819703e6030c1b793d7077e09e4ae886370f563c4c5be85cb08c21604665809108a107ce4ce8197129a028c061836f27ae0efc5de8f1316fa024c230826883df480c7a940bf9512023a031c08f2406146c00585710ec6074404782730a2231742ad892503de07cc031927f16d1018e00585710ec60744047827303e6023405f804518da144462e855b124a07bc93f806311b650e45f940638016018c2588e3283e7002c2888c5d0ab6249436c81ef8016321c3df870d0f6a30240218c731d862704a0a84d90e5d023e0d481dd011d06a600581a883a307440f981fd0e96158c3b1819d20aa07bc8508b5c83fb002c0d481d103ba07cc2b885630a362974005851b14b61fd451841f38016499a0e8c00b0ec61444acd855d232a508421381d10d3e1ab425284c283a3002c18c855d2842146c0e885c7232a12940f984ab03be014c3c5908b11d62f6c51f81a5145d07ce005851b0aba50842b887f5282507be005837709ce1394573916283cf002c6d241d18016196c0e88da482b3002c0ac41d18016196cb4741cd80162a3411b8ac880a7014c4f1419b81fe0444270417d801635f474582371bed05e60058d4882e3002c44685e7087d0596005913e82bb002c67d415782c63c6c0c7415386c20bda09fc00b003904ee005888d0016035c0468c6d17260d0c901862f0c5a0d2409d842508fa2d7444481dd0ea24ea42a4413b81ae179c14c86b6825b002c46e402b80561d0207cc00b111903c600587d68153002c653402b801602a40a280f104ea17fc302802b16d2136c07c830706920aac3b696a50d6d03c600580a9028a20b402082bf10f217fc30286a501f203c404680230016145c2c781152d9103e60058b6f046503c643c84a911a618c2072cdb104922e82054c0a901af002c21f40a98152022a058c00b11a20d340ce8378813f027c6fe8249176902a64db94b30531027e11e87c28117002c35440178a163f24485400b801604d404f80170116075409681888017002c06b80b101ca027c054813f06ce05e400b8153003e134cafd8d610e0a0cc4078865d1666535c3598a7b058503c6054801701e20984a6b8681027503c604f8017027e03c416140e5813e005c0ea8c4a81af027c0a98359105e02c6058809f801602a404f83670dfd027e05480d7013e03944cb8367113604fc04f8a13002e265c1ac8197212e28140a9801f29be140c79a89ee81cb02a434c80e506ce2672072d0d901af02a41b386f2815308b43ae813f02a6158c05480d7251a106c3be80e516ea0cec07c8f73048e2b8a072c0a901ae10b4116877d02a64a3400b80b90ac61d7409f890914de1b845418f7281af005c054822d0eba035c0a990b3184603920a7c9132271039653181ee815308b43ae801701ae04fc0a980a9052a1df432780e502ba055c15c87a3029d0556395815482af054c00b822d01ca057406b80a9052a193c322865502ad05762b1875d003e404c024915f0ccd055e11680d7052a) (ReplayFast.packedGroup 6 0x25ca055c40d012a252c48c80ab2cf6181c30088fa8157287c4b98bd3143a0dd40cb82371ff248b40ad88851412203c055409592e6246404a8a1118b2266c0cb846b0a1a118423a8471142e066c30b8a1f17a657b450e8f11081221447638a088a1b025462c899b12e62844286846b012a316407381dd08f23432235c09518b2266c06180e703ba28444b989ff01c211ac4f38bff0cc6285c24789ff12e6025462c899b142211ac286d4870335025607389731f9e480c50b85610b1a27fc06386630ad2287c34088230f8e21dc62f80f5206e1a5c034809d0bd618cc04a819b217620dc0eb87eb2cfa266a04ac55b0a1a12341fe8c2b08ee02522b4c5692b36266a2b4c9732406285c2c689ff0cc615840cb887b2556066a2b0d203142e11cc2aac87b0335105648c8d311d8e499420a894a8a473cd40cd4519880e47b40cd44f399c608da227cff1046d10560cd8f35141106ae0d5920312e106ae1398973033617c4343800d12a2105449a81ab12ea15742098ddb089e098423d8397084e27a41028c3326a6391a0d5c19b082a24d413989730a0600344a884f30daa1c442f8850303561c9463f896c89e725444b386d529bd1056006895104e6589c4b9435b877a2ea21a6c75720d2007c1a6400d801a3f644ec400d914a0d6c0cd80e72b360bdc20a959f02823164006904309bf05f44b5400dab36003220ac35706ee49b43d2905f2e06314a1adcfd906b6566c20a444f88e6510a20ac377235210544e94227846e0bf4113441589e6139482a857109be2a544ec80c10336197420a89fb217620dc11b90cf0fdd105633a844f066e0bf46de435b9fb2066caca89d9296e00d442a884f12e615d48ec8414869f198c231966d1aa621dc28c90cb27dd00361bb819d0ec62f448b9840720aa139425684ab0f4e26fc475844f00190a4682a8291047106b606082f5046d066e0d689412696066a0d6c1ad1322331c0cd41ad92d2065c0cd834f13e609cc4fb95ed0fd622e40d689f51efe480c4f841ad83360d3c4f9827313ee1c4c0d6434f92d2065c27b89a6835b030c4b48197033633641a789f12e0227aa0cdc9ef12d2066c4c881ad21b227ca0d6c1ad12d2066c4c889ef227a1fac45c836f032e24041788523207e3fe44f641ad920206b4788819b12d244f44c841ad90a21f544f889ef033625a44c885511d8e34c40cb857d13da250431f84a7197e157c33889d70aaa27d487f8b8b026a0d6c0d6455592d244c44fb87630ccd148e4fa904113ed0f0638b86770cf223a4a9d42f1913a05c211bc3c112aa08dc20a8989032e26b42a888ed20c60dbc7fc8f11135621442be914110d213fc4d889a705e226bc23a8f3512750f061e089b512aa08dc20a8989032e26b44c59131277a3fe44d984ff13564d041c889a6878308dc20a8989135a26d493e89b086e70a843408e3a846f08dc90189ae846f08dc4aa8373269624ec24681a303ae26240cb8fdf19b226cc3879167136108de343934b1276269c2398237078226c430a8d9d1d550f068b389b30b160dcc4aa934b1276075c7ef8988846f0dcc23d89a90cbe156c3c79089046e26221b9c87b136a09cc4d892031b3a18549a582a11c8d025639a8094850b2d1c142403d807200f413e42f785ee25d216cc96b08da25c216ac56906110b3652582d314b10b2e16582cc84bb097410f42cb85b2096a15dc2e503e60f141334027804e0b2c30d425d85aa0b4c64d421f9b1206a416b8c6082e3582c7db81710a2e1c5c00f825d0e7e243c34e834304ea087c1b9425d84ba05c40f7425d803e145c2918305052e09ccb77959502e2582c37a825d0782077415d425d86864e9412e827482e3007c28b85230e2e09cc14b890d0e7e1d1cb778fb70dea56540b8830529ae07740708bdb05762c2c9d28bf105a62fda0b8c6a102e2535c15ec1dd049d05c665c8170857703845ed8bfd057a0aec5f8944f17ed04b608a812c8aa7092479c91be8a6b079c52385cf071a022c02886250ac61ddc55a8bf28a3f0cb49ae4101ad5e0ddc08082388a3b3bec13d44e78452117a270c75d0801136e2ca957a89b3090c6c1445f83de117c72644d58e821d1c38c88e889a7023c130868905b501be11e8dd880571d04355802a8017002c03744cf801617f2262c00b0ca1130e00589f8897f002c26a44bb80162922258c00b16d112be0058ce88027002c00944a58016235214ec00b0539128e0058936893f002c2a9449980162e4a222c00b0889121600589cc841f002c107445380162d92228c00b1039112e00589da8883002c2c843df80160f7a21fc00b1945103e0058c728803002c41a43ed801633f21ecc00b14650f060058c2482d3002c0b4421f8016087a1dfc00b09490ee600587688753002c304439b80160e6a0fbc00b03ed0e9e0058b168733002c438438b80160e2a1cbc00b0c790e3e00587de86a7002c1a9438d8016504a1b9c00b18890d9e0058c6886b3002c5b84279801609e21abc00b24410d56005879e86a3002c6c0434d80160e321a4c00b1d110d06005956484fb002c13e433f80163f9a19ec00b26ed0cee005851c8673002c826433580164ba2199c00b274d0cc60058a92865f002c5924327801634ba192c00b1a6d0c7e0058b968633002c96f43178016495a187c00b2ba10c2600588d0860f002c3c342e58016))))) (q (q (q (ReplayFast.packedGroup 6 0x392096c379046e25dc4ba8951040e36cc174820127024e249ac40d78ffa0d8440f40cd80e2046c127404d8c9e007424b8381080100460668011025a045406b94d6802304b411b81150236535c355818510c60044038804d1019061635594d7025a046c0388115024206144db83f9033608140cf83c907b10616a6b8247025b535c066812d0d421aac0f9821d030a03fc03882370b4e0a1c111844a850f2fdc6568289193d08760f980cd0b42535a0f9c12d0d5a535c59b927f03e504b6a6b80cd0eaa04b4a6b41f382460414a9441198a9a455a054c5172891023e71783c71c6d01c605481ef00e2023c5458118811f07bc03880a9011e04661648119050e146a047c1ef053201c40f781f3011e04b20f9c1ef00e2045408c856b000906a6073851a80e301c414d81ee80e301c406b808f815206a40f74071815207bc047807103531ab435582c8813f12440cd4071811e01c40f7408f811e001404780a9013e0b240f781a90336126c28d41a9811e027c0f7851b01520b240f781210439023e054809f059207bc353808f05a207cc0d4857d05ca098416d88211595027e04f82d103de171414c87b703a20b6c147857904a90b460f7843b05320b441a48121071d0d260548ad105910b460f780a905362b4435682c8851b1aac03840a98b0207bc05482d103de122c1f68045023204540028569051a170c20c8932851b023c1a4828d07be1a3c22043ed85a2035c002887b2dbe3cba168c3ed05a215745138052880b246c22d43ed8aba0e7c2e482d1085a0fb498b845087db15742478391083e17241b582d1085a066c4db84db063e0f2430642d18aba17240f7848f0722105c20f805107da4d4c25387f50ada15c43fa84050c7e0b422aec48f085a17242ae8f2f0746002420f8c4d03360c7c029845107923284308860c8abb107c24784290ab91606247851b03dd157681a8004891f02a40f743fb87f6066a223d27f00a50fb62ae800485c3123c0cd4287891e0fb40cd421d850e05741e382e0805306a4014819b04c207cc1e48266835309840f9821d03a100a61dd82c90d0e111c07394d7136e09840d481f300520742223c29900e609840f981d104ce03bc1348263088e06a42fd808e8afb02a41f640298b6a00a43ad45798212093a267c91b00e50c4e6788313197912ce2fb80948437086c15a4447853209aa1e5c2b3056e0f0c17142c987f2133c0cd42a3893a066a0d5c2a1053608dc4b880bb0546066c0d585790bea25bc32e866308de13fc4b58b8b059225d41d2854f266a400c42a8633223a0f2a151c971054619743318c5b12d50a8e150934b05360e5c14d82a1017625bc2be80e7046e25c446488c7119625d4223896b05463cd44b64447854208dc7718c5b021206cc79342a389f211a43fb923d0bda214c42b8eeb10fa1a5c3198635086a0e14259876b0d9e111c151457d8a9e0e5c4ba457992e2066c0d5896f069e354c4b5854f171625d20d1c96b08ca11a40cd81a312dd15ae88192a90c2915a678a89808a77099421a4539875a066a071c01d0ca501ce03980e304e602544ec8939126a065c27b893a80e7276449c8947126a065c29c8073127e32fc96889448a7302544a3893513b221a44288f11227a24e2294d03503351366771819a8827039c1508d9687ff122c4a4439980ae00fc1d4407b801a0ddc24581d5066a0ffc1cc807a87af104c45f85c720d60f5c82f448ba696122c26c8fbc8917122c48a8f3489b325c40a0899925a6283a245ca0f033613fc07d800d12e2419c4cc433790623b8c19b4415882a26721dcc6191add0d2e8b2845886734f2c11b42fb8556103a161cb4b04461b9211dccb11622509c111928b1a2503e619c8eb0803b08ec054808b0152007413a84210bce1ada00ec4210152007435b40a9936e02a4022823b025a03e2054c23b0152480c23b8497033a077451182bc847702a42168641136e14ec2a085470a662fcc11d40a9815226dc1618497083e0a6413e42c385f626dc054834b0c5e291c06b84291e9633b424582c2869702a411d42fb936e02a411d80a90e6a0ee414c86a10d56193c2e4853f0a7214c431189b703d2313400488d30eca0d2c17d84d9002217a226cc7350b92234c14c86ab09b214a41d144d98722066c29c853f136e08dc04a9449134a17dc26c826085f724c42428aa105f615a4b038341052d15a62428aa123be14a603f8f7085f70bec258c4bd0e1112162898cd0877326dc27340a9885610b424283b91e5a26dc25881150c5a02a2258c62d04e90ee64db842d008a0ee4216804501f33bf407c4485885a14a42b084b1053214a42428561894e09b47974485885a12c408a84848a5310642158a470a91149619680948a1b008c47788f9027a026a26bc977006a2852268c07f0335132e1fc819a88d70e340458f5303cd07ae2cd81e50b5a1c040f542dd8a5e150c16e44498f2e1e542659298882b135c29480aa881b3cd43b94409891a066a055c0cb09ae23842c285250fce13442244095815627fc04a894b12e624642048a1118b2266c1b7955b14123cd4673819a815702ac204c0952696252a17fc74d02b6482c3898aee815702ac0cd8a1109fe25cc17f9067133502ae17f899b12e602ac50b86e91422528420a42ff812a252c8fc8c58815702ac5088581143e41cc50e874d05fe) (q (ReplayFast.packedGroup 6 0x15d434380ab05ce0d7c1398095241217c457542a78fca22cc89e8fa9133d0a861b8836f133d070e663807882cf21ec03cc07910ea00d40e18095054e00340b381471e6a08cc3948a04815f1b340578f411409059e03c82a70d0e06741bb876302ce0bf41508da2818303040638ee309bd0a9e03c84d703860254116c52b046d070e03c80350d0e070c26b8fa90cc222d4401887d135a0bd4060816122720754039836509be0cdc771966d0335070e1168079001a144c38b80350ae61a1c4d682fd0542415411c901d270a5b8454884f5038632d2116cfd900f10286a03851c80f301e41b782cb056a3ef4aad8911052a025417180ab02b644f43f187e706c6200c4ee832d01420af415383c108fe101c88691bf019e500c1168cb708090af61b782c9046e081c15e42c98182032c77189fa857b5504aea865d18b627ea050c2cb00f20a5404a836f056a3ef4aad82e3015644f43f1836313ba0cb434381dd057a56344d682a101410af603980c3227a1f9c3e5819b248608da15ac295012a0b8c0558557056a1be400f8763057a3e8c68582c8857b1be400f836f02b627741af82bd0ce2157c2538f350cce0a9a15ac295012a3d040cd8d0b23d204d417180ab0aae32fc4ee835f17990a9e0cd81970d0e27ec31f924e852b065c08cc4f7046d02be36686d101560a1c5bb4079932e01e42a880ae819b0a1c16d40af932e355c11b4079932e0b2c343809505a20b8c11b820705ca01e414d80d705b64e0415a407981760b8c05588e3132e1a1c28b8079270a03341af898f280604646cc8b9f08de1ea40d2819b1236318c1d680ae8233042466140cd852a042415a40798a2e265c2b88079019a0a9c1679448819b1a1c23784d90f5101e617180bb0a2e02ac38b88e3132e15c41af898f197e0cb47de8079019a04d40d294b928922e8a066cec710ae21f427c88e30d0e21fc08c86cd11420e143a2938b0f522edc21a84db019a16fc2d74079a80601d403c822d08161432172c47f0922264c1a7819a85c70a1c1cb42db81ae01c2168c2cb0ae202540ee8687046e0a8465a8a5d01510b2e165899f132e3ea445b900b1a6201cc2a885770336238c79a8ec71f790b2e92e836f032e285449085511ff23e8c6858fbd0593148c03941c7838e04960928072812f25f407d4017894e13b400b815f012e09ea159ca71056509b654c826d0336150429f8aa5154e0f0c5554065837603b403242a58a7a1584218428789c2193c143418591de188c0c24287850e0a942b185350eba0c1a152c4e1264a111a047c3f903360a94164808f167d0b261e183c916790a961fc82a5033506f617181bd177d0a9671b8b41078a38c2125c24b00e10a4e1aa832507860f2c6e88d42851f3cbc20f8f2a850f0cfc14d401380262a2c1ef42779afa08546de42438532004414d421d83ca07a402941f392d611a44b741bb898638e20b8c71702e20bc428f832d03ca49ec11b40ab92ea02ac50982f7133a087451081f300e606ec9de923509fe4e3c330819b2cf6182c07d41f392ea02ac17b899d032e284c2a8821d14420a4c1bd8375088657b40cd8a0110a21fac62d88b90cba1122055c277240606ec287856d043a24742ad848d0b1602ac4ce824318b63b8c72b81c103861d640f984ad137e0e547ae8ba52265090e121807304ee12349018a19043a2884500865f08da0dca055c21d240628645108975032e0a1c500865f01550a1e13b821d144225d462d865d2469090e13b848d043a162c0dd850f0486280462d8ee301fa040c96d8ba52d7109de9a58277043a28849018f65143109de9018a1900e608745108661033611cc43b966d046d090e9018a19043a288432f81bb071210520ddc21d0376284c1218247a40603ea121c24300e608744ba8a21012a1c3c12394991339091e0dd8cc71425090e10e86870376284c04a8a210cc2589c4ce81d923f241120ddc21d144202543878975006a15444ce9303032e21440dd8f1106ea563caf680fb00e6004471641bb9fd63c444ba821d144200d44ce819706da1e5c0dd865d271e0304ac790ab01f508764ba821d14261544121819b09fe450442882f725962672121c975043a0bdc4ce81971426090c8328094848708744ba891d14260bdc4ce824302e228640cb855106de3e8c7fc80731e6a282a121c24312ea087417b899d032e284c1b78ff91992282a121c975043a0bdc4ce8197142615440cd84ff2571087610e934b00e5087e1d58072843b25d4acd899d032e09cc04a913d06de030c3f3887d10f6066c9018b551432280423985f11e2602744b296b884370584ae9804d2b2600ec4df420f802212da102c30500e1080613b821b056d07ce27a88451df106f61218d42833f087c12e82ca832b14540cd400f801e083a0c2c5af11a60bea096c335075103964968b10819b176c2eb845c809b0cb476b402b803a3472008d4d7009a08dc00894d7005603343b180d701ca056c1b7812d037a0dbc3f287e7205a200ca779541012a19747db412d8182032c4b58675294e21b2072c361032e418c27b836f0fce02544018fb72dde19740ca8a0081af26741b089508057535c066801106f2480c11b94d7060a035c19a812d06c228844ce8a13032e485493e815b040e1c4c3f28095102240b4191832100560a9437b84a90d9209fc1898625022a) (ReplayFast.packedGroup 6 0x18cc262422d84822f8a113c4a50031087e18d826881af0a1c06b421b859a0b0210cc23f00e1073e0f481ce842314b41524051850e0142107c4bb0539081e143849e836f0a1c0db41b1850e06c2102c2871995076e0d6964c83970a1c5bd41c3850e0daa0dfc287040906e61438304836b0a1c650412b850e04aa0d6c2870cb1069e1dd84a0834b0eec1d1419b877618520cbc3fd033505f61fa819a82e30fdc0cd416788f2066a0adc4830335054e1f1819a828f0f940cd41418722066a09dc395033504de1f3819a826b0f740cd41198c16066a07dc601033503861c9819a819b181c0cd40c78c06066a061c3db033503061f5819a815f0fc40cd409d87c2066a040c3ef033501fe1f4819a80ef01dc0cd407d80fa066a03dc507033501e61d8819a80cf0ebc0cd40638a26066a02dc00d12e10136181885d044604da01ac2870f5d00860108035163e08646b1403584261132007c4651d5100360269203046e003401a800f087a016c5ed807880b70204006803511c61544026801100b602542808063013a450414b8855109e476486990e303361b342f5851500fe127455880671ee20334108836927961a0c54d81f905be235c36589530c861ad2031c081001a154401a800f0542267c7f680c280b701340088081001a00d44718551001e0cfc0b880ab0542267c8e38713231622dc0cd900b1e6a3b1c4ca400d810201340078911132e003450a8371018622cc45a884f100608dc1b2807300c6025419f8e0300b5018e39091d90336051c2b2400d809a244417880950102265c0068573081a281427e80af0182018c03d82371f62434c44787ff0521030632e80812d5e265a040c04d001e065c065808100e600440ad836f037e1fac45c80c1018628540b88118818719ac62040c186de065c00780cb02b6013467395571ff2066c04a81b900fe23ca040c00f019606d421e80e700f30774a55404d801e10f403183ff0916031c0268a0f028220c47ab8998809b018c1ff80fb001e09cc04a887b033600345aa8998801f018c007819b009a27f403c84812b6a01e4031804d01f609cc04a8295133101e6031804d09160ffc07d800f0336283c0a0899903ba065c061815b06de30147fc95571252281c04a897b1de61f64334404d801e066c901804d010227ec0be8a0313262f4c03c4081810206d40cb8379036a08dc27b820706de030404a4081846e15bc28a82070102265c1bc899f0542030404a832901c21924b3d40e183ba32f4534944881830eb4241860b2de2578c0ee93811979020611b820710ea135c107871306e201cc62d80c10cba1e42026c00f0336185c90189fb02fa241c4c982f1227a471404a400f801e018c901858d13f9003e00780630102013428184ff012a24441788a0e809b003c04083bb009a018c07089971222283c0cb82f10233046404a40e18aa2003c04083bb009a018c8a0885110aa3c44427913d1332238c178809523b208da04ec0950602435c4ca834d015502061dd804d142a267c27f9066809b003426b400f80c61e3c07d809d01c2003c01a804d0a0613ec04a8a05067e32fc02dc0ab05ce08ca026c0630f1e03ec007819d06761e3c0b3806301f6003c43a820f027601cc1b88161006a02ac8e382e711620a5c775940300b602041138095009a071423e840725ae2712040c06301f600d405582e7052e155c43a820f00e602041138094810321d41078035197e1b9c5028135096a0e143298b0c80b7067403180fb10ea083c03981610776016c11380950a2e0cb465f80810436072a040c3bb038a11f42038653161a1164277951080b7500c0d78039010211f4203805a82770dc41dd828702a601c405585570e9a471c4588fd30ee2539c366863308fa007409d8435173630220b3c00f06e2018c3c780fb10ea083c03982fd044e025428b8acc801f018c3c780fb06f2003c4cb837109fe059c143847d171601cc0ee84711a05059e4cb91250155003e3c7837900c603ec1dd9379001e140c27d8095140a0cfc65f80ab05ce2772007c91106ea065c23e840702ce01cc19f800f01560d8416282fe82cf056c389837501861fa491a83a50f3103864fd817d09fe4ef44c9409d80c61e3c1234079867e02aa031c0792696027404a8167124a070c03c81a50336069c1bc8063035a0e5c07041ad89fa06b20d3c095124a13f40d381ada9e608da0d3c095034e08b44cf41a791c60f5c070c48d0dd22a6c0398687132603845ed866308da30b20d2c073013a02542498236813b059c0e1807904e60de415081ad032e087c0cd81db00e611cc06182a7227a1a541e98f13107e1f9c506809d034e069441984fb0ab623c425a88ff1405076e03c81db038609cc1bc82a10d0e09542c4848912fa1a046824255838601e413982a106f2143c11b820703b615b429682f2843f01e410f80790386059c1398379035a0a84343913d0d2a1f9c2ad848d10661f2c43e831514063b8c11b9385040e104a0d6c2730542267c7d488b510661f2c43e82550336156c246934b00e60c544c981ad1dc509569a583bb04e6267c330868700e611ccb068697132618cc23d8a251cae3a6a0b3c0790386059c9a5850520624c8420f842101c22f6c61b8b6d04aa06945fa84bd0ba630ec3b580aa82cf059c03c855927ce2fac1c182b5050e196457942b58336))) (q (ReplayFast.packedGroup 6 0x65c7b4811b1435005e098810702e61c6411b80350052059421a8f3d04f61cd423b805b0b3e164c00f952d0e1212e42af839f0282301c21b85f50a6e102ca24816d1e36008c00b813320920c1c04b8eb482db00340f68f9703e504c60b284350b3e164c01a84b102ca10d402481730b26121408387190e7d041e006817312ce059421a8f3d0b26031c0838049014612140d2915f0abe10dc29b816d2521041e00685db02e61c644b38165086a3cf42cf8593006a041c21b8537033e1c2439c8423026255b2083c59f0b2600d42af810682e700d40b284351e7a00a40b9805a82cb00a402d803502fe02ac0dc816482ff0034014805b0b2602ec05e8203046e05fc0c9825b0bae178c59c847308ea0b64031932112dd096e00681930052016c16680c70bb611cc886914b12d5064e00680350156259c014805b240e025436981931c7a176c2eb832082ff02ec0148f6882e7003411b80ab12ce481c04a83310da60cac2f98eb704b62b8c73d85db0bb205fc12e4029806a480c7bd8c6f002200a407d85ff240e05cc055414b84c6528a014cc6f052e167c2c980350052052c3ce828b020e167c2c980350abe131a145cc6f0052052c01283810b3a4d8c3c98280829700a463782970b3e164c01a80451e7a052c14587090f9206940ca82b900ce05ec0cb428b805231bc0a58035015600449018f7b028212f40b9c2f301f1052e11b8f3d008a10ac0088f7b24060a5c2cf859d0b2600d400f828b02820bcc036833726862d7c0b980e7076e052c8cb428b9e7a0a5c2cf8593020f1c240cf40298d6210d479e82970b3e00d40838029240e128a083c59f0b260d04258810680531c842f18c6f086a3cf413d801d052e1a1c2c98035027a0d0c38e828b090a14248cc80491db20974014428b801a17842ef859f0b26007c33680350516129c1cf81f10ff90c961928434866f00342b993730db6290a179c46705e50c9679e827c80a70a1c0294321801a016c23a82d92d8625ba18dcf6904f90c5e0ca850b03490c5604f831385c23da2183c5450a6e14f41a190490f4d05b60b6816885ef01f417b4305832e24c467540f58f9621f407a857b0d35014e128826300a50c0e34082cc8603101c4568657086600fc0d242ff937e0a6217dc14127850bde03b802285eb1a1c7b4428985220a22151c16305450ad62e58b0e8513027c15a4283850604a412842839872304c1419389181d06a67b4805b05ea06a407682f7168a1a2c5a1927f05122cc20d4c05b05ea06a460f868b183a49fc60882832712302a0d4c2f500b60bec345868d183606a461742fb85ea016c618868f183e06a461a42f785ee3da472742f785ea118402d868b0d1a0bec17b41a9835209aa17dd27f1ed20bec1448dd485f749fc9bf96ca85ef3da4166937f18050bd602d82f501d60bdc3468f6917864e2462142f781d63da45e342f59ed23082179c47113f50b9e34381a885bb010c1c342298b96014412c421d8bae206a09bc237026e08740318a7914ee52c210ec1372206343410e805b08e611bc23289fb080e076c05582370bea344c114824f9036176c2eb910c845b0d844b7421d826e440c6868ce5002211c4109c00d12dd04de672821d00b608b41738a7914ee343435586a5046e345468b82dd1962084c1278d09018204dca249426849f16e499b4213843a016c11686ab1a2a343417382dd196216e43528d170c3208dc008824f00da3ddc588886f26fe3c7466193c90426312c0bd8cf685bb016c3558d150022098c1268b8713763354077889f1622342401f805701ce0302116c21d00b60b7411682e799ca04a4008422d80b6344c68686530d621aec68a80110b6208dc1738b1126ea330c10b8cb104c62e1c21a80e10f6e08b466a42e7844603bc6588263170d0b7668980950bee08da10ecd0d05ce0874689868f035a345210ec2e7035a0b9c18b8a7914ee2fe416e83510bae0872173c687012a02ac173822905e63d1c5fc42f381560254173822919ca1a1c7c28cc328a63d1c0e58d1704a65af2174c68703350b9e68985f3046d08a612785bf0b8208a2172c275085a0c3a171c80904610b6e006896685a31aec02d42299a2a1dac68c40f1845203c2167d40300450b3641c86b500b5046608c805a8597031c0be415b8a72056c91d402b8e6a00ac32942c9881214a214cc40705310a76319863905390b1602c80e6858714447cb42c1a406016a15ec247099e049214ac29509950ad605d807283b70a1c05d81da854f194c02d42a58b9a0692151c07909e90a7605d843482fb019c0be407b80f6050426042998a721162073c0e72559069e07381a681bb039c06e40df81ce037a0eec0e703b904a6073829880e704a40394123824601ca093c12700e5027e04f8072852b0a8c039429189a201ca05dc0bb00e502e605c807284d3125c0394255892a01ca123c47f00e5042e0858072822f045c0394121824201ca08ac11500e503f607e8072821b043403940ff81fe01ca084c10900e5046e08d8072823b0474039411f823e01ca088c11100e507660ec807281a3034403940d381a601ca06ac0d500e502ce0598072821f043c039407580ea01ca0eac1d500e5033e06780728207040c0394105820a01ca008c01100e5087610e88f4848301a4161423f850e11aa05fc19d017d024604882388467) (q (ReplayFast.packedGroup 6 0x16c11b8f690bea043404282db033e00d476c8340810b05440858c01014a02145c0410ba516042a0a8ca4702620c2a08fc00100b205440ad811f05b5056e0ad8340823f016400082372c0e33947b4811f083e016c0d282470b26170c243820b0dd5056e1588c85143505460ad815d0686582c0a8415d91520b6c068830a82b7073c1a190f282af055c11b40d9834e0364a1140a5970232a46878c4902ba0b4c05240598002107c20e8059084204f413d4157841a013202cc0a30092107c8d580ab02060004210839b00b209a408f805b046e17d405180051daa170c40d85dd284d016613d81e9235602ac7b490e1046e01b4229817b018e039c02c84cd029e064a0a8c2a11a0d04c653b9180823b28ec51580e91489042e39c866482070b0434380991ed20952068c6f90549031e049809b80ae037a04cc001073501fe1098463026500060008f3c80e7084c28091292949019e2d9823680c30254055813103720c7202ed2031ed1013e1e784c907a9008e72082b70ed63912000c04b0ba215840f28001009e0c5c02e8263049a008c2978533087e157c18c82df05d606947b49403148e5124030809b00fe0bdc3dd815680c34e740c68161100e056c9b9402380ba0934a0185d100960c5c0278001148e15840f290ef004601cc0b18061240607740ce828105be0bb417590ad031e069417b406180ba3da4027405d83ca012ca018561148e000404c802302c601cc2e88317009e08dc033805b018e018411780d100ba0a8c498809519d64312068c23700b607940ba82f704623fc2063d40300e6012c2e88317148e1584210842b0d7a06742c181dc80c3019c11b81e50096500c2b08a470002026401181630ba20c5c02782790c8e107c06381c700ba3df40308304818f016c52382f705c611cc2fa8e368133068405a813d1e9609e2033d403009623340338073016a04f413c40738ba2012c18b81e50046058c03982f7034a02648484073831651440c84067a406012c46694030ba20c5c0278001148e15840f281dd033a1af413c822f027a008c033841d2939019ea018a4703ca019c0c08f1b04de24c40fe8af480cf019c0e281c680cf05840ce92f326ca0afa02ec05b046e012c2e881a508e601b42fa8b5f1682107c0cd8b4313421be414280aa809f000405d804f00ba0044134804b119a09e4033822f08ee291c2e8856103ca0a4418b940305120dfc0ea80611efa065c46c80fb0b5e1b1c19e4067809617440f281a50abe0c5ca018151013209bc3a9818e809f0004523804b0ba215840f2804f013e10742088067034a152403988ee813354dca28901880e7012c2e8831702c642b40a882f9031d013e05d8073009e0492039c0bb0002291c02585d103ca0994126804f08ee01fc04c855f034a01e402585d10ac201ca04cc47705020aac0f2804b00fe291c2e88561131a0edc039c3172ab1017602780bb0002291c02585d10ac2079418b9403013201cc08482bd00ba23bc23b8f7d0c8e23640f0806a80bb0004027809900e60424a0185d100960c5c05d8a470ac207947a58279045e0dfc02e88d91ef901ce05d807304ca093423b828105be0bac0c44099a8061744025831703ca027c20e810b034a1d4c0a8818a80bb291c02585d10ac20794068805d01a6201c126822f06062b3c4814075821204da027c04f020a040c672404f809e02ec0008a47009617442b081e50522500c03a81a503ee008c03f855f01320d1203fc40f289a0aa2027c04b03ca013a033c11d023e3392027c07511dd00ae12390a1080e3cfc4774001800200ac04f80bb0e6a099414585d103ca234c03387650ec6150c027877508ae01ae04b8e4e809f00ac000809f01761cd42e881e511a6019c0a08291051d00ae2e881e511a6000402581ed009e233407d802b04c61aea027c0010a620b2402d81ed000205043b2875d00961744063804f00fe1e34002870100d605ca063c75d00b607b42e881e511a6000403381410eca150c3ba80c1018e115c41e80ab00d603e4112c47508da27ea035c27104ca00a471f404f8eba016c0f288d30ece013c0358237012a17cc1308e4704ca05ca0f6c001028217440f288d30eba1d9c025841f013a054c1708409028e016c002804f00d605ce11b80ab012a17cc76a406b8a8e14c40f285210449013e0f282f909aa33ca000c75d009617440d282370156013c00088cd051601b422982f90df22d3c19480948003013c2e8804b034a079446980010bb2066cb0386f928a23e62000c23700b617d40f6823705622d8c731806d00d602ec5f480010f821f440b98151192907b629882ed2159013e2e8804b034a15840f288d3009e14c40f6828b817609a401541ed846e291c0738cbf0a16058c856809525224ee42fb81ed1ced013e2e8804b034a08dc298805b197e42b40cd80952772013a12dc08d070d07d63e087bd1e3a1fe41a381f48347210c02d400d801a068a0d5c00d035507ce00681f28407003416c41ed801a53420e1c00d14ad06e6006837c8327003436d417f801a183a056c00d0159029600680a482e70034ab5416d801a15fa0b2c00d1191050e0068142800300340004133801a25aa098c00d12d9041e2e481c280532f2c0778b48803f17142224017801a00a402d8165086a0c9479e8967046e05cc0838131002e2c0c2fa806700c6) (ReplayFast.packedGroup 6 0x34c860910c81a7101c08b823721860132068c00d0246164c2e8823715660022065c06b002204248df80cb1cae01ac00881aa81970034065964700d604241248407022e002c0d2804b02ad032e0358109049246fc203811700221724102800102ad02e6203806b0ab6162c084834a80df1724000822900960614583406b80de02e4065800b01a6034403580df221a0ecc40d40d3819602e4037800d077e002c098868119de4dc408680010aa611544c1842910ca2e9427983390bbe0c040c384a7039101be05c800d001610d40378ba5028d01be05c806f01a60a8471640cf8d0201aa037c06f019e02e41bc80cb01720034069868106b2035412440d3819602e403580d5237d01be0068435019e195c06580b9001601bc5d2881b1c9e176c8868096819f003421a80cb019e002a05cc0cb0171033e1c686250452072c083811e8197003405d84e7071a022c0658b370249032e54c818a8177194c08640b98016003402d823f089e003408683bf0cae191c46c800b043a548a037c001028d002e05d876301760034005806f021a02e432b8647077e22aa05dc0b90a32002c006806f021a194c03540b980160034037810d0ca6195c1df80b90532101c29c80d3019e06541488189032e0004172813b0852175c9128ba5107604b205cc00d001601d402d806f046e02e40008435280e0474862809481730034005807500de0c3c4ea8291067102ce0f181d080df01bc08d81368143000429d406f80de146400582370022028426580011096013405980971b0e2d9c1118eb48167077c1f99522814301bc28c800b00220034050800101c202e413d807f846e004403f8097045e02ca05cc519046e191c059809700ff4e2403f40b3aa46236438b945e8143146411b84351a3a05cc13280b30bb2177405040b384ca146411b8e5b00c605c427884ef09d2565c050c7a1012e01fe6c38dc5042a2d9a037c00b046e0044006806f00ea132c00080a10bc6013203ac4872d26175c3b6940702a210d2037c0750531002e005801380220a6a005c00d0016007421a82090016003400e84350c82192c623838c8017003402d801300de01fc0058519013a2f1c721823d095e08a46ec407f801a01bc0da9407036e187c14c830f019e1a8a037c00d086a26dc13e401380b60a1c0558639002610d423b82791c7e073455780c1038e2a5c0ad876e8027016c2df812b00a214641878a9900e202740378bc6801b02ec14380ab02a6003400980b900b601fc31c810f01fa01c4059829903e604cc04e81d901ae032c60f812b183902e605d80cd14fa139a03fc00d19c9004e0098d0d002600340a980bb021e03f4059807f00b502ce14380ab0c7238e409591bf013a38ea009c00d02a602ec0598013021e03f403f805b08ca04cc8df8a75025604fa03fc01d03fd004e00681530176004c03f8127153203c203fd203017602cc05c8bc9037e059403f80d3059d004e05d82870156016c2378013179201c42c5822c802702ec0068153024e016c237818d04263c5499e400d82a602ec05980b9002203fc08a811100b601c40b2814f01ae004c0068299080e116423784dd2936084a009c013237e04cc04e88de802729d40958012831b016c237800d042646fc095913282a702ec0a9829b017602cc0c7818d136e0b920c6c0bb016606340c7d27f14ea0b320c6c0bb050e02ac0a9805b0c7206341498237264a17d4720415381760074008808f0022054a0c6c0bb031a004400e81530529063605d829b031a10b4148808e831b02ec14d80b3059a29d409f415982b208a4159415b8ab6056a0c5c6bb056a139a0c4c195052205c20b9c52d0a7a10ca0aec73d1f2d056e109846f0a3207ca086c10d0869054e0878ce482a3000413d41478e76391a098c08b036e079a090c6530d6d047e0ac81bd07860c9a08ec0630595045e1da80d308b10436000827c8217015c07341038a3227ea07dcd7d1b7a085c75540178b860b8c0608017103503a607d805a81bf1ae40d140d18b92170c166409d8cc604ca003c007046d026601a80aa810b114c10f80e91145013e3608700800f001c0a98147000201340008007013a051c0a98018808b149416d40199096512456b8ccd145500265a5824115fd001e000804f000e045c090841f04f9001e0278103000207742b98019010a001c15281a50b86029411b832f012a013428b91090805001e000839b083a107c0228009000e0064081804f03ba05842b98f6921c2111405280df012a047428b8445046e055c2f2804c810b107c00c804f02060004210841d08220e7413d84a703ba05840428573068a458a042c1e90a16129c0ee81610ae6070411788470bca4a4402682368033026400c8f6880b354bc18682da8033000401f841f084209ec208841d0206013c0c0817503ba15cc00c84bb054a129c8c0404f8002016404a804f0842111404240a5a8aa08da042d1fd046d013e02c81030426107c04a805b0be2140c2308385014a174c04280ab00d24bac1de804e814b140c1c286cd1fe5021604a805b0be2174c055800503363b5202cc00100b2107c210827a80b3021419f80ab00b2000420f841d0822029424c83310261029619f85cd014a0b6ca96834104364602052c23701a2001c01f823a810b0164000811f000e011401f841f083a10441cd83a1073e)))) (q (q (ReplayFast.packedGroup 6 0x13c427784e32b2e4f2c34195370045003e00b800d0016004402480bb084e12fc05e80b50026217c05f400d801600440048237009202f42b7816700da17d4006803d001e2d0455485170e2e008201ec2e91692145c38b80e7156a3c6a006c00b002208dc2fa800900da005c02480bd1c8e2d2400980e7001a02dc06c40178012002c11b8049002e109c204803d00ae11ec02981d703263082029c00b084a4232024c00900ba002c0088053015602f405a800900de0c54073801502c6015c0528075009201ac0ee4049a2720122052c2f5001101be005801104c60024189823700da0bd40378a2b145a013405280a90129001e008800680471a1c011401f8d0e007a002c687000902ee34380ce807b1a1c01e405b8176016a07bc68702b103c6090805a81b31a1c06c40e58d0e069a071cf7b00b5037e34381a8819b033402d40dd85c2016a06dc0e300b5007600e805a81af1a1c10140d58412016a028c68700a1034e113805a81a3126402d40cb9906016a064c687036d030e34381b08173233402d40b78d0e1f3a053c80100b5027e3438f8c813b1a1c72b409b8d0e33ba04bc92f00b502163d6805a810742ac02d40818d0e20f203fc6871df501d623e805a80df1abc02d40698d4a016a031c69d00b5012e337805a808f1a1c33e403f8d6e016a01bc6b100b500c6355805a8047002c00b80ab084e001200fc0090022002c00b85170156109c25f80bd016a2d2403680c3003e00160028e4d0ed6394200fc731156a07c40ee8ce4802f002486f8408802728e4672400d8016109c25f8011017a109405a8009035e4dac9f2805702be039c08982e102ce020409a805b01ba13d40cc800d006e036a005c009002e0b8400880130cae08dc036801f08fa002c2c98ab30046173c0fd80350156042c229402384f6031c02640178022001c10380ab00b6004c32b85950b26002411b831b0b8a07e42e782db009617d42f98167012a1d04a2080630e7e0fec38b817b0cf6029c26982d71e15002e00880130cae005c13e80310046004400980070b361184004847d24060b8411b820700da02ac023800b05e212ca011c0110026195c003829f0012008c23e8c052b92064a011c0130022005c32b803104f9005e00b8011002607e401a80ab05b608dc0fd85cf0b8a195c2cd8009004600fc90182e100da01a413c81dd015604f4035c0bf008d01a622981750302009c06483a7012900fe0048f69007d012e76a8260807f00240098011046e07e416d80350b9e195c2e28007053e09e401f840903ba074c025817503020d0c1b3404b815602141c5403f9fe2016a011c011002600d405582370b9e171432b816708fa016c2fa8023007e002200bc00919ca005c01fc47d1ed1005e009859b002207ec0038657053e3394126944d079a01240044013807e005c009800926e601260c98c04802f005c01fc47d00123da40098ce4802f004c672801700633da4004401780260044003800905c2194c14f8ce50d4e1abc6848b871a2e34540728d13006205fc041809b2b91004e0048049007e005c0ee81610ae6012c11b801302ce033a009cab500b601b42fa8b491c8e060c009404b80123da4024c03f002e0024008800708fa081c055804783ba084c09984d70a9e0dea01ecf69007a039a01fc009002e077401f94f7066a040201fc009002e5ab40ee40178012480c11b840900da005c7b48b48802f480c02d847b0812156c230800900d2005c31982370bea422434d88810f9a064c07b402b8e4212ac256817b065a011415780b680433c6c07340178012480c02d8237081217d4288855b0022001c21c853d0ada42340b780131ed2391a009d29110350036272800c802300240948013002e010c1c6801700860044045401788be109c0f3401380260044004825b011500460088009084e2cdca3d40118022004e1c68427027d004627382b516a2022a007d1770129003627596a4801704cc109835b266900260048255013e091c134805b046e04cc1a7821280130034005806b0022016c0048013001e0a342df8017005611bc23289fb04e60084028814c805701ac008805b002606b4055800f0b7e0a342f586330012002c006869b10ee2204865900b266a00ac03a82531036177401089fb0cc61bf43854021801e004c2df806b0022002c40d85dd046e00340048075002e0a342ad827302ba162404b811b004100ae028831e802f00440cd400f801201ac008800f0015004e005806b00220024009800f80b608dc2fa81ab013a04cc340800e8027003421a85c300d6004414d80a104f6291c00b806b0022002c006829b0142087403f8009801201ac008800b001a004c21a85c3049d004e004806b0022002c2df824e8013101c0ed80ab00d6004402d800b001a02e4004829d0866152c11b90030425002605c806b0022016c005800d001204148df865d046e004c456854b1aa6084a009c00b00d6004402d8009002608dc2fa8407007e00340238105049246fc1ac845909c60e9432e8069070a02e431985c908521a4c440882b07a213fc48888d70055004e009806a808f26dc0004009880e045c2b7806b0022032c0248429001207940008047036a01ba004c407022e012c11b90c30011012e00681230ade443426e84f109c608dc54a800880930034065800b2c8e03440d280490096) (q (ReplayFast.packedGroup 6 0x80405c80cb273e08b40e181ba801b002c002801d0002051a005c0050002003400582331c99002e006800500020b342f3800a801b002c93f8179001600140048001085a023c01c841b085e030c523826d0c423b0c1c3400b80020014004800d059a38fc13c847300150036002800901ee11cc00780c9061e002e54b800a80030004002800d0027060409b400d80020c8c2f580350026025400b80150036003436687271132402c16080ab294a084a006c009046e01b40ca8015019a03a416080070ae6004c01a80ab0002001407c80ef01da04dc10f8177203207ac00f8069001a04a412885191e8a0a0c06881c525aa025c82e82a2803f39440f7876b1c99006e0028009054e00c406a8e3f028a00a200bc015006a02ac00b845300622d2200bc017032a005406680e914560b0400381610ae6004c0008005003605c403c801f054e00c465c80d4803f033400284350702009400f855f0ce201ec5f58ec30292149a00fc001006a002478387050e022bc417c85ad138a04a4273401b806a05040278f8a802f00d40028b5f002a0b0400980ab00120bcc5a480e30062184c2e084528027005411b803501560004004832d0e72046400981bf00da0a9c2294015846e00040028017002a004456a8e3f15a62d7c006805504ed005600b8009046e00d400083230bd600141748095032a00540bb801b02da0bec03081b9070a51cc0b888970a7204cc06b80c501e9006e04a8237006a02ac2f58072802b00240028014802f00240008005030200562c596450425004e000817b0e420cb439c80452a9e067a008c00908ea11cc2aa82128007001409b40018002000c1608007800a007c0044001800600140048001000e00c40348519221a020c1da89c7001a08dc332919901cd00360028009151604a40504007800600040028013000e018c06d82a7002e1462003c003000a00fc0ce800100260794001800501c617144698211010a15cc02585af000e010c35e92b105020b544e082ab055a0d74aa782ff004e0aea003c0050116016a000c011000e000c0028001001a00542738017953207fa00ac0030022001c000800501e10036002801d01e100061608035000a00240188015003a000405582f31d5a35f4757800d01f21864051881919250056160800905e6001401884351516099c7568d7d1d5e3a8c0068245077100460018069000e00442e280138e5a08da008c06900c6175c16084bf020206742b98035000a0024b1a8685061209d42d28211131a02ac179855f274a03e2003c0030232001c04a8237002201a43a74011833a14c41998003019a03a40048013014e005409480108027000c11b819d0666033407480050012082c00881290062005c12682510cca030421a40078006001c00180cd01d2004c0b288d28027000c06680e9033a00140048333002204a401880150416005c1268251086a050499e8012802f169425580030062002409480cd023203a40ce8573000a0b5418482ab0d8e0ab41ae814b01a605a413d80411f16055200ac0f304690046002803f01e2040406a80a71482218c15580b0800f0334074819d0ae600140348063097e0404b1a868504ea084431440038012000c2398005000e002e14c85550449001e008800b0012001c9af823926e5001e004800700220054005800308ea005c0048533000611cc23a82c9042500562eb8015003616a443c802d0122011a00bd3610bae001400b809d008e2e9404d8353004218a41088275273a29da010c55b0425005e2038005001208e43b18677002e156c00fc1dd026d005e2eb80050a92211c91295b88023000c007c00908e611d42368005001d002e004800308e611b423a80050016003e2aa81028017001c007800b000a000412c84348017002400184730bae001c03f8539045e011c007813d03d2001400880910016016409d803b032a05c2008c00908e6001414c802d00ae0bd40148008801f001c09e822f03d200240018473000a02f4128825f04ae003c00885d7008e01fc14c800b005a017c009c665046d002e0038009000611cc002800b05fd00460028586801f00240018473000a003c28c885f01bd003e0038257045e07a4004800308e600142eb804700fe0a640d793cd00170d5c048812f00b1001e001800b0022001c046800f00120b7422f40118016003c0048473000a10d40a0933d05ce0024002824b038e03bc54b8bc50d162f1a005c00908e60014008800b025209e2008c009000a0044094827500862a64038821900ca02241c34011800a0024239800b8256146406b40038006001c005400f8b7e0142003c2e70011000e008800f000e00d40058263001a0b6c128826b015600147568d7d1bee03e431a82ef192600cc9e487ed0fe21fe43e9822b0006050a008c0051cea398418893891b79003e0028266801b001413380051cea00141638d7c8017001471f4007800a38fc00380050142094c0028be71afa37dc1338e75015a021c01782c703e9001e00280a50219001601a8009046e001406e806d00922d24004800b002202d405e8049084e12fc0028075058202ac009885f02c201ac89c40058012002c11b8049084e10940038017006a02ac00680e5001e02bc00f8005013e02045f59206801f002c0088017001208dc0248035001a02ec2b880e5032a02f4003800f07f6) (ReplayFast.packedGroup 3 0x9ac1318001000a00dc0078017046e00340038573000a04dc00580010ace025405a81750306219c02c820f0e3e1b1400a9403138a0bdc78d85f715ad005e000800b04c6029411b826b000a00dc128800d001e159c00381610ae60cd413f91630472416442f93e50272060c4394015806a05aa007c001000a00dc11b800f00274e34026400f800a004a006c00702c215cc11b80010e42145c9c6804d016600340c0804502f600ac89c825d10be1ccc439400d800208dc9c68517000e15cc3a384e505fa019c6e082211a4d002e1218001000a002400582c1003a026400684cb00fa065403b823702fa33940c0820d09e6))) (q (ReplayFast.packedGroup 2 0x1c005800d00b602840008009009a03ec4d2818101d61332008c00b001a0a9c003800500b6028413d800f03d210d400080090366024c9ce804d0732038c063400f8016003400282a7000200da006c0050022029471f4007800a0004003800b001a0a9c168400d800e00140088e3e800f0014161800b014a) (q (ReplayFast.packedGroup 1 0xa9c0008009000608dc009919901ce0b1402b801480230014003800b001a0a9c21a80e100b6003c0508001032a08dc0018011002a4dd400c4015800a) (ReplayFast.packedGroup 0 0x4400280070016003402d800f0142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36823 : (runProg 6 (evenMask 217) (s36823,get4 s36823 0) p36823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h32 h64 h76 h78 h84 h87 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z932 u84 84),(R (R Z5772 u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1890,(R Z7063 u16 16),Z1890,Z1890⟩,⟨Z2660,(R (R Z7632 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z190 u84 84),Z3831,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1160 23),(R Z6304 u24 24),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2080,(R (R Z7247 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2837 u87 87),Z7777,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z383,(R (R Z4554 u32 32) u96 96),Z383,Z383⟩,⟨Z1352,(R Z6766 u16 16),Z1352,Z1352⟩,⟨(R u43 Z2248 43),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2993⟩,⟨⟨(R u76 Z608 76),(R Z5185 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6927 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z7480,Z2479,Z2479⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R (R Z5788 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u102 Z1982 102),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2712 113),(R Z7655 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z6454 u24 24),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z2100,(R (R Z7295 u16 16) u24 24),Z2100,Z2100⟩,⟨Z2870,(R (R Z7817 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z399,(R (R Z4586 u32 32) u96 96),Z399,Z399⟩,⟨(R u27 Z1386 27),(R (R Z6792 u64 64) u128 128),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2307 45),Z7405,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5317 u32 32) u84 84) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1776 102),Z6951,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2513 113),(R Z7510 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z6122 u24 24),Z1105,Z1105⟩,⟨Z2017,(R Z7175 u16 16),Z2017,Z2017⟩,⟨(R u102 Z2763 102),(R Z7678 u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z300,(R (R Z4010 u32 32) u96 96),Z300,Z300⟩,⟨Z1315,Z6569,Z1315,Z1315⟩,⟨Z2203,(R Z7316 u16 16),Z2203,Z2203⟩,(R u113 Z2921 113)⟩,⟨⟨Z478,(R (R Z4859 u32 32) u96 96),Z478,Z478⟩,⟨(R u93 Z1501 93),(R Z6824 u24 24),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2324 109),(R Z7426 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z752,(R Z5410 u84 84),Z752,Z752⟩,⟨Z1844,(R Z6976 u24 24),Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R Z6252 u16 16),Z1132,Z1132⟩,⟨Z2049,(R (R Z7201 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u23 Z2796 23),(R (R Z7722 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z350 u87 87),Z4196,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1336,(R (R Z6708 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u107 Z2230 107),(R (R Z7339 u16 16) u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2972⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z5086 u78 78) u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1539,Z6875,Z1539,Z1539⟩,⟨(R u109 Z2361 109),Z7449,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5614 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1874,(R (R Z7015 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u113 Z2613 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5776 u32 32) u96 96),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7081 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2668,(R Z7639 u24 24),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1164 23),Z6326,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2084,(R (R Z7256 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2841,Z7784,Z2841,Z2841⟩⟩,⟨⟨Z387,(R (R Z4563 u32 32) u96 96),Z387,Z387⟩,⟨Z1357,(R Z6770 u16 16),Z1357,Z1357⟩,⟨(R u107 Z2271 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2997⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1746,Z6932,Z1746,Z1746⟩,⟨(R Z2485 u128 128),(R (R Z7488 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5984 u24 24),Z1042,Z1042⟩,⟨(R u102 Z1986 102),(R (R Z7157 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3878,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1286 93),(R Z6474 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,Z7834,Z2878,Z2878⟩⟩,⟨⟨Z405,Z4620,Z405,Z405⟩,⟨(R u27 Z1422 27),Z6798,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 Z2311 45),(R Z7411 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5375 u32 32) u84 84) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u43 Z1792 43),Z6961,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z6170 u16 16),Z1115,Z1115⟩,⟨Z2022,(R Z7183 u16 16),Z2022,Z2022⟩,⟨Z2771,(R Z7682 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z318,(R (R (R Z4150 u32 32) u78 78) u96 96),Z318,Z318⟩,⟨Z1319,(R (R Z6598 u64 64) u128 128),Z1319,Z1319⟩,⟨(R u43 Z2212 43),(R Z7322 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u76 Z489 76),(R (R Z4864 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1509 93),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2328 109),(R Z7430 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z764,(R (R Z5466 u32 32) u96 96),Z764,Z764⟩,⟨Z1856,(R Z6980 u24 24),Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7567 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3393⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1136,(R Z6262 u16 16),Z1136,Z1136⟩,⟨Z2057,(R Z7215 u24 24),Z2057,Z2057⟩,⟨(R u23 Z2805 23),(R (R Z7732 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z354,Z4220,Z354,Z354⟩,⟨Z1340,Z6716,Z1340,Z1340⟩,⟨(R u107 Z2235 107),(R Z7345 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2978⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1563,(R (R Z6883 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7455,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5640,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R (R Z7030 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2626,Z7600,Z2626,Z2626⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z5780 u32 32) u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1970 102),(R Z7095 u24 24),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2677 u84 84),(R Z7646 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z6354 u24 24),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u102 Z2088 102),(R (R Z7277 u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2861 u64 64),(R (R Z7790 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z391,(R (R Z4570 u32 32) u96 96),Z391,Z391⟩,⟨(R u27 Z1362 27),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7390 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u76 Z616 76),(R (R Z5268 u32 32) u96 96),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u102 Z1768 102),Z6936,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2505 49),(R Z7501 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R Z6040 u16 16),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1990 102),Z7164,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2731,(R Z7668 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z276,Z3882,Z276,Z276⟩,⟨Z1307,(R Z6482 u24 24),Z1307,Z1307⟩,⟨Z2175,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2887 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z6806 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z7415,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3080⟩,⟨⟨Z696,(R (R (R Z5379 u32 32) u84 84) u96 96),Z696,Z696⟩,⟨(R u107 Z1819 107),Z6966,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z7542,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,(R Z6186 u24 24),Z1124,Z1124⟩,⟨Z2035,(R Z7190 u24 24),Z2035,Z2035⟩,⟨Z2775,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z331,(R Z4156 u78 78),Z331,Z331⟩,⟨Z1323,(R (R Z6650 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u43 Z2222 43),(R Z7328 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2958⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1515 93),Z6849,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2333 45),Z7434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z775,(R (R Z5470 u32 32) u96 96),Z775,Z775⟩,⟨Z1861,Z6992,Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R Z7571 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3415⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨Z1140,(R Z6286 u16 16),Z1140,Z1140⟩,⟨Z2067,(R Z7229 u24 24),Z2067,Z2067⟩,⟨Z2818,(R (R Z7747 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4329 u32 32) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1344,Z6727,Z1344,Z1344⟩,⟨(R u107 Z2239 107),(R Z7354 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2984⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5153 u32 32) u78 78) u96 96),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6902,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7460 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z905,(R (R Z5757 u32 32) u96 96),Z905,Z905⟩,⟨Z1882,(R Z7037 u16 16),Z1882,Z1882⟩,⟨Z2645,(R (R Z7617 u64 64) u128 128),Z2645,Z2645⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z5784 u32 32) u96 96),Z997,Z997⟩,⟨(R u102 Z1976 102),(R Z7112 u24 24),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2682 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z6402 u24 24),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2092,(R (R Z7291 u64 64) u128 128),Z2092,Z2092⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7796 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z395,(R (R Z4578 u32 32) u96 96),Z395,Z395⟩,⟨(R u27 Z1372 27),Z6784,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 Z2299 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z5273 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,Z6941,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7506 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z6088,Z1101,Z1101⟩,⟨(R u102 Z1994 102),(R (R Z7171 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2749,(R Z7674 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u102 Z286 102),Z3886,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1311,(R (R Z6530 u64 64) u128 128),Z1311,Z1311⟩,⟨Z2195,(R Z7310 u16 16),Z2195,Z2195⟩,⟨(R Z2891 u128 128),(R (R Z7850 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z466,(R (R Z4774 u32 32) u96 96),Z466,Z466⟩,⟨(R u93 Z1497 93),(R Z6819 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3093⟩,⟨⟨(R Z747 u16 16),(R Z5399 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R Z6972 u24 24),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z7553,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z6236 u16 16),Z1128,Z1128⟩,⟨Z2044,Z7194,Z2044,Z2044⟩,⟨(R u102 Z2780 102),(R (R Z7696 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z344,(R Z4176 u78 78),Z344,Z344⟩,⟨Z1327,(R (R Z6688 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u107 Z2226 107),(R (R Z7333 u16 16) u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2965⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z5081 u78 78) u84 84),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1519,Z6858,Z1519,Z1519⟩,⟨(R u109 Z2356 109),Z7442,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z812,(R (R Z5610 u32 32) u96 96),Z812,Z812⟩,⟨Z1867,Z7005,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z7575 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3827,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1145,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1145,Z1145⟩,⟨(R u102 Z2076 102),Z7238,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2830,(R (R Z7765 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4368,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1348,Z6750,Z1348,Z1348⟩,⟨(R u43 Z2243 43),(R Z7363 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2988⟩,⟨⟨(R u76 Z604 76),(R Z5174 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R Z6920 u16 16) u24 24),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R Z2457 u16 16),Z7474,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3191⟩,⟨⟨Z927,(R (R Z5768 u32 32) u96 96),Z927,Z927⟩,⟨Z1886,(R Z7054 u16 16),Z1886,Z1886⟩,⟨Z2649,Z7623,Z2649,Z2649⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u84 84),(R (R Z5773 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z1904 45),(R Z7064 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,(R Z7633 u24 24),Z2662,Z2662⟩⟩,⟨⟨Z194,Z3833,Z194,Z194⟩,⟨(R u23 Z1161 23),Z6309,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2081,Z7248,Z2081,Z2081⟩,⟨(R Z2838 u87 87),(R (R Z7781 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z384,(R (R Z4556 u32 32) u96 96),Z384,Z384⟩,⟨Z1353,(R (R Z6767 u16 16) u24 24),Z1353,Z1353⟩,⟨(R u43 Z2250 43),(R Z7371 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2994⟩,⟨⟨(R u76 Z609 76),(R Z5188 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6928 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z5970,Z1005,Z1005⟩,⟨(R u102 Z1983 102),Z7119,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2713 113),(R Z7656 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z6458 u24 24),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R (R Z7822 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z401,(R (R Z4588 u32 32) u96 96),Z401,Z401⟩,⟨Z1413,Z6793,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z7407,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3067⟩,⟨⟨Z677,(R (R (R Z5342 u32 32) u84 84) u96 96),Z677,Z677⟩,⟨Z1781,(R (R Z6958 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z6148,Z1112,Z1112⟩,⟨Z2018,(R (R Z7176 u16 16) u24 24),Z2018,Z2018⟩,⟨Z2764,(R Z7679 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4011 u32 32) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1316,Z6578,Z1316,Z1316⟩,⟨Z2204,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2204,Z2204⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z480 u12 12),(R (R Z4861 u32 32) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1503 93),(R Z6825 u24 24),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),(R Z7427 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z755,(R Z5414 u84 84),Z755,Z755⟩,⟨Z1849,(R Z6977 u24 24),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R Z6256 u16 16),Z1133,Z1133⟩,⟨Z2054,(R Z7203 u24 24),Z2054,Z2054⟩,⟨(R u23 Z2797 23),(R (R Z7726 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4214 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1337,(R (R Z6710 u64 64) u128 128),Z1337,Z1337⟩,⟨(R u107 Z2232 107),(R (R Z7341 u16 16) u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2973⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5087 u78 78) u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1550 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7450,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5615 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R Z7021 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z7593,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5777 u32 32) u96 96),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7083 u24 24),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2671,(R Z7641 u24 24),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1165 23),Z6336,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2085,Z7263,Z2085,Z2085⟩,⟨Z2843,(R (R Z7786 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z388,(R (R Z4564 u32 32) u96 96),Z388,Z388⟩,⟨Z1358,(R Z6773 u16 16),Z1358,Z1358⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7383 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z2998⟩,⟨⟨(R u76 Z613 76),(R Z5207 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1754 u38 38),Z6933,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2486 u128 128),(R Z7489 u24 24),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1067 u29 29),(R (R Z6026 u64 64) u128 128),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1987 102),Z7160,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2720 113),(R Z7663 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3879,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u93 Z1287 93),(R Z6476 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R (R Z7836 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1428,Z6802,Z1428,Z1428⟩,⟨(R u45 Z2312 45),Z7412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3076⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5376 u32 32) u84 84) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1793 43),Z6962,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2518 113),Z7533,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z6172 u16 16),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2028,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2028,Z2028⟩,⟨(R u102 Z2772 102),(R Z7683 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1320,(R (R Z6600 u64 64) u128 128),Z1320,Z1320⟩,⟨(R u43 Z2213 43),(R Z7323 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩,⟨⟨Z495,(R (R Z4865 u32 32) u96 96),Z495,Z495⟩,⟨(R u93 Z1510 93),Z6834,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2329,(R Z7431 u24 24),Z2329,Z2329⟩,Z3105⟩,⟨⟨Z772,(R (R Z5467 u32 32) u96 96),Z772,Z772⟩,⟨Z1858,(R (R (R Z6981 u24 24) u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z7568 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3395⟩⟩,⟨⟨⟨Z157,Z3810,Z157,Z157⟩,⟨Z1137,(R Z6276 u16 16),Z1137,Z1137⟩,⟨Z2058,(R (R Z7226 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u23 Z2807 23),Z7736,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z357,(R (R (R Z4273 u32 32) u84 84) u96 96),Z357,Z357⟩,⟨Z1341,Z6718,Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R Z7348 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2979⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6889 u24 24),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3176⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5754 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R Z7033 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2628,Z7601,Z2628,Z2628⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R (R Z5781 u32 32) u96 96),Z991,Z991⟩,⟨(R u102 Z1972 102),(R (R Z7106 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2678 u84 84),(R Z7647 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6356 u24 24),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u102 Z2089 102),(R (R Z7282 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7791,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z392,(R (R Z4572 u32 32) u96 96),Z392,Z392⟩,⟨(R u27 Z1365 27),Z6780,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2276 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u76 Z617 76),(R (R Z5270 u32 32) u96 96),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u102 Z1769 102),Z6937,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2506 113),(R Z7502 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),Z6044,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1991 102),(R (R Z7166 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2734,(R Z7669 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z277 102),Z3883,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1308,(R Z6486 u24 24),Z1308,Z1308⟩,⟨Z2176,(R Z7307 u16 16),Z2176,Z2176⟩,⟨(R Z2888 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨(R u93 Z1494 93),Z6809,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z7417,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3082⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5380 u32 32) u84 84) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1827 107),Z6967,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,(R (R Z6230 u64 64) u128 128),Z1125,Z1125⟩,⟨Z2038,Z7191,Z2038,Z2038⟩,⟨(R u102 Z2776 102),Z7688,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z333,(R Z4166 u78 78),Z333,Z333⟩,⟨Z1324,(R (R Z6670 u64 64) u128 128),Z1324,Z1324⟩,⟨(R u43 Z2223 43),(R Z7330 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2959⟩,⟨⟨Z505,(R Z5066 u78 78),Z505,Z505⟩,⟨(R u93 Z1516 93),Z6850,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2335 45),Z7435,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z776,(R (R Z5471 u32 32) u96 96),Z776,Z776⟩,⟨Z1862,Z6997,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z7572 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3817,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1142,(R Z6288 u16 16),Z1142,Z1142⟩,⟨Z2068,(R Z7233 u24 24),Z2068,Z2068⟩,⟨Z2819,Z7754,Z2819,Z2819⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4330 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1345,(R (R Z6730 u64 64) u128 128),Z1345,Z1345⟩,⟨(R u107 Z2240 107),(R Z7357 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2985⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5154 u32 32) u78 78) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u27 Z1591 27),(R (R Z6916 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7463,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z906,(R (R Z5758 u32 32) u96 96),Z906,Z906⟩,⟨Z1883,Z7044,Z1883,Z1883⟩,⟨Z2646,Z7619,Z2646,Z2646⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,(R (R Z5785 u32 32) u96 96),Z998,Z998⟩,⟨(R u102 Z1979 102),(R Z7113 u24 24),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2687 49),(R Z7652 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z6436,(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z2093,(R (R Z7292 u64 64) u128 128),Z2093,Z2093⟩,⟨(R (R Z2866 u24 24) u64 64),Z7805,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z396,(R (R Z4580 u32 32) u96 96),Z396,Z396⟩,⟨(R u27 Z1382 27),Z6785,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2300 45),Z7398,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5274 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1773,Z6942,Z1773,Z1773⟩,⟨(R u113 Z2510 113),(R Z7507 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z6098 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u102 Z1995 102),(R (R Z7172 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R Z2757 u38 38),(R Z7675 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z3934 u32 32) u96 96),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1312,(R (R Z6532 u64 64) u128 128),Z1312,Z1312⟩,⟨Z2200,(R Z7311 u16 16),Z2200,Z2200⟩,⟨(R Z2892 u128 128),(R (R Z7851 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z469,(R (R (R Z4789 u32 32) u84 84) u96 96),Z469,Z469⟩,⟨(R u93 Z1498 93),(R Z6820 u24 24),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z7423 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3094⟩,⟨⟨(R Z748 u16 16),(R Z5402 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R Z6973 u24 24),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7554,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z6240 u16 16),Z1129,Z1129⟩,⟨Z2046,Z7196,Z2046,Z2046⟩,⟨Z2782,Z7703,Z2782,Z2782⟩⟩,⟨⟨(R Z347 u87 87),(R Z4184 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1333,(R (R Z6698 u64 64) u128 128),Z1333,Z1333⟩,⟨(R u107 Z2227 107),(R (R Z7334 u16 16) u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2968⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5082 u78 78) u84 84),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1536,(R (R Z6862 u64 64) u128 128),Z1536,Z1536⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u76 Z821 76),(R (R Z5611 u32 32) u96 96),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1869,Z7006,Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z7576 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3455⟩⟩,⟨⟨⟨Z180,Z3828,Z180,Z180⟩,⟨Z1146,Z6294,Z1146,Z1146⟩,⟨(R u102 Z2077 102),Z7239,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2834,(R (R Z7768 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z380,(R (R Z4430 u32 32) u96 96),Z380,Z380⟩,⟨Z1349,(R (R Z6763 u64 64) u128 128),Z1349,Z1349⟩,⟨(R u43 Z2244 43),(R Z7365 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2989⟩,⟨⟨(R u76 Z605 76),(R Z5177 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1678,(R Z6921 u16 16),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z7475,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3193⟩,⟨⟨Z928,(R (R Z5769 u32 32) u96 96),Z928,Z928⟩,⟨Z1887,(R (R Z7056 u16 16) u24 24),Z1887,Z1887⟩,⟨Z2650,(R (R Z7626 u64 64) u128 128),Z2650,Z2650⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R (R Z5774 u32 32) u96 96),Z934,Z934⟩,⟨(R u45 Z1905 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2665,(R Z7634 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3835,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1162 23),Z6318,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2082,Z7251,Z2082,Z2082⟩,⟨(R Z2839 u87 87),Z7782,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z385,(R (R Z4561 u32 32) u96 96),Z385,Z385⟩,⟨Z1354,(R Z6768 u16 16),Z1354,Z1354⟩,⟨(R u107 Z2269 107),(R Z7374 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2995⟩,⟨⟨(R u76 Z610 76),(R Z5189 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1731,(R Z6930 u16 16),Z1731,Z1731⟩,⟨Z2483,(R (R Z7485 u64 64) u128 128),Z2483,Z2483⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,Z5974,Z1009,Z1009⟩,⟨(R u102 Z1984 102),(R (R Z7136 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2714 113),(R Z7657 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1254,(R Z6466 u24 24),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2873,(R (R Z7831 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z402,Z4600,Z402,Z402⟩,⟨(R u27 Z1415 27),(R Z6794 u24 24),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2309 45),Z7408,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z688,(R Z5346 u84 84),Z688,Z688⟩,⟨Z1784,(R Z6959 u24 24),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z7517,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z6166 u64 64) u128 128),Z1113,Z1113⟩,⟨Z2020,(R Z7177 u16 16),Z2020,Z2020⟩,⟨(R u102 Z2768 102),(R Z7680 u24 24),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z309,(R (R Z4012 u32 32) u96 96),Z309,Z309⟩,⟨Z1317,Z6580,Z1317,Z1317⟩,⟨Z2205,(R (R Z7320 u16 16) u24 24),Z2205,Z2205⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4862 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1506 93),(R Z6826 u24 24),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2326 109),(R Z7428 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3102⟩,⟨⟨Z758,(R (R Z5433 u32 32) u96 96),Z758,Z758⟩,⟨Z1850,(R Z6978 u24 24),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R Z6258 u16 16),Z1134,Z1134⟩,⟨Z2055,Z7210,Z2055,Z2055⟩,⟨Z2801,(R (R Z7729 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4216 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1338,(R (R Z6712 u64 64) u128 128),Z1338,Z1338⟩,⟨(R u107 Z2233 107),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2975⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1552 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7451,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5616 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z7023,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5778 u32 32) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u109 Z1930 109),Z7090,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1166 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u102 Z2086 102),(R (R Z7264 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2846,Z7787,Z2846,Z2846⟩⟩,⟨⟨Z389,(R (R Z4566 u32 32) u96 96),Z389,Z389⟩,⟨Z1359,(R Z6774 u16 16),Z1359,Z1359⟩,⟨(R u107 Z2273 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2999⟩,⟨⟨(R u76 Z614 76),(R (R Z5212 u32 32) u96 96),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1755,(R Z6934 u24 24),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z7496,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1988 102),Z7161,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2725 113),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3880,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u93 Z1299 93),(R Z6478 u24 24),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R (R Z7839 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z437 65),Z4692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1455 76),Z6803,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),Z7413,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5377 u32 32) u84 84) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1815 107),Z6963,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3324⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z1122,Z6174,Z1122,Z1122⟩,⟨Z2029,Z7188,Z2029,Z2029⟩,⟨Z2773,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z328,(R (R (R Z4152 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1321,(R (R Z6626 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u43 Z2214 43),(R Z7325 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨(R u76 Z499 76),(R (R Z4866 u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1513 93),Z6845,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2330 45),(R Z7432 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z773,(R (R Z5468 u32 32) u96 96),Z773,Z773⟩,⟨Z1859,Z6988,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z7569 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3397⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨Z1138,(R Z6278 u16 16),Z1138,Z1138⟩,⟨Z2059,(R Z7227 u24 24),Z2059,Z2059⟩,⟨Z2815,Z7739,Z2815,Z2815⟩⟩,⟨⟨Z360,(R (R (R Z4274 u32 32) u84 84) u96 96),Z360,Z360⟩,⟨Z1342,(R Z6719 u24 24),Z1342,Z1342⟩,⟨(R u107 Z2237 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2982⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1572,(R (R Z6900 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7457,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z883,(R (R Z5755 u32 32) u96 96),Z883,Z883⟩,⟨Z1880,(R (R Z7035 u64 64) u128 128),Z1880,Z1880⟩,⟨Z2635,(R (R Z7604 u64 64) u128 128),Z2635,Z2635⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R Z5782 u32 32) u96 96),Z992,Z992⟩,⟨(R u102 Z1973 102),(R Z7108 u24 24),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2679 u84 84),(R Z7648 u24 24),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1174 23),Z6378,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u102 Z2090 102),(R (R Z7286 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2863 u24 24),(R (R Z7793 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z393,(R (R Z4574 u32 32) u96 96),Z393,Z393⟩,⟨(R u27 Z1366 27),(R Z6781 u24 24),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z618,(R (R Z5271 u32 32) u96 96),Z618,Z618⟩,⟨(R u102 Z1770 102),Z6938,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2507 113),(R Z7503 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R u102 Z1992 102),Z7167,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2736,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u102 Z283 102),Z3884,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1309,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1309,Z1309⟩,⟨Z2177,(R (R Z7308 u16 16) u24 24),Z2177,Z2177⟩,⟨Z2889,(R (R Z7847 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z459,(R (R (R Z4758 u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R u93 Z1495 93),Z6813,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z7418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3087⟩,⟨⟨Z724,(R (R (R Z5381 u32 32) u84 84) u96 96),Z724,Z724⟩,⟨(R u107 Z1828 107),(R (R Z6970 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1126,(R (R Z6232 u64 64) u128 128),Z1126,Z1126⟩,⟨Z2041,Z7192,Z2041,Z2041⟩,⟨(R u102 Z2777 102),Z7691,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨Z1325,(R (R Z6672 u64 64) u128 128),Z1325,Z1325⟩,⟨(R u43 Z2224 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2962⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1517 93),Z6851,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2336 45),Z7438,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z808 76),(R (R Z5472 u32 32) u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1863,(R (R Z7000 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z7573 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3823,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1143,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1143,Z1143⟩,⟨Z2069,(R Z7234 u24 24),Z2069,Z2069⟩,⟨Z2821,(R (R Z7758 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4331 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1346,(R Z6736 u24 24),Z1346,Z1346⟩,⟨(R u107 Z2241 107),(R Z7360 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2986⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u23 Z1592 23),(R Z6917 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2435,Z7464,Z2435,Z2435⟩,(R Z3184 u64 64)⟩,⟨⟨Z908,(R (R Z5759 u32 32) u96 96),Z908,Z908⟩,⟨Z1884,(R (R Z7052 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2647,Z7620,Z2647,Z2647⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R (R Z5786 u32 32) u96 96),Z999,Z999⟩,⟨(R u102 Z1980 102),(R Z7114 u24 24),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2688 49),(R Z7653 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z6446 u64 64) u128 128),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2094,(R Z7293 u16 16),Z2094,Z2094⟩,⟨Z2867,(R (R Z7807 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z397,(R (R Z4582 u32 32) u96 96),Z397,Z397⟩,⟨(R u27 Z1383 27),Z6789,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2301 45),(R Z7399 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5275 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 Z1774 102),(R (R Z6945 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2511 113),(R Z7508 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z6100 u64 64) u128 128),Z1103,Z1103⟩,⟨Z1996,(R Z7173 u16 16),Z1996,Z1996⟩,⟨(R Z2760 u38 38),(R Z7676 u24 24),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3980 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1313,Z6549,Z1313,Z1313⟩,⟨Z2201,(R Z7312 u16 16),Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z476,(R (R Z4803 u32 32) u96 96),Z476,Z476⟩,⟨(R u93 Z1499 93),(R Z6822 u24 24),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z7424 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3098⟩,⟨⟨(R Z749 u16 16),(R Z5405 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1838,(R Z6974 u24 24),Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R (R Z6246 u16 16) u24 24),Z1130,Z1130⟩,⟨Z2047,Z7198,Z2047,Z2047⟩,⟨Z2787,(R (R Z7704 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z348,(R Z4188 u78 78),Z348,Z348⟩,⟨Z1334,(R (R Z6700 u64 64) u128 128),Z1334,Z1334⟩,⟨(R u107 Z2228 107),(R (R Z7337 u16 16) u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2970⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z5083 u78 78) u84 84),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1537,Z6869,Z1537,Z1537⟩,⟨(R u109 Z2358 109),Z7444,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5612 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1870,(R (R Z7008 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3829,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1147,Z6300,Z1147,Z1147⟩,⟨(R u102 Z2078 102),Z7242,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2835 u87 87),(R (R Z7775 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z381,(R (R Z4432 u32 32) u96 96),Z381,Z381⟩,⟨Z1350,(R Z6764 u16 16),Z1350,Z1350⟩,⟨(R u43 Z2245 43),(R Z7366 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2990⟩,⟨⟨(R u76 Z606 76),(R Z5179 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6922 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3202⟩,⟨⟨(R Z930 u84 84),(R (R Z5770 u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1888,(R Z7057 u16 16),Z1888,Z1888⟩,⟨Z2651,(R (R Z7629 u64 64) u128 128),Z2651,Z2651⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z5775 u32 32) u96 96),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7073,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2666,(R Z7638 u24 24),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3837,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1163 23),Z6320,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2083,Z7255,Z2083,Z2083⟩,⟨Z2840,Z7783,Z2840,Z2840⟩⟩,⟨⟨Z386,(R (R Z4562 u32 32) u96 96),Z386,Z386⟩,⟨Z1355,(R Z6769 u16 16),Z1355,Z1355⟩,⟨(R u107 Z2270 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2996⟩,⟨⟨(R u76 Z611 76),(R Z5192 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1745,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1745,Z1745⟩,⟨(R Z2484 u128 128),(R (R Z7487 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1014 u24 24),(R Z5982 u24 24),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u102 Z1985 102),(R (R Z7144 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2718 113),(R Z7658 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3876,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1279 u29 29),(R Z6470 u24 24),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7298 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,(R (R Z7832 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z404,Z4616,Z404,Z404⟩,⟨(R u27 Z1417 27),Z6795,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2310 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z691,(R (R (R Z5373 u32 32) u84 84) u96 96),Z691,Z691⟩,⟨(R u43 Z1789 43),Z6960,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z7528,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z6168 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2021,(R Z7178 u16 16),Z2021,Z2021⟩,⟨(R u102 Z2770 102),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1318,Z6581,Z1318,Z1318⟩,⟨Z2206,(R Z7321 u16 16),Z2206,Z2206⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z488 76),(R (R Z4863 u32 32) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1507 93),(R Z6827 u24 24),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2327 109),(R Z7429 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z761,(R (R Z5464 u32 32) u96 96),Z761,Z761⟩,⟨Z1853,(R Z6979 u24 24),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3392⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1135,(R Z6260 u16 16),Z1135,Z1135⟩,⟨Z2056,(R (R Z7214 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2804,(R (R Z7731 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z353,Z4218,Z353,Z353⟩,⟨Z1339,(R Z6715 u16 16),Z1339,Z1339⟩,⟨(R u107 Z2234 107),(R Z7343 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2976⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1554 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7452 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R (R Z7026 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z7599,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5779 u32 32) u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 Z1931 109),(R (R Z7094 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u84 84),(R Z7643 u24 24),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1167 23),(R (R Z6348 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2087 102),(R (R Z7271 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2852,Z7788,Z2852,Z2852⟩⟩,⟨⟨Z390,(R (R Z4568 u32 32) u96 96),Z390,Z390⟩,⟨(R u27 Z1361 27),(R Z6777 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2274 107),(R Z7388 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u76 Z615 76),(R (R Z5237 u32 32) u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1756 u38 38),Z6935,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2496 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z6030,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1989 102),Z7163,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2726 113),(R Z7667 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3881,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1304 u91 91),(R Z6480 u24 24),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2155,(R Z7305 u16 16),Z2155,Z2155⟩,⟨Z2885,(R (R Z7841 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R Z6805 u64 64) u128 128),(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R (R Z1461 u84 84) u91 91) u96 96)⟩,⟨(R u109 Z2315 109),Z7414,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5378 u32 32) u84 84) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1818 107),Z6965,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z7541,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1123,Z6176,Z1123,Z1123⟩,⟨Z2032,Z7189,Z2032,Z2032⟩,⟨(R u102 Z2774 102),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z330,(R Z4154 u78 78),Z330,Z330⟩,⟨Z1322,(R (R Z6628 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u43 Z2221 43),(R Z7327 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2952⟩,⟨⟨(R u76 Z500 76),(R (R Z4867 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1514 93),(R (R Z6847 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z774,(R (R Z5469 u32 32) u96 96),Z774,Z774⟩,⟨Z1860,(R (R Z6991 u64 64) u128 128),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R Z7570 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3813,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1139,(R Z6280 u16 16),Z1139,Z1139⟩,⟨Z2066,(R Z7228 u24 24),Z2066,Z2066⟩,⟨Z2816,(R (R Z7740 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z366,(R (R (R Z4275 u32 32) u84 84) u96 96),Z366,Z366⟩,⟨Z1343,Z6722,Z1343,Z1343⟩,⟨(R u107 Z2238 107),(R Z7353 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2983⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5152 u32 32) u78 78) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z6901 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7459,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z894,(R (R Z5756 u32 32) u96 96),Z894,Z894⟩,⟨Z1881,(R (R Z7036 u64 64) u128 128),Z1881,Z1881⟩,⟨Z2636,Z7608,Z2636,Z2636⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R (R Z5783 u32 32) u96 96),Z993,Z993⟩,⟨(R u102 Z1975 102),(R Z7109 u24 24),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2680 u84 84),(R Z7650 u24 24),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1243,(R (R Z6398 u64 64) u128 128),Z1243,Z1243⟩,⟨(R u102 Z2091 102),(R (R Z7289 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7795 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z394,(R (R Z4576 u32 32) u96 96),Z394,Z394⟩,⟨(R u27 Z1371 27),Z6783,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z622 45),(R (R Z5272 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,Z6940,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7504 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R Z6054 u24 24),Z1100,Z1100⟩,⟨(R u102 Z1993 102),(R (R Z7169 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2745,(R Z7673 u24 24),Z2745,Z2745⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨Z1310,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1310,Z1310⟩,⟨Z2178,(R Z7309 u16 16),Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R (R Z7848 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z465,(R Z4763 u78 78),Z465,Z465⟩,⟨(R u93 Z1496 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z7419,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3092⟩,⟨⟨(R Z746 u16 16),(R Z5388 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6971 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),Z7552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R Z6234 u16 16),Z1127,Z1127⟩,⟨Z2043,Z7193,Z2043,Z2043⟩,⟨(R u102 Z2779 102),Z7695,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z341,(R Z4172 u78 78),Z341,Z341⟩,⟨Z1326,(R (R Z6686 u64 64) u128 128),Z1326,Z1326⟩,⟨(R u43 Z2225 43),(R (R Z7332 u16 16) u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2963⟩,⟨⟨Z512,(R (R Z5079 u78 78) u84 84),Z512,Z512⟩,⟨(R u93 Z1518 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2339 45),Z7440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z810 76),(R (R Z5608 u32 32) u96 96),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1866,Z7003,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z7574 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3826,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1144,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1144,Z1144⟩,⟨(R Z2072 u38 38),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2827,(R (R Z7762 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4332 u32 32) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1347,(R Z6748 u16 16),Z1347,Z1347⟩,⟨Z2242,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2242,Z2242⟩,Z2987⟩,⟨⟨(R u76 Z603 76),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1614 93),(R Z6919 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3189⟩,⟨⟨Z926,(R (R Z5760 u32 32) u96 96),Z926,Z926⟩,⟨Z1885,(R Z7053 u16 16),Z1885,Z1885⟩,⟨Z2648,(R (R Z7622 u64 64) u128 128),Z2648,Z2648⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z5787 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u102 Z1981 102),(R Z7115 u24 24),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2708 113),(R Z7654 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2095,(R Z7294 u16 16),Z2095,Z2095⟩,⟨Z2869,(R (R Z7811 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z398,(R (R Z4584 u32 32) u96 96),Z398,Z398⟩,⟨(R u27 Z1385 27),Z6790,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2306 45),Z7403,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5276 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1775 102),(R Z6947 u24 24),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2512 113),(R Z7509 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,Z6102,Z1104,Z1104⟩,⟨Z2006,(R Z7174 u16 16),Z2006,Z2006⟩,⟨Z2762,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4009 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1314,(R (R Z6568 u64 64) u128 128),Z1314,Z1314⟩,⟨Z2202,(R Z7315 u16 16),Z2202,Z2202⟩,Z2916⟩,⟨⟨Z477,(R (R Z4828 u32 32) u96 96),Z477,Z477⟩,⟨(R u93 Z1500 93),(R Z6823 u24 24),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2323 109),(R Z7425 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z750,(R Z5409 u84 84),Z750,Z750⟩,⟨Z1841,(R Z6975 u24 24),Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z7558,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R Z6250 u16 16),Z1131,Z1131⟩,⟨Z2048,Z7200,Z2048,Z2048⟩,⟨Z2795,(R (R Z7711 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z349 u87 87),(R Z4192 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1335,(R (R Z6706 u64 64) u128 128),Z1335,Z1335⟩,⟨(R u107 Z2229 107),(R (R Z7338 u16 16) u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2971⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5085 u78 78) u84 84),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1538,(R (R Z6873 u64 64) u128 128),Z1538,Z1538⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7447,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5613 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z7012,Z1873,Z1873⟩,⟨(R u113 Z2612 113),Z7584,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3830,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u23 Z1159 23),(R Z6302 u24 24),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z2079 102),Z7246,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2836 u87 87),Z7776,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z382,Z4468,Z382,Z382⟩,⟨Z1351,(R Z6765 u16 16),Z1351,Z1351⟩,⟨(R u43 Z2247 43),(R Z7368 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2991⟩,⟨⟨(R u76 Z607 76),(R Z5181 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6923 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7479,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3203⟩,⟨⟨(R Z931 u84 84),(R (R Z5771 u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1889,(R Z7062 u16 16),Z1889,Z1889⟩,⟨Z2659,(R (R Z7631 u64 64) u128 128),Z2659,Z2659⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36823 ok36823)
