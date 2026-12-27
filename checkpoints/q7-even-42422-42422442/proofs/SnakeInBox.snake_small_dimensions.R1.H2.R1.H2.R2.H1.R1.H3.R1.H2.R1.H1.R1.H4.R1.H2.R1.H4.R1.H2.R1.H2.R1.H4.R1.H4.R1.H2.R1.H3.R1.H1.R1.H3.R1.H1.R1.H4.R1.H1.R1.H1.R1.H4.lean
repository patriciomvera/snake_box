import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 7379454321087469649950) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 7231862342004387381256) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399415980) (lf 846773498377797674) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11342651529) (lf 107213927055404) (lf 11342651529) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 94569274638376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023641) (lf 7010528436916257636364) (lf 2023641) (lf 2023641)) (node (lf 16980549845) (lf 1071971073140834384) (lf 16980549845) (lf 16980549845))) (node (node (lf 14027202721) (lf 94568200896536) (lf 14027202721) (lf 14027202721)) (node (lf 12148170917) (lf 1144013269854945332) (lf 12148170917) (lf 12148170917)) (node (lf 16980353237) (lf 846774596413046804) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 10671579283) (lf 1144006672784883740) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 8265096218100487585864) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 15570567272) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 7379508364282998194206) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434569) (lf 855787292420718600) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718443) (lf 1098981674580869162) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 16040583335) (lf 7600923341861002149928) (lf 16040583335) (lf 16040583335)) (node (lf 5973286937) (lf 1044938477039058956) (lf 5973286937) (lf 5973286937)) (node (lf 2023655) (lf 8707800059272789360708) (lf 2023655) (lf 2023655))) (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396180759832051734) (lf 14227767372) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1013431976714764496) (lf 747687708834709540) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293453)) (node (node (lf 8191075032088930599054) (lf 1144013269854748700) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 122607358967856) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 846773497975144484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375433))) (node (node (node (lf 13221568645) (lf 1335324) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 7379562407478526738462) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 720657313635139596) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 1062952877964492848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1216014781350232070) (lf 138551552344140) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1369155863667154984) (lf 7822230229749414133804) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1007699) (lf 792721504877281294) (lf 1007699) (lf 1007699)) (lf 17114816747)) (node (node (lf 954862087250813060) (lf 1143997876692156440) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551351550132) (lf 139654083887216) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990887) (lf 801734202898137130) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 303139) (lf 1135012667535654940) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 127557510332520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 1071960076413943844) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 138549404860444) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059277) (lf 1008893184392658974) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117540287063797563540) (lf 10738565132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 130853695766576) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026924173) (lf 1143997876691763224) (lf 14026924173) (lf 14026924173)) (node (lf 16174686377) (lf 105565196386356) (lf 16174686377) (lf 16174686377)) (node (lf 1663131) (lf 1062937482922655764) (lf 1663131) (lf 1663131)) (lf 1139548161054572732)) (node (node (lf 1261056275853246472) (lf 927828389891653660) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369022) (lf 8855365002464456196160) (lf 21475369022) (lf 21475369022)) (node (lf 7852564549) (lf 855781796473192498) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 6641602578041397330052) (lf 1008919572671741980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769480) (lf 8559919828922833928200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 7010528451209908797478) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 8855193846986918133790) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 846767998537875464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 8707655929791062081578) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454317793297612932) (lf 12885426211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669903) (lf 8264952085320225423400) (lf 11879669903) (lf 11879669903)) (node (lf 1728663) (lf 9002776796880513089548) (lf 1728663) (lf 1728663)) (node (lf 16443416757) (lf 1071984267280367720) (lf 16443416757) (lf 16443416757))) (node (node (lf 936845490254889100) (lf 7379508360984463310872) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 12685058197) (lf 9372026952319524274228) (lf 12685058197) (lf 12685058197)) (node (lf 778271) (lf 936852086518841364) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 1279038238836817932) (lf 94563100622876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 1135030259721961548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 846768000416923684) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 15637815465) (lf 8264952079822667284510) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 12617580552) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8707746001783609655338) (lf 1974385) (lf 1974385))) (node (node (lf 42334217674757) (lf 16107724912) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176731369638) (lf 9371810772940340330536) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14564368537) (lf 12617613324) (lf 14564368537) (lf 14564368537)) (node (lf 2023657) (lf 134154378182736) (lf 2023657) (lf 2023657))) (node (node (lf 46730922074117) (lf 7379562404179991855128) (lf 46730922074117) (lf 46730922074117)) (node (lf 1581237) (lf 17046683724) (lf 1581237) (lf 1581237)) (node (lf 1013431976446263456) (lf 103365100175396) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244303)) (node (node (lf 8191210140077751713934) (lf 13825064988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 1826976) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 8707655926492527198244) (lf 132506789404873) (lf 132506789404873)) (lf 3539273))) (node (node (node (lf 11074183301) (lf 109964249595932) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 8265006123018195828766) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 81373255860236) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 8560145030894435418160) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892706443) (lf 711652306021744664) (lf 13892706443) (lf 13892706443)) (node (lf 1450157) (lf 109962706092076) (lf 1450157) (lf 1450157)) (node (lf 1007643) (lf 846766899428884494) (lf 1007643) (lf 1007643)) (lf 1711436586065756268)) (node (node (lf 253975) (lf 9371900836136794882072) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1062942981286101034) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 1351843) (lf 954873077803057180) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1827004) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8707718976887310499876) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 1122313) (lf 954852741804097566) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8265069173412979130398) (lf 97318390243469) (lf 97318390243469)) (node (lf 729159) (lf 7010501415318493364236) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 9002866889763781591090) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11879587983) (lf 7084261376612771282968) (lf 11879587983) (lf 11879587983)) (node (lf 98968060313746) (lf 116560312827956) (lf 98968060313746) (lf 98968060313746)) (node (lf 6510321749) (lf 846766899831537684) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 10805780629) (lf 1134993975837704220) (lf 10805780629) (lf 10805780629)) (node (lf 12953575613) (lf 8855392024062220468288) (lf 12953575613) (lf 12953575613)) (node (lf 16443580645) (lf 107764757299268) (lf 16443580645) (lf 16443580645)) (lf 3195179)) (node (node (lf 8412526040113556504708) (lf 1008922871206674460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576127045770) (lf 81372987424776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792233005) (lf 96768163708966) (lf 68726792233005) (lf 68726792233005)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 7379472335485979164702) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 846770197561163784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 8707664936990316838954) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885902347) (lf 13423370312) (lf 2885902347) (lf 2885902347)) (node (lf 16040468647) (lf 113260972589096) (lf 16040468647) (lf 16040468647)) (node (lf 2023575) (lf 7231916387398939181068) (lf 2023575) (lf 2023575)) (node (lf 9298262528114529304756) (lf 15973449838) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 8264952076524132401176) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 116561118134336) (lf 16443154581) (lf 16443154581)) (node (lf 1826975) (lf 8560145015501272629268) (lf 1826975) (lf 1826975)) (lf 3178761)) (node (node (lf 10478164980977407000588) (lf 12080021532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 8855446078252865290324) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 6494019616045590200356) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 13087473688) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966025822242) (lf 105563719991326) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123709085573321) (lf 7674728314962298044424) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 134151828045866) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 17047249022) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 8265042157312772997160) (lf 1450033) (lf 1450033)) (node (lf 1777865) (lf 107761535320076) (lf 1777865) (lf 1777865)) (lf 135256306680024)) (node (node (lf 117108257235091) (lf 8265006119719660945432) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581209) (lf 123159530176596) (lf 1581209) (lf 1581209)) (node (lf 942183) (lf 1062939682751217700) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 12953329823) (lf 16912449564) (lf 12953329823) (lf 12953329823)) (node (lf 13893165191) (lf 14966620196) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 7010564478907416199204) (lf 16175145189) (lf 16175145189)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 13086851100) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 900806791993557022) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 792721504743063564) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 104465416306736) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13892837519) (lf 864774695634042904) (lf 13892837519) (lf 13892837519)) (node (lf 1581233) (lf 131952938975276) (lf 1581233) (lf 1581233)) (node (lf 1810635) (lf 12617629710) (lf 1810635) (lf 1810635)) (lf 1711436585663037532)) (node (node (lf 10671546515) (lf 9372080980121890029592) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 9371846814931498893376) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 103365905481776) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 1351717) (lf 1144024264971190300) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 16376291444) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 114360215797796) (lf 16846282987) (lf 16846282987)) (lf 3473751))) (node (node (node (lf 9740205143286557491204) (lf 1144003926154002462) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 8855392005370522796062) (lf 103915460010125) (lf 103915460010125)) (node (lf 778263) (lf 6272640659568023879692) (lf 778263) (lf 778263)) (node (lf 13724904574675183108148) (lf 882809993186279486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11879424137) (lf 9297870665461944008728) (lf 11879424137) (lf 11879424137)) (node (lf 133052920774802) (lf 139650057355316) (lf 133052920774802) (lf 133052920774802)) (node (lf 6241820749) (lf 846767999343181844) (lf 6241820749) (lf 6241820749)) (lf 14093884494345342271550)) (node (node (lf 14563877001) (lf 864783491727163420) (lf 14563877001) (lf 14563877001)) (node (lf 12953559201) (lf 9298167925027583557696) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 130854501482606) (lf 15906676933) (lf 15906676933)) (lf 3178801)) (node (node (lf 15503532199) (lf 1080987063388209180) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162573) (lf 792721504474628104) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 12617826342) (lf 139104127639725) (lf 139104127639725)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 8855211861385427648542) (lf 15637749927) (lf 15637749927)) (node (lf 44535523156041) (lf 7010555456314998652936) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 936852087995236394) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 14228676692) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 138549740404776) (lf 16040419495) (lf 16040419495)) (node (lf 5973385289) (lf 8707664920497642422284) (lf 5973385289) (lf 5973385289)) (node (lf 1040503) (lf 127556100358206) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 139650862661696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457348696) (lf 127553281785876) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326217)) (node (node (lf 10551960965571011592206) (lf 927840484519739420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 116011094343692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 8707628904894762926116) (lf 62129453998121) (lf 62129453998121)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 92369915805724) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 123155906297886) (lf 11611234443) (lf 11611234443)) (node (lf 16174948559) (lf 9003074032256896827400) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 855787295105073200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11610988677) (lf 1080969474624847936) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381414440) (lf 8855364989270316662824) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 761931) (lf 129751768203276) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 117110136283269) (lf 8265042148516679974936) (lf 117110136283269) (lf 117110136283269)) (node (lf 139101174472885) (lf 131956428636256) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990885) (lf 792724804620124198) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 15100813465) (lf 927847081589604380) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874309) (lf 14966669354) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 882808892064038948) (lf 16175145161) (lf 16175145161)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 9298059819944828796958) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726246480931749908) (lf 882793497290637324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367650955440) (lf 114361021104176) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892837519) (lf 954846689523630104) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 8855337969871575646252) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728715) (lf 765699907515662356) (lf 1728715) (lf 1728715)) (lf 139104664395965)) (node (node (lf 1261021641035644936) (lf 10603446300) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325151) (lf 1135012667535753280) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 1062946279820984368) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 99517413531813) (lf 131948912148508) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 6493884492663606050824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 130852890460196) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 10268778631) (lf 878307491728326696) (lf 10268778631) (lf 10268778631)) (node (lf 6936768500368374268044) (lf 9371954882630858309662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038938879508502) (lf 8560036924712169029644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662517) (lf 1044942878306795588) (lf 16443662517) (lf 16443662517))) (node (node (lf 14027202701) (lf 7822176175558769311768) (lf 14027202701) (lf 14027202701)) (node (lf 64324987412501) (lf 8265006135112823734324) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241755165) (lf 93468420816916) (lf 6241755165) (lf 6241755165)) (lf 1148555360443547838)) (node (node (lf 1946378259) (lf 954855485616750620) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 9372081002112122585152) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 12751994942) (lf 15369543845) (lf 15369543845)) (lf 3227955)) (node (node (lf 22542605918217) (lf 1144052852273938460) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 6125057697579801018376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 8560226090190170095654) (lf 139104127590573) (lf 139104127590573)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 756691603917439006) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197523471) (lf 8560027915313891016712) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 7010555475006696325162) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490135177) (lf 12080930868) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 98967321215016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777815) (lf 7231889365801174908940) (lf 1777815) (lf 1777815)) (node (lf 16980549813) (lf 1098992670905106512) (lf 16980549813) (lf 16980549813))) (node (node (lf 792721504878035080) (lf 9371720692151699734552) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16443154611) (lf 9371900851529957670964) (lf 16443154611) (lf 16443154611)) (node (lf 794719) (lf 7010564470111323176980) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 10671579275) (lf 810742494416699420) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 8855392028460266979400) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 15839002732) (lf 7449927719) (lf 7449927719)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 810734799445983262) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192783) (lf 882808890184990728) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 12617859114) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 16107044899) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 7822284270745919422504) (lf 16040386703) (lf 16040386703)) (node (lf 15101272277) (lf 1062952875548573708) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 114362363281476) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944596496389) (lf 131951596797976) (lf 15944596496389) (lf 15944596496389)) (node (lf 1396180759831953430) (lf 15033172044) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 8302034753247350751392) (lf 765702107344224292) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 12885426204) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 116012436684880) (lf 6912860231) (lf 6912860231)) (node (lf 13282160193960348811304) (lf 7010555471708161441828) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 548892) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 864777994974527518) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670280) (lf 6493920523659648335884) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107241) (lf 1098981674983522352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1216014782356905990) (lf 1008922877850550356) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333661736) (lf 8264952087519248678956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 679963) (lf 103364831592462) (lf 679963) (lf 679963)) (lf 2072701)) (node (node (lf 1237015) (lf 8265069170114444247064) (lf 1237015) (lf 1237015)) (node (lf 138551351550124) (lf 139654889193596) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892547) (lf 103365502828586) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 319523) (lf 1144019866924613660) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1540179) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 1098981674178215972) (lf 7449976939) (lf 7449976939)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 878300893987373086) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 1080950779504328734) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834406036) (lf 6272631652368769122316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 1098981675117740082) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805698697) (lf 6346391613663047041048) (lf 10805698697) (lf 10805698697)) (node (lf 16174817457) (lf 109963242962996) (lf 16174817457) (lf 16174817457)) (node (lf 2056347) (lf 10738630676) (lf 2056347) (lf 2056347)) (lf 1139548160517701820)) (node (node (lf 10268893333) (lf 954849988058529820) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028272) (lf 9298086860234290741312) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 1062947379332612146) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 8412526040113757855906) (lf 1080977167783411740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443753096) (lf 76974940848136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 8707628905994274553894) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 9297915704756752678942) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967695) (lf 8560036922513145774088) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 9002803834970951778346) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 16040468651) (lf 105564391079976) (lf 16040468651) (lf 16040468651)) (node (lf 1827015) (lf 93467883945996) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 15570796648) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936845490254889096) (lf 810731500911099928) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 16443220149) (lf 109964048269376) (lf 16443220149) (lf 16443220149)) (node (lf 1843423) (lf 1062952876085444628) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 10478164980977407000588) (lf 927836086473162780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1144037459110920268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 7674593222366639472676) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 15637749897) (lf 8855247890182446678046) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192777) (lf 7231979435594699227144) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 8707908131370195288106) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217805837) (lf 16912769148) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953479747289230) (lf 900812289551695912) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15101272265) (lf 7231979437793722482700) (lf 15101272265) (lf 15101272265)) (node (lf 2007273) (lf 129757942218856) (lf 2007273) (lf 2007273))) (node (node (lf 46732801155093) (lf 864774696439644184) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482921) (lf 123159127523406) (lf 1482921) (lf 1482921)) (node (lf 843877) (lf 855774099891798052) (lf 843877) (lf 843877)) (lf 3293455)) (node (node (lf 10805829785) (lf 14227767324) (lf 10805829785) (lf 10805829785)) (node (lf 15503794375) (lf 116011094540324) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 9002803831672416895012) (lf 132506789404841) (lf 132506789404841)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 5100560412) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 8855301933377975222302) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 738678309214519308) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 8707718983484380266544) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480967) (lf 756688302966538264) (lf 10671480967) (lf 10671480967)) (node (lf 16174686381) (lf 11543347244) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608356753915930) (lf 846770197963816974) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436586065756252)) (node (node (lf 10268893331) (lf 9371954879332323426328) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 8265042170506912530496) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 1098971778305130538) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 1368227) (lf 1008916274136809500) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 14161526846) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 9002866882067200196644) (lf 16846266603) (lf 16846266603)) (lf 3359063))) (node (node (node (lf 40133852209159) (lf 954870333990141982) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304007577765) (lf 8855364983772758523934) (lf 130304007577765) (lf 130304007577765)) (node (lf 974937) (lf 7231862344203410636812) (lf 974937) (lf 974937)) (node (lf 68727329300533) (lf 104465550524466) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14027071631) (lf 7822131139562495524888) (lf 14027071631) (lf 14027071631)) (node (lf 133052988022946) (lf 123157382692916) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510321741) (lf 7010501419716539875348) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 10268876937) (lf 1144001175226662940) (lf 10268876937) (lf 10268876937)) (node (lf 12953575601) (lf 9298113881832055013440) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 114361827065936) (lf 15638241477) (lf 15638241477)) (lf 3244331)) (node (node (lf 1368103) (lf 1080980466318344220) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 738678308946083848) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 855787294433984550) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 774706002426953758) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125265038) (lf 7010528434717234380808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 97867943788586) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 1597516) (lf 5033517067) (lf 5033517067)) (node (lf 16040583345) (lf 116559507521576) (lf 16040583345) (lf 16040583345)) (node (lf 9076798002143725928598) (lf 8560081960708442816524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 16376103028) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 9297969744653746339864) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843297) (lf 9002866873271107174420) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 1279072873654419468) (lf 864790088797028380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 9372026969911710318676) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 6567806592340562624548) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 1008895936929988632) (lf 2483134469) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 109961766567966) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448521) (lf 8560226073697495678984) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913457) (lf 846774598292095024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121271134789642) (lf 900825489529700416) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35737416605737) (lf 8855337967672552390696) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564270233) (lf 114358605185036) (lf 14564270233) (lf 14564270233)) (lf 2056315)) (node (node (lf 117110136283283) (lf 8855301930079440338968) (lf 117110136283283) (lf 117110136283283)) (node (lf 1384601) (lf 131955623329876) (lf 1384601) (lf 1384601)) (node (lf 106994141370981130044981282) (lf 1071946882005975076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 15100813471) (lf 17046683676) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 122608164323366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 8707664933691781955620) (lf 132506789388489) (lf 132506789388489)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 113254932439068) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 7822320294045380313118) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 801728703997820940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 7674728336952530599984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695887) (lf 900803493189877784) (lf 1695887) (lf 1695887)) (node (lf 16174817457) (lf 138550008840236) (lf 16174817457) (lf 16174817457)) (node (lf 2056413) (lf 104463134605326) (lf 2056413) (lf 2056413)) (lf 139105067245757)) (node (node (lf 10671546503) (lf 756691601501437980) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 927847081589702720) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 855780696961564720) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 29140078370853) (lf 113254932774940) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 720652915320127496) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 127554355527716) (lf 16040943819) (lf 16040943819)) (lf 3490135))) (node (node (node (lf 9740205152082650513412) (lf 11275624488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 974919) (lf 6494001588452941152268) (lf 974919) (lf 974919)) (node (lf 13724936101521842143284) (lf 1044939579771912254) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14026907785) (lf 9371657641756916432920) (lf 14026907785) (lf 14026907785)) (node (lf 1482805) (lf 864790089602433076) (lf 1482805) (lf 1482805)) (node (lf 8389369941) (lf 6494019607249497178132) (lf 8389369941) (lf 8389369941)) (lf 115457101795695841518534718)) (node (node (lf 7969714099905612644488) (lf 900812289282998300) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557105825) (lf 9371954901322555981888) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 134153036365940) (lf 15906676901) (lf 15906676901)) (lf 3211569)) (node (node (lf 1035920284480454790) (lf 1144037459110920220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 103364831543304) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 7231979452087373643814) (lf 139104396091621) (lf 139104396091621)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 9371720695450234617886) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 8560081958509419560968) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 1044938479052324906) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (node (lf 16040583339) (lf 139649252048936) (lf 16040583339) (lf 16040583339)) (node (lf 5973385241) (lf 97865930522636) (lf 5973385241) (lf 5973385241)) (node (lf 974951) (lf 129755123646526) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 10201169944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276263) (lf 123158724870216) (lf 4228276263) (lf 4228276263)) (node (lf 1585320401457348688) (lf 129752305074196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 10551960982613777399830) (lf 954862082686615580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 122608164110348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 9002776810074652622884) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 107213926793244) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 131951999451166) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353737) (lf 129751499767816) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 882808892869345328) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 94567463469188) (lf 1135012670153392192) (lf 94567463469188) (lf 94567463469188)) (node (lf 11216124835161333661736) (lf 8265096200508301541416) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1007709) (lf 134149814779916) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 810731505810817156) (lf 1008889885857775640) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139101174472877) (lf 138553498501216) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876163) (lf 103365234393126) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 123708011454617) (lf 954868679756480540) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 116011094638640) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145129) (lf 936852087592583204) (lf 16175145129) (lf 16175145129)) (lf 3244369))) (node (node (node (lf 10134560903) (lf 123156241842204) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 9371846796239801221150) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 1044923083876270092) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 127555160834096) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9597722761) (lf 1008889885857382424) (lf 9597722761) (lf 9597722761)) (node (lf 12953460909) (lf 9298059827641410191404) (lf 12953460909) (lf 12953460909)) (node (lf 2056403) (lf 792721505279934484) (lf 2056403) (lf 2056403)) (lf 139104127525053)) (node (node (lf 10330573011789929414664) (lf 864777994168942620) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863194270) (lf 1144019866924712000) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852630117) (lf 1098975076840013872) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 95119098552453) (lf 138546787221532) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 846753704886501384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 134151425392676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))) (node (node (node (lf 13490004103) (lf 810742501865848876) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 9298239963929923944478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777875) (lf 91268860657676) (lf 1777875) (lf 1777875)) (node (lf 139104664576213) (lf 13154877508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879587977) (lf 8264898033328603856920) (lf 11879587977) (lf 11879587977)) (node (lf 64324987297813) (lf 8855301945472603127860) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 846773496901402644) (lf 8389369885) (lf 8389369885)) (lf 1148555359906676926)) (node (node (lf 1946378251) (lf 1008898681950502940) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 927851479636213832) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 936856485370658884) (lf 1892455) (lf 1892455)) (lf 3309875)) (node (node (lf 57727112241189) (lf 6641584558137745408030) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 6493992579054663139336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 127554489745446) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 57727649128485) (lf 7822176178857304195102) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 90169080578056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399366828) (lf 7231916403891613597738) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13490266249) (lf 13087703092) (lf 13490266249) (lf 13490266249)) (node (lf 11879669927) (lf 810740297004122152) (lf 11879669927) (lf 11879669927)) (node (lf 1728711) (lf 8560054939110678544396) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 13960183888) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836692953890952) (lf 98966247473176) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 103915996995749) (lf 9298167918430513791028) (lf 103915996995749) (lf 103915996995749)) (node (lf 778319) (lf 97866467393556) (lf 778319) (lf 778319)) (lf 3252619)) (node (node (lf 86871821664394) (lf 11543085084) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 16375873652) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 7600869293167915466782) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395977) (lf 936852085713534984) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 8707718980185845383210) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143932939) (lf 16107462768) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583311) (lf 8265006128515753967656) (lf 16040583311) (lf 16040583311)) (node (lf 14564368585) (lf 1071960074803331084) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 129755526299716) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953493673) (lf 16107044940) (lf 12953493673) (lf 12953493673)) (node (lf 1013431976714764448) (lf 792723705108496420) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162383)) (node (node (lf 8191210140627843104910) (lf 13422362652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181895) (lf 122609506451536) (lf 5302181895) (lf 5302181895)) (node (lf 13282160193960214593576) (lf 7231916400593078714404) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 1597468) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 7600923336363444011038) (lf 59926672416811) (lf 59926672416811)) (node (lf 696403) (lf 846758103201513484) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 12617908272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671480971) (lf 1080987068958376032) (lf 10671480971) (lf 10671480971)) (node (lf 11879686313) (lf 9371756731943835041836) (lf 11879686313) (lf 11879686313)) (node (lf 1007691) (lf 10738581518) (lf 1007691) (lf 1007691)) (lf 68727732084845)) (node (node (lf 2080579607) (lf 8265096191712208519192) (lf 2080579607) (lf 2080579607)) (node (lf 138551150149804) (lf 900825483691229248) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990891) (lf 882798996190953514) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 352291) (lf 109956263641116) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1728700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 12617809956) (lf 7315742763) (lf 7315742763)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 1144001175227039774) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 6493992581253686394892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 12617924658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879440521) (lf 6641539518842936737816) (lf 11879440521) (lf 11879440521)) (node (lf 1466419) (lf 12080218164) (lf 1466419) (lf 1466419)) (node (lf 9224371956932425629850) (lf 6272631656766815633428) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 10805780631) (lf 1008893184392282140) (lf 10805780631) (lf 10805780631)) (node (lf 175926223028272) (lf 9371873836529263165504) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 11946688562) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 1135020364117164060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 720654014831771656) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 846773498109362214) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 6641602572536254922782) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 96768432144426) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (node (lf 12819243175) (lf 109962437656616) (lf 12819243175) (lf 12819243175)) (node (lf 2023623) (lf 846773496364531724) (lf 2023623) (lf 2023623)) (node (lf 139104664461493) (lf 1071986466303623276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 936845490254872712) (lf 7600869289869380583448) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12148056213) (lf 12885524544) (lf 12148056213) (lf 12148056213)) (node (lf 1827023) (lf 1098981673104474132) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 1279072873654468628) (lf 954857684640038940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 1144046255204073548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 89620398440472) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 9297969747952281223198) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12396644407632502292552) (lf 8560145008904202862600) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856946257) (lf 9003074050948594499626) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731369614) (lf 7600959370658021179432) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1843417) (lf 8707718963693170966540) (lf 1843417) (lf 1843417)) (node (lf 2007257) (lf 130857722298476) (lf 2007257) (lf 2007257))) (node (node (lf 46732801187861) (lf 7600923333064909127704) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482905) (lf 131955220676686) (lf 1482905) (lf 1482905)) (node (lf 876645) (lf 882795697656070180) (lf 876645) (lf 876645)) (lf 3326223)) (node (node (lf 106113677910169) (lf 15033171996) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512007) (lf 122608164306980) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 96768029491236) (lf 15638257865) (lf 15638257865)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 10939367452) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9298023791147809767454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 747685508469276684) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 8781505959779352690736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1171591) (lf 810731499300290584) (lf 1171591) (lf 1171591)) (node (lf 12953460905) (lf 116559775957036) (lf 12953460905) (lf 12953460905)) (node (lf 1827037) (lf 846773496498749454) (lf 1827037) (lf 1827037)) (lf 1711436586065690716)) (node (node (lf 10671562903) (lf 9298239960631389061144) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 8855337980866691924032) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 11409817642) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 1400995) (lf 1080973869248479260) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 14966833214) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 104464611000356) (lf 15906726091) (lf 15906726091)) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 1080950779503992862) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 9298086841542593069086) (lf 130304812916909) (lf 130304812916909)) (node (lf 729111) (lf 8707601870102859120652) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 129754318340146) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14027202703) (lf 8264852997332330070040) (lf 14027202703) (lf 14027202703)) (node (lf 1089970077883973778) (lf 131953475846196) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8389402717) (lf 8707601874500905631764) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014)) (node (node (lf 10805780617) (lf 810740295393411100) (lf 10805780617) (lf 10805780617)) (node (lf 12953575585) (lf 9371900858127027437632) (lf 12953575585) (lf 12953575585)) (node (lf 15638241445) (lf 127555966599272) (lf 15638241445) (lf 15638241445)) (lf 3309867)) (node (node (lf 10847144904496058220550) (lf 1135023662652096540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 747685508200841224) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 882808892198256678) (lf 139104396091627) (lf 139104396091627)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 7600833264370896437278) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 855787294702420010) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 123156577386536) (lf 12819194023) (lf 12819194023)) (node (lf 1777753) (lf 8707655913298387664908) (lf 1777753) (lf 1777753)) (node (lf 974963) (lf 7674728344649111994430) (lf 974963) (lf 974963))) (node (node (lf 12013707411) (lf 9371756720948718764056) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 131954281152576) (lf 134702859460773) (lf 134702859460773)) (node (lf 12986944728738600517712) (lf 104463537258516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 1302559) (lf 900818886352863260) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404162) (lf 9372081013107238862932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266164902) (lf 846770199440212004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 10603823134) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353743) (lf 114358336749576) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 7010564485504485965872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797121271134789636) (lf 105564055633984) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62125695672361) (lf 9371846801737359360040) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777817) (lf 127552744914956) (lf 1777817) (lf 1777817)) (lf 8523849851)) (node (node (lf 117108257235077) (lf 9298023787849274884120) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565197238424) (lf 138552693194836) (lf 105565197238424) (lf 105565197238424)) (node (lf 1892581) (lf 11007164452) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 123708011454623) (lf 900825483422728220) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 122608164356138) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 97867541135396) (lf 15638241481) (lf 15638241481)) (lf 3408207))) (node (node (node (lf 4764852231) (lf 113260637044764) (lf 4764852231) (lf 4764852231)) (node (lf 97318390292645) (lf 8265042151815214858270) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762089264516544363790356) (lf 103364831576076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 8707746005082144538672) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892706443) (lf 83567984214040) (lf 13892706443) (lf 13892706443)) (node (lf 1974449) (lf 139649520484396) (lf 1974449) (lf 1974449)) (node (lf 1810587) (lf 738678309751390228) (lf 1810587) (lf 1810587)) (lf 139105067180221)) (node (node (lf 711652314142883974) (lf 774706000279355420) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114341567) (lf 1008911876090331200) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 882802294725836848) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 116553870311452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668971721) (lf 6124949611188743929864) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 9003074047650059616292) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 9740205152083657170950) (lf 13087604776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 581655) (lf 846767998806310924) (lf 581655) (lf 581655)) (node (lf 16980549875) (lf 12752224318) (lf 16980549875) (lf 16980549875))) (node (node (lf 11879587981) (lf 92369177608216) (lf 11879587981) (lf 11879587981)) (node (lf 29140480991253) (lf 7600923348458071916596) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820701) (lf 846770198366470164) (lf 6241820701) (lf 6241820701)) (lf 140204578824383)) (node (node (lf 1269787) (lf 92364077334556) (lf 1269787) (lf 1269787)) (node (lf 12953460897) (lf 9298239982621621616704) (lf 12953460897) (lf 12953460897)) (node (lf 16443547845) (lf 1540256) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 1384489) (lf 1135039055815114780) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 936836692550746120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 8707718977986822127654) (lf 132507057823917) (lf 132507057823917)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 98966650126366) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 96766150443016) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 1062952877561839658) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 7379562412976084877352) (lf 16040419471) (lf 16040419471)) (node (lf 6510288969) (lf 882808890453426188) (lf 6510288969) (lf 6510288969)) (node (lf 2023667) (lf 130854635290686) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 1396149972701069334) (lf 138551887888456) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1585320401457315920) (lf 130851816718356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195149)) (node (node (lf 10551960982613777367054) (lf 1008905279020367900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026937276495052932) (lf 14966423564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 93469494558756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 98966985670684) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 138549069316126) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 936852088397889584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 1369155862660481064) (lf 8855446054063609479208) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 761883) (lf 738678309348737038) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 954862087250813074) (lf 1080947480969445400) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139100905971885) (lf 139653010145376) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876131) (lf 11141382182) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 15101075617) (lf 1008911876090232860) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 122608164405296) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1044938478649671716) (lf 132506789159081) (lf 132506789159081)) (lf 3342673))) (node (node (node (lf 11208302727) (lf 123158389325852) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 927828389892030494) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 1062937482385784844) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 9003074054247129382960) (lf 1990771) (lf 1990771))) (node (node (lf 10805698701) (lf 1080947480969052184) (lf 10805698701) (lf 10805698701)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 1728667) (lf 103364831641620) (lf 1728667) (lf 1728667)) (lf 1139548161054703836)) (node (node (lf 1261056275853262868) (lf 900806791724777500) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581121) (lf 7822347334334842257472) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 11812470832) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 125905692598437) (lf 139646433067036) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 7010393326728413020168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 6494019617145101828134) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 10268778629) (lf 11544059948) (lf 10268778629) (lf 10268778629)) (node (lf 8707655931444491223180) (lf 9372026940224896368670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827033) (lf 6494019602851450667020) (lf 1827033) (lf 1827033)) (node (lf 139104664576181) (lf 1044949475376562256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14027071625) (lf 8855193843688383250456) (lf 14027071625) (lf 14027071625)) (node (lf 1387172460461588500) (lf 9298023803242437673012) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305045) (lf 8707655917696434176020) (lf 15101305045) (lf 15101305045)) (lf 1148553160883421374)) (node (node (lf 2080595987) (lf 1080956277062172700) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 1080973869248512072) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 13154648132) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 26940786663433) (lf 92369580261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 846766899026231304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 129753513033766) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 6494001586253917896712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 1008913530995081268) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243179) (lf 7822230227550390878248) (lf 12819243179) (lf 12819243179)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (node (lf 16443547829) (lf 1062977068025610344) (lf 16443547829) (lf 16443547829))) (node (node (lf 936845489046913160) (lf 7084360455804573614104) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12685058213) (lf 9371954894725486215220) (lf 12685058213) (lf 12685058213)) (node (lf 1040479) (lf 855787293226024980) (lf 1040479) (lf 1040479)) (lf 3285391)) (node (node (lf 15944730714125) (lf 900814488306286620) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1080977167783411788) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 6494001601647080685604) (lf 16040927463) (lf 16040927463)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 7822230222052832739358) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418185) (lf 1044938476770623496) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 104465013653546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42333143932933) (lf 16107044931) (lf 42333143932933) (lf 42333143932933)) (node (lf 855780697633505422) (lf 8855301938875533361192) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777877) (lf 1098981672567603212) (lf 1777877) (lf 1777877)) (node (lf 2023669) (lf 129756331606096) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953493657) (lf 16912449612) (lf 12953493657) (lf 12953493657)) (node (lf 1013431976714698912) (lf 801730904363253796) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211535)) (node (node (lf 8191210140627843072142) (lf 622620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 129757338665068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 8560081973902582349860) (lf 16175145191) (lf 16175145191)) (lf 3457353))) (node (node (node (lf 13221601413) (lf 109962102112284) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7822284265248361283614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 8707529812508821061644) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 7231979457584931782704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171595) (lf 1135030264486920288) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 105564659515436) (lf 12953460909) (lf 12953460909)) (node (lf 614427) (lf 6493992582353198022670) (lf 614427) (lf 614427)) (lf 14020088513050675347548)) (node (node (lf 204823) (lf 8855392002071987912728) (lf 204823) (lf 204823)) (node (lf 1135012671898681516) (lf 7600959383852160712768) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925315) (lf 1044928582776586282) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 417827) (lf 927851479636181020) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1540191) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 8560145024297365651492) (lf 7449960491) (lf 7449960491)) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 7822347315643144585246) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 846766899294666764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8560145031993947045938) (lf 2007157) (lf 2007157))) (node (node (lf 14026924169) (lf 86871619387416) (lf 14026924169) (lf 14026924169)) (node (lf 11289920812058490978322) (lf 113261777895476) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1810525) (lf 6493992585651732906004) (lf 1810525) (lf 1810525)) (lf 1139544861982818492)) (node (node (lf 10268893321) (lf 1080950779503951900) (lf 10268893321) (lf 10268893321)) (node (lf 21475369008) (lf 8265096213702441074752) (lf 21475369008) (lf 21475369008)) (node (lf 15906709733) (lf 104466222415934) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 8412526037914533249156) (lf 1144027563506122780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 8707529810309797806088) (lf 13893197963) (lf 13893197963)) (node (lf 68726792429645) (lf 8560081975002093977638) (lf 68726792429645) (lf 68726792429645)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 94568603549726) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 6494019600652427411464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 846774597889441834) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (node (lf 11879637135) (lf 11274911784) (lf 11879637135) (lf 11879637135)) (node (lf 1630359) (lf 7010555458514021908492) (lf 1630359) (lf 1630359)) (node (lf 139104664330421) (lf 15839232108) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422724115) (lf 7822230218754297856024) (lf 3422724115) (lf 3422724115)) (node (lf 16443154597) (lf 113262583201856) (lf 16443154597) (lf 16443154597)) (node (lf 2089183) (lf 12617678868) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 1279072873654468620) (lf 1080958476085461020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 8855392031758801862734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (node (lf 1342096881098178570) (lf 9371756724247253647390) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 12396716465226540220488) (lf 104462731952136) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946225) (lf 129753781469226) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797112474035109892) (lf 17046986878) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176731336846) (lf 7822320299542938452008) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101272217) (lf 104463000387596) (lf 15101272217) (lf 15101272217)) (node (lf 1908953) (lf 134156257230956) (lf 1908953) (lf 1908953))) (node (node (lf 83418980840616371454885892) (lf 7822284261949826400280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581225) (lf 138552290541646) (lf 1581225) (lf 1581225)) (node (lf 876647) (lf 936838893184614436) (lf 876647) (lf 876647)) (lf 3227925)) (node (node (lf 123705863954585) (lf 16107044892) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 14161313828) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 846774597486788644) (lf 15638257833) (lf 15638257833)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 5100822556) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 9371810767442782191646) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 765699906978791436) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 9002866888664269963312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302671) (lf 10200776728) (lf 1302671) (lf 1302671)) (node (lf 1450153) (lf 123156845821996) (lf 1450153) (lf 1450153)) (node (lf 1810643) (lf 1062952875682791438) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 10268893319) (lf 9372026936926361485336) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 9298059838636526469184) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 801737501433020464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 1466531) (lf 1135017065582231580) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 13959323728) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 8560226089090658467876) (lf 15906726059) (lf 15906726059)) (lf 3424599))) (node (node (node (lf 9740061028098481635332) (lf 1080950779504255006) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 8265096195010743402526) (lf 130304007577741) (lf 130304007577741)) (node (lf 680007) (lf 90169349013516) (lf 680007) (lf 680007)) (node (lf 13724936101522781798452) (lf 134152364916786) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805682313) (lf 8855148807692109463576) (lf 10805682313) (lf 10805682313)) (node (lf 1089970077883973778) (lf 138550545711156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510321693) (lf 90169885884436) (lf 6510321693) (lf 6510321693)) (lf 14093884496544365527102)) (node (node (lf 14563942553) (lf 11274616860) (lf 14563942553) (lf 14563942553)) (node (lf 12953559217) (lf 8855446067257749012544) (lf 12953559217) (lf 12953559217)) (node (lf 16443613413) (lf 129754989854828) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 11342766215) (lf 1144030862041055260) (lf 11342766215) (lf 11342766215)) (node (lf 44535388872717) (lf 765699906710355976) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1044938478783889446) (lf 132507057873069) (lf 132507057873069)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 7822194193255813709854) (lf 11342766217) (lf 11342766217)) (node (lf 1712209) (lf 846773496096096264) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 882808892466692138) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403029131) (lf 14228414548) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 131952670539816) (lf 11476983951) (lf 11476983951)) (node (lf 6510288981) (lf 96766418878476) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 9003056047545201262654) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 12986944728738600517712) (lf 114359142055956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)) (node (node (lf 34636696870927) (lf 98961147199516) (lf 34636696870927) (lf 34636696870927)) (node (lf 954873085387358340) (lf 9372081019704308629600) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 7010528450110397169700) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 107212987154460) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 116558836432926) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15101206735) (lf 127552476479496) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 8707664940288851722288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 954868685058244672) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446953) (lf 1008898681950797864) (lf 62126769446953) (lf 62126769446953)) (node (lf 761939) (lf 9003074034455920082956) (lf 761939) (lf 761939)) (lf 8389615731)) (node (node (lf 117110136316053) (lf 9371810764144247308312) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557138605) (lf 139652204838996) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925349) (lf 765703206855852070) (lf 1925349) (lf 1925349)) (lf 3473689)) (node (node (lf 12953329817) (lf 105558217064476) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 14161362986) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 855787294299766820) (lf 15638241449) (lf 15638241449)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 116559171977244) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511147) (lf 8855337962174994251806) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 855771899526365196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 107763951239216) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13892706439) (lf 927825091356753944) (lf 13892706439) (lf 13892706439)) (node (lf 11879686313) (lf 900814488574951468) (lf 11879686313) (lf 11879686313)) (node (lf 2056415) (lf 747685509006147604) (lf 2056415) (lf 2056415)) (lf 139104664527037)) (node (node (lf 1253401) (lf 810734797835190300) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 1080969471202000960) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 1044931881311469616) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 123151745384476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 6272523563778688778248) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 129753378816036) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 9740205152083657170948) (lf 864783498371137576) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 9298167906335885885470) (lf 130304812884109) (lf 130304812884109)) (node (lf 974871) (lf 7010510422517748121612) (lf 974871) (lf 974871)) (node (lf 16443662549) (lf 936856487249707076) (lf 16443662549) (lf 16443662549))) (node (node (lf 14027071629) (lf 7379454317788934766616) (lf 14027071629) (lf 14027071629)) (node (lf 64324987412517) (lf 7822284277342989189172) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369933) (lf 8707628896098669903892) (lf 8389369933) (lf 8389369933)) (lf 1148555360443678942)) (node (node (lf 2080612379) (lf 927833887449874460) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305052832) (lf 9372026958916594040896) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547813) (lf 1098982773421408318) (lf 16443547813) (lf 16443547813)) (lf 3309873)) (node (node (lf 26940786663461) (lf 1144046255204073500) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 10738532360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 104464745218086) (lf 139104396091565) (lf 139104396091565)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 7084360459103108497438) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412361) (lf 8707664918298619166728) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 1071960076816597034) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 864783492532666408) (lf 12819161231) (lf 12819161231)) (node (lf 6510288921) (lf 936852085981970444) (lf 6510288921) (lf 6510288921)) (node (lf 2089207) (lf 134153170223166) (lf 2089207) (lf 2089207))) (node (node (lf 15944596496403) (lf 116558433779736) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396180759832051750) (lf 139651399532616) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 123709622460577) (lf 134150351650836) (lf 123709622460577) (lf 123709622460577)) (lf 3244301)) (node (node (lf 105014166282391) (lf 1080962874132037660) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 122606553661476) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 6567833613938326896676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 286748) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 139648580960286) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 846754804666581004) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 1044938479454978096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1215988393071165446) (lf 123158389325900) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155863667154988) (lf 98967589650476) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 680011) (lf 747685508603494414) (lf 680011) (lf 680011)) (lf 17114816755)) (node (node (lf 954862087049461892) (lf 1134990677303197720) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565801316524) (lf 138554572243056) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925351) (lf 792727003643379754) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 1008911880453079192) (lf 1080969471201902620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874249) (lf 14161428530) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 1062952877159186468) (lf 15638012073) (lf 15638012073)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 131952334995484) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 954849988058906654) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 1098966279404814348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 129754184122416) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879440525) (lf 1134990677302804504) (lf 11879440525) (lf 11879440525)) (node (lf 12953460905) (lf 9371954890327439704108) (lf 12953460905) (lf 12953460905)) (node (lf 2056395) (lf 855771900063236116) (lf 2056395) (lf 2056395)) (lf 1139548161054703804)) (node (node (lf 1261056275853262856) (lf 86866519113756) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 8265069192104676802624) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 103366039699506) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 125905692565637) (lf 954876376337989660) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 7231754255613330292744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478797) (lf 846770199574429734) (lf 68726792478797) (lf 68726792478797)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 13087637548) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 9372080983420424912926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777863) (lf 846770197829599244) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 1062963873886077008) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202697) (lf 6641602569237720039448) (lf 14027202697) (lf 14027202697)) (node (lf 12685058227) (lf 9371810779537410097204) (lf 12685058227) (lf 12685058227)) (node (lf 16980386013) (lf 96766955749396) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 2080595979) (lf 1134999473395925020) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 8855365006862502707272) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 13959954512) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 57727649128487) (lf 7084306415907579953182) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 7010501413119470108680) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 6567833617236861780010) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p27926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e40998024a00715dc2a746e58a021b92800c67b0a9d3fa628184ed0d6a3fa23a2c7450fca20727ffc4f5024e05147a74ec99d92066a7cccf9903353ff679b83629ff704740c64fe78a163f9a7fcc07d00f200927fbc445070a114a3bfc8230efd3fd63108ff28f97208c3e584789fe71a8c352854e9fe313247b844638952118a21dc50b087612ac290478f8f221e3a7f7c8290f73201c3dc4fed8d1e14043704feb824e05727e4c50906a23f227f4c6ed1efa14627f3c4410a4d04de09b84628a2b127421585149fcb16342e04fe38872104a7f0c6b51ee13f7e2d88fdb0a9d3f76092818c9fb717b435e86dc9fb315b40f14fc98d6a3f2475a4fd78a02118a7b6c4ef1ed93e563c3878d10461f943a487e31f2a066a790c4471e411d467b681450fce066c3c887509fab0c843c0c80f0f013f4e277849f1eda05747e8c7df1f9f203c39a4fcd8cda3d3a7e5c6a10d3a153a7e4cec71ee13f1e40c88170d993f1635a8f669f871e1c3c688230fca1d243f1819b097a146279ccf3903353d9e1a68f671ee93cde79b8820901320344044fa9869a141c2778fa89f83143c1ab81a309c61be27c3cf870e913efe36086bf0a9d3ef6021813b003602ea7ddc44b0d7e199277cc4471df13ee641187491d7d3ede068840e9f6b111c2314fb389da140c3c387db102a0d8c28d863b0d993ec6223845e9f5f1f943f14fad8b92190c7944fab822a0ba27d4c49f1f0214627d3c14702b93e9679f87329e5f05dc0a28f2f03353b2e765815c9f470d241b14fa18a1e0d6430e86fc9f3f054c1d684929f3b143c1ac86f89f3713fc3704f438b623d0a7ccc74910463e5e3c383629e23161c2b38f109f2b11b428c4f938cee1a147c8c6210c46153a33cc6790d0e153a7c7c61d0ded3e3634f850f0cea19fc35c8f8c9e8f11147a34f8d8dee3e2e30786150a9d3e262818eb70fb6208c3a48eb49f0f208c3ed4f6b8a163daa7c2c183018a06827a7c49b088a3d3a7c1ceb71f030d847bfc7e30fca1e323e0c44509360514095815d0e621ccc41188190e921f040cd84bd08ad3dce2748f729efb1f6c7bdc82310413de641188211ee13dde35a8f758a0e1a641a686ec9ee704ac7aa4f718a0e1a641a886ec9edf16e432c4f6d893e14627b5c4a709fa14927b4c6ed1ecf20844118f658f0e0d827a9c699069a3d4a7b1c50b1e913d861d483e09ebf206440b4f5d90361f0c22b4f5b8f8e1f9440e86ca9eb30f1c3d1c7c110321e8a7abc6cb1da63ada3e1c80f0f853d56222849708ae3b6c75b4f538a0e1ad479986ed1ea3205c40c88249e9f115c0ae8f4d8f8220643994f4b8e92208c3ed85189e9312b479e4f4788ae1f0c407874103193d162c386f69da73b4c40b4f438d3e143c2d3854f0d82183c37b45d1888e1a142e8854e9e8319d433f854e8e9f1f943a74f3f90321cfa79ec4ff0a493cee1a58ebf1e730d843a48f3790461e1a79ac50f0d3e1be2799c6b50d953cc60bb8ebf1e5f0634796c74910461cf2302c50b0c09075e01c81d68ebb01cc3ae88110e2116462c98591092501960e5859300c93cae02180ba8e731f9439c4f298ace17fa793c1cd0132098411e4f258b9e0264132823c8ff70ae43fd87549e47171c119451f88fe120428f4233811e08ca790c4fd08c53c7e75880ba8607073c18182ee8f371f643cd4f1d822a010c09d4f1b875a009278cc37908a20e3278bc7550ff60aea635c1cf18d53c5604580ac9e2712942494f118c861702032c06503e53c3e3ba87ef901a1fba38ec8130e393c363ae88111e171dc415c4eef8afa18cc2ce480b9e0a0b0239dc1c900920c4c0f4472f8e5e203438f470f82be1b9e387873a8dbf1b7c26986e6873b0df41ce47ff80ca124a3fbc5870b811e663cc87ff10151c1e3fd87f68ce31e64383880b0ce109c60e4804504e20782380c5c5038a1c023b3c76710221e4a3fdc8130ee51c0604683f30e011fd60e48eee8e0317ac3fa87010ece08ca386c70d0ff53c26408875c8ec30724026857903cd1c1638287608b9b172c2e684e49e0f0aec782c75d10221dc2781c08d048608ba780c75f0ed3204c3b44eff9dee1c6a77ec37d009a15e41cc4efb86fa01342bc839a9df3129c2324ef790221d9a77ac5cf0bfd3bce3fc87218fb21c82778c71f0f2f20343cb4757839201342bc81e48bb320343ab40a18bb2028411e42ef8cc20bba777c2e905d6003429c81e88c0b13f425185228c03180429b86049ddb071402981ec9dd7208c3a44ee988f21d3440787ce9dcf01442bf81ec9dcb153c30b85fe8a3f142c28f86f709be10323d3c8070f4d3b8e28584ab087a148a601c1ff03ee300a770c50b095a149276fc50d1d993b761e883c90925174e2e8862687c7060c01243dd87c611fc1ee45d18ba617442724edb8fba169640c87c08b47169429585a29db313d422a818b1daf1f0c40787409dab1cfc769c8190fb93b461f283f69a5b34b410e8d549d9f312c10e8c5088e311dc23886ec9d9b0ea42094ecb8e92208c3984ec98dda3b1e3a787e510553b1604f823c9d8715f42e3860c9d8305440c081a89d7f14240bb8eba9d7b17c42fc854e9d770d2c75a4eb98c6218b47434eb78a06125c27485189d6b05240cd4eb3893e1452758c09701361392635c11505d930060e081d697bf3004019802d17bd300663580291801) (q (ReplayFast.packedGroup 6 0x3f7602583989fa73d3422a4fc38c1210127cfc5bf07b93e562b583949eaf0d247dd48119022196276cc4a71db13d560208f2f8ae20e62781c03d0082118202fc05f09253b9e08e84649dcb15bc2b886b1091a0f6276cc4fd0a41300e34c86ea904710742f0881987ea10140b087aa9027169c7ef45d18cee174222fc44708bd20462e48ee4901f13b47ab480d8a063f4a403c5031f8520062848f2e8ffb140c7ca47f3888a3b623f4c4e91ea91f0628487c08fcb13ec7ee470184961c023ecc50d1fc5075e2b281d68faf14447cf4233838608ca3e7c1fd180514761008ee6838b0714781438b8a061472173c1c705cd07b60e181ec845f07141174235838a08d2118c1c5046108de0e2823686f30de41c5438d86f20e321c4c37907110e3e1bc838e880f14142034457888a115a229c44508a5116622284588a37140c28d46ed8a0e1bb20ccc50903310676284819c8ddf141c37746eb8a0e1baa379c5070de5101628284048813141420441d5838207523cfc7e50f3d1c0e40687028e2b203438a479590261e523aac8130ea91ebe40387ae8f9b203c3e6477d901e1df23d6c8190f9d1e1640c87ac8997208c26543a78f0a0e9a3eac78510011f4e3c287f28f7b1e143de479d8f0a1e72395c7d90e551c5e3ec87168fa320443fe472590221c92299c7e90a65132e3ea84ca8f9f1f5c26544798fa211e23e6c7cf08f11e7e3e984788e171f3423c43a78f3e0e9a003c70b000d1c0e38180068a2b140c28a506b8292066e284819aa0d3127c28bc5030a2d419e0a681a28de3141c3784ebb8a123aea352c50f0d49412e259904a9f57073c7d54f23838a3c8a177c1cf05dd07a60e481e883cf07240f3439586fa0e521cdc37d0735199622586649d8b0734762411b889a046a0f1c1c903c507960e481e483c307240f041f3839607ca293c50b0a4d149628585248a47142c29145218a161482233c44708cd1186223846088cb111c23243e987020fa21cbc37d072d0e661be8398881f143420745298a1614a21d9c37f076508f60e6823c88231434208440d8a1a1032209c50d0825105628684148dff143c37f46f78a1e1bda37dc50f0df50bc60e782f085db073c17642e9839e0ba2175c1cf05d5069e28881a6834314440d041a38a22068a0d2c51103491be628786f88dfb143c37e4fbb8d723cd2351c6a31f753c960e68f24814307340504ec18a223b020d4c511035141961d58492a0c70ea421983e0a0c317846c1505f87ca0fd282ec1471d67127c281815f1fa23aca82dc70f0fcd41662588f458b721ac2352c6a51e893e162888f849ebb19b47ae5057824e404628190109e8f19b47a3505582ee3f223d8c81d0fca1ec27aec44509f63d72829c7b31039413e0bb818ca09b15b42e0500f8d6a13ec3654f5d8d9604b47ae4fd98f460f027b6c5031ed93d2606280cb00493d1e27d8f468a33140c28c48179032205c3654ac986120cd243fc509028a066a3f1c41f205d1e460e48fd88e6b2a043f18f49158e1f8c5408791201e2b444808acf056e142c27f852106ce1e2c407873510fe0564036843d1591403e2818ad112020adc8078f6c9e7b04747da47e3896a1f8c567850b03723cf27d4c6bd0d76153a3f1cac70f222a04277850315a20adc1b3878d0fca1f8c28d842915951e465408791096a3d2625384ad09623d2456747a5901e1e927a4c50312022b24566806d024e3db47e881588f234114563879120a23d247d48acea07f153c7a0869d0d613ea656a8fa912013f5e2f9904c9e930cb419f8abf1aea05a47eb8d0f025a2b323c8c79115023d248278ace9e93140c4808ac900da3db43ef880f0e6a056443fc11d024e3f5c5664791958e1e44567887d8a1606e47a4479189de140c56a8ac9093a14643f187e50f1a21fc43e8361069e40fc50747478f221d1a828c4ff0875413e27f9034a09b17b42a7504b829a06ac0418172a09305dc3e348219046141c41086eca08f142c79e4f8f8a1e3e3a3bcc80d0ef1411635c90438a1e1a7c7c750418b9217fa81fc1ab029a144416a80cf034206040c18ff902e63cac081503d8356053428882d5019e042c0d0807900fa06041f1503b8356053428880d108720684270861f082140e60d5814d0a22135406781a09f6f14441d484331f6d04de25481369d9b144406c8ecc88ab111422a50378a2213fc25781af0a49117e22f83910bfd40d628584410a4140ce27a9031824e3d3a7dcc34b1f2f3ee47cb4f998a123e62817c3a107891d2641187490f8d40b608e902b894e3f5a814c2b706c93d2e2848f4b1d75409e096818c9e8f04b47a34709800e1f64384502589de05dc3a8c5090ea104de3478136a04705140ae4463888e14042315021869e0d8280fc083087e042a75acfb90fb51f1e28483511d691cfe3ee88190e7e063a3d9c7e50f8d058641187b282b305842368158a03b1ac47dd8f42a02b143c80a501b899212ec0c6501982ba3f3c3c54fd7888e3f5a80bc46d08d60c8a80ac61d0df5201640388049c9f13947ed83e89c6b1a842d386b09b47393c6d182f71c69404e24986b10b720eca808c1471fa53f5e3408fd69fd7126c7f54137888e140409b500f8fc61f943c68366a01b049c0c64f398a123ce2805c447026d40267af8788a00f13ec0928fdd1f4a0572764c5071d913da62838f68a00b) (ReplayFast.packedGroup 6 0x422a8f4c1ad0345050624b8140a3cf32a41238e22a3cb0c6c6c451e38376411a8f0c57703c5477e1298d949bab01140f04dab8baa3c9a39fc73f0a2d366e6cd8dd5048a36aa8eec2f71a3d476e6d68c6f04a2375a708c0a10baa36ce76284e49b0f08046c34d9f843e07826c9cd931b3e38dc1208db29b3f09141248d9e9b2738446ff824f1b2547662b981e2a3af010c09f419389f202ac0c84189831212f40c951d58a0217cc34586dca3a713ac28b51d189d610a428b51cf8092013423051cd8c3610e432c51cba23e146272cce5901ee325a8a6d14d0fb947262d586190cb1435e86b874aa38f069c270848f0829470e7d891c31f6947167da8fb1022a470e025813aa2270d448899048a38310fc2de83e0a37f1d3c82451bd891e054c20791bb87ce00928dcc4a507c146de021804708c146ce8cf91b2a36b159c11651b39e92467c0d381a502a60f8a8d8cff30df946be06380cd0049452602291489feb3efc37dc6f91fea1bea8d6c49f0a3146ae29c82eaa353167c8d3c7d30eb5460e0d89182a22b05240bb8351222a066a8b2c08522c946961b68d74a347357c66e82f51a51468634c8fe8a33f06040a881a28fd319b43f450a189d242828cec6990641466e8808378a11306048444e33848238ca8ccc1451019465e2cf8073232b1c5c3f85193828e20328c8c3e50811463e0928d0ea31b17dc3714f4f82563d3a8c5c4df0df5427630486f0a0ff054c84e4fc3884e0f941d08fc28f8b109c1f2907f0f89462606781a4a30f049c24d918582ee3b2a8c1c3532303033c0d350cba196149424084831f8145fe255843d07c1432e26a84d306ae432c8bec3570df145ee0928ce2a2f312ac21e8528a2ef049c671503189ea051c818517582ee21fa8b9c0d9034945c61c28d7ca10b0e848424fcd82563f328b7c5450bfd45b61f484e4a2d70d5437e4f4f89e63d3a7adc35506ed115e7ad8456a2d3176438f51678bd21b328b2c5bd087e0f728afd15f22ce459470051678482093463f5165848e32328afcda122be36528b1c241049e38728b0c2491c81457e1218c66a2bb04440aa515b809245662bb81e8a2af17dc13d4ecb828a3b2c43f51558536194a8a9c04b0739454625d85189efb1bc47be851687ab0f541e584928b17162c2c48492a29f13a422b4939892e126c24c8938a29b1e141fd512f8ad244ba8a5ce931cca0bdc6e2513fa27e35ca410c8210a2d45262b9827503d1451e1a88b02a28b0e1422a4fcd89e63f328a1c08f045d44fe89f8d5ea28310d4293513f85ee34a289ec3bd1af93f5634c8fd5104d44ee3b48772a09f13bc8274f87869605244038360959b3e1c566480d824a203289cc68d0dbd3e8634f8fa0a24f04940ae4f87958e06f4893482190421f6a0a0cf87223104f60a0800d027944de093880ca26b12c42dc83d89f9b051c7e6512589ea449475b513389321f12898c12709ea0d4440048178cce205a897c5670dbd44b61ab8fbaa257036420a5127a24e2402894c6b51eb9449e4c29057159d44963ee8f3f209d448e30f8658a24304ac0ae511fa16a1f6a88ec38109c9446e30e86fca23313a428b51178c36103288acf871d6d444e76386f0a2230d5431286fca21f161c7df510d9dd641aa3a4c145025605747a78731097a1d227f8c7830f021d3c4138ff0874f01140f44007874e001a885c5c90a9d44261aa86f8a20f3bc41bc51058bc22622881c58d001207ca880c79d0eb543fe7da8fb10dba04d479750fd82ee066a1d9c3b3092543ee0968d0ea1b705247f086990f9a209a0ccceeb02c2436c0cc50f98aea0e5287bced50a3143d67d78518a1e717cc1cc50f18752103284cc7dd1e7e3d7c84c50ef898a0fea876cfaf0a3543ae1d09070a13f13a424b8425070a427a850d0a108ad43a630f87d8a1cf3e1c28b50e58d72438e34f86f6a1371a6484d4c038c12300a870c5b70a9d437e2bc839ca1bb1ee43f050db88ea101a86cc41b20e1188631186211e81435e79f818aa1ab123420a50d38f7220a43784f59870a13c47ac8454a1a3011c1cc50cf8a0e051c34c879f10561baa866c61f08193fbe2028fef0dd51b9e373881ea19712440d150c9a0fa115a863c7a5078543163338452a18713cc095866d08ad43063408fb0a17f1ebc3a14f9d8d723e7285ec5bf0b6e0e6285dc015027542e641381470f993d3635a86ea82b33d340ac50b789921bb285aceeb1ef63fc67f887c6a167006c09d47a38f46114a856c351215a3dc279ec6671e7942c61d4840ea15f38d47d486e0812b025405d50ab89fe42aa856c82b0e9e0672855c4ad0a4142a60698410a14f034c08550a5828a05dc0cc4edb9db6114a851c4ef0a3205dc3ed8eeb0331418e04284b10b7e418a850c5a50fba14623e2c38508aa0fd43d787c4a13f11542d287dd0a2d3f6627883851fb2115284ec1510049426e35a86eca133406c3655097819e040a84ac3591f75424e3e9859ca12315d41cc508f895a14a278bcf17180142362ac8c00a117145c76d8456a113054408d50878f460f0a842c7cb0f7d420e27c81271fd60e147e945338e1214ca840c56b073141fe3158404a0fb3d340ad507b813202ea83cc777057141de2ea823ca0eb01342bc81e8a0e71ae437b507187ca1012837cf3f0fc941b627790689fc73ec47da813907313f7e1fa84c50d99))) (q (q (ReplayFast.packedGroup 6 0x19f6346867d0a9d3aee7758eba9e43128c790443189560ea421883da9e370dfc78d52f7894646dc96652f58e3a1c4a8a0c2c5158d147e30d84352282147c29052f38706199c94052f187060fd2977c4370c094bb60958456a5d709046e252e98d6a2c62973c3e500ed4b9628e80510eb94b8e1b08f390f1213247e352e18e121d8a96fc4331dbd11be1f28161099611bc83852dd80da057a96dc04525694b662c881f2a5af0a8420a50df809a437a96ac57507294b4e18692d18092079a967c0492575152629e85490bfd4b362518f2121222ef28b7c53922dd4b2e2e7823c87fb07240e6827887f30fe425c83fca5930d4459e5081879e4202963c57303cd4b162e785faa58709d430052c184d6180295fc47d09c94af629c85450bf5474e20d91d2a57715cc0f44ecb86a23b2a95cc0d31dbd4ade3b083dca56b15dc0f352b387621052958c6b90dc54abe21c861f21514ab604e82ae81af035c01252ab8af20e9a954c3552235454e2b89152a54f109476dc3851db6145a952c5e90d91117e252845ea5473c0c0b952a1869a28fa7bcc34f1e7213247b44ecb828e0574765873109923de294fc6cd21df12ec877529d8bc21b2294dc23d0a6e07a294cc37f0892124a714ce290836271a72ac0b701720092714c419084a2782688ce671a220be474b4d9b9b3638a412782411c5938a672e82491c1538167028251048638a2702ce55049638120a7c14f00cd429e16a8439214d4a5e6178e99040e373294ace3b1c86114467d47a387c20f6c1e0c56b073901de22284f10f5901d63d183c0800301d400080769f3b411c2408f9ca527034c858c4332161104e069862508254a46304841d0c814a3e21b852308fe120c20784e1034145162789144a42f07fc90b528d89de472a7a7c66d1e9d449e0a39126a15b05248564f5989323d627ecc4991fb13b962b38ee4901f19b440742598b9e096291fc34d247d2dfe121918896f72dec5bf508b89d2422a911c203244545861209160a50f143c94351fb86724a0a8f4c14d23d1430e04c91fa9b3f00fc6cf41d78936430a0e0c1c103ad2ef62518bbca3c712bc8f150cb836a432a8adc31722b544960969124a377104c20883b123754a2e0dd8f6a9e27111c789481987ca2062411c3e509ee208a944cf4709923d72943c44906fe12d434f8492a50b0d547dd52838d061b7a22bc66d08ad4a0625184fd1f6136361c0837f086e034c2074c1b8d6a22b2605c21f03c92fe627186e28f9f2fe460d87cf1b1a080c605527f86fa0dfc25983de993f327c70c46ed8dda49f623b819a9c6738cc6d75119865e079a6f3c4eb08360f948a691189b4f10e41c0837f222d306e5fc8c1b1b4e07e46f3513586fa0dfc89a527b84422e9a93cc4a708c105060a0819aa4ef02ac0c4425984b217fa1f3c12d09ea3cc2064c0c907ce103a93ad20f0bf6172c37b511f9e7e3d7c80d86ce8f8b0e8427c84a1070a049c22a8fd90f7e05843e250e18c0e165c3294bbd89fa1182368c5af21c11b2636484bb0da12ed688f851a8ea312ec2648750975b2ef45d68bb4a4e7011c938c571073949be30c86130a9d3c160298f048a3b070c28e526d900e0d925d6c241175947ae06e82aa977301148f54ba78ada2e8602281e4973f2e7c5d3824f17412e765dc8247173949a632f82e697372e6c9348baca4d708141268a80a4d309345de52678ada089c929c03f03c9086e10d9252a4cb1c5c3ac52638b82498629f85fea4bf1c94060521f8486487a92ec58f03e5481e1f286b5240d496e2c681f2a4b3291c1c28a40a4af48fc58c52558ea63bdc79147018aba1c02929c58d24a301740f9524f8b8a08d2926c5c30bd5492e2008ec297672eb45de81f71765492689d82bea48f013c0395245809e01ba763cec70de5490e24e8b48a2d345a405652418e4202b291fc351146148c60289230a47b023c11a523b8b8e08d291cc6330afa167a91bc053246148d602981eca467161c286850f0b92190c31352318b0607b2917c5c70a4948b6029857f03d948ae0bb84ef0315446624b91189fd31a6424b8fe8a4532a94550841b153d489e2cf92198fa61d92292c08f24320ae218fc4af0a490c7618f84770639489601a83791de202ba911c241244300b460051a98afa46a290fc08d243546a62ac91a9243b00cc600521b8b8e0af490cd13b0469485e029857f1e0b0af478281eca42b14ac29785eaa42701cc908c79d0e3146260468234970f0d4c0d8918896ff2dfc5be841f170d2dee214842308562dea5bfc41b084a2dfa907c5c90bf5430625385012181185e30b83af081948362b3856f0d61482e24e841f0a2d482624e838aa40f108c30492050dd611ac239851721ba1012902c82910561ee47d7840508d2145a869c6091f861a648695203895201f409a8172a40332346d082531c8147fe020856b07a60e628fec5cf0ae6097c2ff51fb84ba011405d4d8784be4762603c00f003a02ea2bac5710aea1b7a5fccc07040a07fc1048bf8980f361c10381fb180d47e68fc8e449b0f361c5fd51f99b8a093465451f79c3636f41208e3ea3eb36f4650824d1c7d479e8f38dc4993f36ec1238c9ea3e7045417851dfa3e6477c63f824918cd477e12591dea3e7328c6df82471c3947c62b986dea3df07ec0ff8da0a3db007c00880baa3d715cc0f2508b892e) (ReplayFast.packedGroup 6 0xd3c0bb86b51ed211dc79c44b7828e449c09287310e661f2c79f84c3096e06321cdc5890b163b74253839a9b43368475c8e7d0c5639fa6d0ce811d1218dc7464d959b2a458c8b08e009b2b36846df82451b294fae0c181a0a7d308843c851398be644e295bc43f0b724adc3e753e780f2020c0b383b2a04f13d4813522b89de3cc22aac02b0aaa0ef4228838d245616820b7c16f02ca124a6cfc2671b3d4f962af825324394f8e0b08f7b20e24f8623986ea95bb17a42f08adc81af13ec06b53df89f64e0a941c5f725054f769978362a1eb11ac87a53db9ef63dda9ecc34f06c642d43c353d7824a4f5634c834d267942de7a186bf21c5188634f862120e5201e403909a88e31e1c23887fd1ef611ac85b5323893e4c8a9e9c49f224d373e24e83a11b9d4f460958158a79f033c0d453cd85761dd43829236a7971a7c37e46738ac219ca91ec5c524794f261f683bb06f14f1e25785288f3308fc2ff467388a23c643cc86728ce311443388f18885f18b4200842e9cc7120c031c06503e6018c2494dc384be499a686cd0d19d2370c17c8dae9a1b398c68082f71a19398e17d82f51cc54936316924ca4cb00bc9328072a78b023c79180c10e561db29e1c7650ede07b40028234a78306cc8bc53bf887a12ac29053bd83720c7a8b9c35322e54eee1a890d29f8f06040d04fc38bc213ec35a8fc31f8e1ed29dcc1bb063d05660ac9144a51f10dc94753b783f2080c6f453b59b8a343c17a8e64a76730a41de8e7aa76318cc31c8eaca75f13a427584ef13a94eb60bb8f88a4cb49940e04b8989f213ec5c453ab9e7e1f7428d514d89ee0f9420d85e1229a146a9d4c1b31dc53f069088378835b06b40a6869f1f814e9e69e831b1ac937de7288df703fe07f40fb8e99185e37349d2c03f274715b40f34d539aa60c6c6a753a1889a111c09f52a3895204d4951539f8cc20baa800c50123aa400436e52d1862e4b429cec04f273700a403953998aa615fc1df86370b3d48062ab851d06f21e543af4c67a402319a236c46d08ea0f12956d2ad0479402e254900a974b06ec56645d78bae08f25d1cba3174a13925dfd35d177d4e5e30d90e4a72b49e43485393861e4ad29c8c20524394e3e04580b0a4034e3c900824d19454e3e129824f1919319e6df8c6724014e362c883b2a7171ae47cd53898d320c8a9c3c2cb270b49bc3295383824a2002941c33d250511a62348404a703140435c86dca6ff044c09d4153819e0b240d481071d82054c72a528f81a24a3c0d984d109aa103c9bec48f03414dee0a681af034d4de6006800b04b608f42a282eca6ef0ef41bc5375825a31129b9c441211d4dc624c8f5c8b6b16d42d68fbea6df2c643048b14a6db13b428d536b86964a82947c1b3251d3b962588ee4a02b0d5480a514f892e453a229c49708a5451624c9144a02738d48094e4fa23a393a87fc50121fd447e27d911ea37b05448de5369828e401a86dc50721b5420e24d90828e93126c3a450c9893643223e2c41d0f894aa634f92a8a1ab435437e53678b5a1ac29a6c4ed26994d660a49358a4fb04ac84551518d321f1c26187ca9f673bac7bd86ef0de2132493e48079ef63eca238c34f0f0e1e344038f7b1f5e4544238536584fe4b1c13c4c6784a2319a22bc4ed092e115a9b1cfd102b54d7e9af8e44a6c31ad4366535f849e37129aec44d08960bb29adc5bb06694d5624f8f8690ff1cc47e78eeb0fbe21fa8e5c2d526a93b267d7874f10ff46b425e887e8ea3127c0a283510d32472c3a884bd1d914d6634c8ec8a6af16e41ee5355a35e041a82ec06d20b94d4e0a2819ca6a3127c98144138866104a0ecc57303b217fa2d9c5b30b52153a88ec44922394d3e2ec921ca69b3b4c366445389d2114a06bc5e30d99035606a80d68c83181c320522b8f2a1fb288bc5bd0ead43a621c9116a18f03dc07a865a9bf30ea48744dcf883e431c9054c339866373c0fc8df8a1ef13bc87b922aa69718244dc5349824e413a203c0a3080d4d1e007802102750fae1f580768f9b1f343ef47b7884e3f0c30483e507421edc7f784c10f994d167da8467094a3bf29a1c42b08522d129a0c35116314cfe69a81f71a794cf67b49327a64e0d8299dc049027d4ce614f8102a66f2ea4272533584a63562999c42b07154cc63ea8764a12311848488fb4a1b30e8490487db02c24362997d0f50f194cb61a789b2a65701240f0532982920d2c0ce4ffb9ff63ed2203c103021a02f420b8406a64f1e2479f901aa64b3ad475b53239f020e2a7f3c4ff1fcd4c860fe923088270ea4209531f934204ac4f746e58d1e1b92874c0d321d14c7626986f8a6371f7479f904ea6330e8420c83c280c301840f953178ae215bc7d85315840a35426bdc4271af54c4e1648ac6a6230b7456350ef89a63e3a85fd30f261242fc877530f89f617a498487450d994c362e78ec4a5db13cc976530b821204340638059004927b64f689cf070a276a7ccc1491f314c2627c80ab031d4c1e4e4841913bd4bce1a592e28a3f0fd497986c6886b147c30d843509a2134c206848d0ded4a7e3a187470f5e207c94f50eb883243aa982c43d0c09431e86387dea60713b428c530186ba0d046ba4fdf89ee3f7a97fc43f0cb54bf66ae8bf7040634d297dc2b706cd4be62b88394a2cf13dc8b3468d86b639ac68a82f51b99)) (q (ReplayFast.packedGroup 6 0x35563c783609a971a247904ad7a2f22b5a6a3c41d0bc21ad49b08d458c124f8c40a4d41829a033c0d04d39a7b6205269bc34f230d2b6e26a8b8695b318242f08eac95af3d8c9b98adb15b218048308ad6880f4c6403484069a6713d4250908728012b060d9937293072b044c14d2f888242aa696c12b2045348e0a290829a4310dc5f54cd9a39e45623ffc7ff271901d624c838508320e8403a4cc183760d5498e4cbf801e4d1c966419b82ee413c796819a862b0c548f04cbd9f4a3faa62fc02f1b15316e00c802302aa4a6262cc69f2796443c37c4c4f83724dca542d0f30db9260e5428982989b430434085010aea42ba5fac1a7034a1244271917c97e3007c011818522392fbe03681271eb12fb68ec91e10dbd2b060928ac097d706e49e34ac1824e2b025f2c177028a401a5e9c4411db12a16095812513191e5609593fa8f273f447d345fd8ace190c2fe4647809e0ef403991950b45156e2e486470bfd14c60238f1e842715ac868420f841e156c1258245284a08fc1098d291ad250546a84213842614c462c8ecf0ead14c618383a704e215e46964213842634942988c4a8ebf15fc3af45318aa603c406f80f917d632f4697808f009e18dc3c98d3308023b0c29880c08f272fac65e83bf0eca0a4469047658afe08043afc59f24323bb2109c2131a69168631685830802030430685318faa1cb2109c307042635549558c50841f156c1258245284a08fc6ba820f1a6a0c1c1098c51285a355a109c307043a4fa41388c5a841f35d42ad824b048a509411f820f077a0ee410983070a6209c40f0803f17a514c610e822317e1084e69282131895087e2548fb0842703c407c8bf4841f35d42ad824b048a509411f820f04263494628804504e2503c17983131ab614c466d4213841e35d4109821f0b370c1c138421f8ab635d410782130aba092c2ee823f043e508c0f08d9f03c6317c004804917a614d46208f190f263c2428e81f31899087e1798313062a31042988c5e8427156c12594251896084c690821f052234cc2cd83ed01f234ba2cdc55d0b360de210fc02f043d166e2be862b0f36166a109d42504262fac2aac2010ce5084ea12855b04962fba107c55b049650942aa802f041e084c625821f81e22faa109c20f042615fc0fa855d0496091410f85a11509083e0fa855d049609146928bf1041e2f9469c857f0b43505c77645558ab60914a1285550afe1684692820d1a71168610e94250aaa15fc2be87648aab07d46ba855d0ab6092c1229425047e1d7c5f68d2518a22f940228a85281e356c2aa85a119b61fb4189879497db1d7c627855b04962fb41058c4d01be32fa5f6d4250ebe313c65e828f1a411d7e0fa875f0ab650947768bed0fe21c5c6609247042533060fa855b048a50946928d39041e491c5f84bed83ea15742d047659a420a44699421384262fb41058bea8427084c10f8d208ebf15743af94210ec9313e0fa86730ab6092c1229425150a2f9410f8bef81e2312a5f2cc5101b63302542cbf117a6037c5f246738afe0ef4017855d240214742f292268a6300dc2ae8f190ce619c43cd85e30a62166e3f8859a8ab7350c7958d450aba509469185dd047e0c1ca118a85044608741128bef281a34fc6a3855b281650a4a154a859a960c1c0f0827103c600240068049007e313c29a85390ada33645f783f31a8e3504542820103e634daa14c7ed19b201143ca4f19806e3c62795d4251a46013411f857903d20c1c6a147958f2a3caa6a0c2f905da3502795c02f077a0e34227813f00363caa2adc23f284a348c2ee940d2816011469f8d43281e352c2ad94290f361fc4a15542d8ada0e9aa15c1f5041a089469b8d470afe0ef431c859ea85300ac11f94251a461774a06940b008a350ca078d4b0ab63c641de82251a8d458e2bf805322c53f9610a8fe4a84f15fc0289162a4d3043c934542584923532a11c23f23c215dc1d39423043a5032a11c21d281550863ca87d306f217942cf5413a8263152794c64d1e51507e2bf9162981700fc605541d9a9a091c69a541b891a1ac2a0ccd43048e34a2a0bd2190b41505610e8756a82735bc1258d42a823504462782411895504612682431a45503e18a9158a81b5034128824b1a7d50366a482431ab1502e6288c5d048a313aa04c3610f16501e7e78fa69f670d3c7d95101a2020702a02c46b02bd4fee9fd9144a0ff0d2c8c34ed1a0fe124a203c3a107ca101c768501d8d3e4072a01c69f216e1ac2a00c12708a94ffe280902b0d02430436e804b1e5d4ff60558de6a7f71efc0b090eaa7f306f47704fe389fa128c344928127da3f8a9fbc0cf236646dc78181028f631ec43665167a61213248b3518b8da20cd286ad18b21a9062e27a812703154fd625681b50a514fce0da9046a7e3140427247458e8a403a9f7c2d106ed4fb62b586b0a6ef12c41f052d18aee4b4298ec69f263a3b826c5c55726ed08ce7848ef71dda14bc1194c33845217020e8c1d11b16080461941d183a2081c619516383da48642ce4bdf805e2f7a8b0c5670bf510561ac80d90dfe137c2718415091e06a27c0cf6b02d23c82635d35d18d6198c272415980da05626d9c0a10b9e36ca75ccf811ed93a365108385144d39367248e4d0c56392a740ce811a493a261258d909d0334fc1238c509b7f072c0e682aa8b13) (ReplayFast.packedGroup 6 0x5240cd48bf8aca466c0e048bd80920c340f048b1808e49cc8dc8f2e9153093c1288c4a912b0bd417c8dda91270c1c0f146718ac219c2448d1dd19dd078e0f181e110bb14dc005823c8607157c9104257819e0d4c12b8511034a135426e84e31c220b44157426199663a9c1298dd084af34f412b833704b60d4c8cf885c84af34f44488257066e098c12d8261047e0d4c8cf82e90606314c18d8c568607467c174835d112a0c0c17a81f71126358a44ad19f05d20cbc54181f71aa5224e3fd93e49123095c131825b04c208fc66b8cdb06ba31046708cd50abe07dc3fd921c90eb0da48cf430399b6349417a82fb1a9e0c0c6ad485d9a560c6c1748d26882b189420a483586b2189406c90d49043125c7ae448189de3eda230c48120e50c5e7d8831708c11d7609390a08e9f0534a1b44c185da4ed2011c0230982219a2fdc1bd26e5150e0de91788983150c2608895111e17ec45893f9108a1d3c9ed88991062126c0bb84ff115a3d1ca22474f908a05dc28291e32516306c44c889307ca01dc3a590488bf713042a1888f00463304a0a454386ba1304011834b0bf60d6c3a788ad2156110445888950a8e150c45486271d391d3e4588f7710561d3ca2445fb895a142c34f8c5b108a3afc77587870bf6313c45445fb869640a4199887488e713cc7a943a586a21a647639048832f0d6498e40238046065c45083a5111e432c45843a5958222542a385430dd2189c44981b31ec614ec2a38ac10bf622a456c88ac832f008c44a8197074a11cc2608f63158222a445684f71a8d130601188a088e722540118197074a06cc0d5883510ba1a641a6814708e63f1446144739fd6420c39888bd1ef64ffc84e88c4874b0e940d988be874b22847b18fc51181065e4498023112a22c49c688a110622b040d993db115245e442288990f8a2242011c1971126008c44a88b1074a50b444743a5a71a20c424f869f083613ac288837d06fe145c3f3878f074a224425893ff253222a40a18eb300d20f7c1b385bf056e21d21d2d38d1062127c20d84eb0a2e1f9c3c790d90c0e0d841a493ca804722540cb889309d60df401184730c1222a49ff889124161f6c7bd83a5069a426c45690c122e222621d2c4eb08e6106c0d58831069a0e92239c41b09d60f949028473287d008e44a86e908360df400885470046150c44784c12882306c86083291132221493f889127fe211409f86271a39130628884490a86181c30488a906a60b8c0679183055e12441978e62874b1a64282849f028e145c4108eb30fb61f7c3f384c10efe3f3c3c787cb06463e9c1b283a1074a4c8401581fd0eb911ce20d84eb08d611cc28b90dd20e1065e449944710ce2254a2588a9083613ac28d87e70f1e1a7c2878197115a4a148728fbb111e181c1a49443096240a462d90fd10e9065e2a3853b0d8617ec2f0841b09d6146c3ed8197111e3aec0bb88449d77106c2758ebb0a35065e0b0869f0a0a0d54a1d86f91d364644359819708dd512e43388b1112a106ca26544790ce2254a23944aa89b13ac5da544ba7fe224c448888f093a474c3ed8eeb28933afc4225447a7fe224424e889323a61f7479f833110622114756944586522212a21c893112249fe24e90eb02c249faa20c4eb07ca48149f186eb0fb611ac28b543f869a1bc2a1ec4b107bd481e2759206a877181c304916b116140be2cc902e9a3b04b468e506fa0de1f72806c4ef201950e67a886cca86b14041be8011004650d423051e986ae47a28c0c1ab029a4602a1ad4351f6146061ac9180a86f06ac8c054358d1e04eaa19c24318c150c67118e45048a3a3aa17cbbd22b64a02953c497254d45f6008802322fa0ca409d542d86ae06c40678bf4a2fb1a7c287837d094e1184269917d18b550ae7e793d2a4ff1f6c8e9516b8d3e45aa87ec0870b7e49fa873d0e721f950a61d090daa84b0a4c37c542389c61b72a10c35323d1505e3048822a82b12b4285869f18b5501e0588eff249d3d4e3368f529d3b182474e4ebb9d761f6a9ffc43f226944f689e8d8091870df446148c7a80e1d02461c8c72182230a9edc37d0022008c5de92810d1204ea976c49b25d94e960938fa6a71b053494352ab8a1612b494c5227844e4e9290cc1271a1d1f8e24e87e2a40301fc08651f19aba07fc69e4bf989aa2fe28d5c5011f614476005800d0309443e336927ca1e713fc29045a18b861682857c0490626078284cc6c30685421e25686b090470e841c28822a0ef1b2473d83f319513ede7b6812521313e961119392989b17145bf47b9893241f48a2470b989a0df486044798b76194a203c50508320e8422284f1070a1c2c3e584790f0a1e843dc8406989b129c6264f2d861e47c40f24f2ba356079a78cc3531dab14440678b8723060b4476a84dd0306120c24880630a7e163c11e82ac9dab033c5c382d1054e0abc0c190769d870b440e681cb019e0d4c1534a198c124f8a50ac1a109c23eda4aacad312aa28460d98f6292ab3b0c0de8a1112a9284e34c8f7894232b1c79d898492ab2b4c27f8955277e28424aacec30372238c0de814712aa2b4c1da8a1514361ae450993ff2106285a50acac709fe285450c8ecf895a40d250ac34d215610dc50990d314293b0e7b18ad29d6b0d6c9b58d789d5b04948274d9f9daa06226c5ceb50a35355e0a48ff12711)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed240bc3711ce91f5609589ba8deb3b4c363431b8d720c6c4d845698ad615a47d8431b863645ac37a431b8d720c6c49283310deb067c35c8b168637067c35c831b162e2cec1efc4d327f10e4629a84db09a6470c7d8801502220e441d9431b8636187431286b9165e2cfc211906d28561f7a18dc6b915dd067e35c819f15de0c6c8c083de863f06bc18f43df87be067c79d899087bf067c50e431b833e0c6c26986b309c60f7c4c889051d722baa1efc3490696264450e890515d613ec0a393cf1eda44dc24181510fba2ba440b91c28637134c770831b03660f7a368c28b1c450f7e26984ad0a423b840cf86b906ba0d0436081011c8a0f7c7488cf10b2b0d2c50e43df8c5218bc3198e8f22c23a2a18dc4ad09a6067c81a8aec83df06fc6ba419f8d720d741a0831b1cea067c35c835d06820f7c18d8d5f0faa0cd41b087891ebe0d6437a8e910d3e1afc36084d30a1e06fc25692ab0a424efc0f782cf206a03f407b80eb1b7e39143688d53045a3a2c3338efd276618cc83b8b7c83df136c26984ad0a424efc21b87fe833f1ae41ae83411abe1f5419a8d010d3e1afc36084d30a1e120c2478d0d0dea067c0df8c5b0a4203ac16780fd1b7e1b44358859503de08348ae93b48b2b08b42ca90029a1b1ae41ae8341063639d23eac1690d7e0bac3ea86b909a60ccc45693b48fab12d434f86bf0d82136c28786b102ca4a1c3ea480fa14237ba365cff902e50c6e1a583490d7e134c686880f06363b849e58ec10d0a1b2c0d7886710ca3e42365c4d306923434407831b1d821afc17586b906ba0d049ed86cb03923cf69a393b48d970d243654ec19f6a3ec46a9837d0ad63e049a38c58834705340d781a28637203c68683490d720d741a08f5d1e7a0c6c26984e30352053476091c30d720d741a086850d7e1b049e58df10396163c2a7883500450c6e35f82eb06353cf635f82eb0d720d741a08f3d06370c6c7324f3d86921ae41ae83410d3e3cf27aec80f1a1a0d2c35c835d0682219c4328d750692134c0df869f0dfa3e4c0b48fb4901f0d2c1ef86b31eba28dc818880f147140c68188fcd0372239a818c4d31dc13d761a484e309a640c40d18143029a3b847ae89ab1662203448f5031a06243540d58f5ca1ab138c4d58b3103564f3c48f8143101940c635c835d068206bc09e8f5d13563e5e8c7891e9ebb04f41ef86b906ba0d047e690fb119d34361a484e309064f3c6864f3d8dfa3c0e1518df09a1b0f7c1a584a7092a1acc4ac8f5d146d2c9e35f86c12316354a365cf932795182e27d86b309a63cfc7af818d1e7a1b2a1efcd0d0c16435435c83df124a2c9c9c14d5f8d724c02305cd010c1634361a583de9a031afc175460b8d72182c1998a988c1707d425a869f0d720d741a086bf0d82136c269850f0c1605a40b2816d02de4a6403287d51a0237bc60482070d6222b46c44d01a1aa1ae41ae83411a0207fc7cb83de9a0307d434f86bf0d72134c61381f90d6236f4456c7610aee4e523eac6ab0b1634340e487d48c1707d434f84db1ace1bd46b8860b1aa20a3469d8d011ada1aac456913f1a0f01249d14d018b2e08040fd86b117e6349c694460b83ea143c37482b31a0234ec14f829500c6330c6a1858d011e182c6b64d0183fa07fc0fb8bf31ada489c6944b2789f22c9a678c6f51ce90f7e35c83df147922b66af8cdd05f235ca455c57323690f7e1ac83df035622ac27193ce91570d7419a90d50d72249409286bf05d60d741a088ab027a2cd46838d0120620c6c3338cf1041a3432455c1510922120c26991c30d7222ac45686bf0d0a3e4437e43dfa1aa1ae41ae83410d7e1b0427184d3115a22ac1ac81a3233e120c247814d124a049466e8335027a04ec3688f03009635b45f98d6907be0ef458e50d58d7226c2850c2071b1142661b08f6921ea1e3242ec13d21f50e561cb885d0729421e84c8954a0f3079400592ca8bd718bc2e183f30bd52f065d582051781404e0ff922c8fab15b42a7476f8eea1fbc2ce460b8b8e48ec319857d0ede1f54305448789b6121c37b4ff78ed61de46a74eff9dfe02c27d2cef7249d3d4e38b90789e6f08949d14f01888e113499d4ec7808249c275dc55903f615fc2cf4e8181fe03cc13e44498b0e1122720c1010a41112622584490ace442a700c47b257d36661f68e80991b160c91b93310c1931b67208c8d04963802631cc63049a09441218d9898c7318c6368241190d318e122824f18c51bbe77e92d11f6112ce24c8ff6810f12cc0438f6086cb0d9479b86ee9d3b171c9188f010469168602985a09d03369c1dd87970f7610ba2d0c08b0b410e2e9a6838a9cc750447404e29872a43e49f64471869e11c2708c4911cc522fe01c88be912700a4922425b84b6224a3aec4970eb901d6278807497eb0d5c5fa4ddb893650026d3c55d2791363612693909ac713ac953438f8aca0e3a6adc2452479354e34f90869a9f0be493445fd8b9217f25efc06917bd0c161829378971313bc5c44d479b1a008a693c03f1f493476134927a84c7098c9864bb984ea2ee266bcda70045330601190128f6f141c3db446f8a0a11ba62bc4a921fd314e2898e28989713c48994c41893a4cca60dc08523812b6627f918c950713f497b43138626012409d438f80720e3a462c4ef21cd230e0a6920323652306815811d0337) (ReplayFast.packedGroup 6 0x3e5e5408d5d1a7a3e340ff87911b013e3699f8d5c9baf09c40f0803f020536766ce8dd71b593d1636b86d51e893e2e0848103087e0224009805d047a184c1574f818872103a7aec32f1da904fe0078021027d3d163328fd69cc73ea48004d59802a002409f4d4998ba02644544cd9825a049448f4c5d841e336462e8d589a6300ec05d4cd9841e352262ec2411a61314619c833b19b211f422386d322b2447427248a998a222a4698824d18b93146692933518a131961b88e6298c7318c632487581b2008a3f2c3390fca0ce41b88f45143a055c4c8887515d23d5e09e917690eb0dc419c85010d02129c43a91c29e8b0ce44c881771e8a1d2c79f930915c93d160bb904920d63d5c5784e2d95e2382e1a88a1c99b3140483a8cd9235533f62808466991304b40928948988f382c64482511c59310e6218243049633f2621cc43048a311a744ccd91f61375e12082451bad3836120824d191531a67068dac98cb31a463282531d113196632824918f93b5e09389049da7003405d4ced99ca09146764ecfa16a1cf2760ca1b15be46644814e0d9c1a091c64b4e9d84a6325a637cc6f1b5a090c6ce4db38daa36ca712c5a71e81373e33a867f0b764e121d3c577074d372601f81e09b7f0bac1748545003608f2266c4cd09ae1b7267bc24919f9339667b8cf3049e33926d4c3e51895365e15891db049e093465c4d79835a4dfc8b64d5f9b060dcc72f4d0d861e4782230c461208d34060a2849f118932b66568a988df31a7c0b786f8995b27f4656896f065205dc7e48a9b19e31a7c0b79108995b25bc79d8a8a992b406c3664c819f1a2f92634cc631b5238241238c9498135034a054bf597ea30246cb824b18d13026129824919012fd66568dc9048e38925f2c4b10d3e3d125d5d2811fba3c825beced722892c9e1b88d5c915b157401a8378914b12c419a830b0d6122862ac82071801221602881f900e5219e1238baa90cb14d4930481784021f22407c08d03f2091c74e48018cea19923e4c02925c91ec62b682210b811cee25883da8d9f008c7fa86268d8315cc139873a8d7f09146ad913b0579182e27793ab0311164e26384c90f620fea2b4c43721510f7e35f86c11f2246c21d7c8171af10e6e25191c2872300e478b431f801242ea18dc80f181107460968125125d06b600590b2833f12849b4416f835a067c18f8b1509a605bc7678b1282df067c18f888f0d7e222c0d68b151e861a7c57086b906820c6c1c884fb0d82137c35984db09a6143c1cd8b11094e15a4358854f07be182c08e812524f2245c1c183331a022a2c45691a302de05b44008593075e1f3c5858b0f1b9e04040e8460b89be067c18f81ad162a223c35f888b1e86134c359831b07222b841cd8b11094e1b0434f85690a9e0f7c35886671f161ae41a084fb161a182c88f87dd20da145c48b849d161610fc4008d6a8c1717742f493110ca50f7e20b8617161e106c586439b89f619b4096914f21161f243e187471036062436783f116190c7e95481ad06360e4418f83df1672182c51d84e323d2248c09288a527a63f343998fcf16663cfc3ef839b031241b4333911f07e22c92305c60b0d0b0cc4491460b893e2f9222bc4a70ad10c7e0d692a915d906b60cf86bf09a61a7c18f8ae11106221422b8a1d06ae4f2c0d684a70d0906b618f819f15c2115c50e8391035a2414574813d024e06c46714457833e0c7c57084d327f20e4418f819f15c22bac22b860b204a1f9619889048c17221444184d30d3e129c2b486bf06923e449e5445787220c7c5758177033e2b845748eb70fba3cfc198900d12090c7e1c8831b033e0c7c22b860b16221f948928b128fcb1f9448b84d32779182e0cf831b07220c7c22b87e5122e12d426993bd0c15200634f84db0a1e0eac0b7460b82ee2c4c30587dd26da10a458647e582ee4f7c3f283490e821f0c0eb8b11094e223c445869f0d7e134c9e586858ad23e4222bc4d327f20e4418f81770636115c44e9125112e129c30587dd1eda0cc441744578d3e115c888802288af115c198868507220c7c8928801027a45ec48f48018d0a35d41b493cb0c522c9a342c391063e0c6c89281770c5213ec198837106ea391434284a70736182c35587dd1d1618f428d4685827a3e5a22bc33107220c6c18f81770c5213ec490812510021f941a4874127961f0c0eb8b7c863f115c18f88670d0a2274865886490cf228486588668d0b0c7c22b8685147206b4490835727960c6c3148fcd16fb2cc4593cf9307351a161ef831f88ae067c5188b1306b20c7a2b4c5690d0a1ac218fd3cb033e223c44584d3063e245c18d8b271f9a3e4c5884457833e1ae422b8341146235d40d58391033e464c48b44578d7e115c1ab93cb03622fd46bc82eb05464e9a22bc33110ca0c6c1c8862909f61acc47381251f6e115c333839b146d0e461c88b7d18b70cc4467439187222df60cf89a28ba310ac82e439b8d3e136c269850f22fa129c7da8fb10d62470c197804b0b6a15a4088839b0b810e4642085d106aa4f2c34f91111322055c18d8391135604ac3f4485b9a1e188e1b88ce28ba31744865869f22220d549e5899102ae0c6c359885b07224bb44f445d18d3e44441aa93cb1322055c18d884112b20e440a28f4f13550e46253862300461a7c35f84e309a6143c7c885d10722)) (q (ReplayFast.packedGroup 6 0x254a259c2631441032633d8263131a06c40a384530192165c25992850bba127c0e6870b275e2a1c20b84391076145c3e683e50fba1e141fa849f0a2e1f7c7e7870b06523acc0ae83bd263e257476d874913292a1e0e682630cf6051c22980c90b2e12cc942849f05c619645438e830c3e3892760c47f2835389662987cd13a52a1e17186590be6073433a8e42896717b42f981cd087e1c2c89a84b11f9641647a083ab26ee3b1c1ec40c988a626341718ec1096603224c3ce430cb112ce2f685f3039a16e489a84b10cb23f2c358829d06da19d454340c99d82114c2f69285131a06c4131867b039a3894064895f13ba1c2c4ea87490652265a064d07708a64a144c6867b0362051c13181cd019210944ae89d11db61d244c340c989d617b4942849f039a20ec28b87db0e1612cc24f85031392274422286990f960e7c064823c8967127c27585170fba169482e84b312f30cbc4bc4e25828e127c1ff80230f9a314c7418e251cf91f3628189c513ba1c2c20f87cc9d834a1433d814704c6127c28181cd082e10fc21c883b1d8227144ee870b0f9b0e8434c93af13aa145c22287cc9d83073424f867b04c6263420b843f087220ec94281b1028e140c8e987db1d823b6c1d0870b1dd6258c8a889ee9db71c2c4e44ec1a4fa01d44c3c329132920ee4e989c70e1613ac76d89de88a72634131867b093e41dc0e682e30dbe199c41d8417087e10e407b89870046319c71c86530b2e3ab435e86e309ce140428b87dd0b4a3d7493e84531fd60e1476089c69fd747ec4cb4f5d939241742dd89789d8349f403a91fb13293ab636f81cd1c4938e636f86750dbe15dc836483b8dbe41dc0e682e306ba195c32d906b0baa0a748978d01020e499c6338acd1076358e823854e9a0317540e691ed1c492636131867b20ee0b8c1bb8a5f131a0a6c32b498d8dbe0b8c4c68099211608f24c6c43f0dbe199c17181cd130e319c1878bed044a349c329829d0205261e4c389891ac61c2c4c64a5f85c60ddc83b85ed1e4a08f404e8109087e0cbc52f4263a0ee0b8c1b882631a023c94965864b013a0422680c26319d20da483b833906e207341718e2d087219240118d01065e13342d886af0b4e1aa47d486dd1153133c03182af01c222a47cb4d018d56098e1b4837120ee0b8c13186d70ca633ee1978cfa84c70b8c1b4907701420dc41978cfb0ca617b436d86d525964ab400981f31c6a098c7004cfb8baa0a746d5823d00163e2a674d07706720cbc0f1467ba0ee0b8c33d85ed19d20dc479392cb0026002c04e8103021210fc67d4ce9a0ee19ec2f685f3039a0b8c1ae8f252596002c00f809d19d204241b68a87208e2b341978cbc99d341dc33d92cb0016004c21f8ce919f70cbc0444ce98cf641dc965809f170e02747929285093e0734171810310c70db41ae870b065e0ca4566898310c532f60f291f896032e6c5664a5f847a3c941b680130016027404481029443073438548638bda17cc09e91d914be289c0a38863144640cc7e590830cce41645104a878a9e390c157858d0cb1260e0bb8145027a476452f89831fd632f439880ab1dd641245804983a28e260a52fc12519d233ec1268c44930705148ba91850e9a049471c8fcf0f022c0c543815f03fa4e2233dc67b14be05dc277849f20ee0b8c680833906e238b420b85170fba3cfc0c68ead0fca260a716c657053a36ac0844d0194be0b8c36f91fb1a02105c8594d01832a13bc24f85171a021f741a48f3f1f763ab47164c5198ce2b3233dca5f032a144c83b81cd05c6140433d86df0dc6411c958868f0d16175c721800b0132195c8ac841718ce340455f83511d8119ee83b8a5f028a13bc17183710cf61af42eb8f27013a0424081841700d23aca33dc37106721404050819509de127c0e682e30dba475433d8c511c86432c32b809f030a105c006851701761f744548f3f1d5a2afa52fca5f0a0242ec36e867b23aa0b8c83b8f5d06720284277849f039a390c32b84170a2e1f7479f90cb02ea063409287e5157d432e2808371088e4cda864c00b013e06b47009090a1770b8c83b8f5d06e20ce428084e30d7a175c3698b871e4e06b49a288a9141d3d762808bf90dbe1b8c5c3868f0d16175c005809903d2319c5074a5f94be1b7c19c813d06e23d748bb8a369ebb0dc483b8257052a3d7252fc2e314be422e2ea8ec58d56194a52fd077211607347628b8714bd422e1718667024e422c20b865720ee0a742778127028e4324034810714cf026411e4a5f85c6297c4358e250cb6194c97f843914a7181c529927f14cd42ce355865aa1532aec503897b230e23ea850c4f1096541de171833b0bee1b7c0e686ab0cea19fc548506d839a390a548ce430ca52a365488a95151e49fc546506b8cae161c32d50478a021aec33d86e09f03377c1208de49e7b0dfc7c0802290f7073c79e887aa06308fc096937519d249ac67d4e438c3e008c9374e2182ee051465eccbd031531e628292e6918b10944624811887220425f0ce43194e090c7104bd597aa07fc0fe8be097ab2f541048c78a01b2f6463982011925400e07e92270cb53b4e083829d0cad38761218ca898ff137c30b8fa898db31b463f8e1d0486328a70ece1d18ff09441228c7e99db006c7694ce799da339a731c13d268e398a7fac44727e133be17b82f919dd) (ReplayFast.packedGroup 6 0x15646ca85f30c52434470b80390af619643a48f810c2e3aec60887eb01b63c249168cca8e930a847dd8ed51c2a1a3e55a8351140115ee07b8d428a2f0324171800705520cbc2c891f70ab236542f985dd014618a42bd8517182e00b43478417088210fc21c864501ee43441bb83491c760ef430b86f395622ab447b8aab07ca13ac0a383fb0f561dfc19193890d2641cc55a468f85c6001c06482a9065e164428b8c17005a47dc2bd85591b2a17cc31486590c8e185c7c0867b8b1e07cc009c009002602ea323c3b5077e0ef48688e528c2f01442bf91968a2f001c17191f70af636542f9862901de03cc06d83770cb20a847c08d3f0ab2333428b875f076a0ee48688e3a8af70b8c0fd82070af63e022c8c2e31502164430b8e5b03f6081c6f4857b8af6307230bc2e3040a080c0fb8c370af637ea2c8c2e31ba636b410481ff180a363c2bdc0ef01e60ddc1508658892b202c91642a98192001c17182a922be16441ae8acd065e2a0469a8d81040a3572233c02f0c8d0aa619782a888070e0479e42a997da44e40f28049007e00243ab82e30192001c1ae8629055207cc2bd840308ce0b8c7224467892a090c70d8c1108ce385a24acbdb193a3284233c3bd0aae08242cf8f0f0581100e1ae830f19fa2b3499c837685530b8c0648bed22720794024803f0eae0d741548a81061e33f456691f11b010aa617180070b66325c71d8c171bca38fc0a0c3bd102d032600382e301920504933849508ce100c1b6810718da185c32182a88ccb16cc7224617842216aa2d9ce1d1c45119e17180c9028212541ae8acd0a0208945f688bd0eae0c3c2334495a4ce100c0864141800e0b8c0a0915f065e2a0424a800705c605048af835d0b222b322d5c58d00c11646194887b0e151606060872b0eed145e70c82411c79050617180070966050226dcd291a8609046a844b39c464bac722414185c60d741978a810282411c56684959f1a086c97e414185c6050406485ed0c860cbc6038a8108a644bc003854f0b1a47ac7c6445386fe0e042068022880708945d340c98c960502003c0c906e2001c83b82e306ba12cc5668403218e194c71c8c66880703241b8800702831aac36f40c9800e47ec00382e301921b7c1bb86ab22a903261719077065e078c00383691c5a03240a08653047a1aac35786a90b4e3f6c26688a8800f001c19282e306723c9483b8a5f06ba12cc56685f32596002c65e4007a0ee0b8c197800706e20da40a092ca800f41dc13185ed0be607347e582e3000e100c24a85a70a9e3ea46df8664800f41dc0e6870b06ba297c56681b1037a0cbc6c39285000e0b8c21f80f70c9647d426d8453127212845c044db827a136c4884453865e1c2c2c08863133a272c0368452892b001c19781cd0e16297c0de81b104c617b42f98fcb20b216046c382e30d62196424a8299053a145c07787ce8b032aec503897b11f62adc6918ab08a2f297c1b69077039a1c2c1ae8acd036206f409e832f1b0e4a1400382e323ea041c0348517145226744c189108a2f1c2c1ae8acd065e114c26dc9452062236a229c70b10c627a44eb93d11395100e3558675130d098e1bf8381004610e486641f181323c942eb86e2813f4b2451c4007a0ee001c1b880c90672027c171836919d20cbc0a092cb047a38b426686530a7e3f6c35786a9115105060058099013a3e2a064c2e30191027e83b800706e20b8c04f80c9853633ea04fc00705c61b5c762400785c6027c36f8ec5000e140404f80c9028210e436f86190baa008c0e68f4082831b7c83b82e306ba195c32d829d1a02041c084900318a103268fd809f800e140483b82e30be6297c965800b013e0cbc0f2409f9e4a0d74229400782821b8c79281410dc6297c83b85f30bba1b840648007039a0b8c1ae80a12596002c00f809f04c610fc21c864b01fa100c0f881e509b606b48648acd1736139428b890f12164ff44864517a3ea40c45dd8bc111f1136e3478453a3f22b320f8c1f1045a0c3c95d4263a0ee028437192cb013e297c009801b003e002c37081cd05c60d748e582632392100e2f68f4084c71b8c2f981e5011206747eb844b208e2c04272419d8c3216a432c4141a0ee073435d86bd0bae004c005801b003e02640a08fd7033a192c2d985ab0112472a0cec14114be41dc0e685d70d7617cc836801f1fae138c5c380130036055404c800b0d7a1ae426b84db0192001c1718659082e0db427792ad03e216440f284950a2e1f6c775819d2092249a0ced1f911c5050683b85d7003e1af40e682e30dbe3ab432986191e81032600388ce8153026469840078a06073424f867b04c626340d8814708a617cc2f692850192199c003885112be27741a886990e163f2c4ea9059088a1f344e984390281001e83b867b04c626340d884530192199c2f692850be6051c1ae84b3159a1d244d984eb0bda17cc24f81cd000e21647e590591db6109482e8978800f1a641a885ed0be6177428181cd088a001c20b8425015237e44248fcb028331fc37084d10c2e3f5c40082e5219a0e7c3cf8783064102a60118c531f964162003c44509d6140c28b81410fb61f7426384c902fa05fc7758f7b0f961e141fd819d0de60e7c1bd83f5015202f402a86070b02100c1c287d910a6001a3a4c4eb0cce073441b8fcb20b22574212905d065e))) (q (q (ReplayFast.packedGroup 6 0x165640485951f76226e1a48f828b2b46042ca87e89013460451c47e99f0628e22cad181065a1654096834b14721fa451e4769825a1fa2337d0571671197682b8b3a80ab2dec59c8b7b16362dec2108b2a80a7014c02a84098366065a058c4b10d61015602980550162248c84a892509ea125c28c92890fce1e3c97d8905065623d2058c0531242015624d81270cba2ce402a90951675015639c869f082a049c24d84f51f4e19bc39887331f9e178c44d889f1656058479f85a50f1606340c48ddb06ce131c0bc817b006a02c4317863b080a102438f80550e051ce62f0866f824e126c27a8fa70e663cfc7af8c9480a7014c48d907f146919763c98f6c80a7014c79d88e6870f13fc87286b90d06354c36e832b1e21014e39c8fbb0692461c02990ab087a051c8418a3280a7049c1ae844f037e338c09e86831b0a0bcc67190e51f761b0c22782a105360a941498d3d1a9a33146ae808f00a602fc394872710121da46ad8d8322a635f41c3866f0cba197c8f98d648dcf1b9c36648c78cce4a7239ccf3b11ce126c09388c7024e126c27a8a3b147a178480d86cd103a1ce47d3490d902a1b322b4c6250ad2137c87148f782ee13d424d8127031a1d047e790228197032c03347a99f8a2cda379c6f300da1c3e38787a891b710a42128b82915310a45da419f8662067a41bc41b083a2e420cfc9ab033e20dc43dc4ff27f1067e41b819f10c706d456d8ee0833f247c0cf85fb106d067e0cf8b3490b31a7c429d20d24e9067e41b81bd10a62164194813d19c604945138fc9106e06f48bc8d75066e33c40cf48599642180456e8d8290a705dc51b4851820203d4659460b8156182a424cf5f1e7e459a41bc9ab123e2cc47b687df1f9e0ca441b483b89a2137c3704837a7a62ba2408c60707491fd635a84bf89420e843048699097d067e581819f17091f5619486f8834f467c7a481a68f9b05245094087971e16fc04346978f0e1e343bf8faf202e1462335cfc514e519a6876878c8b870d3424f83610b863d9a1abc3570df1170e25d932e82fb05141a786b5204219a433587870f121e2c7b48f391dd63ecc7af8fcf08d61a5c0be817f26a64d840af90230b86013c01585328f573ff47ba46ef862e1bba3cfc28304f24c5c96243179dfa0c5a3c8c1bd1ed51d7e27b85e10e931ad4a1c8f70897f3fbc25f90ce8a3f182435a84f70bc20f949f187ab102a147a379c4a100da40ba377d1cf0dde4ad49a2438fa2020e3a138c43904e20b842dd912284e340ec13881b106691b4e02293a283a307443ea88d08d1f1094904467b985237141038e8a8ce732a4747824b1c45191e7a086de8af7042c01d810888fb10e432b42718c3e034421c84110fb213849be417199da475a02cc17127cd00e692e82a6800f0cc417180390676001c8ab85f70dbe09fc05c832f272500e601c833906e23f9c13880590af611f469a8d65273e3eac2c8cd8505f6338a2bdc339157d11f61b88d3505ea0aa656789012022261202cc32f007209c400382e300b21b5c36986d918c616441544059807209c419c800705c6016409e85011fb63ef409e8501268e318c36a859108f717cc8608fcb00964164797405984e2016400382e318ca00e202cc2e300b200e43f282710672001c8f6857b180e33b41b486470be617b436d86d51f962004358881108f611f202cc0390fca09c41b88339000e0b8c02c857b0b4e1aa48f68c071e8a191e6cd8cef1b25016663186db0daa192c2c8810d02121aa402c90590b4e0224007800d05d23d122c8c023080614340688bf088fb11f47588e4f1daa06122bdcced05d10aa635586750cfe194c603926e84e300e41b88339000e0b8c1ae862920ea1fd4138832f062a1e440f091d91bae42bc01f865305463e5c3f285910552311c323857b1bfe0be4679464797aa31f22c8cc430b22191c1228bd918e63244649900d0ce5191e65b82f919311646121824b1c6e0be472e42a98552381401a857b1c12381c6078ddd0aba0ef430b457b84a238ac6f1874918290aa66438c8517ae31c43398c8284e300e419c832f04e100e61548039008a145c89c832503c9145e95d91590dbd03265dc8325229100e617180390a2e0324154832f0b22191c32c857b0cf61f3a323c2e301ee34922c8c00705c600e428b8d9101920aa419785911b2a17cc2ee91f7014618a43478bfb0c8e105c220843f0872191407b80e121a20ddc6638da50692155c1de875f0de5191e171851700720324154832f0b221a3c5fd80071b2a17cc2ee91f701461964323879f037a47b4603861f24de411c93983dd15562ac45568de7155d1e7e1718d248d1f0b8c2bdc0ef1a49145e171800701920aa4197859123ee36542f980390a2e0d74314857b17fa08243a48d890d1e03dc694468f80ca0b8c32c82a111623eec76a8db707ba1a3a3a4c209101614722bdc2e323ee0d7431480ef01e6036c1bb865919920a846c491ef0929145e1da90d11b720ee41de8dbb01e62ff201cc00705c60324154832f0b2236542f991f70a2e090401c83b521a2385c1dc83bd1c3203cc608403981920aa419785910a2e0904171800723ee36543148039087e19642bd8f8100ca0a841bb80ef11620f722bdc2050ab23aec3f58f09245a332c06d8c11005a185a01cc0c905c6001c154832f0b2247dc28b82050482) (ReplayFast.packedGroup 6 0x57c1a4806900da054c21f8b1e87ef404449343f58f522e520b0c0a502c2061e59e8a130e69048e21481230a35058600e80a517122cdc253832d023e2ca44938f6d0fba2d045a18f3f0f0a3d7c214898282471f7479f87851ebe260a08fcb3d014b42547d087ff014a05bc34f918106b2105437f81231242248c8c0869f082a008c08f882f1f25048e2538b89024605847b6849f0fba3cfc3c28f5f07ea061c7b687df1f9e4f4c57743f59eda1f7c7e793d315d9061e463838a82c31a7c0b786ff16722cec3038023094e22747c98a070e661ed45758b2b224e0f9420e846882472c8c7b687df1f9e4f4c57240a5a3021a2405289211246047e5c4891b094e10a428d87dd1e7e1e147af88931249029634f841506b21a242538b89131a3db424f87db0fba1f7c0b087851f9e288451181472022057c08e8123023e228c4538b3f165a3ed423283e50836134c1c183f70dfe0fd405281870c0e177c2f3919120e211bc02783a30d6e14ca511ca21094e3db43ee87851ebe1a2479f849f07161f9c3c792fb06562a62510cb251eda1f9c3c792fb06562a3a4c6cb2316722cec34484a71712281c3c4832b1319281e79f87851ebe224c500c41d1655263697d8a9493074a7433388938bc2224c366489b881e008a1c5c4290bc20e2c449cfdf20360e0c77347ff803a1ffc5988a13123e404466c8ae88fff00743ff9181123e3db43f38b330f1e4bec1958a928fff007459847e98d7a40ac34084a7088e470c9a381111f523f2c2c586b08e6b249c808812515e10a9e0e581cd054d197630493fa8b131ad49764473804646ba1f3c11d1e61014e96a889a803b19742398c4f0e6a162400e80530fd205dc1a78f890fd20f9c57547e9a6d61fa239ac32d08e51626239865d189e014c00e858926d64eb459e4589803a014c51f4473803a1974029898308e616246978893124116263ff8589124911ce029865d003a260c1ae8d3708e634bc0df87349307249c83f8a3e8fff3f144784473803a11ca39ccfc514ed1cd61ae8eb488e73f144c6401d8cba281c00e847289bb390c1c0912b00450076196814d03563e1419984b50a220d7406782d50806068480f84d509ba138c138801d067e1cd45f68bf90dc217cc96586750d4e457c3ff8c071c860aaa00ec14d096a17dc36e867f0cea1aac00e938688e7281c5008053144211cc39c898316851ce624b93030fb63dec7bb873888e72cec59e847315d528861968a068b47168c8ca8000940f19745608a0693f73f1449249d58d6a4dc24bcc12d16fa0622449ceb70fba3cfc3ed8f7b123627547ba890509924a0c98489008ed3120c24886b08e731da4578466f8d32444a32ec65d0cde1ce40298979206e0cb44498a7d07ce2c224bcc73900a62d041a68979124519be39c80530cde0cb45a0889393aa2bb2337c7390cde248a39cc65d112621f439c489b870a39ea39cc8931442014c511889b1d6e1f6c7758739264a27ea44dc89b0e9d288e57589d516792886196889293f728cc75b87e70f1e1f743c287db1ef6125c27a844f0d320d344ea8f7525f64f7484e86f113f61314512862f0c6a418c51083f5144528ce4ea8a28912719740298a07146642ac7b18a1101ee040407e80eb06ba0d6c9b58e51185e32bc66982b7009e022c44987110e4a3cec05f4a338cba281c0298a1126d625e2503c0531466248450389269467014c0a38979226e0d3459e4a219d1a288a500c1af140126761448e2293072754577465d80a619744c18a1303720d741ad936b1ace0cb41a049838cba26744c18a131676445451e4983933a19745099055130628e2509c1ab14030cb4980499d80a62d0c029865d167a1da41968af08e733afc51f465d8e723f14492865d0e723f1459f834d0d3241fc4ce898d0e624a3c7bd909d165d1ce60298b4300a62d04029892700a61ce4594465d94023f1432e8924940f0d347c14a0180a62cf482b892693d31a64283904902923ba24eac12d27a9267624d93a4931b0d344bc88f0930f113c7ab88e493070d347f44979824e126ca044945829a06ac7c281a109aa060437086dd1ff209b40814943874210647ec469199ba35a42288d728b2b41cc2f88ff280a7014c2ca854d865a20ca00ec54d089e14f434881cd0392003c00e835d128a1534227853d0d2204fc0e681c906ba196c4a181ab1d0205ca4a2c5f70dae02ec8af8734928707340e48735180e318a49dc67b150124e601184b50d3e143c2dc86ab1e864074225814b05d10ece13d86d304fd052e00a814b0765244613d92db04fd1656029859511f712b434f90ef206916562ca8053106705bc821459580a616541ae8195037e1a7c41986671ffe0cac185830f0d5634a46b6911b06923e0c47d82d5262920ce34f8f8f19ae1acc26f869f22360d248c38f830c3a05dc28484f5088a20cca018ebf08fe1d2c87487ad12860f9449d459580a61a7c88d83491f421fa2029c0530b2a21f40298595065a06e498043d58d3e12d448884ff21563d8c37b850f0c423e446a986dd08960ccc0b283d51e21244690684ff0cfe1b72487c62500463e42404cfbf21c516562ca880900a6460424b84f50a321f6c775889f9d7e28ea404cb390b2b014c27a85951012125c28c87e70f1e0cb47d186f890133ee4404459580a616549928595056e0cb419983e71511)) (q (ReplayFast.packedGroup 6 0xd9e844835f829a06ac7c286ca862f14ec2a584dc814b0d3435a880680d70f7c37d40218d022a14860401d803a0294010806b17a634bc18b8f3b0cd50c5e256903509a6410c5e98b3680d7008423b808700d5044e0dc92ee810f13f49de406b9e76008423b84fd088e142c052835d00d63d8c8558681205643049df80870736012c0bd8335086e04040898f2f073242f429a85d306b64dac51d81239c9a4ec474c406b804211dc27e80a502460c5c53d88ef145621b44378ed9277e295c21b8a6314d614141d0806a862f048c23b802127b613f40528ed9277e32fc1af83170d3e05bc22b86f71f262eaa18bc8f3062e29fa1afcfc511e24f5c5164317945e10f452d85e709421784201412388ee0084043c6891e4204e494084fd095a3dac76c93bf01ee03f40809081062e3cbc19583090506048a010c0a50042021c1af836709de0f9c815811d07ea04dc0bd846908f24f544384479826e430434083330ec20df42538e350a023f6c815835d08f605a480084cd09be138c635835b26d611ba234c17b205604749ea8a2e87eb0d740df835d208a3ad21b3d02b023a0d9c09b817b14720d2c23483f488df35dc69582f71ac10fd6815811d1e6213e45c54367a1820df425386811c6a14047ed902b06ba06fc51c836702f64d1c8e2834b0e1611ec19a90011cc61acc2bc835b067e35dc6958d6105b20bdc1fa8811160d0d9e1ae81bf20564114964835b0612359a1afc021010e029400e8b311e762c84277835f14ea1a647b3834d06c213243c387890f1a3dec79f8faf0de24c2428d8607142e105c16e85f70cad0d7e434886b21ca4e5c6408a5282ab13e45904087814a008400e808702aa0d7c1b3846e87cf0f9c815446f82f640ac08e93d5147d0d7e0bd902b023a3cec1af446982ee3cc425d935886bf4f5453c417ba1820df481586810a02129c223850f0d3e439435c938108ae1ac42e486a51f5620042a793470666058c76e8f1082ab05542378f3b14ea0d340bd41559f760d240aa8f3b02f72c842778a71085219a41b04155810e3eec1a48155172229bc0bb8f99056e0ccc55d408786be021c0bd8367a0560474915417ba056047409b901111cd021e1b3835f09de2c84043846902f62cca234ca7114ea2814214834d0cd240a2043c35f06ce2c842778a3706964094234817b17262ed420b8837010e236a0bdc4ef02f62c82234c9491152251a1b3c6b907160cb47dd834906be13bc590832b06ce05dc27790250ffa251c81488f886cf29c450288eb085240a47bf906886bf0d7c5988f3b026e40ac08e8a7906ce23b21afc6b906be0e2e81583091fd90d7e5c88a6f1d7e3bac3c3832d1f760d241af82b7065642a20aacf3b144e23ac8c98a6e8247319c49d40219e7602941c58477024611e4010846909de0ccc51f92a10d2e282c1b085330f1a07ac7d7851905aa12740aa8a588d2f13bc35a90988a671a5c1b04479804211e225bc1451e7111e679d846908f23f1425b447991e6464c517438b865a11dc052812307163cec01084790a6512de2e188f088f3008423c8eb91f8a23ca23cc02126d50e2e05284770246008479d846880430d74010883282ab020c95b402199ae1a7c28784a7088e1a2419586b117ca38d419685b1037e0e2c00b800f004202240aa90a719810e2e7df8f8e8247029423b838b08f23cec25b812314fa3f1453d412389de048c53f8699069a0d843c3878d1ef63ebc84e86f10a3631045368607082e4ae452c4123894e048c2f346b786b64dac73a412389de048a2f3cfc514c912de51d84ef066632b497d878d1f5e146c6208429096e104c52844b794ba12dc50145dfa0aa2c1a299c8f10b8629fa234c73914f10e2e29980a508ee177c1c58469124605144068aec88d311dc29980a50bbe0e2c9aa84688717177c1c588f1232628b21c5ca3b094e13bc473838b0cce3edc50e438b893e3db43ee8f3f0f0a3d7c1c58a348bbf3cec51c4533865a029423c84770a664d54491846988d2246a299ca3d11ce1a24253849f1eda1f6c3ee8eeb1e7e1e147af8a350716227a25bc4230cd24bea23ccf3b014a28e223bc01d014a3cec51b446f9e7629ba234c4ef02f710a46c54179869a1eaa053c175034101ae2508ed9082e049427e93691f4e12dc0bd81790e661cdc349869b0d2a3cfc3d3845703122eac0538667223e179c2ef83f30a6601ac1e14403824a13ec9b48fa707ef132437343f5a1820df481586810a023f6c23d847887271a8c48742b3826204d47a4416187261192052c01d014a05840d98a111ed63f1459a4161814a007415983f502c240ac08e93d482c30fdc0b089fa87ef0cb44fd43f5803a02942e183f482eb13540ba8ffa87eb0acc1fa902b023a0d9e1a6836687eb3f1459d4367a64e3da41b0847708d64062159c2b3069a1a6448f84b5029a06ac6a08f8503024cf444b8899023a1b2a159c34d1d722cc208fc1ab1a810296052811f03663daa08fc0a5003a102459b40a5803a029408f8b3d166e40ac08e82b3035613bc6a0874f02ea0d240c68f3f0f120d82159d02b023a0fda0c3c42520b9047e052811f030d05860d59300823f029400e816107ea047c19686890656249c2539011023a3ed426a82b3279e0d2475c42b39eda1f9c3c7814306ce2a6c1598f6d0fbe3f3c24f80cf080622bc54d8ad51d72) (ReplayFast.packedGroup 6 0x44e0aa8748814f00740bb843107ee029c22c811316e9116627d8748886300746278bd3120e24d43a2892e855b178c3a441a7a0aa2bf2043c075007a1eac43e8087003a0ab450f8a4d148e13ec35a91290cda069c096846b0932205440e8a411ef61ecc37584590706313c5258609148a020c21842ad847e0d1c256801d189e351c947860107ee11e405582ad194511e600e8b5915e62c845ab8b530d6a1ffc0d343f787ee178c2f28b5887ef2dd42f48b56858f2d341c28b56855b301c676817106bd064e6e08ca5048e387a0c8cc6722be4c5c77a4075807a01d459e81930662064c48a819112a208e63d383711ec506460c982ad122a05dc27d8239033e322433681910e8e207c9528940855b02ac4a042398f22064e00e893710fa064c00e8aff02ee2de427d808716da04b433681910e8e207c9528b5a832700740558b5a80eb007403a891506622bfa03ac03d003a01d44a5833116e501d64038075033e04b41988192836b456c6e24193895a23cc0c993f312a1064e27d88f327ea105c4a080ab0bd211e42c9819280eb3dac94581b511e500f601e8075055a0b1c11c817715863f244aa42c7803a2b1c56f8ac5058e2552156c03d055a0fdc3f4819520aa20344368d74901b0cec57747e9807a01d411c83f795e20ab403a81570fd20fdc5cb803d00ea0ab43f492c927bd1fa6163815716860fde19d87a6858f0fdc40642ad807a01d4403801d20aa217408e8125024e2bf48158af68473049442e40758fd201d41634039847200e415645df8bbe2c123f4c075007a00743f48af916ce04b443747e98fd240ac08e801d10df2dcc42ec17710d642d439e901a8fd300745b8905516e50c8617c832080eb00f403a84ff27f21fa23d3c7a710ba40aa435c35126b11fa6403866f90fa42ac00e8d2f126619bc21b8609125901d601e80750fd20cc482a892490d3415448947e9807a01d4198892680eb01d400e87b795fa415457f4075803a1edc03a411396b206e408993050fd101d600e8b79126e0ccc5548c4f16ee06e48bc8d2116b63dac5a88b6516da166433680748f6f1edc053905516ea06e48bc8d2116b21fa65a793bb16c51ede0bb801d1f92313c49a47458cda1d1481340a7803a415449a403d814e00f43db886b10d228a4561833b0a22221c0ab882f0a02430434085750fd21b82434c0a7007a1edc4358869159d21ae3618955067621ac41784a327e628bc25193f31ed60cec436482f82ae20ba436ce0b06da39d2435c6c312aa21a619d8157024a1e9c687885da1821a047d5804b0aea44648a54837803a2b823dbc03d0f6e06ba400d36f161d1ede508880085fb1a0409e403d814e0bf43db8aeb014e0bf43db8b3b014e0bf43db8a39159e2cf416d86b525da067c1a981b1233e055c41b813b008600f484b48378362129c5c384d507360df493c481186ea35d23dbc1570f6e20440de8791130e067a417c19f027a4862408c7b7147a1edc51f86b525da20363c8819e8f6f055c0da8f6b1eae067a373cf7b18050bf605382fd035d12fe21084be85fb007417e8a1f149a293c35a92ed148e290c5e98a4b0a3e291421b8ed885fb007417e8afd15fe13ec35a928f15822bd45798afb083a18242f093e312190bf600e8157024a1b9c09e82fd16d64a3c5608b6316b22dd420e87c5169e10f41a08d0885fb0bf435a92ed0efb007458846e785fa1b9c00e81470d324a3c0d98ac1260a2d8c5ac8b75169e12843db46e785fa13f456087fd275200743738b45251e2d1c28fc41d0a3d1b9e94784a10d6a13ec00e877d16a6449c2f086e68efb128435a86090742433c261936885fb00745bc82fd16da0fde24d928885fb00745bc801d024a051c5608b7709fa13ec9d48b5b16a21784250815d07ee401a053c0a705fa248419880a7035e0bf617e91e3206e200217ec4ad0f564fcc47341bb86a606d41bb40a7814e2b3c0538ad3003a2b1c17e928b277206ec26a8ad72842283450d89d5142d0bf600e8ac71206238c47f81b51ed62b5c4ea819e814f029c0d782c7866224820d7c01d1625029e05382c70662239c0da8f6b033e04f41978927124a2414336812d201e347c67f881b0d561df468c82fd040a23d20d1c35322e603648e340a78f5620040d78807095e029c406834903461354770480d803a2b8400e909b104a2c447af81a78cda403a053c80d035e053427e80a725460d249bd8875034d203600e888a895f007458b40a789f606bc0a684af003a426c447888b104a3cfc7af900f0cce3c8415980a6900f007458c4801803a28c23ffcf5118051ff600e8b148f57007448b47a9a44e30a23d3c85d033d1e260fb8dc48e7305440c093ce8e6f3cbc14140d78d6a035a39ac3f31d1d055627a81548df70e0c2a546cb894613f47d88bab1dfa15ac11646a58356230a183c30703c119c61a88d568c1b160c3064037806e19c2229c45323750c5e18b903c8d2f0dbc593466b805e3662334c631249512262448e108c2b08049cc431786fe0c5a307c02d1141179e1f988ac8ba71a74400454b89ea376a299c02f1b4d14662ac8d8c89bb067c4dd44c9808e420223dd0e50c1e18549cb80231e8111e627b929e860f0c1c796447783ea37da234d16f0dbd100e185900a87eb100464643e7a0ea50ba1efc35900d50e6e06782a727ed0c26184830b1e41))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a442e7828904b23ca466886291d1619ec2ac857d273a46542cf488599521d146e28029015a1c7c38d85d90e2a3bdc3078e8b114e334414788851be1229e32682591c463714654939d1e4607e42028e9081db30a401483b51b8a094c0768e4504060c0c3ac88a38e42214e38b80ad000a01ca076cdc504a630a401488531d0a0f3c07648539b8a094c2af8c2900522f145e483f110a602d4748871f0bb230040fa867b03f2161c6f884890d523b72450cca91d0a228411f866524ce47f47458659107a0a740458cd091430fbc01a8893016a14b42ab871b1d163bdc6e191891c45227e2b9826b1815227628c88998eb21c8478a889781ce3342449c03507de441c05a488784121fbc38a923900e6491c748805111033c0c66845a9876a21ec7478573039200d41c18e8507ba0fbc05a871f0e361e5c77b83790a5a158474991891c46173c8fe825f0c0616a42de88810cfa361a43dc03504a20fcc2f38ef1016921d66548e45006a37148fc8203038249943ac8005248121c6135874507060ed474283dd0f3a19349f4856125821a0c749486f853a3a42076ce8b0c1e1d643908f1501da33423cec3ef24491c8e6e28c29006a0fcc2f38253117e1e740fc87231be23c541478cd090d300d43ec88690e3e1c6c3cb8ef710de3a2c2ab83b906f121be3218dc31d22388c046923a904b37140e08519104921b6046803510d220f438d8e8b1dee1fc491d8e9090d31f6405a485d81fa35d23f8c587044e4132386ce85005204fc28982510aba0fcc05a871f0e361c8c3cb87250e1a317c2f58e8b1d22192422183ff08163344027808b0181185e104921f1c4600a41de85572472185c3f88df10e2e4e7414b8cd0907b0ee441e4853816a3bcc926483d87de155c912482f847e183a3a2c08d01161d12412c1f71d16086c6f8481fa3fe39ea3ffce851d1e196c1f687fe901b15c48684807877e0eec74587ff842639ea06eccd101ba35d23f4c0fb1ae91f661f883ef1d1e3d5473d47ad81de35d23d4c3f10c7627623d3c0f71ae91d260808d748e8f028c747828307e61a5a3a2c99d19a11cd6668828f1be11ade354806284630a74668422f9e123bdc8a1822f04623344002852f0b8e07b47818e908d2f3bf473d466f99a208cc6f846238a3a30a22f4c0ef23f1101e24c840682fb05f479990092041164e9288c28827f04fc4d681b31ae9145e9a589c288ff268c1a689b288d74ecc74544599cf61cd4654413f827e116423589ac88f34abc069861f0fb2134423f903488d723ec35b851708f1116609f85fb13590d1e0ff81f703fa3a2c3d48dc4827f0d1c09f845903de164c23586b68bbf257c4ae838512c511ae27f86b927161b8c2b78f6321563eec872867501ee11ac820459389fe4efc4ad851727160e1c3408993027a0744687451786b64d0473a4479949e0d6c91f8e7488d7243c14983fc88b30d1c43d89ac886327741c289d0880b0a446f8413f886204fc202895887ab4cb44d1413f868e2f2435c89ad271613fc5f8832d07aa1a049cf883d039204fc9da4431868e478c4d6440593464cb41ad8e74868f0d1c4d689a7135e26c42f08e8f0d3e12b442943e789ee4d821d7ca430bc229321a3c3471362269c27b89b326c2205485a8958868f26bc4d885e1134d0c7e18f898f13b217a44fa431f863e25542f289da863f178c88242418c72154ca0f41f199b633541278ce0836b339c672824119ed06b692c8a4280870f94304841d0085014e20e93e28087141c3d687b5104a4f84202403d803a00f411f805302ae04540538043036a04f411c8af91f7a06b20dac043014e04540298d0f024e40ac00e882f15ed010e053811500a6055c01e823f024a343c09e8501036a06b4021851703e212cc189c0f51ae906b611f8ca9035a4b3c16891f8836b00f408a805302ae0494687813d014e08e411f801d063e3ef411f8ca9035a4b3c16791f8835b08fc74786df04a606d209dcd5118aa093469440a7835a0c4c0298115105e1e4416880a7036204ec1bb4313835a04540298157007a007457c8239027a486457b41ad822a014c0ab803d047e0494687831305a20ebc0d6823f259e012494d9430862700f40298157022a04946878313047e00745b8834716de178c3008e8e868f00740928d0f063e055c11f82e10b763a2c1a383af9f7a47e21a3d075044645949d98b4a863f08fc55281d3117a3712189c13d047308fc1f384a309fa3b647b5844101ee040403a4191865e3c6209dc01d06a62be208ac03d047e045411c87e5067d04560298157022a04f40c881250c45045601e8053032204940ab844704721404253902b0d02470c1978111063e0da41b883af02762ea408a92d9274d08e601e823f0689069e0fe8d8e8277338c34b8313027634d4021824d18c1064601e8113847e0cfa053c5df145101d611f819080a7014c198807480a7014c490408782ee3b3c9844075835e014e03a803d010e029c27f91e302261f943c8890b033e4efc02989088227478c11c40a782260cc4434823f0f2217ec0cf813d0c02029c0968d1a8227044c8f184ad1ec64fcc1b887a711c9044e198823f0bf618040de8d83014f029c4a685e91279029e2f185e5127d021e03a803d010e19bc0bb823f003a10c430083f7014e069c11f8347003a044c5b58b59025a02ac68581711945) (ReplayFast.packedGroup 6 0x3a1406e813f0c9a3eb47488edf0802274c21489e283ab037404e80ed1d0a30a409f8807138a10a44e6864d05c219ec4b940ed8e920272056c02d22d2183a04ecc2901ba04fc72280ed03aa32a40568e85038a027474583dd041218f41be90df094a3d841f083ab04d212241e885cf0b6509a60e283b5047e228c134409d83aa02b406e8e45020e158c2b585b3013a4b2a2b5c0ad1d0a391406e85631f5a3a4431a8c2901da075465481c50b52263c88b8e7a8ac730a407681d5195202b474281c51c8a00a406e8573039208fc12f840b0b52388c38d8e7b011a3bdc1be90df24763a443218587241e411c75e41c59dfa39ec1f783bb138902b66148e4503aa32a401480ed01ba158c1da80ad1d16082421f91fd0cca19aa056cca901ba391432591fd1c46199404680ad0e363bdc0e24563985239140ea8ca90052037407685731dfa39ec12a8e8b2766155c443871f08161fe474886330c2d102e11f825f015a023471142559952037409f85130c9647f42218e230cca0234056871b1dee48ec7488f11081607d4108866e83ab03b47228c2901ba430c13a804522922ee471191ed012a33440ea87a71d0a09541ee88b121be0eac24485c90b9619647f692c2891315cc0e48d630c050f464c4841b131509567d682111d2237c431a85c7080215aa0eac0ed01ba09d402280bb013630a409f87a71d0a201c4e2842918a64abc4e640ed9c8a30a46e2820301da0ed40ea8ca923f2228c3ac8519243a0f4474541d5985203b40ea83b51b8a39142448e8b07ba011c12a823f20f612ca12ac203005a0954307448983aa3a147228dc50406037409f8567091208fc2598c0719da004c8f680990b9e00942ff804722ca37e4260c975083625da244c3b51b8a080c016825524420f462b186ab1d2509563ac871707a107561da8e451b8a080c01680dd03aa32a48fc88751cf60f3c74585590a32221c3ac871f10a507567228dc5040600b40708cd1248e1c4438987191e121d543e981d51d161564307901324721cd425941d59c8a371410184c90c2a39ec11f81c081db30a47228dc5040603b474281d5195247e412a8e8b077e1464451875884ab47e46548e451b8a080c09f8255138a228c21482698eee0af212ac203027e109421589750b7627620eac0ed1d0a30a409f8807138a10a462989cd224603b47428c29100e04fc4e28429139a39146e282030b7625ca076cc291c8a371401680dd027e144c0768ca923f2075474582690a31075609f851301ba03b48fc8ca9185239146e28203005a159c134921d038207542b18e7b05e63a4c97c8f2f1fba19dc00684c081db30a440680e119a203b43cd8e8a81db013c4068e7b1c8a3714101864b0c2a110c11f826507fe07047118753011e497a06ec4890fd23a3c06e8ca90e1a3a141f884890e4603b412a8e8b07ba18dc4ec82e105ba1d5a12acc290e4603b41da870d1d0a03746548e8f00520fc424482210f5239ec3ab823f04aa02d4711871b011a3e923d4c55d0e8a1e723b2c0e91ae91c8e74780dd19521c3474283f1091204fc16a89c508562762386c749091103b624480dd19523a3c1da80ed0e4639ea244c0dd19523a3c09f8e4504a2122474283f10f52195c32d870d23fe39ec2ae8893083e187c4e9470d81ba32a47478e4504a2122474283f113120a0c3d4865b0ada195c614810700520a8c05a8df10e3e07f43cb89750a66076c2de83991cf51226244885d1851167e32487f08913105c06e8ca91d1e391412884890b3e0ed443d8e7b079e3a2c104866b842622a4668459f81ba32a4747870d0d2d122665480291d1e39141288dc504064f94134c7590e423c54668821381d635d206ece8f01ba03e406f80f11d0a33446148213218609a468e8e231d16154c31b83bf0eca37c410587571cf60f741f689c4842730a46e28213047e09247118099051602ec74880470cd639ea06ec7ad1c8a3a3c61484892186388c3d38e850c76167c74582090d7e03722cfce8f1c8a30a424490c31c4601143d3856d0b3e07d40fe93a31be20c3c18092d31d26399468788db19a23fdc6ad48db8546236a2cfce8f1c8a30a424490c31c4650c43d38e850c761afc66888db054637c4028859f057a0ed43ba87710e2a3bdc0398003249d236e7478e451d0a18ec09f865713b2106c06989e2891330a47228e8f1b8a00b4101824f06061d6438b87a709120ed41e848c38546334245fd23b00063002457c5c90cb11e8e6148e7b27661e8a3fcc64520811e8e0178557248e465491c479b9b8a1564614804f1c8a080c0168e7b2766491c93287110e3212cc78487d3202648e439acdf105323a4230acdc51c8a159c32584c90bfe410473d85cf1d22159471184b324aa488a306c3ed117d167e77e88071cf600bc90985328ad74c84998860c89133a1440383d1a48e0372109cdc518522f2420b879b1cf6011c2b581f50cf607e410983d1079237c43d1858d09121aa4789456b8abe30a401683030eb21d6c38b87d30e6a15ac74583bf0c6e18542cf8df10afa22b239acc2921a20ed4039804f00a21cd23cdcdc50abe30a41dd83ed0a6622fc3cd81f90ff237c492688ad85223a423f7c2bd0eea1dc43f78ef7046a14b4297859e914700a445148a980523c5497a9246910b32a46148571076a2214453cdc5185208fc123855b1c46)) (q (ReplayFast.packedGroup 6 0xc400e8e8f000208bc7229431000a0a8c66892491ab50016113822f00620074a188ac704fe01147228e231d1e2f0c5e380011d224e4c36f8e9304d62dbc5ba84ef0d8a0afc5ab87750ee21c5477b923b1ab6000c00280930122334426580e101b61f6c7428c291eda1094038426b97922f14134865284630714745422f9d1e388c018801d062632a41259312844f00c400e8e231d1e37141248ac704f63a3c1248031003a4c4a014c23f04790006014832f000100a6018801d1be23a3c00081f500523a2c1138e450c7208bc6548251158e0a0c13f8223242e3344018801d185209ac437422f80523a2c74782271c8a18e4018801d1be200040fa822f01b61254668422f80523a2c74782271c8a18e42a98df1000207d4a138c28844f0b3c000421b81f23a12014c031003a3a3c00081f50b7e08bc72282310c5e3a4410d8ca904a22b1c141827f044e0a746148cd100520ae43b9871d0e8e4e3a10dce8f045e3914118863b1d0a00040fa82c32186086c1a3ce45006200747478e23286217142924231845e08c400042c3899239ec7228031003a3a3c00081f51b8a093c3fd81c084633a3c72281f5046208946e2423180620074127855f05761dd42ec92210382207c614422f84520002097c80b2641017e1198f0a806f127446240018cd637c40008e8b006e017c7228e8f0c72485c0978cd080bf19ac6f880011d1600dc7228e8f00be50c412890c31951017e72281ff1d1e18e4018801d1b8a093c540828305761dd406d87052026334201bce45185207fc02882411d1d00063358df1046239147478031003a00dc0008c2900be489c1178329154d08be31d862f1d0a037474840ad857608bc3b8405f800230a47478e450d6e08c401b8a811b8a0a0c02f80f31d09017e35b863b157a017c1da83d30c1a39ea02fc63b1566036c21280ad19a1000611880311c8a00dc74786b7003a0d1c0008e8500be3a442b183b5079e39ec1618ca90cde48442f342c380023a1400e86b7006e2a0412e8e230b8a149410dc0e119a1000602880370d6e007431d8abd04d60b0c74887750ac61c5410d83b500e600040158d9f1ed90d1e7478e450d6e00c401b801d1b8a1fec181405f8c5e09aa01bc1f703fa0d1c6e28c2905e615b469392d306023a4c6878e650cbe017c1da83d3006e39ea118ce451d1e18a41188e8b0cb6194c2bf855303fe458c2ce8cd10fd63c2477b8623053a03cc7118c4d195108c67228e8f006200742dc86b700be2a0434b8c290e1a19247428711195209fc1f880ad04611c467428e451d1e036c66887ff01591a5e2dc805f0d6e18a41358e910c923a1416187750bb21e5c18185330d2e371202fcbc9178a07dc0fe83471b8a30a4196803f0d5e1aa4044805b80b6017a386ce8f1c8a1adc3148031003a195c74893cd112d1ade11f8251049e32a45d38dc48cf700fc95a466f80a24e6a335ce8f1be20c4c654866b005235d408080e91d0a33441f8808b0b423a441458e230496501a335c7e9185119a634f942521c5185e0e889068c2b007446e45a9954e00744be459f96de00744f8456ba1ca0a4c7dd45638ada1fda244c4891cf20efc611448987720eec61343e187c23a1a1e8c3d11cfd102e25a833487af15fc2ac859d234e487218dc3d706350fd66678c3f04a633221f0cdbd0492386a1ebc3d703f608045fe43d79b7a309c0fc8dee87a338641248dba86fb03dc269852085c30d543ea40ed839203b216bc351147502d62888ed0816702cc00180b484d73c1c99042698b1a1abc35b42558006030210dc3b50e2a4e6a0e2c21b185104fe02780c0825f038c6ba410f853a388a076c5771c8503761eb859e815b18ec78282bd0e0e485204ec1fd03d900d615086ce806300c43f4809c8063027406e80ad0ae600fc0e28031010a0792018c0ad027e03b404e80dd038a0ed44508e7b21be113c6548e45006a3a2c742863d007e15cc11f825f1c4602343f781f526ca0bcc96983011a1e3994018810f08161cbc09741c5827e32a40768e85006a3a2c056809d1dfa1f6473d83b9138904fe0768035015a027406e8bb9010a04fa076c85d013900d6056809d01ba370c93391ff1c4608fc13a8e7b195200d474288a1076a21a4436403581ba02b404e926704ea32a48ff8e7b006a0f5c12a40ad9c8a027406e8dc5015a3a140768ca923f200cc0e28e7b23fe3d5474583b50c7a146410291a90eb21d6c74887210fa63c5475d8880838b3714019809d07de02d438f85d9104904fe7228e851d1618f404e80dd027e3d5473d83b9138a27348918c5281db1eb404e40ad9b8a391404e80f3195247e401980ad07ae227474540ad9b8a027406e80f3195200cc8fc8e451eaa39ec44c8824813b0374614809d015a09ac0ea8ca901da3a140e283b510e239ec3ab822104163a2c40b8df083ab15cc135855b1d22430c5dc8d1d01f2388c06f81f504163a2c74285c719a237c431883f4815b027461480dd1b8a03b474281d519521d140568e8b04d20ed44428e7b0aca1e72056cc2901da3a140ea8ca9013a03743a28dc5077e20f40568e7b0ae2229a134c64d0ace3f9412c8df11c46203c7488fad05ae3c420eac0ed1d0a30a46e2802d013a037413780df19a2013c0ea83b504d23a2c33d83dd00e6011c2b887110176156c3e880991d2219a4711426999a2) (ReplayFast.packedGroup 6 0x1dc415f822f0b6506de0308019025e06dc668828f054616ac0758658836f018400c86291c8a30a4018801d000211a474882c305821dd43b885d90e2a1c941e98e8b0f46154c6e2802d0c1e491c0db83908aa7097c3ab43d3809e00042b3864b1d0a10041e980c1076a0eec0458e7b21a232a2234c04f0c5200c400e80010c8a190c7428e8b077e0f4c38b8777058101860978061003218a4614855d0b023a2a030c1f5003218a4722812f185200c400e800119a2086474580611d221e8c16087750bb21c541068dc5005a14649238ca9036f0ed44064061843211a200cce45025e30a401880191d1608241978061017a0a8c1478e910c662af40d881b7141223f4244c145093e428a030c32f1c8a30a400c8e8b041204bc018801d000233440308e910c661e8c16085710eea176416183138ac60002161ce450002388c189921f177232a2030ce45009e0824018801d0b1e0a641508e23011e01847228031003a00045dc82c309120ffc2a945819c8a0824018801d052e15f61608775041a17646e284b30c1d158e2e791fd0bfe20bc6e2455f8116154e2c082b883b33914018801d0002388c04780c10e4a1dc415c85b303b212ca234ce451d160824018801d05320834030c4b31b8a1fec3074019825e2f245e2801903ea09a200cc12f0b1a30a400c84690aa601842aec219025d154e7228e911d0a18d400085670b1a3344200821915723b7c2e044698b1a11a4668821900c111a600c8e910002159c2c68e450062007410c85c1005e1c5c3bb82b9047e12245dc85ff0b9e0c4e7228031003a388c259922e8033000410c8018825f0c4c16983130c5237c46148031003a39140fe8469025e3a42234cdf118520c4c72285531d1615fc0fe862900a200c400e8001092a334423481ec8aa707f4018801d0002190c3258e91053e3a1228ec0f919521d14614820100a214743e48763076a1cac264c0c108930ffc221431390220cbc6f88c290062007472281fd062611247488583053e3a1472281fd00a200c400e81ed01c21226000866523fa47e2224cdf1065e0c4c6148e4500021124745857f08d207f40288031003a07b678681ec88d30a7425980c90b65112672281fd00a200c400e80010ace3c441da837f1ea60f4e000939b00e632a40168bb91b890c4e6148e4503fa00c400e800119a20f4c745856706263a44990829f0ec63c2474287170ee200bc15c83fd8b820fc611f886487a7391461481fd0062007400090130ec63c2438b877105720e445dc83cf9e4a12ca1c8c23f185232a48fc939d0eae4eca189c0010b9233447228c290ace3c442c3838d06260c0e11884b10b920ea42079041241e0f6c41d83030d0249cc1fe438d83fa00c400e8001005e1c5c3bb82b9070308fc7d6437f80020d1e11f904086270b84313429f8c6a04ba017c3b5079e491c0178e7a80bf00c400e8e230b66017a147c29f06ed02fe244828e8033496c00c858d0ace170425881cb0b92112491980be86073d0441d42df9996091c664421b8436109420d8b46806b163c0e5862500690aee2b991490576153a084c1bf021102c634f80b0858717240e485730d9d045e08b82e883b307648a442bb8cfa11a2147ce7d184a0ef473b426b9c36091c6de4249807e079a11ac4a70cee1ac20a8c1511f8d08c61bf83811135003600682e8845f097c2b385bb20f1089e6228c9d08a2329a10dcb4b08322d7a10bcbb710ce2e620e2c67508d1024ea0c8c54809b17e42ca40058ace4b7c9314001812600041068001000a0a647478001000a024c1428e451d2218bc018801d042e08fc12e8ca9057e1dd43bc81c51cf61d840269393061a0c047498d0f1a9e399210bc2851c8a00c400e87571cf607146548099174214dc11e41c58aba18bc12885eb0e0e0afa05fcfcb00c5024e00280010532024c6e28e8f017e39140008e910c5e07d4722824f0062007415d8775042e17641818c2881bb1ff401840939b8a3a3c05f8e45049e0014000809315020a0c06e8e4505323a443178a9681bb3a3c722855f049e0a64748862f0062007406e40938126371206ec6530cae13241c88e7a8127024c72240bf800a0a14000409184a632a2002c0311d1e000471180050c5202440e28e450c7618e43178e851d163a4406e82110ac60a8c61483b5079e33440278e7b011e356c2ae802f0ed61db43cb87150e56179c1c680711c4202fa0e2c091000a388c7478001115a18a42e2862b0c5a3a2c742858d051e34743d88cd119520ed41e7808f049639ec11a87670bcd02460028e231d1e00046e282490122391413d86391d1608645408203038902464088031003a388c7478dc504922b1c1408001115a3a3c002862d043500160008091041a02440fa80051d1e388c018801d00023714124855f05be391411782271d2108be15d87750ee2176477b88be844f07d41a388c2815b1dd42ec9222812302440008e8f1c46089c7229431045e09fc018801d04623a2c0568e4504121eb4614423180023a3c7118005044e02447229431045e0ca41d9422f8eae2a0473d822f174e2e8474585350412164a117c7011951089e7478e230002371412480911c8a09ec540809384060814118409190220016000800503ea089c105821128620d1c66882a31d1e3a2c2a98e4503ea00c400e8e910afa1dbc15d40059c46))) (q (q (ReplayFast.packedGroup 6 0x6dc40a86e7168d07ae24d84450a0e00741638b4d16c21a640a390850a95057600e8b57168a2d643fa8b5280c300745864053895a014c27f887d14223d8c85593bf206a105c21b810101fa01844e189dd11c225ac4e889f713ce0514250821513420b0c14886f302ba27bc4c087310d022eac365877f0696115c0f58693064501864d18053215610dc2568a1109fe40d49df834d1eca0d3416090b500c10b0685a895e842b014c7b190ab020203dc508833d06b611fc84384ff0a162f2c6578e5104a2090c74d8db31c4d01864b381c521a62582029c21500a627e44e1806113ed085602989dd13f2313c5608bd311c225ac4f781451e9e2684195898106c62744218806d058211e44f34053842a26dc4e0837f137e1d7c029437f936e313c5608bd311a2256c26e81451f9a264c1b189b5070a0cac4b8806d05820d9623c89b886c712b46278bd308824dcc2dc832b114a12341ec917f1d8e03ec97f431393ca273c4fa89ed0c120a7a181d2f921be0e545fa42c3823a40ac98f402f89ee00ba160c4a10e1e4c62148c4a105210afe3d0931885771ad44d842b9889e00740938616854f179414fc3a110310a46278812b070a3f4c696417d82fa2dd2147ca4d003a25a2137c30b1aa509569b5925680bb0174044402f8cda00bc7994237803a26ba117c4bb10d5018600e89b300c208b600e89a6842b3f144d842138936049c0ad4211856e0d9201cc2a7007200920f6c8b5003a21320ecca47003a258a0eac01d12b10716520801d12b906de27b914518961f0c262881b0d99043e49b8935125624b428f810e82fb2de45b58b4f16c619745ac412f96322c3440093e3161d043e49b8935125624a44979417125903760bb8a308187415452540ad80da1ee2047c93711ee293a039c6070345014e4ad89b713864a3c2f083e70d6a26e428b8053102901be00e89b280c334e401a405f87061e147af8fde80630d3c01840358bc20f9a018c17d097a12da017d053214100b6283869921723dda002c145069e0d8c3c58fcf280a3de2000c02f0eca00bc00c8c2900620074668805f1d0a000474583bf000a3a44200863100dd0016148828b1be2388c100802c8003017c7428cd100c23a442008001005e00d400c8031003a0b240028b6116be10a45a94061805e00041648fac806b00d43b2802e806b00bc00c8c290062007466880351be2085474580611d22017c7428631077e1004037cb4d1dbe2d82030c02f080a00d66148cd1009e07d401780351d16018474892370e921d8c74287170e560efc200825500e50186668802f1852018474286d1005b0efc2bf804f00023bb43e487631952075438b8dc5005a01ca030ccd10a3a00ba01acc2919a2013c0fa802f003208846e2802d00be3a1401a8e91080248dc3b187170e5601bc06181571aea06540df4035805e1b4401782211b8a00042b38019006200d4654826f0ab5017e3a4802e806b00741239140805f00bc7228019185200c400e803500be37c41518e9100c23a2c1048633154d018601a802f00be16ac6f8405f803200c400e802f185239140fe8aa5154e00d41098e850846034c5504035805e391400c8c29006200740008cd1009e017c0308e8b04122a9c3198e910b920a642c780ad0ae62ee401a8ca90b66189c1ff855e80c300bc030805f98523344027802f1c8a0064018801d000237c40fe8aa700be3a2c80986330afe1d8c74881ed0e2e08fc1c88bb9208237142b8802d276601ca02fcc291c8a37c40fe8019006200740178cd110ee21e402780010ace06dc2e485871e22017c14d838d06061b3a017c02f01ba0a5c06e808f1d0a39140878e8b0c7a07d46148031003a15f206ec001021e023c7428e451d1618f400c8031003a30a41df8b4d07ba15c40fa8df1045a0a7c748837f158e037412f8e22821f08640008567011e3a1401781f51c8a00646148031003a37c414f8e9106fe2b1c08780dd80a200c400e8001057207b43ba87710a5614bc2ec8ef724462dfc6e282751951023e109802f805e3a2c7228c2919a207d4018801d0002037474886330f460b042b887750ee2176477b83131c46171c047823681bb03746148cd10532163c00085c9009e07d4056857303b20ffc01a862681bb00bc7458e451852334402781f5006200740008df1115612542bf863303da0d1c748402f99a207d47228019185204bc74881b7042200bc742863501b900be00080ad0b9e159c01782650bfd00be722804f0062007465491f90572157c3ba83ff0e2a00bc22141b79c8a334474880010ace30a40278031003a37c491b829f0b061d8c74281ed0e2e1cac11f802f1dea388c04784c8825f30a466881f5025e37c41088299015b37147228031003a388c2598525057214b4056412f8b0e00042e485671c8a30a4668804f03ea04bc118805f039a06dc2a781c50bf9017e2c380010b923914018801d1c46017c117823f096617f40e482ba845f07b42978524825f391400085c91852013c0fa838d025e3eb40dbc031003a000411f826504be07b415c8ca91b8a14ac9a78774825f07d422481d88033204400c406197922f141344019825e30a4018801d0002391400c862900c206dc10182091b8a3a2c5dc86430c9632a47488e85045e334414b8e230b66171c9249188845f2ee4314801d009e022c20080c10e4a) (ReplayFast.packedGroup 6 0xa7e6348e0d18dd01ce21f9200806b005c01a8b3b006a043c00b8b3d006a01cc12b40d7949200744b24073866e01cc35a8035002e26b45678a3902ee4c3c5914073806a005c03980d70b3d01ce039803504af005c0d7825681af005c01a8b3900e700d400b89ad002e0cdc56780d7102a3dec0d886b50d32300c7a68073165509be19b826e852300744d841b78f0e11c47758f7b097a12ec3764035865200d42578035136105862e188de814b18544994035806a058405285c3003a0cb446e4161821e01bc01ac10f05220cdc01a8161036e28ec82a89ae836f0cdc27681b7130a0ab44ac41b7866e0cb40db80d7102a20747758faf20923db447341b7a0aa283a0b0c9b3168228fc56a817702c22ca201ac337053e00d456889af0d0a3db43ee8849164900d635a833709da00d44c286990bc64d8440a881d1ef63ebc60186eb0a2a26a430389a501b24b7a01ac33706621a6435a84ed006a035c40a881d1ef63ebc60186eb0a2a3db448e8607123210cc0db403592023db43ee8f5f006a2b2a14fc9b315aa0cb44938f6d0fba21245944291821e2c6458a89a3065a245c7b687dd1ebe00d4586426f864a3c620dbc91d1d9a2462087c10f003a06dc12bc017135906de196810f036e07ae00e895926aa233a0dbc69f021e00747d08415135e26c44d4842326da1f9c3c792fb065625ba0d6c4972485043e1968329002e043c58940878962111c34487d7010e00e20c6c4d509060e6a0b0c5e3015610a485f410f922e043c34f81610d12129c358410f821e245a0b0c9a302bb415c588415595161744585410f86561abc56482ff0616268c4458b17111e3db4808901d0fba049c58a87851ebe2c442328b0d070610a42f08fde810f04e4252816080a7083c6c1402f852e095a00bc017005e33c4194801780a6005c0178087021e13fc8558a1110fa4efc21b817b0df20d24089c01d02aa06340ae81ad2706044c49741ad803a06b4474415d803a057457b41ad9496076452287c50389063600e892b148623dc590415d803a287c8c38906822705dc15c818d221a1cf2087c341010f043c19e802f0d7213fc043410f865a005c08783090ef9043e00b810f003a23dc48b410f821e0c240ae81d8821f014c00b801d005e113c256869f10b2043c714815d149606b41d78ea4821f005c00e93c11461014e0298833005d014e0898017003a014c19b8309174a043a029c017003a222c0294113805e06dc0b79015022606de194823f005e0d0c8288386832f08fc1a14053805e10d4011805304dd0576204802e802f057400b8cf1005d05760ae90ab086e105c00b802f02de438c30384ff277e4ef40bd81b711aa234c46c88d7070a43ac24c84f1032d06de0ae84ff277a4efc5088017005e05bc8718607215610dc0bd841703d60a444d381b713550a464af88c9038a25843ca81d883d7265c46689951332266c27884a1070a43ac0cbc1970f6a17742d290c50db906de14889a482bb0d0400bc0171ec605720cbc38509e20a7a0aec15d002e269c01784ad10b226c483089ae82bb005c087c02f1dc209bc84784d30c92438a00bc02f002e023e27f810e802f023c4d3802f002e06f40dc826f06120d0c2568859059226c44d184f70d3e12b40ae8e29135e1784752819711a60e1446c4197828a4bca0aec43d082616fc4d785e11d4e397c20e82b712ed005e4d3802f086a008c0dc844117a60574256869f04de014c71485bb002e003c423885710aa20e44168089070a10640368c3082bb4efc2699043005d023e4d3802f011e3dac0ae86c309fe0cf42308ee30a4e25543038417088210dc0cb896312ce25742ef896109e20a9a0cbc02f011e3e740aec08f1ed6269c017869f1dc209bc84784d30dee181c3249179086e05744b1896912ce2574411896082bb065c017410fa77e0e1a047c1b312b1021e13790e50d063eb436e40539e860c2c17f86a2805f144c04789b3021e07ac0ae8053058206dc8478f6b1ec6067c16182c70606021c017430385863b842738f6b033e423c20b8f6312d210dc4f28313063e1a640a482db080d0b1e20b89cf139a10dc35a80351a8a271a017c437005e267ca0b899885873dac0cf8445211e3d8c4e2895f13b6126421b942913a50b062fd8052842b0ca401e41eb8a86014a0dbc37100a505764318052821f144c047c115010f0ca4029c053003a2c640298513022a023c8558f6301ee13fc9de81b7021e014c00e833d06120d6c91f8ac7060605740558cab010e06b20aec01d1256057459041b7811e13fc9df410f9422023e1a08053003a043c1848b6d036e0cb400e808e836f014c00e810f06122db41968053003a043c49b8ac116ee2d6c94793c116ca1f145a8410f80a6144c087811482fb3e5497c865a821f0cb4029801d021e05f40db893511d224ac3af8932836f014c087801d036e0c240ec905516d506de029810f003a48fc8c38a3082fb0074256903517a61344220836302fa24d4474892b125224bc35a81772092126422283a50e9627a43038c79073e1034496417d803a05f40ec8b49028a4124250832b0e9a2a8c7e792dc82fb05740a39131210607120aec01d2262290a087c053003a2b0494793c10366423c7b5841702ba043c499415d803a05740be8b5d16922dac7e18b6882fb057400e812702fa1ad40f585e1006a)) (q (ReplayFast.packedGroup 6 0x2fba159c0d308e508568e791b7050506ee09481210e0506c62f086f523a106362f88ebd1f964d9a0aec06d1eb105664738351124d021e1978086821f46941bb408785b6021c28980170f2206f419485fb211e150c1bb843706aa034401e896e81a3005c1bb908f082e3d8c1a483310652067c0ac80d1021e126c8c3815d06aa063403680ad070a11d4699418d963e2b8c8948b1c82bb06ec51a410f9246246c48c810f123905664c888cf134a269c0958158821f16644a140d199b23b5a043c15d021e08540ae80d100460cec194808682bb26b4068815d021e25644d9875118b5043e94280d0801b003479540d185c2043c19480d10079043e1948845108226b44d882db13220cc44678cf113661d444ac83530362033c0c6810f033e105c88740878662021a146c33111e907de011803c810f111c25385010d0243048159047286a1b8436f91c3268e012c75e84d71e5e044404341b7804200f20d3c513014d06860de837682a7012c0a94189861a4d120c0c18903024edc0d34189830230140fb8c0c830330749db8dac82c305241a88fd51fc1053e24f814520b646b206cc49f028a4d8c8d640d185c201ce0108073147a2d0c824874d1f9e034457793d306622492068c751064e2492039c329066201ca02fc4290bc24db43ee8f3f1ebe413c364866700bd01ce065817701b201cc068405f823a017c23240d9a0aa2bc2068d055124d032e01088e723262872039d06f1ed9008e1988329033e04f40118eb70fba3cfc89293491209008e01088e7024e216a010c0230042062400e9181163100860c4801d11161ba40d0888f00460534277807305ba06ac7c28333218240ac09881350d4a047c3b082b3004a3fe42708021161e0ec496b814e80431ba40d5814d1f0a047c27186991116223c3528349205604c47fc813506662a2c01080cb036e0a84146936f02c100863748b0b0042127420f936f1ef901ce01184b505ba06240a6801d111e2c4457081ab025a047c0c0835f23ae01cc06880d9161501ce34c8181092e06ac4478b0f01b22c2c58691d30fb61d3c0398f7b0692200437841a18312008c16381a085bb0cb4011426f896a11ec34f939704de1ac2138d3fb21c2250a101c2dd02a906de21f8316834710a42118b528197009478d80ca81a3034450a41a1835635d20c4c331004505867308c3d040637620a7c14d0342053c1f140878d424192011c0872326008c3d540878346008e0438357010e008c41b91930f5505562dc92fe804705848c9808702aa05847b687df1f9e1f742d287db093e06c4138802305c6140c1a980cf1d86460c0c68af1021e050c0cf843f0d3206245714161810e05540d8827100460b8c0b08353019e3b0c0c6810f033e10fc0968919213e246a0b0c087120905560b0849f02aa3db43ef8fcf224e068e043883682c31eac0aac15502bb0c6419d819082ab05547b687df1f9e127c0d88087224e2bc45768f6d0fbe3f3c24f91270fb63dec34c8aef1e9a181c30481a315cd05560c882db124e021c482892510621ad40c68821033d021e1948087067206dc0ae41539dfa1cda06cd09f1619021e0b08329003a0ce424f80d9162e057434484a71f422c648d08349010e051c00e888b111e3db43ef8fcf093e404408e815f1f6a01a403684d5161610fc0a940d986720ca400e8b15162e036434f8415161e057434484a7084600747b687dd0f0a13bc8088b0d023a17841f292f108c9036600e8f6d0fb63dec2778b1925d21a646018f4d161e181c06c832b25be05520aec01d02b9058619e8329067200740b08ac6867f1ae41c541619eda1f7479f801d02c2057219ec329003a2c5c00e8329158e0ce47b687dd10922c3219cc3290f550cde1ba91f8831b06c41a99183031a2e1a18cc35303624fba134c41d143107ee0fd83d6843308641344231846246f208ac035022908e600b82388377005c0dd41d9833e076211ac69d04690c4e01a86e48617005c56c4309806a0c62181c03506890bfe01a833e858f00d41a042c38d76174a160c01727150ae601a8bc8855b4e846bc426f8b4e24e20f5c4a10de5052e226814a8043140401041af83fe458a087c2310af646ca01ac017021e26b408780350672005c0d7410f865a09bc0878035212a07aa137c10f003a095e46785c31365043e01a8339021e268a09bc13716d1043e196810e836f40b48084189888a049c2a587cb076e056a087c03506720cf456389171eda1f7479f810f02c340ac08e92771619043e01a833902b900d601a80171676043c01a8161168505d61a781b682c30cb40ba801d006a05820bac03506522c5a039c43f05aa01cc9854035806a05d412b8017066e2b3a01ac035021e0ca40378b18806b00d42768189003a25641a7847106c1062601a8189055a415413742ad941e0cdc5184189831208fc1938342831300d40f5818884df268c19b8984831300d41948a310ea2245a0c3c9590ea2233a0bac23f06520d0a01ac10f006a01bc0878329163100d635a8f670069021e1958a8a806b062401a83290686268c4478689094e13b415682dd122e127c7b687dd1e7e05d48d08349019e1ce49e784910656021c5458b0b030e2c320c4c32d04de268c13784ed122e2c440938f6d0fba3cfc2d28f5f0312152c9b083f316190ab681c8402854f476c6cb8e9d1abd) (ReplayFast.packedGroup 6 0xdbe11f926686d708fc5d34369847e47621b3c23f0ead09ce139807284eb09d403941db83b601ca0f4c23f03d109b6136807284cf099c039427784ee01ca12ec25d00e50996132807284bf097c039423b847601ca0f2c23f03c9078611f81e086c717bc03942d985b201ca165c2cb00e50d8611f860086af08fc30140bb847e02ea141c28300e509f613e8072869b17e403941dd83ba01ca191c5f500e5077e0ef807284f309e40394303847e0c0a17fc23f05fd02de05b8072817302e4039401189fa128c00b902b0d024304823834d06461b7c02586bd1e5e004422f434d802e15d4345928080eb01d43cf807282f327ac00e8b6882bf08dc1668b1480af051435a849b216a19c40bc80570e62057a183c03d137d0b5e5bb801d13ed0b360568b3883c70b340f1415f83fa057a15ac34d23390a3627285cd07d1089e9f5802483c7021c45e87571a1a33f40e9807303c6002c02286df2596067c11383750d21089e5f09295044e090c67a84511c2d078e043830683a700d41b8836f03c6005c04380730fca001c1ab836f03a625bc54a89fd23320a320e9c371010e01cc3f281d31a4a0ad41b48fbb1a560b5c5a041e3810e01cc8ec8dd503c630221afc00700250d5e0438f18831b35bc694824f1aa10046008818c81ab004406a435580220d9a01cc01100710d4e008903e816b004405a433b80222022190c01107bd0bc60088944809b004402642ef8022191a176c0111b9d0abe0088fca80d7004403542a78022316210fc0112805083e00890b683ef00449c341f1802216d20dac0111ca906460088620830f00447d44185802219e20b8c01110250566008900481a300442a7402580220092056c2d102b21e4419780d113020cc4470819f037a423c194843d263e27740a380ad13a103460ac8791065e067c0de83310bf6423c1948f63086e10f406888cb12da16244bf41598f220ca40fb412d82ee1cfa065c1210516319a055ca43003a257a050c013058d026619d8d5c802702641b88087002601cc10790c3010e01cc1b78d5d04a2318204fcbe304a2307204cc3710156360a009c013005f021c03987e50605004e0438073013200bc0658013015600d41818ced05da0bbc33186dd0a0205c41b781b505f6366a04cc02f01560dbc0438d9d00e500be0658013010e3c9c2a28ced05e1004e0558013010e01cc1b7837118b9004e0178369013e032c043837106de02ac0398b9f010e0c0c6d580991e4e021c0508ced015202ec023801303220612009c08700261b6429f837106de005c272832f090a1aaca1e81f3055e038406980551745032e1b780ca813f0dc41b780ab010e027c03940cb81560a9a017c08701560c0c1b8802f0a021b742eb836f02b100be0178035066204f2017c0ab010e0c0c1b7837100e600bc28086dd013f35242eb402f802e021c039830306de0da47dd837102b2175c36e84d50662067c04f802f0349027e23781f1013e04b40654159810e352403940ab810e180405583691f7502ae0438035065e0564055860106e201cc3f286d722de0bac00b809f010e00d48ec836908dd056605580870c0244b418b40ab8156021c3008369065e3eec1988f190197061c4d940ab810e180436d86d700460d4c010832100e602ac01a916f05d60dc43f285dd06aa10a41b48fbb019605dc984846f0e821d0c7e787af27a60fe40ac8383043d032e04386010dae008c03987e506ae047423180ca86af021c30086d7064200d48b782eb0db6008c1a983550852182c039435586e2021c03987e506d23eec0108b4105ae11ba1a9c6c126890c864d380870c020dc404380730fca1b5c00b8b23004228d40a4928516521a641a88ff103360c846c24323802e3e6a18ec5f700e50b9e6a68d35048e3182164d15700e50b1669a8d6505ee36120e5c1cb0553007442041cb8396222a14fc2c500e509fe44a889084f709ec6ca80728397072c1b7808700e607340e48c07053d072e441827f0396021c03981cd039212ca13fc08700e607340e4836b0965072e13f808700e607240e582cd10e6074c8f28db684ff07340e7808700e607247078daf04fe074c166887284ff07240e78e32805700ac9944263810e1994039423d893e05141a5887f02bd007e1648072802309fc043801f04c6151c29d85ff23da0aa411e8010854f021c153807285530b4413f428183161d2a008c08700e6004429d81c318c600d40f4427f911e007442241c398da09fc03941bb84ca41ea090c28123be01ca060c2b3020502760e181c7063900ae0278121005611140a381bb0e121ca43b1804f0efe030415487cb06460e8c04e42a98ef61d8c34a869b05ce027418e41b1887e4d5a0d3c147224105d60ba90208253125c27481b080af1ad424d84450ce200b47658fc9215a015c2c28121025205fc970923480e70d4c4c2801d158e008c1708073205604740d3833105510d4e56781a7930a0074563832905c226144aa86c3034d0d3e5aa801d13ad068e21181a3085200744e943459172007442f434393fe00744a94341840a2ffa19ecb9d17610ceea198d4c867301a406c4327a0ea3a22048ce8f0122371218ccd351b06094c63040cb85e6032a18bc017022a26b2186c9af0852269a0c5c5a51e7e062c1f5854a85bb05dc86b917484d310741348609100618fa16dc4270b32)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c08741cf893e1e4c9a841c7839606420d0c1ff048100ce1268032833b10646d44185802e0682014c029010d05f68af827882c3073c33080d082ab1ae423d90e30d3e1ac432186df006a16ec0e9826f26b5045621081ea815700744d24057958211046278ed9215611e416a829102aa02ac00e805711b22c844ef89c9260e12841d08bcf21b5015e055817d003a061402b8114815700740558960822b235c08a88d280af126c16c816106f6071c02b4185803a23544af884b109e015a08ac385022905562568ac10882313c81a8ed921560a4416a84e7003a06742dc81550cb2177477286070b92210435a801d055e1ac433381850d8e205440e8fb30f6623240ec81d712ad0b667e484c300590a0e6338282858f13f400b8bbd15064b3477e8c6700e5029e17980a6854b0a6c32a428f874a097a100c02112e1027e1008035074e0e6c01f8315041a089404f8e5f054a00d41d3839b007e0c54100820d044a027c1c58e5b051e395a152c035074e0e6c01f8315040208341128c1d013f0a9404f8c3a854b00d41c582a5197237f475581411d490a961288cb51962094414fc55518f50a3e2aa8de8848b322c1228cb884e731846c182511ab9080636b830283ef088c1d8417b867e05ea055c35d038a007405585df02fa045620c8ea2804712d406b80350396021c16386750cfe1aac353828f1f7609541398023022a00d494b826708ed048e10081ff1831008e00d8035039607dc011801f02462f345e5858f00c509ce04382c7006a072c1478fbb04aa09ca147c19106b509ce0b6816b006a035c33d939f005e358469582f519bd0456139801d1515035e1998667010e035c17b82f081af199c0178035002e021c176828f01ae24c47ff8b670d022dc49ef83490df20452147c28f05b20a7c052428f85da021c1528667005e00d4092828f05fa338a176c08705b226fc14fc6ab054a006c6c08d830c720a7c6ae428f805e12040928f6d26360a3a16cc2d9003600d40e5808705da0b1a17bc681058d0bc60178017003a0b844b288c91ee60762152c087002e0ccc0df427f88161ac20e0c1f50f9e05ac19a40b384e6066c00e89fe806700cc2b283ef03823c5c3ac801d0e4202ca08cc26d023109ce4a982e112e1083e0178035177e2ebc17b8bd0834f41a47e881a681431144590406184aa1a3200dc20f0035015602681690589006e00d80a0809b09fc6da80611cdd006e00d805504e600d40e5802f010e1b5c026828d84aa0d6c74f8dcd05ee39aa026c34d0726013213bce6705ee3a5a136c26d1b960be46d8426d85f60bd473441199a0633ac17b8d12803701541398035039600bc043935d273e0ba47d582eb0036046495e86630db609b412a835b043509b6287804d0c4a0a3210dce9f1b9a0bec68a41098b2234d202ac055060d02c66e88ea905f6345a030c2fb1a0901561a6803503960c8436a86d700c2008402a8277010e11fc06782f113464c8c4674061802e021c11f405580c20c5c0308055002e021c084801d05c2083c59c841d084e02c406789e125be272a058c417002e02c495c8a54841f021c18e82c6821301841368017010e0a9410d8b4b084e2ce418e80350396005c1078108854b018402a8417002e021c1528b39083a4ae45af42a580aa105c1368f6e8213029c4de4061810e0b1c02a8417006a072c043804d054a10a421581a300c2034c76f89c480ab021c084861f00aa0f7c030830c87bf015418bc017010e0d3a02ac055062e042430f80550852008a084c05502120a94183c087058d0a9618e80228213021c0d18017069e045420e89e081630c1c20e83de80ab18743128017021215bc2b380b100a90426312861d006a072c190806b054a105c13b826d002e021c02a8107010604221efc01714d20b845af4307802e29841708b54843f187410f42e1860e0074170817513650b8618382e086a704c4012430786960d74163801d006a005c0bd89ad1f0626aa170c7cd003a005c4f942d785aa12c42dc843f02aa06742f985ed06a5083e30d820f239909c61f28c4b0bba09c2017c03505ae00bc57042d7806a0b3600e8990856b20dc4c8423f962600744d6415f9936312417c8cba81874c5c1ab40a58186253c17080a4826f209c3c082b481871ba4011c9af01860b342778023010e04dc0bb815f047e253c8d687dd1e7e4c245c6423f86a21d4482a819b205a25320afc331018504de06182cd004228ea061c237026e26fc0af80a7046e26fc0af8b7505ae0084061415f846e04dc57d89bf05ae057c0108a4b02ee1f1c1a8874b1e7e23048138b6882bf08dc1838137846e26fc16b823f14960f7c0af81770ea20d447c4813712650f7e11b89bf047e292c16b83df237e20aa1efc2d7046e2dd435a823f1ee2292a11fc237137e00840af4215847e299a039c21500e50c9e11f832682a7054c0394203840601ca043c08700e500e601c8072815308fc05443d7847e494a1e9c23f26550c7e11f831e85e30bc4039404d809a01ca1d9c3b300e50efe4888072876f08fc78f4095847e02521d8c23f1b910ebe11f8c06874f08fc1d343a5847e4b2a1d1c23f215d0e6e11f940e862b08fc18a4395847e3ca21c8c23f0ab50e3611f8530871708fc83a437f847e175a0fbc1f700e50c2e185807286ef08fc95d4375847e15220dac1b500e5) (ReplayFast.packedGroup 6 0x72c10184b502aa18a4017801720560d540b9839704aa0d6c8638d110232096c086811b04122a3208dce4b191e391c3808e02821b06445ee8c130e0230aa01cc2cb0036016401a82eb039612d40aa8e350c520ccc0e9802f03e6046c36e84e3023e09541ad810d00720462086c035023a05ac05981c104b6166c3b0810d03a1046e19984b51c6a07cc1658059006a0bac0e5815503a600bc26a811f04aa0d6c08d826d02320704059411b806a072c25a81550666074c26a811f06b6095471a81f30596006c02c862904b6166c3b08039023a05ac0e880b3021b048c61681fd1c9102ce00b80b302dd00e601a81cb096a055419981d3023e0d6c165801b00b209fc248865305d6046c309806b03be0acc01c4059806a0bac00d8203059613340e584b502aa38d419981d3005e1aa40b885b1099e134426984d50a02034408f825506b607840a5805903c633040da816502c6043408c864904b6176a0f1c02f006a00246ac93a302310786308847c83b3065c06b41d19bc237cc6fa870118ed073611183d6838b424c9e141b7a5d22c5a0d0c01d05c2256201ec035007a06dc12a819b1461067e00e801704ae26b20c2c1d1003a06120c8cc3917ce0be460f418585c2232409581d882f3074c0a14177976a12f411740dd81ba268a0afc13506a5027e3b085bf1df5023e1588d97011e091465c8ca9006a027c1c5817702be32c40f4856d196a07dc106829f17c5023e158825104863a3c717802f013e3abc0bc8049060a023a0bcc2511d1e00d41c58ea503d207842b68eab03ee083461d81411bf9057e017804902bd05de017803503c20e8c0afc30502bd029635a85e104d101ce0528072802b0c440a18681027a0cc417f80230a220ccc968816b0d56072c0c886ad0dae06dc23f817712de060494b8295002a475c13e41778622050c340813d06620bfc00f411185aa2a4200ac015089a044496c40139aba360c6c08d3d00262fda0b7caa5003a25ea060c01f018103561fb801d063d009606a92b30049050e1818306822b0354229411386fe1b8a064c03d137902b600581e48153080455240a582be092c757808f9cda0be468d40739c2633e417c8e3080d7072c157827e80a3110432d4029808a078a007c051005202b40074029895a23ec052885900a200a400b850f09fa3b6434493bf277a01ac21b816f04720b1c0e190e300e61754156400f881212b447d80a510b2014400b800f050609ec03584d31e6a0a6c871406b895a3b8407b8520801f00a4007857700d6023c14d90e3061e05ba047c029095a23ec052885900a2005c0e1830f00524b6c19980c9087a03dc079800f005215dc035834921be199c00b86ab015235b41268bf71afa0ef404740c9801e00a42bb806b25b60d2486f8667002e423c0778f9f0152093404786ab08d502a62b488fb02250296014800f0321023e0e289c90f82234a028c4ad00a2023c29040518202023c770402980520144047c4d30cd1014601484ad1c823b82014c017001e354c25688fb05822164047869f0a1e00a437e90e3090e0d2426986b303e201440b78ee10a424fe47f181b301ee10dc141856d0b82162c0a180a901922c3c5858115149602948c38178822b245c2828115153e27fc0bb8aa2819326d44df88d112e204544dc40a9803a26bc00e809312de269408a89a8812700744674029802e003c6a984ad11f60b0442c808f012609ec0e1856d0051024e6a9800f015215b404940a9895a23ec1608859002e0a0c14d931d06fa3cd2049c29b054d023e1958225045216bc2db86f904f60a6c19d4051865a05ba014c02906020e4a007c8fb095a005c0e481cd0396003c0478859024209ec07a9178801f072c0e681c911f612b400b8387001e216413d400f802e12b447d81cb070e014406488b301260d140e681c9001e14f434f885907323f8c0f68121015222da064c1cb070e005c25688fb00a2024c1a281cd0392003c29e869f003a211c42c83991fc62134090885701531784213838501f23a82049c861003a22ea028c329039500a696d86d31aa500660cf8b10802701440d040078052021c13c80130052021c00c800706e602a2014c0130052001c1b8824080530064003803504c5001e2e78007002600642b9808706e20cda003c0870f32001c1ab4013810e004c18180930b9e021c00983570ae6006409d808704f2004e0498029002600648fe93ef010e0a1c8fc40298126173c014835f001617cc0f18019010e0b4c8fc4093810e061406480190126193c33240938126021c197857307ae032400c82e30219024e04381850125078e04381e9064a07920c2c0c9010e001c18140c9810e004c00c8665010e004c1b080190153078c8f34093812600660438019015203c413780c909650066168826f0502061400c428185a20324043826f06da3c9426d427985a60d82137c35f0606006a08bc6af022e124a0dec2df187d02b600b81bd1eb602b2126c2cd1325090604381d783ae12ca0f5c6510c960a0a0bbc177050245d20d6c41b20bd043e08782cd005e072c4c981eb04822be40108a1f10661c2c16b8aff035a4a32120cd2f03d70b34087899303d6144c419803c83d720cc166810f13262be401087b7143d043e08785fb05c6021c01781eb0bd200620f5c087005e07dc00c41d7a8624524332410f805e)) (q (ReplayFast.packedGroup 6 0x4fc04781d1242e0702006c035004e16ec04f86d31a0e1aac0064035804e008c16a81cb094e00d42dd85b10b4e09fc3b08d070476119433b80d0806b001c0e584a7006a009c01182d51066194c11a811101da07740ef857908ca3b043b4829b026205ac0b480c1056606d403382a100e605e201ac02705aa00d49138050806b009c16a8055004e008c16a8035007e09fc028403f804e008c0e5823b055e16c401f4035895a009c01182d5006a09742208ed2807f0b54028403584fa09fc3584027804e008c01f8323006a0232013c023004d00fe01f84ad09fa10ec8e786ef21220ccc084408da1be00fc419862903ea16ec1068ac1000e09541ad824b0492090c0fb8557284d00fe011827504be02cc013d2c7007e009c3b0825f04ea0b54314813f03a60594120808d0536055c0f786430c9605c4058923b07de3bfa0f7c143011e0a1c10485a28167001c16a88330c5207d4199813f03a607bc0b280cf0166023490d82bd038205e40b8877104660a840e8402385aa0aac1bb800b074a008a155c2d50046430c00942a78482050c1dd80b081b7099406d82aa8537001c19a425b81ea018a08bc007268610a4215811682bb16640ae424d84b61aac2d68187049902860aa8029827e00a410b400d838e090410080a1001a11620f7c00d03dd064e00681928277003409d41eb801a07aa14ac00d07e90a4600683e0851b00341e84287801a11aa141c00d0591032e00680ca82a700340a9426b801a09aa140c00d0cc909fe00683b284fb00341df427b801a0bba03ac00d00e9070e00681c284f300343854277801a3682137c00d276909b6006828284d300345d94267801a15d2131c00d193d096e006912e84af00348a5417d801a05f2128c00d18e9093e0068ca0849b0034370424b801a39ca124c00d1bd509160068c9c848700347384241801a39ea11cc00d1c2d08be0068e3a8457003473c4229801a37b2112c00d0dbd08760068ca4843700346b84217801a371210ac00d1b81083e0068db8824300340904203801a09ea100c00d1a1d07de0068c2083e3003471f41ed801a34ea0f4c00d1aa1078e0068bf283c3003466441db801a350a0ecc00d1bbd075e0068cc283a7003465441d1801a37c20e3c00d1d2507060068cd0810f09440894029849e044a011c00d03ad001e168800700460034043935f0225008e0068007010e0b44a188023042a14dc01441bd837e0b9a0d3c00d03790686006831a833f00346b54197801a085a0c8c00d1791063600691e6830b2a2c00e896e82f3003473a4171801a3a420b2c00d1c45058e00e80571301055600683cf23f1052e0fa86be82870034614413f801a3912091c00d0f12391208fd10303c9046e200813e82330eec1f78fc12739045e00e89c482270034747410d801a47e205fc00d017d04265e9813c81af00342808ff51c020ae41938bac819300345e240b1801a3a12048c00d0965023e0068e8a811300346b6406b801a50c2031c00d1ae90186006818c80b30034048401b801a19ca000c00d0001005600694128027008c006c0130036021c00a83590019004e00d8087002501260808052806b088c124402f89d2125c0d3401b85fe0cbc0bc40178456022200ac0350df20036006819f0026005401089a2802b00d400b80c8802700340178035002e06fc009813d030a338a009c059002e00340df8015009240ac0cb801b01ae099c0ed8ef9217a004a00ac017001a06fc0178015205607640844015802e00340df8d3503ea129c227802f006a00546be90c1032e006c06b838f1b060b141f98f1d18c1012600b800d037e1b0401a821d0092004e10682230025016600b800d037e050c253800d005e00d43408501218247143b082c48093012479b40558b76014201ecc4f066900e600b84ff0225008e0478e44802b117422d91c5058900360068015006a4e7a00ac143001a0cc419984b5006a072c00a92d106aa008a00ac4b5001a0cc401c803d005e1d3c00a8060807b00d40e5835b002a0d5201cc00d006a071a011c00d05fe008a006c14300c63eec01a833300721d8486081d3002e096c00680550036099c2668059007a01ac039c0b304a901ae0178e9f1cd60be468a403d866612d401a811d02d2058c7808d5920ce4b6412a81a108ee00f44b84063866600e412d8035001a015400d805903a6018c01a80390666003416184b503961a7c87286b10ada243a031c11f06b501562cd802f006a0da41e98072809b270c1a8895a80730ccc0e982ff041e00e419981d3005e00d400d84cd00aa02c4086814d009a018c17585390a8a01ac8258c32821b00bc01a81691f560b12058c33303a615ac08640638666074c25a80350a6a14fc2c5806a80ab00bc02a801b099a083c01c833303a612d40178035002e0bac7d585390a82151434e806b022e018c2e083a9079a0f2c0c080b102de068c2d440398666074c17f8038821b0d6c12a802f006a0a347d5821a816711fc010823e80b31354a1140398036133401a84b51c6a080c01c82c30d3a1aec17486dd029613449574039806a072c00d8203059612d40aa833303a600bc1758059007201e4086811d1ab2315c28086ef09c6047c12a835b0166368c08c82771b8d04661048340821b00e403c80090596006c02c86530c0e196c21c833303a600d413f849105d6) (ReplayFast.packedGroup 6 0x159c1a3819307de0eec045804f0802046c39487270e5a1e5c38a871d0f7a0de41c48071015e10b42b0875c80b3002403181d300b20032031c009001a011c2e782cf050a01ac00b40398072011c03185cf00120034142806b872a0682031c1d30012050c0cb833d00c6081c0fc826b0432026a031c1d30286012400481a7048e00ac11c856517be003408c826300b30404a0e404980120034144818c808f050c0158009001a044c023805904c2044c09080490a661e5c3dd83bb07da10bc03540598012025c006404985120a52023c24504a6083a00dc00900b200ac023800c801300ac006801b0012011e327864d00a100260e98143001200ac006804700a2040402481ed102e0222023c00d003608842b981c906c20ff40b0824c8037050c004802b003600340898051008e018c1228229102e08aa031c10100c602240a081ec80c70a7c127404b887a00ca024c02b00a20034023c10102a100e605d800c8037006c0898009001a0a2c01c865103a607440b880b10b42018c0e040398ada003411081e50016006c089800100720352004c00d050a0024024800d041600ac028856d023d0026006820b0ae6079400482d507e207ca015c00d05aa012c006805d01ae011c07c80f50002181401583c1022609dc145828d0c6e0a42035c28b00d5035e00680f700ba012c089800d019601ac3168261012f040418c406b843a094c10a404b81ae01ac04b804b2055025e04b80d702c2058c79740f7859e0d9a06bc09706c1030e03680bb859e005a04dc1d9048e0942035c09700d615c486f800d04b2063204bc2d5001901ae006880d00d6025c327864d1161025e1b0816102c501ae9398447101a011c2b8800d09160eac16a836106ea05840c383b6801b04fc035800d008e20342b89273094a0ebc05d81bb012e026c06b80f702d2122c1d583c901863fd40a940d786c20fc40c380d682d304fc035800d101a49cc25280f7183622c41b5815481ef04fc035800d087e2032006c00d01ee0002076c0ed1402036a07bc00d00d604fc0b480f71ec60d820b4c4ad00d600348798360801b01ac00681b1006501ae09f80a1218601aa09fc13f0025059605f810282c313fc0004153915e0d5a061c4d30b96061c061413f850204fc8fe810c827f04fc0a9843f0066028477e800c82a7041c14e8658827f050c2e781610066054c0838297027d058e9df8000827f159c2e787990b7a04fc0e881fd002d054e2b3815282c305841da8efd02a905862b385cf001a1e620a9c64b0f31054689e81e281d30c3c0c4406381d2018a0a5c69f01a104de0a6809c801b0034143412f887e00ca04ec151044d00ae30290de80470d2c24d85091f123adc0118ec9039e08f40bf87db0f063bac04e802a825b0ea40194123895600ca02ec23700b9044626384b91e95001e00381bc80e7001c039410f800e06da06ec00701b9035600380d48213001c11f40ed800e068a070c0070569036e003834e81a3001c12a40c9800e04ba060c00707a902fe00381be816f001c4d140b5800e2232059c007111102ae0038b0c8153001c48b409f800e222a047c00714610236003835a80cf001c58c4065800e2c5a02ec0071629016e041803280ab06749fd862b1285014605f804d87ba00ca01fc00713520074587403d9e7e049c80d8c78806b00d44288e58806b35746bf80f918c1009e1728026806702ac0038b0a804f3ddc0a381368047052424f926c802f001c0c2400d8c960a9a001c0030b62072c2d382d5001a005c136817d0b9e03440f585b9021e18a409f802703a602c40868217006609047ca81530cee00d41004017800600fc00682d5002e009c003801d0b72028c0878a9d153e008c5e989791545008e00384f9003a05bc0548425093a04b41a14017800e000c2d385b9007e003416a88330396005c01e897312ea2604026816f0d1e02843ed80231ef63ddc4bf404d9066058a01ec00d00060b54013c0c90246064410c81d0802f003416a80a1000e26dc00b84b5000616e44da8833138600fc4b885a7001a0b5408781cb004627040138069189e02e405b89bd0d1e06043ed86ab0d523dec12b806521364d7405a804c804f001c00189b7002e16e40a18007136a26dc62780f3137a10940584017800e000c2dc89b5007e25c42d385b1001a0b540e588d100da0284013820304760abc068844b028600ec02e86af002e09a402d4027800e16e44da897111a201b416a86430c96009c61a842508320d944de402781b600ec02e402385aa0c74141823b04f5000e00682d50142001c011803f001a0b54314803d027e023c10b820502de009c0b2800302e2187c32280b124520074260403d800e00fc01e4023801a008a01fc5bb03ea003416a810f039618a410b813f011e008c0aa836306460ccc0138165000605c430c8e43046a04f4137820102c200d617d81c68007156477787eb0fda3bdc3aa923b00064232013c55904ca074c28c81fb0eb607443e982991dde05c2011c08f042e156416a813f0c52080c3298299053a07440d781c0801b0b543148023004e0034329865b006a070c01f813f022605940a580e1038100fe01182d5004e00343298629006a070c02281e70cb61d842a881c3027e044c0b2808f0482171401f81d101e60a8c0a181c10412119a01fc57f03fe071201ac299053a))) (q (q (ReplayFast.packedGroup 6 0xbc02e844108f2002c8478051007e06cc1f2801501ba132c03287bf0df60132001c04502120084001803b017e028c0438488805f02dc0008045024e00bc01d80dd006e013c021804b05b60142021c4ad001202dc00f8001008a049c27a849b088a42ac083807b01461fcc0288383070a010c037812d007d013e0008045016e141c05e80eb214a42ac3a5807b008f062c02840378002011401b80bd01a6429401f874b007a014201bc009003e000402281270936040c08580a300961fcc1c28050805f002400f8001008a06cc067810b082e012c0ae8050801b00040068109001e00d402b805d003a0024022801f005e00ec0d980cf1ec6042c15d804b086e12fc01f402f801e00d402b805d008e0adc009c32b002d003628980068007008487b803a8003003400380b7002606ac01d8109000200d40399055275a066c024902d0031000600680030a9a0002009c00d0212004c01d8021004b001c05b40138006002400f800d021201440098085006a05dc20b841b0216034c01f401380a200340848013085205dc01a40138006078c004801f03d2004c01f862501a6086c08181d70c5e02e40278113278a06ec0ed4013801a042421484eb0a361f7479f87db00060f940038195016e03740cc818f017a028c081400d801a0ccc00b400d801a06e4025908e801b01440dc8013001a4f1a001c08100b6005c01280fd00a2000c009800d888210dc02e803f001e3d8c00680348007014403c807d0052009407e80e7026e00ec1968081002e016c084868f0fb63dec017859900ba20cc00180351fc20122017c06900b6020400b8025082e042424e80510d1e1f7c3d284b50fce1e3c03c807d005203f4073813700761f8c23683c5078e00fc1cf83850a1a10e402e92fb016e006401b844702ce052c2494025804a2fac084402580b605b40288425033d008e0748074802716649b9805c800f008c0038029002609e42a680491f8a00d2009c007005e042401181ab0026017401484a9029a14442238333002e40a43c3878d1ef63ebc012804909da3ddc28a803500b61a7c0b98493026a016409b80c502bd00960d5814d005214040bd902b254600d46a081310d32427437884e1030600fc3038024800f01140178109000e170c7d08034810b153402e402f807604240178175006900be0849355008a05241a580230a9a05ec02e804909da4b8c2f080508047007408489ab092e008c7c3803a804700744d580231f060422011c0731f42004e1a48109000e1d3c022400780ba127c00e808500924d443ed87dd1ef61e147bb803500a20c3400980a3000d004e2f084ed07f64534088803f106a00ea003c04926a21f6c7bd8f77006a1a7c02885e1000e007400f87e1100a1f747af8785002601a40e7811d0036144c0ab8089007e020c1c1808b135600bc228802301c204a401d832b0d660d6400b86ff056e1902045c049118e3be2044c83501a60592042c05d093e01448e887e7010a3552043c0bd02050216289834b00e6425401d4007800e012400480690025020e27581ac80ff1b0c053407b8dd2043a008c279002101c61da839680670f64019406f87b600ca035c4330065019e03f803280cb16e40194063810a00ca030c07b006501661d6803280a712c40194051845a02aa022c093015100ee0ea808e806b01bc033402b8166007441f40298552027a00dc0b5003a210a00ac41904e1004e9a8849f028e416a006c0a50091002e35986b500920c2c003c00b00e2001c02c400b801a014c006800b000e430c030400d8016002401d81bb0056001c048400b800e09cc0038099001a15cc1d2801b00160cac1bb400d8276001e0048007006a03ec0cf400785aa001c20b805d2156018a003c007001a004c7714007801a001c009c0fb0011001e16a805d01da105c00990b11dbe13841458293034a00a40788083000e227c00a4029a162137c26c83a90a1a04141c6873a80270b5402e80d301d9003626884ff0026003416a805d01da4a4c031400d808a140401490df00260144032800d006601ac1dc8245010e08ba035c1f1010e093a006c01300520114028800909a213fc032827301c6070c20b84d5010a020c00680bf216206a407682a500b9019602280290012430c077805280a300a41b78008808b00a42b9801309fe1344022806500a20a02032c41705aa0e4402e80ed21e2018a022c0290ae6004c27f84d1008a0254001841700ba0d1c20880ec8053004c27f84d100d600a403280f502a901960c6810d05120b5402e80ed2162018a014c01309fe1344032802880e303bc004406b80d601840aa806b8026105c27f84d100d60b5402e80ed00c643c485883910702039413383dc80d7004c27f84d100cb105c16a805d01da018c87890b101be032a031c033022e109c06d40138162004c01ac0ff0011004e01a80630146004a031c0b1006a028c00480630ae60732031c0ff021900d601a800901e602c201ac059056200d202cc01305020434028c00323f901264d8801d00c9011e00e93d9136500e624d907d08a9000e01c8683000500e611285f3063a0b5405080390502000c195801a807345241958bb88057088c5dc401b851e02b412f400d891e120c1b3836f07b10026004825b00190026015814300122f7c00d804703a6012401c820f03c2018c02c805104c6) (ReplayFast.packedGroup 5 0x400d803101c203ec0778629004500160078035001a0054024800b095a004400084450936007400f806700c6018400b801300520adc002803b0366148c268802700a100a6024801d001e00d435a800b005200b40d980cf013a01442478231006600fc2cb80a4805b000405b81270936004400780350a0e00ec06e814502b6011c399402780161784008800f006a000415b8005007600b47bb839f1052033c2078805252200fa009c00d003e019c00a8013009213cc2278011001e00d4000838321be0e743438147007204740938309004e02da012d055016d007e028800d002a002c2138049070a0074227801f001e00940d9808d01a23a52012c385003a35ec005401f808201c200ec00b001e00d4025843700a2505c01f4013801e00d4000801301c100567b180fd21550036008800102ae0034004801901c204f40958be88023002c0078035000201a400880190012038409580132156012c21b805100aa00fa009c58900910046034800d801e002c0148011009200d4289801b00560004004804301c2181403f81b3016e00c401d400b80ba11e401f805107ca003c01a800b0a0e000402b82d5088202dc00680190936049c00a81230a5243cc0d98049007603740a28f4700ee0384399821300d20022006cbd300b900060008044801300040228009005e00dc084849f00321a24009803f001a02dc7b680210fba02fc00f80d30f0a040c08580030146105c21c811d00a201748158ef900920e0c2f083f8803326ac00e80188027000402280370212127c01484a70d1201448e987dd0f0a004c01a817b009200941c180830bc2087c02e4025806e1a242538465023a00040228109000e404405b4013806e04240008045093e014434484a700260e0c8d5846500920474903805d05aa000c0124013806e04240008045093e01448e987df0f4a1f743c287db0836002404185dd002601349f186b30d6a0c4c024404d8c0e182402e801f00ca04bc32a401387420f0c0368012806f014401780371356003c01a80b700ae017401480110092147c01f8037001e00bc4d58035016e015c02e8029002201240218605036600ec06082bb1a9604e4099832b022a005c3038210808710dc01f851f00a100de0078035005e00a400e80190d120044940807b006e105c0258441086e014401f8001008a12841c1832b002e032403682be806f00a4017801d0032352c01b8011009213ec08e8009003e003c00080450c0a041c0d980a30076034416e4037818e03340ac402f801a004c00480b7003e000402281270936000c017800f006900be0008045093602dc0938009003e000c27a84450a0e)) (q (ReplayFast.packedGroup 3 0x2fc24480bd0006002402e82d5001a042a004c009000a042421480508013000c0028109016e00040108157017e067a001c0b7001600240028109004200ec277800101b2030c00140098002049407080050212008401d800909de0036034814e800700140848021007613bc000849f02ae0ce4001400b801604bc02e400b801600140008109016e008401d902506923db43ee80dd00d6014401f8fbb00a6012401e805f0031002e0028001021202dc010803b00e64092002c4ad0016003c01a800d002a0124002801909fa010c29181b3007600940028019095a003c01a800b001a0054024804309fa148c0d9803b0056) (ReplayFast.packedGroup 0 0x5000e0014084800102ae02dc27780210076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27926 : (runProg 6 (evenMask 217) (s27926,get4 s27926 0) p27926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,Z5199,Z999,Z999⟩,⟨Z2006,Z6786,Z2006,Z2006⟩,⟨(R Z2784 u102 102),(R Z7569 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4340 u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1146,(R (R Z5316 u29 29) u93 93),Z1146,Z1146⟩,⟨(R u107 Z2229 107),Z6963,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z2984 124),(R Z7784 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z399 72),(R (R Z4955 u29 29) u93 93),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u92 Z1335 92),(R Z5631 u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2361 109),(R Z7239 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318⟩,⟨⟨(R u109 Z657 109),(R Z5087 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5802,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2587 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z5238,Z1028,Z1028⟩,⟨Z2055,(R Z6848 u30 30),Z2055,Z2055⟩,⟨(R u87 Z2828 87),(R Z7603 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4536 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),Z5375,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2251 43),(R Z7004 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7819,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z463,(R (R Z5007 u29 29) u93 93),Z463,Z463⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R (R Z5726 u29 29) u93 93) u102 102),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R Z2482 u128 128),(R Z7293 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3378⟩,⟨⟨Z772,(R Z5126 u78 78),Z772,Z772⟩,⟨(R u43 Z1789 43),(R Z6248 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u60 60),(R Z7425 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,Z5268,Z1096,Z1096⟩,⟨(R u72 Z2095 72),(R Z6901 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2864 u64 64),(R Z7656 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4644 u102 102),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5437,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u45 Z2307 45),(R Z7056 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z511 u78 78),(R Z5035 u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5749 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2512 113),(R Z7321 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z6582 u30 30),Z1858,Z1858⟩,⟨Z2677,(R Z7458 u30 30),Z2677,Z2677⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4182 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z5287 u102 102),Z1129,Z1129⟩,⟨Z2203,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2203,Z2203⟩,⟨(R u113 Z2928 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4920 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1246 72),(R (R Z5598 u29 29) u93 93),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2326 109),(R Z7184 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5066 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5770,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7345 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩,⟨⟨Z930,(R Z5173 u78 78),Z930,Z930⟩,⟨Z1888,Z6726,Z1888,Z1888⟩,⟨Z2748,Z7493,Z2748,Z2748⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5204,Z1008,Z1008⟩,⟨Z2020,(R Z6797 u30 30),Z2020,Z2020⟩,⟨Z2795,Z7574,Z2795,Z2795⟩⟩,⟨⟨Z191,(R (R Z4513 u29 29) u93 93),Z191,Z191⟩,⟨(R u87 Z1177 87),Z5347,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2234 107),Z6969,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2988 124),(R Z7788 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z403 72),Z4982,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u92 Z1345 92),Z5649,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7259 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3325⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5094 u78 78) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1753,(R Z5830 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R Z7402 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1033 92),Z5242,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2063,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2063,Z2063⟩,⟨Z2840,Z7614,Z2840,Z2840⟩⟩,⟨⟨Z266,(R (R Z4540 u29 29) u93 93),Z266,Z266⟩,⟨(R u87 Z1196 87),Z5381,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2272 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7842 u64 64) u128 128),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z474,Z5012,Z474,Z474⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R (R Z5731 u29 29) u93 93) u102 102),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R Z2486 u128 128),(R (R Z7298 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3385⟩,⟨⟨Z776,(R (R (R Z5141 u29 29) u78 78) u93 93),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,Z7430,Z2660,Z2660⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5272,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,Z7662,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z330 72),(R Z4904 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R (R Z5455 u29 29) u93 93),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u45 Z2311 45),(R Z7073 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5046,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1572,Z5755,Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R Z7328 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7464,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨Z1133,Z5293,Z1133,Z1133⟩,⟨(R u43 Z2212 43),Z6938,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,Z7710,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z387 72),Z4927,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R Z5602 u29 29) u93 93),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u45 Z2330 45),(R Z7193 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨(R u92 Z603 92),(R Z5071 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1652 92),Z5775,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2550 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3519⟩,⟨⟨Z934,(R Z5178 u78 78),Z934,Z934⟩,⟨(R Z1939 u102 102),(R (R Z6763 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2754,(R (R Z7511 u64 64) u128 128),Z2754,Z2754⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z5213,Z1019,Z1019⟩,⟨Z2046,(R Z6809 u30 30),Z2046,Z2046⟩,⟨Z2816,Z7584,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4520 u29 29) u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1181 87),(R (R Z5366 u29 29) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2240 107),Z6975,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2997,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4986,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1349 92),(R (R Z5711 u29 29) u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7267,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5116 u29 29) u78 78) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1771,Z5853,Z1771,Z1771⟩,⟨(R u113 Z2616 113),Z7411,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4080 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R Z5258 u29 29) u93 93),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2080,Z6863,Z2080,Z2080⟩,⟨Z2846,(R (R Z7632 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4552 u29 29) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1201,Z5385,Z1201,Z1201⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7021 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z489,Z5016,Z489,Z489⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5738 u29 29) u93 93),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u49 Z2496 49),(R Z7303 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3432⟩,⟨⟨(R u72 Z811 72),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1828 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2665 124),Z7436,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4160 u78 78) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z5277 u102 102),Z1111,Z1111⟩,⟨Z2175,(R Z6920 u16 16),Z2175,Z2175⟩,⟨Z2885,(R (R Z7666 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u72 Z335 72),(R Z4911 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z5460 u29 29) u93 93),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u109 Z2315 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z551 107),Z5056,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1591 27),Z5760,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2522,(R (R Z7334 u16 16) u30 30),Z2522,Z2522⟩,Z3467⟩,⟨⟨Z883,(R Z5164 u78 78),Z883,Z883⟩,⟨Z1877,(R (R Z6710 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3721⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4250,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1138,Z5299,Z1138,Z1138⟩,⟨(R u43 Z2221 43),Z6946,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2970 u60 60),(R Z7769 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z391 72),Z4935,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z5607 u29 29) u93 93),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2334 45),(R Z7206 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u92 Z611 92),(R Z5078 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1663 92),Z5781,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2554 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩,⟨⟨(R u87 Z969 87),(R Z5183 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1959,(R Z6767 u16 16),Z1959,Z1959⟩,⟨Z2769,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2769,Z2769⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1024 92),Z5218,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2050,Z6821,Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R Z7599 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4532 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),(R (R Z5371 u29 29) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2244 43),Z6988,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7811 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5003 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1358,(R (R Z5716 u29 29) u93 93),Z1358,Z1358⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3359⟩,⟨⟨(R Z746 u16 16),(R Z5120 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1780 u102 102),(R Z6066 u30 30),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2647,Z7419,Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R (R Z5263 u29 29) u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u72 Z2085 72),Z6879,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,(R Z7652 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z285 72),Z4574,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5399,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u45 Z2299 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z505,Z5024,Z505,Z505⟩,⟨Z1558,(R (R Z5743 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u113 Z2508 113),(R Z7308 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩,⟨⟨(R u72 Z821 72),(R Z5150 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1849,(R (R Z6448 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u124 Z2671 124),(R Z7454 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z5283,Z1125,Z1125⟩,⟨Z2180,(R Z6925 u16 16),Z2180,Z2180⟩,⟨(R Z2891 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4915 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1240,Z5477,Z1240,Z1240⟩,⟨(R u109 Z2322 109),(R Z7175 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3203⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5062 u29 29) u78 78) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1618 87),(R Z5766 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),(R Z7339 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨Z920,(R (R Z5168 u78 78) u102 102),Z920,Z920⟩,⟨Z1884,Z6719,Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4276,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1142,Z5306,Z1142,Z1142⟩,⟨(R u43 Z2225 43),Z6954,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2976 124),(R Z7777 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z395 72),Z4946,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1317,Z5612,Z1317,Z1317⟩,⟨(R u45 Z2338 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z625 45),(R Z5082 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5788,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3557⟩,⟨⟨Z992,(R Z5192 u78 78),Z992,Z992⟩,⟨Z1966,Z6779,Z1966,Z1966⟩,⟨Z2778,Z7552,Z2778,Z2778⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1001,(R Z5200 u102 102),Z1001,Z1001⟩,⟨Z2015,Z6788,Z2015,Z2015⟩,⟨(R Z2785 u102 102),Z7570,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4426 u29 29) u93 93),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1147,(R (R Z5341 u29 29) u93 93),Z1147,Z1147⟩,⟨(R u107 Z2230 107),Z6964,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2985 124),(R Z7785 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z400 72),Z4965,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u92 Z1337 92),Z5642,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7240,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3321⟩,⟨⟨(R u109 Z659 109),(R Z5089 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z5803,Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1029 92),(R Z5239 u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2057,(R Z6849 u30 30),Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z247,(R (R Z4537 u29 29) u93 93),Z247,Z247⟩,⟨(R u87 Z1193 87),Z5376,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2269 107),(R Z7005 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z470,(R (R Z5008 u29 29) u93 93),Z470,Z470⟩,⟨(R (R u27 Z1385 27) u28 28),(R (R (R Z5727 u29 29) u93 93) u102 102),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨Z2483,(R Z7294 u16 16),Z2483,Z2483⟩,Z3380⟩,⟨⟨Z773,(R (R (R Z5138 u29 29) u78 78) u93 93),Z773,Z773⟩,⟨(R u43 Z1801 43),(R Z6270 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2653 u60 60),Z7426,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5269 u102 102),Z1098,Z1098⟩,⟨(R Z2096 u102 102),Z6905,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2867,(R Z7658 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4676,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R Z1227 u8 8),Z5438,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2308 45),(R (R Z7059 u16 16) u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3158⟩,⟨⟨Z512,Z5037,Z512,Z512⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5752 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2513 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z7459 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5288 u102 102),Z1130,Z1130⟩,⟨Z2204,Z6933,Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R Z7703 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z384 72),Z4922,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u72 Z1247 72),(R (R Z5599 u29 29) u93 93),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2327 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u92 Z594 92),(R Z5067 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5772,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7349 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩,⟨⟨Z931,(R Z5174 u78 78),Z931,Z931⟩,⟨Z1889,(R (R Z6730 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2749,Z7497,Z2749,Z2749⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,Z5206,Z1016,Z1016⟩,⟨Z2032,Z6801,Z2032,Z2032⟩,⟨(R Z2809 u23 23),Z7576,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4514 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1178 87),(R (R Z5363 u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2235 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z404 72),(R Z4983 u102 102),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u92 Z1346 92),(R (R Z5708 u29 29) u93 93),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7261 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3327⟩,⟨⟨(R Z693 u16 16),(R Z5095 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z5831 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7405,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1035 92),Z5243,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2066,Z6856,Z2066,Z2066⟩,⟨Z2841,Z7623,Z2841,Z2841⟩⟩,⟨⟨Z267,(R (R Z4546 u29 29) u93 93),Z267,Z267⟩,⟨(R u87 Z1197 87),(R Z5382 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2273 107),Z7009,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z7845 u64 64) u128 128),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z475,(R Z5013 u102 102),Z475,Z475⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z5733 u29 29) u93 93),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u49 Z2490 49),(R Z7299 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3388⟩,⟨⟨(R u72 Z808 72),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1818 107),(R Z6314 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,Z7432,Z2661,Z2661⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4157 u78 78) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,Z7663,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z331 72),(R Z4905 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1231 87),(R (R (R Z5456 u29 29) u93 93) u102 102),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2312 45),(R Z7098 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z542 107),Z5050,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1578 27),Z5756,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2518 113),(R Z7330 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R (R Z6626 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2712 113),Z7466,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3716⟩⟩,⟨⟨⟨Z150,Z4232,Z150,Z150⟩,⟨Z1134,Z5294,Z1134,Z1134⟩,⟨(R u43 Z2213 43),Z6939,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2964,(R (R Z7711 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z388 72),Z4931,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R Z5603 u29 29) u93 93),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u45 Z2331 45),Z7194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u92 Z605 92),(R Z5072 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1656 92),Z5777,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2551 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩,⟨⟨Z936,(R Z5179 u78 78),Z936,Z936⟩,⟨Z1950,(R Z6764 u16 16),Z1950,Z1950⟩,⟨Z2757,(R Z7531 u30 30),Z2757,Z2757⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R Z5214 u102 102),Z1021,Z1021⟩,⟨Z2047,Z6810,Z2047,Z2047⟩,⟨(R u87 Z2817 87),(R (R Z7587 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4524 u29 29) u93 93) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1183 87),(R (R Z5367 u29 29) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2241 107),Z6977,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z437 65),Z4989,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R (R Z5712 u29 29) u93 93),Z1350,Z1350⟩,⟨Z2435,Z7270,Z2435,Z2435⟩,Z3352⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5117 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,Z5859,Z1772,Z1772⟩,⟨(R u113 Z2617 113),Z7412,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1065 u23 23),(R (R Z5259 u29 29) u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u72 Z2082 72),Z6869,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2847,(R Z7634 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R Z271 u8 8),Z4554,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1212,Z5386,Z1212,Z1212⟩,⟨(R u107 Z2277 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3105⟩,⟨⟨Z495,Z5017,Z495,Z495⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5739 u29 29) u93 93),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u49 Z2505 49),(R Z7304 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩,⟨⟨(R u72 Z812 72),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1833,(R Z6368 u30 30),Z1833,Z1833⟩,⟨Z2666,Z7440,Z2666,Z2666⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4161 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5279,Z1114,Z1114⟩,⟨Z2176,(R Z6921 u16 16),Z2176,Z2176⟩,⟨(R Z2888 u128 128),Z7667,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R Z4912 u78 78),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u87 Z1236 87),(R (R Z5462 u29 29) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z2316 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3191⟩,⟨⟨(R u107 Z556 107),(R Z5057 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R Z5761 u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2523 49),(R Z7335 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨Z894,(R (R Z5165 u78 78) u102 102),Z894,Z894⟩,⟨Z1879,(R Z6715 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4270 u29 29) u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R u43 Z2222 43),Z6947,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2972 u60 60),(R Z7771 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z392 72),Z4936,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1307,(R Z5609 u102 102),Z1307,Z1307⟩,⟨(R u45 Z2335 45),Z7215,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3237⟩,⟨⟨Z613,(R Z5079 u78 78),Z613,Z613⟩,⟨Z1665,Z5782,Z1665,Z1665⟩,⟨(R u113 Z2555 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩,⟨⟨(R Z986 u91 91),(R Z5186 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1962,(R (R Z6770 u16 16) u30 30),Z1962,Z1962⟩,⟨Z2771,Z7539,Z2771,Z2771⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5221,Z1025,Z1025⟩,⟨Z2051,Z6824,Z2051,Z2051⟩,⟨Z2821,(R Z7600 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4533 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1189 87),(R (R Z5372 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2246 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7814 u64 64) u128 128),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z455,(R (R (R Z5004 u29 29) u93 93) u102 102),Z455,Z455⟩,⟨(R u27 Z1371 27),(R (R Z5720 u29 29) u93 93),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3372⟩,⟨⟨(R Z747 u16 16),(R Z5121 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R Z6068 u30 30),Z1781,Z1781⟩,⟨(R Z2649 u60 60),Z7421,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),(R (R Z5264 u29 29) u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2092,(R (R Z6880 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2856,(R Z7653 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4582,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1223 u23 23),Z5403,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2300 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z506 u78 78),(R Z5031 u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1560,(R (R Z5745 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u113 Z2509 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩,⟨⟨Z822,(R Z5151 u78 78),Z822,Z822⟩,⟨Z1850,(R Z6458 u30 30),Z1850,Z1850⟩,⟨(R u124 Z2672 124),(R Z7455 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4170 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,Z5284,Z1126,Z1126⟩,⟨Z2199,(R Z6927 u16 16),Z2199,Z2199⟩,⟨(R Z2892 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4916 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1241 72),Z5479,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2323 109),(R Z7176 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3204⟩,⟨⟨(R Z587 u16 16),(R Z5063 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5767 u102 102),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2527 49),(R Z7341 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩,⟨⟨Z921,(R (R Z5170 u78 78) u102 102),Z921,Z921⟩,⟨Z1885,(R Z6722 u30 30),Z1885,Z1885⟩,⟨Z2731,(R (R Z7488 u64 64) u128 128),Z2731,Z2731⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4318,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1143,Z5308,Z1143,Z1143⟩,⟨(R u107 Z2226 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2978,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z396 72),Z4947,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨(R u45 Z2339 45),(R Z7229 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z627 45),(R Z5083 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5789 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,(R Z7377 u16 16),Z2575,Z2575⟩,Z3560⟩,⟨⟨Z993,Z5195,Z993,Z993⟩,⟨Z1967,Z6781,Z1967,Z1967⟩,⟨(R Z2781 u102 102),(R (R Z7560 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1002,Z5202,Z1002,Z1002⟩,⟨Z2017,(R (R Z6792 u64 64) u128 128),Z2017,Z2017⟩,⟨(R Z2786 u102 102),Z7571,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4428 u29 29) u93 93),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1175 87),(R Z5344 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2232 107),Z6966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4980 u29 29) u93 93),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1338,Z5645,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7247 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3322⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1742,Z5806,Z1742,Z1742⟩,⟨(R u49 Z2591 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1030 92),Z5240,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2060,(R Z6850 u30 30),Z2060,Z2060⟩,⟨(R u87 Z2833 87),Z7608,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z256,(R (R Z4538 u29 29) u93 93),Z256,Z256⟩,⟨(R u87 Z1194 87),Z5377,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2270 107),(R Z7006 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z471,(R (R Z5010 u29 29) u93 93),Z471,Z471⟩,⟨(R u92 Z1450 92),(R (R (R Z5728 u29 29) u93 93) u102 102),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2484 u128 128),(R Z7295 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3382⟩,⟨⟨Z774,(R (R (R Z5139 u29 29) u78 78) u93 93),Z774,Z774⟩,⟨(R u43 Z1802 43),(R Z6272 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2654 u60 60),Z7427,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,Z5270,Z1099,Z1099⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6908 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z328 72),Z4696,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u87 Z1228 87),Z5442,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 Z2309 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3163⟩,⟨⟨(R u43 Z519 43),Z5042,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5753 u102 102),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7325 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5157 u78 78) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4210 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R Z5291 u102 102),Z1131,Z1131⟩,⟨Z2205,Z6934,Z2205,Z2205⟩,⟨Z2942,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z385 72),Z4924,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1254,(R (R (R Z5600 u29 29) u93 93) u102 102),Z1254,Z1254⟩,⟨(R u109 Z2328 109),Z7189,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨(R u92 Z597 92),(R Z5068 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5773,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨Z932,(R Z5176 u78 78),Z932,Z932⟩,⟨(R u45 Z1892 45),(R Z6732 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,(R Z7503 u30 30),Z2750,Z2750⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1017 92),Z5209,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2043,(R (R Z6805 u64 64) u128 128),Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R (R Z7577 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4515 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1179 87),(R (R Z5364 u29 29) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2238 107),(R Z6973 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,(R Z7791 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z405 72),Z4984,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u92 Z1347 92),(R (R (R Z5709 u29 29) u93 93) u102 102),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7263 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3328⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5096 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,(R Z5834 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4050 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨(R Z2071 u8 8),Z6858,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2843,Z7628,Z2843,Z2843⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4548 u29 29) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u87 Z1198 87),Z5383,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7012,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z7850 u64 64) u128 128),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z478,Z5014,Z478,Z478⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5734 u29 29) u93 93),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u49 Z2491 49),(R Z7300 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3390⟩,⟨⟨Z809,(R (R (R Z5143 u29 29) u78 78) u93 93),Z809,Z809⟩,⟨(R u107 Z1819 107),(R Z6316 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2662 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4158 u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5275,Z1107,Z1107⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,Z7664,Z2879,Z2879⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4908 u78 78),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1232 87),(R (R Z5458 u29 29) u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 Z2313 109),(R Z7109 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z545 107),Z5052,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1579 27),Z5757,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2519 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R (R Z6628 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3718⟩⟩,⟨⟨⟨Z161,Z4237,Z161,Z161⟩,⟨Z1136,Z5296,Z1136,Z1136⟩,⟨(R u43 Z2214 43),Z6942,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,(R (R Z7729 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z389 72),Z4932,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1304 u91 91),(R (R Z5604 u29 29) u93 93),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2332 45),Z7198,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u92 Z608 92),(R Z5075 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1657 92),Z5778,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2552 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩,⟨⟨(R Z959 u23 23),(R Z5181 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1955,(R Z6765 u16 16),Z1955,Z1955⟩,⟨Z2762,(R Z7532 u30 30),Z2762,Z2762⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5215,Z1022,Z1022⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,⟨Z2818,(R Z7597 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4528 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R (R Z5368 u29 29) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7797,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4990,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,(R (R Z5713 u29 29) u93 93),Z1351,Z1351⟩,⟨(R Z2456 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3353⟩,⟨⟨Z724,(R Z5118 u78 78),Z724,Z724⟩,⟨(R Z1778 u102 102),Z5862,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2626,(R Z7414 u30 30),Z2626,Z2626⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1067 u29 29),(R (R (R Z5260 u29 29) u93 93) u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2083,(R (R Z6873 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2850,Z7635,Z2850,Z2850⟩⟩,⟨⟨(R Z273 u8 8),(R Z4558 u102 102),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1214,Z5389,Z1214,Z1214⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7030 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u45 Z3108 45)⟩,⟨⟨Z500,Z5019,Z500,Z500⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R Z5741 u29 29) u93 93),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u113 Z2506 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨Z813,(R Z5148 u78 78),Z813,Z813⟩,⟨Z1837,(R Z6416 u30 30),Z1837,Z1837⟩,⟨(R u124 Z2668 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4162 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1122,Z5280,Z1122,Z1122⟩,⟨Z2177,(R (R Z6923 u16 16) u30 30),Z2177,Z2177⟩,⟨Z2889,Z7669,Z2889,Z2889⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4913 u78 78) u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R (R Z5463 u29 29) u93 93),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u109 Z2317 109),(R Z7173 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3193⟩,⟨⟨(R Z559 u91 91),(R Z5058 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1607 87),(R Z5763 u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2524 49),(R Z7336 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨Z904,(R (R Z5166 u78 78) u102 102),Z904,Z904⟩,⟨Z1880,Z6717,Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z7484,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4272 u29 29) u93 93),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨(R u43 Z2223 43),(R Z6950 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2973 124),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z393 72),(R (R Z4941 u29 29) u93 93),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1315,Z5610,Z1315,Z1315⟩,⟨(R u45 Z2336 45),(R Z7218 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3252⟩,⟨⟨Z618,(R (R Z5080 u78 78) u102 102),Z618,Z618⟩,⟨(R u92 Z1668 92),Z5784,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨Z989,(R Z5188 u78 78),Z989,Z989⟩,⟨Z1964,(R Z6773 u16 16),Z1964,Z1964⟩,⟨Z2773,Z7542,Z2773,Z2773⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1026 92),(R (R Z5236 u29 29) u93 93),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2052,(R (R Z6828 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R Z7601 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4534 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),Z5373,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2247 43),(R Z7002 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7816 u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z459,(R (R Z5005 u29 29) u93 93),Z459,Z459⟩,⟨(R (R u27 Z1381 27) u28 28),(R (R Z5723 u29 29) u93 93),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3373⟩,⟨⟨(R Z749 u16 16),(R Z5122 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1782 u102 102),(R (R Z6100 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2650 u60 60),(R (R Z7422 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4138 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u93 93),(R (R Z5266 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u72 Z2093 72),(R (R Z6882 u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,(R Z7654 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u23 23),Z5408,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u45 Z2301 45),(R Z7053 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z508 u78 78),(R Z5032 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1563,(R (R Z5746 u29 29) u93 93),Z1563,Z1563⟩,⟨(R u113 Z2510 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3451⟩,⟨⟨(R u72 Z823 72),(R Z5152 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1853,(R Z6460 u30 30),Z1853,Z1853⟩,⟨Z2673,(R Z7456 u30 30),Z2673,Z2673⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4172 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R Z5285 u102 102),Z1127,Z1127⟩,⟨Z2201,(R Z6928 u16 16),Z2201,Z2201⟩,⟨Z2893,Z7683,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z381 72),(R Z4917 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u72 Z1243 72),Z5495,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2324 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5064 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1625,Z5768,Z1625,Z1625⟩,⟨(R u49 Z2528 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨Z922,(R (R Z5171 u78 78) u102 102),Z922,Z922⟩,⟨Z1886,Z6723,Z1886,Z1886⟩,⟨Z2734,Z7489,Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4326 u29 29) u93 93),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1144,Z5309,Z1144,Z1144⟩,⟨(R u107 Z2227 107),Z6959,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2979,(R Z7782 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z397 72),Z4948,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5615,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2356 109),Z7234,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z631 45),(R Z5084 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3566⟩,⟨⟨Z995,(R (R Z5197 u29 29) u93 93),Z995,Z995⟩,⟨Z1969,(R Z6784 u30 30),Z1969,Z1969⟩,⟨Z2782,(R (R Z7563 u64 64) u128 128),Z2782,Z2782⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5203,Z1005,Z1005⟩,⟨Z2018,Z6794,Z2018,Z2018⟩,⟨Z2787,Z7573,Z2787,Z2787⟩⟩,⟨⟨Z187,Z4452,Z187,Z187⟩,⟨(R u87 Z1176 87),Z5346,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2987 124),(R Z7787 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z402 72),Z4981,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u92 Z1344 92),Z5646,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7257 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3324⟩,⟨⟨Z676,(R Z5093 u78 78),Z676,Z676⟩,⟨Z1748,(R Z5819 u102 102),Z1748,Z1748⟩,⟨(R u113 Z2602 113),Z7399,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z1031,Z5241,Z1031,Z1031⟩,⟨Z2061,(R Z6851 u30 30),Z2061,Z2061⟩,⟨Z2834,(R (R Z7611 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z265,(R (R Z4539 u29 29) u93 93),Z265,Z265⟩,⟨(R u87 Z1195 87),Z5378,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7007 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7839 u64 64) u128 128),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z472,(R (R Z5011 u29 29) u93 93),Z472,Z472⟩,⟨(R u92 Z1451 92),(R (R (R Z5730 u29 29) u93 93) u102 102),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2485 u128 128),(R Z7296 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3384⟩,⟨⟨Z775,(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),Z775,Z775⟩,⟨Z1807,(R Z6280 u16 16),Z1807,Z1807⟩,⟨(R u124 Z2659 124),Z7429,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4154 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5271,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6913,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,Z7660,Z2870,Z2870⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4704,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1229 87),(R (R Z5454 u29 29) u93 93),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2310 45),Z7070,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5043,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1571 u78 78),Z5754,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2516 113),(R Z7327 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z7463,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3713⟩⟩,⟨⟨⟨Z139,(R (R Z4212 u29 29) u93 93),Z139,Z139⟩,⟨Z1132,Z5292,Z1132,Z1132⟩,⟨Z2206,(R Z6937 u30 30),Z2206,Z2206⟩,⟨Z2946,Z7707,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4926 u29 29) u93 93),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1279 u29 29),(R (R Z5601 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2329,Z7190,Z2329,Z2329⟩,(R Z3210 u128 128)⟩,⟨⟨(R u92 Z599 92),(R Z5069 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5774,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩,⟨⟨Z933,(R Z5177 u78 78),Z933,Z933⟩,⟨(R u109 Z1931 109),Z6760,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2751,Z7507,Z2751,Z2751⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R (R Z5211 u29 29) u93 93),Z1018,Z1018⟩,⟨Z2044,Z6806,Z2044,Z2044⟩,⟨Z2815,(R Z7579 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4516 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),(R (R (R Z5365 u29 29) u93 93) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2239 107),Z6974,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2991,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),Z4985,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1348 92),(R (R Z5710 u29 29) u93 93),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3339⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5098 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,Z5839,Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4078 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5246,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R Z2072 u8 8),(R (R Z6862 u64 64) u128 128),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2844,(R (R Z7629 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4550 u29 29) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u87 Z1199 87),Z5384,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2275 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R Z7851 u64 64) u128 128),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5736 u29 29) u93 93),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u49 Z2495 49),(R Z7301 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3415⟩,⟨⟨Z810,(R (R (R Z5144 u29 29) u78 78) u93 93),Z810,Z810⟩,⟨(R u107 Z1827 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2663 124),(R Z7435 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4159 u78 78) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z5276,Z1108,Z1108⟩,⟨Z2155,(R Z6919 u16 16),Z2155,Z2155⟩,⟨Z2882,Z7665,Z2882,Z2882⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5459 u29 29) u93 93),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u109 Z2314 109),(R Z7141 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u107 Z547 107),Z5053,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,Z5759,Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R Z7332 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R Z6669 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2714 113),Z7474,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4239,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,Z5298,Z1137,Z1137⟩,⟨(R u43 Z2216 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2968 u60 60),(R (R Z7732 u64 64) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z390 72),Z4933,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1305 u93 93),(R (R Z5606 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2333 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u92 Z610 92),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1662 92),Z5779,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2553 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3525⟩,⟨⟨(R u87 Z968 87),(R Z5182 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1956,(R Z6766 u16 16),Z1956,Z1956⟩,⟨Z2764,(R Z7534 u30 30),Z2764,Z2764⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1023 92),Z5216,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2049,(R Z6820 u30 30),Z2049,Z2049⟩,⟨Z2819,(R Z7598 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4530 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R (R Z5369 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2243 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),Z7810,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5002 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5715 u29 29) u93 93),Z1353,Z1353⟩,⟨(R Z2457 u16 16),(R (R Z7282 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩,⟨⟨Z738,(R (R Z5119 u78 78) u102 102),Z738,Z738⟩,⟨(R Z1779 u102 102),Z5868,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2628,Z7415,Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5262 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u72 Z2084 72),(R (R Z6877 u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2852,Z7639,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z276 72),Z4566,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1219,(R Z5392 u102 102),Z1219,Z1219⟩,⟨(R u45 Z2298 45),Z7032,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z501,Z5020,Z501,Z501⟩,⟨Z1556,(R (R Z5742 u29 29) u93 93),Z1556,Z1556⟩,⟨(R u113 Z2507 113),(R Z7307 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3436⟩,⟨⟨(R u72 Z820 72),(R (R Z5149 u78 78) u102 102),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1841,(R (R Z6446 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u124 Z2669 124),(R Z7453 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1123,Z5281,Z1123,Z1123⟩,⟨Z2178,(R Z6924 u16 16),Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R (R Z7672 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4914 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u72 Z1239 72),(R Z5473 u102 102),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2320 109),(R Z7174 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3202⟩,⟨⟨Z565,(R Z5060 u78 78),Z565,Z565⟩,⟨Z1608,(R Z5764 u102 102),Z1608,Z1608⟩,⟨(R u49 Z2525 49),(R Z7338 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩,⟨⟨Z906,(R (R Z5167 u78 78) u102 102),Z906,Z906⟩,⟨Z1882,Z6718,Z1882,Z1882⟩,⟨(R u113 Z2725 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4274,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨(R u43 Z2224 43),Z6951,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2975 124),(R Z7776 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z394 72),Z4943,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1316,Z5611,Z1316,Z1316⟩,⟨(R u45 Z2337 45),Z7223,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z622 45),(R Z5081 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1675 u128 128),Z5785,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2557 113),(R Z7375 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3550⟩,⟨⟨Z990,(R Z5189 u78 78),Z990,Z990⟩,⟨Z1965,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1965,Z1965⟩,⟨Z2775,(R (R Z7545 u64 64) u128 128),Z2775,Z2775⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5237,Z1027,Z1027⟩,⟨Z2054,Z6835,Z2054,Z2054⟩,⟨(R u87 Z2823 87),(R Z7602 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4535 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1191 87),(R Z5374 u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2249 43),(R Z7003 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7817 u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z460,(R (R Z5006 u29 29) u93 93),Z460,Z460⟩,⟨(R (R u27 Z1382 27) u28 28),(R (R Z5724 u29 29) u93 93),(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨Z2479,(R (R Z7292 u64 64) u128 128),Z2479,Z2479⟩,Z3375⟩,⟨⟨Z756,(R Z5123 u78 78),Z756,Z756⟩,⟨Z1784,(R Z6236 u16 16),Z1784,Z1784⟩,⟨Z2651,Z7423,Z2651,Z2651⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5267 u29 29) u93 93),Z1095,Z1095⟩,⟨(R u72 Z2094 72),(R Z6892 u30 30),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2861 u64 64),(R Z7655 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4632 u102 102),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R Z5432 u29 29) u93 93),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u45 Z2306 45),(R Z7054 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z510 u78 78),(R Z5034 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5748 u29 29) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2511 113),(R Z7320 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩,⟨⟨(R Z826 u78 78),(R Z5153 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1856,(R (R Z6530 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u124 Z2674 124),(R Z7457 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4174 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z5286 u102 102),Z1128,Z1128⟩,⟨Z2202,(R Z6930 u16 16),Z2202,Z2202⟩,⟨(R u49 Z2902 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4919 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1244 72),Z5502,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2325 109),(R Z7180 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5065 u78 78) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5769,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2529 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩,⟨⟨Z928,(R Z5172 u78 78),Z928,Z928⟩,⟨Z1887,Z6724,Z1887,Z1887⟩,⟨Z2742,(R Z7492 u30 30),Z2742,Z2742⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4328 u29 29) u93 93),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1145,Z5312,Z1145,Z1145⟩,⟨(R u107 Z2228 107),(R Z6962 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2983 124),(R Z7783 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z398 72),Z4953,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u92 Z1334 92),Z5616,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2358 109),(R (R Z7237 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨(R u45 Z633 45),(R Z5086 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5798,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩,⟨⟨Z996,Z5198,Z996,Z996⟩,⟨Z1996,Z6785,Z1996,Z1996⟩,⟨(R Z2783 u102 102),Z7567,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27926 ok27926)
