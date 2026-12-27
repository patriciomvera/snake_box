import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1693419988264484952) (lf 1153024870645727282) (lf 57349)) (node (lf 125905424130181) (lf 954873081829687368) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 123159127523406) (lf 17114325179) (lf 17114325179)) (node (lf 1810643) (lf 8707709956493916209164) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454791) (lf 3490079) (lf 1153029269497610302) (lf 92918464454791)) (node (lf 12550774955) (lf 7600815249972386922526) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 1062965521945559082) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 9002749779680795328532) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3162467) (lf 10671480967) (lf 10671480967)) (node (lf 167133284016168) (lf 900812292504485928) (lf 167133284016168) (lf 167133284016168)) (node (lf 1695823) (lf 6493893499862860808200) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1062950678135930916) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876937) (lf 14228414548) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1153025967338799112) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1153019372550635562) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1335443) (lf 141304358985975) (lf 140750106329148) (lf 1335443)) (node (lf 127004935774343) (lf 116557897203796) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575609) (lf 1004399483054063624) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 1153052355886694412) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399556) (lf 3326251) (lf 9003056057440805912656) (lf 7379454317793767399556)) (node (lf 130304812884139) (lf 7084387480700872769566) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013001) (lf 1062965522482430002) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 882806691967041556) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3342703) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030800529) (lf 1080956277599633448) (lf 132503030800529) (lf 132503030800529)) (node (lf 8191291231262545068174) (lf 6936714436824497684488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 9002893903664964468772) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12550627475) (lf 756691608480841758) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 7600959383852160712768) (lf 33539064487979) (lf 33539064487979)) (node (lf 778263) (lf 6936615359831718608908) (lf 778263) (lf 778263)) (node (lf 132507057856721) (lf 7674647272159237783600) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074084997) (lf 1157564758318907584) (lf 1071984267011932264) (lf 11074084997)) (node (lf 57727649128457) (lf 7379454317788934766616) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 950362885400789012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7231916388498450808846) (lf 1843297) (lf 1843297))) (node (node (lf 1207006482449645572) (lf 3440961) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8707709974640019669132) (lf 7822338308443889827870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 1044951124644003900) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 8781713109969049321492) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 1080976072298594380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716473473078771784) (lf 6567833598545164107784) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1080994217999302828) (lf 6936768496512700645414) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10551960965571011592206) (lf 927833891879370792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029098) (lf 9371954901322555981888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023623) (lf 9002749775282748817420) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 1153024870511509552) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 8781532987974186729532) (lf 11208302727)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 140748494888996) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 1153025967741452302) (lf 1892581) (lf 1892581))) (node (node (lf 13758472325) (lf 3293521) (lf 13758472325) (lf 13758472325)) (node (lf 16040583339) (lf 94569275260968) (lf 16040583339) (lf 16040583339)) (node (lf 112713566560397) (lf 140753059340392) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 6936768495413189017636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893319) (lf 13087522846) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091763) (lf 105565330604086) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 936849886690279432) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 8781496947082539794470) (lf 16175194319) (lf 16175194319))) (node (node (lf 1843345) (lf 954865385248292922) (lf 1843345) (lf 1843345)) (node (lf 35738356211743) (lf 13422755912) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368537) (lf 828760197366693900) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 8781695110963702595632) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548875) (lf 17114816755) (lf 8560226096787239862322) (lf 548875)) (node (lf 1026913085091496068) (lf 13422952520) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551833759) (lf 139652204838996) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827019) (lf 8560145011103226118156) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454789) (lf 3227941) (lf 1153051259730493502) (lf 92918464454789)) (node (lf 129205167038635) (lf 756691606870229022) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 140752455024682) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1153012774004375572) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3178857) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460909) (lf 918826691014000680) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 8781289765007005958152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 7010609514903689986084) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416393353) (lf 1144037461594194016) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719529) (lf 8265006138411358617658) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 8707800026287440527368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 1153024870108856362) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 872488965) (lf 141304358887615) (lf 140750240546878) (lf 872488965)) (node (lf 127005875298439) (lf 15033565280) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 140752454746120) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843421) (lf 1153002877996924942) (lf 1843421) (lf 1843421))) (node (node (lf 2885804043) (lf 3309873) (lf 9003083079038570184784) (lf 2885804043)) (node (lf 130304007577765) (lf 7379562407478526738462) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 116011094704188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1098979474081218580) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 139649252048936) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 8781388844198808289288) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 8781587017975575740452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1548443) (lf 900806796556959774) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550600218) (lf 8265060184905422045248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 828743704692031500) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 882806693846089776) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 140753327554668) (lf 11074183301)) (node (lf 128104447402149) (lf 819749700382408728) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 140751649538068) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 9002803819577788989454) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 147339658502148) (lf 3178821) (lf 147339658502148) (lf 147339658502148)) (node (lf 11879669903) (lf 8265069173412979130398) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162629) (lf 1098994320172548156) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876947) (lf 3473791) (lf 10268876947) (lf 10268876947)) (node (lf 3422855189) (lf 131952939040880) (lf 3422855189) (lf 3422855189)) (node (lf 114912858316945) (lf 7231916385199915925512) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503521126143666995278) (lf 1153018272770555942) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671579279) (lf 11275468840) (lf 10671579279) (lf 10671579279)) (node (lf 9224227823600260169882) (lf 139650862661696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 6936723446222775697420) (lf 6510288981) (lf 6510288981)) (node (lf 16846348531) (lf 7674728336952530599984) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 8781587031169715273788) (lf 11208417415)) (node (lf 128105521160329) (lf 8265096191712208519192) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 1004399485067329574) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 9002947934765865107470) (lf 1925351) (lf 1925351))) (node (node (lf 1215988393071165446) (lf 3424599) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16040386703) (lf 7084387486198430908456) (lf 16040386703) (lf 16040386703)) (node (lf 130306960662733) (lf 140753462091886) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 8560081973902582349860) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 1098979473275912200) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 8560226090190170095654) (lf 16040911055) (lf 16040911055))) (node (node (lf 303139) (lf 1144016569598197818) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 113263388508236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 846777894411141132) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8121147447) (lf 1153051258790969392) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204357) (lf 16846250171) (lf 1153055656971763762) (lf 1204357)) (node (lf 10847144912192706764834) (lf 1080976070419546188) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356260913) (lf 139653010145376) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403))) (node (node (lf 110511187435657) (lf 3211559) (lf 1153035866970128452) (lf 110511187435657)) (node (lf 97318390292645) (lf 1008900885134966814) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 950367285326413872) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 7674638249566820237332) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956873) (lf 3342697) (lf 9731956873) (lf 9731956873)) (node (lf 11879653521) (lf 927833890268758056) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 6493920521460625080328) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 9002857874867945439268) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959676955) (lf 17047249022) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897448) (lf 112162668904506) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 1153049057083326472) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8560226092389193351210) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1409392645) (lf 9445881518900173848766) (lf 1098986073566904388) (lf 1409392645)) (node (lf 22542605918217) (lf 1144046256412147824) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 950357387305697292) (lf 565315) (lf 565315)) (node (lf 794719) (lf 7231862345302922264590) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3359031) (lf 1153051262549065832) (lf 11476770955)) (node (lf 103915460010125) (lf 864777997927317534) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 116012436881488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 9002857866071852417044) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 12886310976) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 828753600028393480) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 8781713118765142343716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810581) (lf 1080950781652107294) (lf 1810581) (lf 1810581)) (node (lf 103916399648923) (lf 8265069192104676802624) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 1153002877862707212) (lf 2023641) (lf 2023641)) (node (lf 141303419117745) (lf 1071957878195994672) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1105927) (lf 3293443) (lf 7231979464182001549372) (lf 1105927)) (node (lf 101716168335497) (lf 8855256894083166552088) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377247941) (lf 950356289404665892) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821457) (lf 140749837549582) (lf 17248821457) (lf 17248821457))) (node (node (lf 11610988683) (lf 3342661) (lf 11610988683) (lf 11610988683)) (node (lf 16040468647) (lf 116558836432926) (lf 16040468647) (lf 16040468647)) (node (lf 59928551661581) (lf 140752455172156) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 7231871364596804927524) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408773) (lf 1179715) (lf 14295408773) (lf 14295408773)) (node (lf 7852236837) (lf 7084387493895012302902) (lf 7852236837) (lf 7852236837)) (node (lf 132505178595473) (lf 1153018270757289992) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735787) (lf 846777896155971622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302673) (lf 113261241565262) (lf 1302673) (lf 1302673)) (node (lf 106115557187757) (lf 8855355999663247949896) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288969) (lf 828759097855049740) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 9002893910262034235440) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133852209159) (lf 3293455) (lf 1153049060572987452) (lf 40133852209159)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 950356289807319082) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1153052356020912142) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 9371783751342576058408) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130305886822541) (lf 6493884492663606050824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461608) (lf 6936777502612443775012) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1253401) (lf 102265521111098) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 113261912113206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 7674692286165279014920) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1153052357631524902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351843) (lf 954868683783176256) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 8855446073854818779212) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 1044936278015803404) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 882806693980307506) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 1044938479991849020) (lf 1597575)) (node (lf 12282306727) (lf 1008919575893114958) (lf 12282306727) (lf 12282306727)) (node (lf 175926223028272) (lf 116009886015530) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056347) (lf 1153035863212032012) (lf 2056347) (lf 2056347))) (node (node (lf 7379382255801213173892) (lf 3162411) (lf 1153051260133146692) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 8264961087021922041886) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 140752455073840) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 7674647256766074994708) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940559) (lf 3309933) (lf 14026940559) (lf 14026940559)) (node (lf 97318390276241) (lf 9371900844932887904296) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 1153002877594271752) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 9002866882067200196644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1532059) (lf 1008889889079164952) (lf 1532059) (lf 1532059)) (node (lf 105565532782744) (lf 123157785346106) (lf 105565532782744) (lf 105565532782744)) (node (lf 9003002017000365523092) (lf 6051171644292049518604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 1153051258388316202) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 4630683653) (lf 141304291786976) (lf 1071971072872398928) (lf 4630683653)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 950340894765252622) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 6936723447322287325198) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3391803) (lf 1153052362329145452) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 7600959365160463040542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 134154580066420) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 8781587009179482718228) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 1080973873275338824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 1153012773199069192) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152620) (lf 1153055656032239652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12684796045) (lf 819747500822282280) (lf 12684796045) (lf 12684796045)) (node (lf 138001528610987) (lf 116561118134336) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 7231862344203410636812) (lf 1728663) (lf 1728663)) (node (lf 9445818464107209818288) (lf 7674692308155511570480) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 1153025970828460092) (lf 2617434119)) (node (lf 97318121808009) (lf 7600923333064909127704) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 950362886474530852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 8707709957593427836942) (lf 876647) (lf 876647))) (node (node (lf 11611021453) (lf 3359055) (lf 11611021453) (lf 11611021453)) (node (lf 12819194023) (lf 131951999451166) (lf 12819194023) (lf 12819194023)) (node (lf 114912724082885) (lf 1098994320709419076) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820840) (lf 7674611236765148987428) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1677910023) (lf 837759151492251678) (lf 1677910023) (lf 1677910023)) (node (lf 34638307680295) (lf 7379562420672666271798) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 1153019370268934152) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 7231970444888118886438) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253521) (lf 1080963975791640630) (lf 1253521) (lf 1253521)) (node (lf 1564735) (lf 8855365006862502707272) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 8560081960708442816524) (lf 5973286937) (lf 5973286937)) (node (lf 134706416615636) (lf 8781587024572645507120) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9740205152082650513412) (lf 3490073) (lf 1153052359107919932) (lf 9740205152082650513412)) (node (lf 1342130966965346338) (lf 6862945487022662680606) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 57729796874309) (lf 950363986388828202) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 828752501322055700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671497359) (lf 3473761) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 7674476113383164837896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992018976014504) (lf 1153019372147982372) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1261056275853246472) (lf 1008911880586788928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015642742935) (lf 8855446061760190873654) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 1153024867827154952) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 8560081977201117233194) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 12886081600) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 1144026463994839116) (lf 12819325111) (lf 12819325111)) (node (lf 614427) (lf 140749837533196) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 140749837844530) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90117) (lf 1693419988130267224) (lf 8707718984583891894322) (lf 90117)) (node (lf 774711505958748292) (lf 1008916277358231624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551866527) (lf 9371954909019137376334) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 8781496932788888633356) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499207) (lf 3522847) (lf 8707800055974254477374) (lf 110510650499207)) (node (lf 11611234443) (lf 7822176178857304195102) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1071972721200316458) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 1153011674492731412) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892706439) (lf 3195235) (lf 13892706439) (lf 13892706439)) (node (lf 167133284139057) (lf 9371846801737359360040) (lf 167133284139057) (lf 167133284139057)) (node (lf 44535523106831) (lf 828740405888663560) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255266859) (lf 1071957877390688292) (lf 8255266859) (lf 8255266859))) (node (node (lf 12416393365) (lf 123156242038880) (lf 12416393365) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 9372026953419035902006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 7674728314962298044424) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1098979475557613610) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 882809992917844030) (lf 1597587)) (node (lf 12282290311) (lf 14228258900) (lf 12282290311) (lf 12282290311)) (node (lf 106115557171377) (lf 122607895642120) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820749) (lf 1153055654421626892) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3178801) (lf 1153049061915164752) (lf 1138699)) (node (lf 130303739125901) (lf 8264979101420431556638) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1098994319501459506) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 936849887495585812) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 9372026945722454507560) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125297806) (lf 7231862342004387381256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639371844329750604) (lf 1153029267752779812) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 12550627467) (lf 819742003264143390) (lf 12550627467) (lf 12550627467)) (node (lf 34638576115755) (lf 8265042170506912530496) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 8781289767206029213708) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 1153019372953288752) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221568645) (lf 141303352131776) (lf 140753059119208) (lf 13221568645)) (node (lf 97318121824421) (lf 7527028270378879615000) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 950367283447365652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 7674638246268285353998) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8707709976289488437388) (lf 8265060166213724373022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634004080183119200394) (lf 1062965523153518652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1153051256911921172) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704425491) (lf 3383707) (lf 5704425491) (lf 5704425491)) (node (lf 4094058533) (lf 1008919577772163150) (lf 4094058533) (lf 4094058533)) (node (lf 12396716473473078755400) (lf 828759097586614280) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 7010555472807673069606) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 954855489643642920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029082) (lf 131954281152576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1630359) (lf 1153011673955860492) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 7231979457584931782704) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 1153029269363392572) (lf 13355786375)) (node (lf 101716705222793) (lf 112160387203096) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 140751649669156) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 8781532962685419290638) (lf 1925349) (lf 1925349))) (node (node (lf 13758734477) (lf 3342673) (lf 13758734477) (lf 13758734477)) (node (lf 16040419471) (lf 11544100904) (lf 16040419471) (lf 16040419471)) (node (lf 130305886871693) (lf 140753059438696) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 7010555471708161441828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175639) (lf 1144003926154002462) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 9371810780636921724982) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 1044936277747367944) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718443) (lf 1153024869840420902) (lf 17114718443) (lf 17114718443))) (node (node (lf 1843393) (lf 1008908580776837178) (lf 1843393) (lf 1843393)) (node (lf 69823350956087) (lf 139651399532616) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 7674647252368028483596) (lf 15101272265) (lf 15101272265)) (node (lf 16443539668) (lf 9003056039848619868208) (lf 16443539668) (lf 16443539668))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816747) (lf 9002947954557074407474) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1144024266179592264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 131956428636256) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 9002866868873060663308) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499205) (lf 3309861) (lf 1153055657777070142) (lf 110510650499205)) (node (lf 12550758539) (lf 92369580261406) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147973) (lf 116010826203184) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 828755799856988180) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956877) (lf 3211625) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 112161460944936) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 9002650693891923230728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 8560136017098110894116) (lf 15906726091) (lf 15906726091))) (node (node (lf 14564139161) (lf 1335416) (lf 14564139161) (lf 14564139161)) (node (lf 101717107875993) (lf 105565599039546) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704738771141) (lf 8781587002582412951560) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 8707718980185845383210) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 936856486981271620) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1144037460319125600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559289) (lf 950340894631034892) (lf 17248559289) (lf 17248559289)) (node (lf 14832804045) (lf 6125057700878335901710) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033287691) (lf 3326257) (lf 1153052360450097232) (lf 5033287691)) (node (lf 103915728511117) (lf 7527136360068471586846) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560226109437932765320) (lf 116011228921918) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 140749837598740) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026940553) (lf 3506545) (lf 14026940553) (lf 14026940553)) (node (lf 7717969971) (lf 900819992575541302) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1153011673687425032) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 9002947946860493013028) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684845205) (lf 918821195066474526) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559987) (lf 8855355995265201438784) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 7231790286609372577804) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 936849889374634032) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1099009163311087726) (lf 13221666949)) (node (lf 101716705222823) (lf 11543969816) (lf 101716705222823) (lf 101716705222823)) (node (lf 112713432342661) (lf 140752454844436) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 1153018271159943182) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731940491) (lf 3195205) (lf 9731940491) (lf 9731940491)) (node (lf 16040468651) (lf 8855364983772758523934) (lf 16040468651) (lf 16040468651)) (node (lf 44535388872717) (lf 140750105501756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 828753601907441700) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3506559) (lf 14295408787) (lf 14295408787)) (node (lf 7852154917) (lf 16107536496) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595529) (lf 7674638242969750470664) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 828760199111524390) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12819095695) (lf 1144006673993547816) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 7600977402648716738632) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1153012773467504652) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 8560172052492199690288) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 1153035866433257532) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503777927) (lf 950362886608748582) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 8781695092272004923406) (lf 1990887) (lf 1990887))) (node (node (lf 1216014781350232070) (lf 3473751) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16040583311) (lf 7822257249148155150376) (lf 16040583311) (lf 16040583311)) (node (lf 121510062301325) (lf 140753864646772) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 9002803831672416895012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282224791) (lf 13087719478) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 140749837500424) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 1153035864956862502) (lf 17114718415) (lf 17114718415))) (node (node (lf 319523) (lf 900825488254632000) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 8265096220299510841420) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 855785093665898508) (lf 761939) (lf 761939)) (node (lf 8523800691) (lf 1153052358302613552) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1335429) (lf 1144052310303654074) (lf 855787295641944124) (lf 1335429)) (node (lf 10847144904496058220550) (lf 112159850692684) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047702576) (lf 16107110512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 8560226075896518934540) (lf 1728667) (lf 1728667))) (node (node (lf 110512261177481) (lf 3227943) (lf 8781695121958818873412) (lf 110512261177481)) (node (lf 103915728511147) (lf 11544018974) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595147913) (lf 1044957720908464176) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1153018271562596372) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015049) (lf 3178861) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686377) (lf 113260972589096) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 828743704423596040) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 1153024869706203172) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 819738704729260056) (lf 1302683) (lf 1302683)) (node (lf 105565532897432) (lf 8855364999165921312826) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406084) (lf 1153051256106614792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 9002947950159027896362) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 140750643200068) (lf 2483134469)) (node (lf 57727112241189) (lf 1179768) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 1098994316951322636) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7674584203072756809742) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3424567) (lf 1153052362060709992) (lf 13624254603)) (node (lf 130304812884133) (lf 105563719991326) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 127557510299752) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1153024868632461332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 918844286689706056) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 6936723444023752441864) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 9003074047650059616292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1548429) (lf 86871083253790) (lf 1548429) (lf 1548429)) (node (lf 138001394393267) (lf 8855365002464456196160) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777815) (lf 6125057699778824273932) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014928) (lf 1098979475960266800) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 8560145037491505184828) (lf 1006706695)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 1004399484933111844) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 7231970431693979353102) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13758472331) (lf 3375433) (lf 13758472331) (lf 13758472331)) (node (lf 12819243151) (lf 1008893186003435550) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114947140) (lf 140751649882174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 7674593222366639472676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954846693886673028) (lf 1597584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852236821) (lf 8855274924974350483510) (lf 7852236821) (lf 7852236821)) (node (lf 123709085556937) (lf 828760197098258440) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 855785095410728998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1581215) (lf 131952939237488) (lf 1581215) (lf 1581215)) (node (lf 12953559227) (lf 918844283200045128) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 6936768482219049484300) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 1153029268558086192) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 8781713131959281877052) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 10201530392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 950357389318963242) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1153055654555844622) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3375457) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369614) (lf 7379562412976084877352) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306960629901) (lf 828739306377019400) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 7010564478907416199204) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1261021641035644936) (lf 12483584058) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642841255) (lf 8855392018564662329398) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 8560136001704948105224) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 1153055656166457382) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368227) (lf 1008911879311720512) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 123158993305676) (lf 12953575607) (lf 12953575607)) (node (lf 680011) (lf 1062950676525318156) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 936849889508851762) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 1062952878501363772) (lf 1204363)) (node (lf 11342766215) (lf 1080977169931173966) (lf 11342766215) (lf 11342766215)) (node (lf 175926223011888) (lf 1004392885984198664) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224371956932425629850) (lf 1153049057351761932) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454313395251101828) (lf 3195179) (lf 1153052359644790852) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 8855256897381701435422) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 116010826219570) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 9002812830075578630164) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3342701) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030833321) (lf 8855446054063609479208) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532717199) (lf 6125057697579801018376) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1153025969217847332) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 1080947483117223960) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 6124958620587021942796) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 1153055656434892842) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4630814725) (lf 141304291786944) (lf 1098992670636671056) (lf 4630814725)) (node (lf 26940786647049) (lf 7600770210677578252312) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 950352989393338382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 7231871352502177021966) (lf 1827023) (lf 1827023))) (node (node (lf 7453250302387237781643) (lf 3195197) (lf 1153055660864077932) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 8265042151815214858270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 17181597880) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 9002947938064399990804) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 109962706485320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192781) (lf 828755799051681800) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 6567806593440074252326) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832607381) (lf 837761899331797032) (lf 14832607381) (lf 14832607381)) (node (lf 102816351084699) (lf 8855446067257749012544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 7674584201973245181964) (lf 1827015) (lf 1827015)) (node (lf 9445818464106941382832) (lf 8560136023695180660784) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 7674728343549600366652) (lf 4765048839)) (node (lf 128104984289445) (lf 8265006119719660945432) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 950373881590972452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843843) (lf 8781496933888400261134) (lf 843843) (lf 843843))) (node (node (lf 13758505101) (lf 3440975) (lf 13758505101) (lf 13758505101)) (node (lf 11476983951) (lf 10604183582) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323595) (lf 1098994321514725456) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 1153014974101405732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3691192343) (lf 864780749256523806) (lf 3691192343) (lf 3691192343)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 846777894142705672) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 7674692302657953431590) (lf 16175194343) (lf 16175194343))) (node (node (lf 1581209) (lf 12214992950) (lf 1581209) (lf 1581209)) (node (lf 35738356244535) (lf 113263120072776) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 8707655913298387664908) (lf 8120901657) (lf 8120901657)) (node (lf 16443654372) (lf 9002947953457562779696) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 79791760605869319544422404) (lf 3522841) (lf 1153055657642852412) (lf 79791760605869319544422404)) (node (lf 1342130965958639626) (lf 7084306415907579953182) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535120437257) (lf 950367284923760682) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 6936714443421567451156) (lf 1876069) (lf 1876069))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 9371810772940340330536) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132620) (lf 1152998479547695112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 846777896021753892) (lf 1925227) (lf 1925227))) (node (node (lf 10268893333) (lf 12886237248) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 1008906380142968886) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 7674701293364533772296) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1153018273038991402) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10773348921001831055364) (lf 1144019868133081152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911309471) (lf 139651667968076) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 7231970430594467725324) (lf 1007643) (lf 1007643)) (node (lf 1144050111280365750) (lf 7010609522600271380530) (lf 1144050111280365750) (lf 1144050111280365750)))))) (node (node (node (node (node (lf 90119) (lf 8523833459) (lf 9002866889763781591090) (lf 90119)) (node (lf 1026915284316102818) (lf 1080973871396290632) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819292319) (lf 139651802185806) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 1153024868095590412) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3178789) (lf 1153035866567475262) (lf 110511187370119)) (node (lf 15772000427) (lf 8264898036627138740254) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 1098994318964588586) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 828753600833699860) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892837519) (lf 3228003) (lf 13892837519) (lf 13892837519)) (node (lf 1369155863667154984) (lf 7822338313941447966760) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 61028331806735) (lf 6936615357632695353352) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 1098979475154960420) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094446217) (lf 15033720928) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 12214796342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 1153029265873731592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 140749837778986) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 7158066364012550996100) (lf 141304358985919) (lf 1044939579503476798) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1080987065535823968) (lf 15503646887) (lf 15503646887)) (node (lf 17248559293) (lf 950373879711924232) (lf 17248559293) (lf 17248559293)) (node (lf 15101305045) (lf 6493920524759159963662) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3211569) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 103915728511141) (lf 102265185058846) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 140751649783858) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 1062950677062189076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940557) (lf 3441009) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827363070096) (lf 11275272232) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125265038) (lf 7674584199774221926408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639370194860933196) (lf 8560226089090658467876) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1269909) (lf 837756401773658142) (lf 1269909) (lf 1269909)) (node (lf 34638576050203) (lf 8855337980866691924032) (lf 34638576050203) (lf 34638576050203)) (node (lf 581655) (lf 6051198665889813790732) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 846777896827060272) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 1071986466035187820) (lf 11074117765)) (node (lf 101716168335525) (lf 7822176175558769311768) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 1044951121959649300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 8560081961807954444302) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 147339658502154) (lf 3522881) (lf 147339658502154) (lf 147339658502154)) (node (lf 11879669927) (lf 112160789856286) (lf 11879669927) (lf 11879669927)) (node (lf 1679437) (lf 1062972120223285308) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1153055654958497812) (lf 16577781927) (lf 16577781927))) (node (node (lf 1677893637) (lf 3408255) (lf 1677893637) (lf 1677893637)) (node (lf 4094058517) (lf 1080977171810222158) (lf 4094058517) (lf 4094058517)) (node (lf 114912858317001) (lf 6936768480020026228744) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 7674638259462424887334) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399822) (lf 1008898685172187176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150619963546) (lf 12885884992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023575) (lf 6494001588452941152268) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 8560145030894435418160) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 8560226102284798001212) (lf 11208351879)) (node (lf 128105521225897) (lf 8265069170114444247064) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 140752454975524) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 1153029266276384782) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 8264961092519480180776) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323589) (lf 1099008065611399276) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 7231916400593078714404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 112161729380387) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957911) (lf 7822320307239519846454) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966728) (lf 1062950676256882696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 8560145025396877279270) (lf 16040943823) (lf 16040943823))) (node (node (lf 15101075609) (lf 102264246042682) (lf 15101075609) (lf 15101075609)) (node (lf 69823350956063) (lf 8265069198701746569292) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 9002812825677532119052) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 1153049059767681072) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 1153035865762168882) (lf 1106053)) (node (lf 1368103) (lf 927853683088670796) (lf 1368103) (lf 1368103)) (node (lf 9371810785588751548574) (lf 15033368672) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 1153025967607234572) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111941) (lf 3326245) (lf 8560226106682844512324) (lf 110512261111941)) (node (lf 15772115115) (lf 9371702681051725103134) (lf 15772115115) (lf 15772115115)) (node (lf 110514274869385) (lf 122607895969840) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1153014973027663892) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3228009) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686381) (lf 8265069178910537269288) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 1152999579059339272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 8707709969688055742500) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007049) (lf 1597560) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288604825) (lf 9371810782835944980538) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311307415701) (lf 9002947931467330224136) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 1153025969620500522) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 1044942878038360132) (lf 2483101701)) (node (lf 1384489) (lf 131951059992688) (lf 1384489) (lf 1384489)) (node (lf 17248559281) (lf 950352989259120652) (lf 17248559281) (lf 17248559281)) (node (lf 1810645) (lf 6493992582353198022670) (lf 1810645) (lf 1810645))) (node (node (lf 9597722763) (lf 3195187) (lf 1153055658985029712) (lf 9597722763)) (node (lf 130304812916909) (lf 7600923336363444011038) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262138234951729288) (lf 122608298688574) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 7674692292762348781588) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559497) (lf 3252619) (lf 114910844559497) (lf 114910844559497)) (node (lf 7718002739) (lf 1080963977670688822) (lf 7718002739) (lf 7718002739)) (node (lf 53331750412365) (lf 6494001586253917896712) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1153035864822644772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220749) (lf 927828394321231902) (lf 1220749) (lf 1220749)) (node (lf 105016045559979) (lf 918839885153534016) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 7674512144379207122956) (lf 1827033) (lf 1827033)) (node (lf 141303419314353) (lf 1044936280431722544) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 140753461772398) (lf 13221798021)) (node (lf 97318121824393) (lf 7084369463003828371480) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 1004393987374891044) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 1153019370671587342) (lf 15101272273) (lf 15101272273))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243175) (lf 113260301500446) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162573) (lf 140751649865788) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454243913) (lf 6936723459416915230756) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10268876933) (lf 105564056191040) (lf 10268876933) (lf 10268876933)) (node (lf 7852154901) (lf 1409144) (lf 7852154901) (lf 7852154901)) (node (lf 114912858284177) (lf 8560081958509419560968) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541540430) (lf 8560090982201348735014) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 8191210140077751713934) (lf 109962706681928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 7822338331533634011208) (lf 4362575931) (lf 4362575931)) (node (lf 8120901717) (lf 6494019602851450667020) (lf 8120901717) (lf 8120901717)) (node (lf 16846315699) (lf 8707746005082144538672) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7305658333200028598407) (lf 3162383) (lf 8707908141265799938108) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 1008889887468552216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 1044957720237375526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 8781713106670514438158) (lf 1892547) (lf 1892547))) (node (node (lf 1216014782356905994) (lf 3490135) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 855780697633505422) (lf 837761897721184296) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323533) (lf 5239505895649074839560) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789159081) (lf 1153018272636338212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 135802505339063) (lf 7822347328837284118582) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609906933904) (lf 7010609499510527197192) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 1153049059096592422) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 352291) (lf 918839886764146752) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 954875279242330188) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 882806691430170636) (lf 761931) (lf 761931)) (node (lf 7986896951) (lf 1153055656837546032) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 882808893406216252) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 13691387980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 139654083887216) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056395) (lf 8781587004781436207116) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3309863) (lf 1153049061109858372) (lf 110512261243017)) (node (lf 97318390292621) (lf 6863008537417445982238) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 1098994319367241776) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 828760197903564820) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059465) (lf 3195245) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174817457) (lf 9371873823335123632168) (lf 16174817457) (lf 16174817457)) (node (lf 114912858300559) (lf 6936642379230459625480) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 7674701308757696561188) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269907) (lf 918817896531591192) (lf 1269907) (lf 1269907)) (node (lf 101717040758936) (lf 116560715481146) (lf 101717040758936) (lf 101717040758936)) (node (lf 8117540287063797563540) (lf 1153052355618258952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 1153035865225297962) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630618117) (lf 141304358904033) (lf 1044949475108126800) (lf 4630618117)) (node (lf 26940786663433) (lf 17046831230) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 140751649472524) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 8781388847497343172622) (lf 1040479) (lf 1040479))) (node (node (lf 11476787339) (lf 3506487) (lf 1153055660595642472) (lf 11476787339)) (node (lf 130303739076749) (lf 9371810767442782191646) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 127558315606120) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1153025968144105492) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 927851485944463432) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192783) (lf 7674593206973476683784) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 1153051257985663012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1810573) (lf 10604380190) (lf 1810573) (lf 1810573)) (node (lf 105015911276715) (lf 927847084408291392) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 6493992581253686394892) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 140749837828144) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8707718990081450033212) (lf 2617319431)) (node (lf 128104447402121) (lf 9371765728147973521432) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172896167502018) (lf 116010826104868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 7674692289463813898254) (lf 843877) (lf 843877))) (node (node (lf 9731940485) (lf 3424585) (lf 9731940485) (lf 9731940485)) (node (lf 16040583345) (lf 123155906297886) (lf 16040583345) (lf 16040583345)) (node (lf 100344237589254090412032012) (lf 140752455188542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 8560036937906308562980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 7852040213) (lf 102266795671606) (lf 7852040213) (lf 7852040213)) (node (lf 132505178579145) (lf 7674647250169005228040) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 1044936279760633894) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843359) (lf 1409168) (lf 1843359) (lf 1843359)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 6510288921) (lf 7231916387398939181068) (lf 6510288921) (lf 6510288921)) (node (lf 7852679253) (lf 8560226095687728234544) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9740061028098481635332) (lf 3408153) (lf 9003074060844199149628) (lf 9740061028098481635332)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 116010826154026) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 6493992585651732906004) (lf 1990851) (lf 1990851))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176731336846) (lf 7822284270745919422504) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132676) (lf 6936606350433440595976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 7674647265562168016932) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1261056275853262868) (lf 13087752250) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015642841239) (lf 116560447045686) (lf 105015642841239) (lf 105015642841239)) (node (lf 680003) (lf 8707709954294892953608) (lf 680003) (lf 680003)) (node (lf 62129856946225) (lf 828759099868315690) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400995) (lf 1080969473349779520) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 9371954907919625748556) (lf 140200686117047) (lf 140200686117047)) (node (lf 679963) (lf 1071957875780075532) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 1062950679075455026) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 1071960077756121148) (lf 1335435)) (node (lf 15503532199) (lf 113259362320462) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421881) (lf 1004393985495842824) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 8781713105571002810380) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 8707908152260916215888) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 100066161770526) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 950367285460631602) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1153019371074240532) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940489) (lf 3162479) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1008898683561574440) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405532684431) (lf 6493992579054663139336) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 7674728330355460833316) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671579275) (lf 83572548370456) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399027) (lf 12483231802) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 6493893502061884063756) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 828760199782613040) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9463472261) (lf 141304291655872) (lf 140751448506448) (lf 9463472261)) (node (lf 57727649128485) (lf 8264852997332330070040) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336097181701) (lf 950352989795991572) (lf 42336097181701) (lf 42336097181701)) (node (lf 2089183) (lf 828759097989267470) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 3350935) (lf 1153055660998295662) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8855337962174994251806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 17181696184) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1153035863748902932) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 927853684967718988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 1153014974235623462) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 990895282450497676) (lf 900812294115098664) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 138001260109995) (lf 1008911877701107776) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 8560027917512914272268) (lf 2023647) (lf 2023647)) (node (lf 9445818463007429755056) (lf 8707709976285125509168) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 8560172059089269456956) (lf 9597689991)) (node (lf 101716168319113) (lf 864774699392434200) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 1004417077119418404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 1153024868229808142) (lf 876611) (lf 876611))) (node (node (lf 112711552868493) (lf 3457359) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419495) (lf 139648580960286) (lf 16040419495) (lf 16040419495)) (node (lf 114912724082829) (lf 140751447679056) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 6567833613938326896676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3691241495) (lf 1008913529518686238) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178579089) (lf 855785093397463048) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735759) (lf 8560136018197622521894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1843353) (lf 900822189719748666) (lf 1843353) (lf 1843353)) (node (lf 35738356244511) (lf 8855446071655795523656) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 8781442889593360089100) (lf 15101272277) (lf 15101272277)) (node (lf 16443654356) (lf 1153035865627951152) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 9740205152083657170950) (lf 3359007) (lf 7674728344649111994430) (lf 9740205152083657170950)) (node (lf 10994736881380117200906) (lf 7379454321087469649950) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57730333745221) (lf 950373881993625642) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 7231862348601457147924) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 167130062790696) (lf 7822320299542938452008) (lf 167130062790696) (lf 167130062790696)) (node (lf 8707854107422429315212) (lf 6051171642093026263048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 936849888569327652) (lf 7449976939) (lf 7449976939))) (node (node (lf 12416393367) (lf 13087801408) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 8560145008904202862600) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 828760199379959850) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95119098552453) (lf 918844284810657864) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551866551) (lf 8855446074954330406990) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 7674692288364302270476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583272) (lf 8707709977384637136946) (lf 1693419988264583272) (lf 1693419988264583272)))))) (node (node (node (node (node (lf 548871) (lf 8523833403) (lf 1153025970157371442) (lf 548871)) (node (lf 8412490009117514285188) (lf 109960827437128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 123159530176596) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 7674701295563557027852) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3195173) (lf 1153049060707205182) (lf 110512261111943)) (node (lf 102815948431499) (lf 8855193846986918133790) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 140751649718314) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 8560036929110215540756) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 8855355982071061905448) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 7674485120582419595272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 140749837729828) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007061) (lf 15033983072) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 8560226073697495678984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 8707709972986590625834) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1089541) (lf 141304358953151) (lf 1062953978012991550) (lf 1089541)) (node (lf 15503515783) (lf 123154966970464) (lf 15503515783) (lf 15503515783)) (node (lf 12953526449) (lf 1004417075240370184) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 828743704826249230) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3244337) (lf 1153051260938453072) (lf 2885787659)) (node (lf 97318390243469) (lf 9371783745845017919518) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 140752455090226) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1071957876316946452) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466419) (lf 1144006672785539112) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8560027915313891016712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639371844329701452) (lf 8707800041680603316260) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 1269901) (lf 864777999537930270) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550665754) (lf 109964048269376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 6493920523659648335884) (lf 974871) (lf 974871)) (node (lf 141303419347121) (lf 855785096081817648) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 1099008063799459948) (lf 13221601413)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 1062965520469164052) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 8707655914397899292686) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1207006482449645572) (lf 3547567) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819243179) (lf 9371864810638310735902) (lf 12819243179) (lf 12819243179)) (node (lf 42336231399437) (lf 1071972722408276028) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704458261) (lf 3441023) (lf 5704458261) (lf 5704458261)) (node (lf 7852236851) (lf 15033794656) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595533) (lf 7010555456314998652936) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573222) (lf 8560081975002093977638) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10551960982613777367054) (lf 1080956279210246184) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224218816401005428890) (lf 1144019866925072448) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002143725928598) (lf 828753600296828940) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 1153025970023153712) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 8707800054874742849596) (lf 13355835527)) (node (lf 128104984289417) (lf 113259898847256) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 950352991003951142) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 8560226076996030562318) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 819747499211669544) (lf 16040583335) (lf 16040583335)) (node (lf 114912724033677) (lf 140753327775852) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 7674638258362913259556) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282159251) (lf 112161730093132) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 8855337975369133785142) (lf 135802102669491) (lf 135802102669491)) (node (lf 8265082710607389065360) (lf 1071957875511640072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 1153029267886997542) (lf 17114718439) (lf 17114718439))) (node (node (lf 1008911880251703440) (lf 12483428410) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 34638576148511) (lf 8855365009061525962828) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 1153019370537369612) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 8781713125362212110384) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138821) (lf 16846315707) (lf 1153051258925187122) (lf 1138821)) (node (lf 10846928731713944436742) (lf 1008918476381487180) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1581121) (lf 1144037459111116896) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 9002893890470824935436) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3162407) (lf 8781587035567761784900) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 900814494077878302) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 950362887279837232) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 828759098391920660) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460905) (lf 8855364989270316662824) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644899552838074382) (lf 6124985639985762959368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 8781496945983028166692) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080595987) (lf 17046986878) (lf 2080595987) (lf 2080595987)) (node (lf 864792845495894168) (lf 109963645616186) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134704738771093) (lf 1153035862943596552) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 1153029268155433002) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630585349) (lf 9445881521099197104318) (lf 1062957276547874884) (lf 4630585349)) (node (lf 26940786663461) (lf 16107307120) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595545776) (lf 1004399483322499084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810637) (lf 6936714440123032567822) (lf 1810637) (lf 1810637))) (node (node (lf 10403029131) (lf 3227955) (lf 8781713156148537688168) (lf 10403029131)) (node (lf 130304007577741) (lf 8265006123018195828766) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 116011631575108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8707709960891962720276) (lf 7047274535) (lf 7047274535))) (node (node (lf 14027202705) (lf 3375481) (lf 14027202705) (lf 14027202705)) (node (lf 92487031319406406267060242) (lf 100067101835318) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434573) (lf 6567788562548890320904) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 1153049058962374692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1548437) (lf 1008893187614048286) (lf 1548437) (lf 1548437)) (node (lf 103916399648939) (lf 112163071557696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 9002677717688710758412) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 1062950678941237296) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 140753864425588) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 950352990869733412) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821465) (lf 855785093800116238) (lf 17248821465) (lf 17248821465))) (node (node (lf 112709673787531) (lf 3293509) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879637135) (lf 8265096195010743402526) (lf 11879637135) (lf 11879637135)) (node (lf 59929625468997) (lf 140750105600060) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642313) (lf 7010510435711887654948) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295441557) (lf 1335440) (lf 14295441557) (lf 14295441557)) (node (lf 4093943829) (lf 17047060606) (lf 4093943829) (lf 4093943829)) (node (lf 132506252353743) (lf 9002803816279254106120) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584176538450182222) (lf 1153019372282200102) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1302681) (lf 112161729937484) (lf 1302681) (lf 1302681)) (node (lf 173727132655674) (lf 8265060189303468556360) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973385241) (lf 1153014972490792972) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 8781532981377116962864) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 3211535) (lf 8781695117560772362300) (lf 1122313)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 140752454991910) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1153051256509267982) (lf 1892515) (lf 1892515))) (node (node (lf 1216014782356905990) (lf 3359067) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731369638) (lf 102265856147496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629957) (lf 6051162634893771505672) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 828760198977306660) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6715326495144419672198) (lf 1008908582051905594) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 8855364996966898057270) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 7231970428395444469768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1153051258119880742) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 927847086018904128) (lf 417827) (lf 417827)) (node (lf 106115691405495) (lf 116561923440716) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007709) (lf 936849886958714892) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 846777896961278002) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204359) (lf 69826975227967) (lf 936852088934760508) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1144026465202847820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028284) (lf 17046683768) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 9002947933666353479692) (lf 1663131) (lf 1663131))) (node (node (lf 6198790635083801870468) (lf 3326247) (lf 8781713136357328388164) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 7084369466302363254814) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 140751649767472) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 6936777493816350752788) (lf 15638241445) (lf 15638241445))) (node (node (lf 11879456911) (lf 3244397) (lf 11879456911) (lf 11879456911)) (node (lf 16174686353) (lf 8855392010868080934952) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 7674512142180183867400) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 8560145024297365651492) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 954846693550620696) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 1008908579166224442) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 1153055654153191432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 1153049059365027882) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2483200005) (lf 141304358904001) (lf 1062963873617641552) (lf 2483200005)) (node (lf 57727649128487) (lf 7084261376612771282968) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 140752454778892) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 1153011674090078222) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3359035) (lf 9003083094431732973676) (lf 13624270987)) (node (lf 130304812884109) (lf 7527172388865490616350) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 129756533555308) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 8560226080294565445652) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 1008916279237279816) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 8560036922513145774088) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 9003083054849314373668) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1810621) (lf 1144001176435408926) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 113262583201856) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 7231970450385677025328) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9002866895261339729980) (lf 2617368583)) (node (lf 101716705222821) (lf 102264782405656) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 122607895871524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 8560136005003482988558) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468623) (lf 9371954882630858309662) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947084) (lf 1062965523690389572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487820872) (lf 1153012775078117412) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 8560090965708674318344) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735783) (lf 140749837746214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15100797081) (lf 1008906381753581622) (lf 15100797081) (lf 15100797081)) (node (lf 105565801365676) (lf 8265069196502723313736) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901705) (lf 7674638245168773726220) (lf 8120901705) (lf 8120901705)) (node (lf 8121131093) (lf 8707800048277673082928) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 9740205143286557491204) (lf 3424537) (lf 1153051259596275772) (lf 9740205143286557491204)) (node (lf 1342104577679573002) (lf 6715371534432717832222) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 57729259986953) (lf 950362886877184042) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431687) (lf 3440993) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176328683662) (lf 8855301938875533361192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8117504253868195217548) (lf 7231754255613330292744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 9002812838871671652388) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1261056275853262856) (lf 1144016570873266234) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135801968418983) (lf 9371900852629469298742) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 8781496930589865377800) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 7674638261661448142890) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1466531) (lf 105562780926016) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 13691191372) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 1098979473544347660) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 1098979476094484530) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1597579) (lf 14093884494345342271550) (lf 1098981675520393276) (lf 1597579)) (node (lf 100616656707719) (lf 13825605710) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691389105) (lf 950352988990685192) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 1153051256375050252) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399558) (lf 3309867) (lf 8781695128555888640080) (lf 7379454317793767399558)) (node (lf 103915460059277) (lf 9371765731446508404766) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668971721) (lf 950373882530496562) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 846777894948012052) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3244399) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607913) (lf 123156577386536) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297862) (lf 828752500516749320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 8781532974780047196196) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 12550660251) (lf 10201727000) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 139650460008506) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 828740406157099020) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 7231925414389403238448) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10000343173) (lf 1157564758318907584) (lf 1062977067757174888) (lf 10000343173)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 950356288330924052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 6936768483318561112078) (lf 1826975) (lf 1826975))) (node (node (lf 147335430619140) (lf 3375425) (lf 147335430619140) (lf 147335430619140)) (node (lf 8707709976289488486540) (lf 109961766567966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772278987) (lf 950367286131720252) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 1153049057888632852) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 1008918478260535372) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396716465226540220488) (lf 1153014972222357512) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1067481769849749676) (lf 828759099599880230) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302559) (lf 918826692624613416) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 123158187999296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826967) (lf 8781388846397831544844) (lf 1826967) (lf 1826967)) (node (lf 1990771) (lf 8781496952580097933360) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 8707746011679214305340) (lf 10134560903)) (node (lf 128105521160357) (lf 105563317338136) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 1044957720103157796) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 8560145012202737745934) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11610988677) (lf 3211601) (lf 11610988677) (lf 11610988677)) (node (lf 12819193999) (lf 918828893258481704) (lf 12819193999) (lf 12819193999)) (node (lf 130305886871749) (lf 140752455336016) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205353373736) (lf 828759099465662500) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893331) (lf 10940039198) (lf 10268893331) (lf 10268893331)) (node (lf 11437512780695877238806) (lf 8855301946572114755638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132506252353737) (lf 882806691161735176) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 8707709970787567370278) (lf 17114734831) (lf 17114734831))) (node (node (lf 1581201) (lf 918836588229263418) (lf 1581201) (lf 1581201)) (node (lf 69823350956091) (lf 123158724870216) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 1153018271025725452) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 8707908134668730171440) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9740205152083657170948) (lf 3473695) (lf 8560172060188781084734) (lf 9740205152083657170948)) (node (lf 10994736881380117200906) (lf 7527028273677414498334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933166948361) (lf 1044951123436044330) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 7674584206371291693076) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706443) (lf 3539297) (lf 13892706443) (lf 13892706443)) (node (lf 1369155863667154984) (lf 8855337967672552390696) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8707854109071898083468) (lf 6124958618387998687240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1044936279626416164) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094462601) (lf 1144019869408149568) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 1080963974181027894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 8781505937789120135176) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 8707664936990316838954) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 125905692598437) (lf 927851484065415240) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 1008919574282502222) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 8560136003903971360780) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583256) (lf 9002857882564526833714) (lf 1693419988264583256) (lf 1693419988264583256)))))))
set_option maxRecDepth 524288 in
private def p36967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259a3e0c25f1b0e091469a86af079e35540f8820b0cf61a7435186a11b12360c6c684310f820d1c1a68d711a2e45b469e81b915bd45de45382111127213c4494adf83e2082c3518d830d3a36248938d4b19f213e42688adf0e8145b68b486ff1142241e32f8855120d22ee26284d121fa360a033c43500ce1474360846c879f449c6a581f122ee345c024813922fe082c33286970d3a0cfc6c38d890efe45b411682ff11462294423884b113222ec8b48d3d075e0f3c6b8516da2ee345c0f8804922fe082c33290c106ae04e419f91271a96461c6b883af22da34f28c3c4111ac20d846bd517fa2ee345c09c8049045a07c48bf8d3d230e3584122825f22ea34d46c3835722e61abc860889b113a19d43df87c7101e212c4278d8d1122241433f82132232001c0288d070cbe009438086ff0346362c6c482b305d60f128c7c2ff081e46360c18392a3171cdc8c4c7090e16186a8c3d17f22ee345c09c81f106720d5c8ba8d60837706ec30d51759a7a08b48ba517fa2ee345c09c91271a9607c414c8d7105020ce46b0838906c235ec2088b8aa2f7223c49d88a2845319e401282290cf200943fc917982da0e128bbd1771a7a45ec14c81ff22f145ee0f8917b0cc619943508d8d06a635c41d7833f00360a3a8bdc1f10416003c008917b067e19c4147517b83e2082c022813f075e0eec6b883531b1a445431681bca2ef45dc1ab917b1ac2097c6c39127048a34d41168d4b22fe1a746c486ff0efe09e48c2c8992307211c8c0c8a3060145fe35781f1041600440138045009a0cf467c8d830ce2449426284d10e7e36228bdd1271a9607fc6b0825f1b0e45ec6c486ff0cfa1dfc13c917d9132211c48990e0a2f70acc8bccd7106a645c28bbc22d22da35848bac24504be34d46c386af04222244425889b22e744cc13c8cf90dfe0ad46c451719b1a45be3e387daa2db35848b5c22d03e2091412f8d351b0e1abc10888911096226c8998cf9008a082c34e8d8922d31bfc13c5133814e09da893d127226635828b3c89122cb24f444d516183e245828b1c1f104154586022820aa2bf1e9c6c7515da2a2218a8adc433009a1a8c22c515988660134351845aa2af07ac1085155908e223c108515383e21a5c10251519276226289cc1ad19f113fe2d9838489f313fc30184f8a24f07c415482a5054e0a446c48d7119f234f489c91271b061a8c1838208a29f10cc22e80250c5e453625e84faa29743e40de5149818e451e48c914591e221a28a1c5df228318b42cb513f84fa448e44c8847224544f6433913b925a2332893c2a719f200d41548d8909a21a1c21882a51ae20a4469e9139014e1bfc0f681f1060e082433286a11b1a1c944898917108e213c44c88cd04fa11141cd83a10b0635548938d16a273029c37f81ed03e20044013804d0092360c68b84310d0e1344063886310ce211c4278899119a09f4222839b0742160c6aa8d8d226b1f1c19f513384ae07c48978d83226608140248d17008a33e40138011086207c4332867b0d2e1a743508d871b1236342688583088a23244668847109e223c4808867226a34f489bc0a7018d44d616582c9058a362c6838d350dfa1aa402b81eb0cbe085c3e08357067a3552899c257226307c4101512f83e201343518206a25b245c894c92d1111259e4b383491ac23494894820b040a352c12f824512ca361a895c71701720a3a894d1291a2e358412b82050406198c350800f1b1a0a3c1a683531aaa0ebc6b851298092080c12b8d60a24f04e419f4adf85f21b2c4b3820b0d3a3624171877f0f6e2d024b2cd350d960be411b8adf0d5e25944b38011004e01141008cf90e82449469e82e31b161de45a087b70e1a1cfa892c0a72246211c4478899042209dc1ab832907360ce46aa512390c6031a890c84f120a197a88fc721223b226449d8912a2370ce419d80110cca082a3a0c2f90262273a39ec73d0cc61d0288cc1ed00ae084a88bc94310f944563e387dea22734946b8834f1a2d44460fb819503320cfa59dc0550d5e084a570cae10da62cea887c197221b02e430d510b8f8e1be634987d88c9f24cc49a88c08c9b18e4327864d1056185428f46f78df2198437b51098c7215e42ee85c69a4f08dc1178d26a20f18ec8764ec783d607a40f68ec6a20b126424585c6a207440c3c18781207d440e7d6877d1f5d4406387876ca1ff171c30d87c90cf2202c3fd44b19022203c33c419da1ba07340ce8024895712c42d784aaa1fb10cc2c8869f08b943ee0f886a304151c3e388870f0c3543e60ca8197004943de47a86df927e239236ec6df0caa1b7287ac4b509a943ce26085268b43169c2d0881aa1e318ec23084b90a8a1482877c281060e0bca876c4610a4943ae406882ea1d312e427a50e78c7a1fdc406883305c60f12872c80d0f9a0cfa871c87d128621ca46fc81b110223f44a543c1919624f446f43bf878218641df50e18dfe1c7a86fc6a90e021d2286ec1650336073286dc6930ddd43661e68416a1af0ca41ae50d5812a12b2869c4310a7a14ec22050d18bb61ffa867c3e1219143363bb877320d9432e31885c90c3e191a864c15d0385431e6c58d890eea352a321c5d50c8502be05780b30c35431633986630092082a861c1ed073e09e2860c139067942fe0f481fa99ef42fc019802d19ed42fe6dc80291a45) (ReplayFast.packedGroup 6 0x363423786930de5468600391a1057a0b046b0836308460e428d0c6950d7a07cc0038d25184a309c8d08d8d06a20d546b08d711a2e0d8c156822b2182019403487cb05e644148d1c78b0de5468634a916ea2e3001c692867b0d1a45c28ced1971b0e1af446480071a4a0d241a58d611a2e363412986930dea11bc8ce8d83233f16443f1519d800e349401984310d1e110c2c087e2a32f244c44280071a4a00cc34190bf045a08f46a58d61232a0ab42118d89232e1dc41688d8aa32f1bfc39083cf098a360c8cb8d5523370d8c1c8519980d608aa8cbc0071a4a0d241a58d171b1a43f602590fca32b07cc0038d251ae2444c1a183511aaa36341b187c72181464e1748d06801309ec004865ea323229c486c92d1219463e0d181a10049461e23784c522b5460e0dc8d1690cb24f4432517f928624ba8bec89d112644628bbc7011b152116422800aa2eb228c17e48499092002a8b5c7c71b19449e34e8738a24724b448b511b88661176278845ca22b10c43458583088913be27784df0c3521ee0bb885790ae21ea862c61509f522be457892d113908260f8869704112b7e34e896783e20822481c6bd0de122ee219845c909f1adc379484785ce35ea3a0c20b1229080e0f880450562080a1e7c6ff03da1d02196c865041724f445242058d4208060f88204800f07c488a80070736082c19683cf041200444238d8d040244d414e82b31aaa34f41d08d70908f082c0f883cf0412012468b804519f2009c19689051b0644541a98d7105320acc69e8d89109e029c268912304f50f3e196820b222a001c0f8869d079e34f44238cf9056235c41d08d5522ea3582423c20b0d3a0f3c69e91271a961a5c6c38d890efe213c33d89051b0644543a0c0a709a2211a196c20b03e2081434e87408417358445d9115000e0e6c0f8832d0d42082c0088049226a345c6aa83451ae2240c69e83a31af610741eb490383e24454003839b0d42082c00891351aaa012468b8045009a003c147870d12cd0cb612f8d871176445400381f11b1a0cb46aa911b1ae245d41a98d3d15be345a196c25f1b0e19fc1228d350d5e22ec1169115000e07c41968329069a345c024820b0d3a1a8c6c48d8308622b7c69e86ff0422197c448893d12052b7e8628049222a001c1cd81f1051e02c456f511b91764454003839b223622ec88a800707360e241eb511b83e2446a45dd115000e449c6a581f1117634f48b58d551ac2097c6c391751ae20ac41598cf91b12029c37f867d0efe45f413d517587360e7c6bd836106760ce43e381391b1a0d4c68b5173827244d28b5c8bb1a7a44540038329074235c415882b319f2362405386ff22d63582423c7211226211c44c827aa2d734f4116824504be34d46c386af0422459c13d48bb83fa08b488a8007224e352c14e8299053636246b88cf922d635541a283470652345c6b08d8d048a097c45d8d351b0e1abc108867d0efe225c8b6c72710ab215448d516ba22a001c1e6822d0736449c6a581f122da04e468b83531b1a35843e3824504be0cec69a8d8706ae45aa8b6d115000e0f34116839b224e352c0f8833906ae3584122825f1a6a361c8b5c6af0efe45dc17f513f9276223a88ac1eb1a6a44541228d60a22b07b469e81f1079e1a7414e8204879f08043a083cf1b19001e00381f1222a1a741028209056601246b88d1706a60d146c69125a2de355288ac007120a360c0f88d89040236344278741079e34f488a8209004e011467c80a709a244fa88ac007040236343a083cf1a7a362434291271a961a5c6c3877f21c2244c423889922e5259605384d1223e09f2482c1f1009a1a8c10448538d0a134439247419b12449c6a581f1225e08141018d830d2e01146c38cf909f21dfc2688b410e82259417487b6909f08046c68d89224e352c0f886fd0dfe362c69e83cf225e080c6c1804519f213e417184d10e810f3e0f882991ae20d1c1a98d551a2e012409c82090cca0a0419f42019b12449c0f886a1040a08240088027008a01340248cf91b06345c1e782010dfe34f414c8d71068a35541409134879f36246a5876f0efe431c6c3832b8d6e1bc2100cd890d0e134421886a10e42245c48c884f10a6233443484450b02031c0538d3d053235c41a291151aa9001e6b083cf1aaa08040038299053a35c41a28d17224e352c12f8d871b121dfc1228d350d5e08b419582110f83460c447432ba24e352c12f8d871b121dfc1228d350d5e08b41ab83591af60cac423888f05be084c02b8d068657228c8c740078402097c6c382451a6a1abc1e78d55045a34f48ba91730656226c42588910426001c3e08d890cfa45b23e0c2451a6a097c6c386af045a080469e91731136212c4488213000e0014000889d109e241444c884710c60f3c6aa9175065607f40ff82b3056a35c467c8345068e345c6c687c11b0643f4456c4c5018d1f0643186810cbe1bec3808d8b0f82031c26287368f831e346c7420184be361c1228d350d5e0f3c6aa822d03e21f040078011004e01140268201009233e46c18d1708621a041a2834d1ae236344568d3d22d644cc892832b113a1314268884f1b12241432f86fb0e7d22b609a8d830d0210c435789670e1a0a3c39f83ad098a35ec1ac8211111e2244423884b119222b4222832f0b021efc3ef49679b0633e46c484f909a2)) (q (ReplayFast.packedGroup 6 0x1c69281e9184a309c68b803706aa07ec6c682331b0e1a4c8d24869800e34940f48d3522d2228445e891b113e23c4434889d125a222444c893b0dfe108c6128c270066029c0fd91a1046636346c3835510a6345c6c184330096441434a88ad08b1211e0038d2503d2211c0dc8cf90066457c13b9183913e45ae4788869017d211e0038d251a2e46c48d3427d908e36240038d25236e46ec6c6868d22aa0e6c00481e9230633e4019916b1ae20ebc2118d3d0dfe029c13e889d06aa24b468b888903f608b40c1838ea2d746dc8b55183a36e46ec6c680071a4a45ac1aa91831ae146e68a88884908f45548dc8199108d46ee0fb87c7067946e68db917783ee1f3419e4847a36e455400480071a4a30946138847098a13bc8dc8d8319f200ec8af9176919f23c446751778736001c69281e9018e218c49d889922d635c41d782771a79457e05380a51a7a0b246834847a2aa0e6c004915f055a0a5c15783c51a7a33e44239176a2d707dc0038d2506a245ac19e4847800e3494019889d114224b445e8889123646546c3800904ca46dc0fb833d0f8e211c6c651b3a27e22128bbc0071a4a07a416a917704f146560038d250d0607a40fd91952365457e8db800903ee0cf4332867122be1cea8dcc4e309e6186a8dbc0070272444c0038d250272345c01b9155066e0e6c00481e922e20ebc2118d3d06aa36348d88d8922d22274496888903f608b41c851b3846634d28d8c6990fb5469613291a4a35f060c1cc515580124554214c4291b1d45560038d2503d246c41ab83631a6a46bc8d98d870d061abc11981fb22aa22128d9d1b106ce0d9400481f7184a309c13291b31b1a1f1c89a8693027246963ef83990c5a17848d28594a367001c692835106aa35c40d78d16a35f07dc0038d25006e00cc68b8cf9027206e489a8d71235b0d446c644e189c2186a8d4c7ad1b1d08460038d2503d23094613845b220a361c35782330421464e1cf827904ee19640028216a18f1bfc392489b8d7219e2425c4650049211e33586650de2001c692868d0ede1e5c3d18d8b235e362222ec4310b06110a004cd4b000e3494004822f1a6a08b41b181f7047a361c35e822b00d201ac00b8c25184e0cf433287cb0b8e0e542f386f4801307dc0038d2503d2226c1b191b30736431c69e845d2352211c1158d7104a645c46c391b70f7e1f1c6c6884b110a24ec44c8901235a002405491931b15212e0038d2503d2212c0fd51b7800e34940fb81e9218246e468b8d8b006e0ba40fd8d07110a02a449d889904ed46a60038d250cd61b0c35e8d8b1b0e1a0c8dc445d873601948db8d070f8e11746c650c79a96226c8d982dd05b20ebc6c58d7b1ae246a43b790c70ef2361c348890384a6240a8dcc1f7000e34940f4870104f22274496888903f600dc8608d16a36f0d8c8dac1f7002e0cf222ec0071a4a1a340f480a904ee2274496888908ba07ec6b8884b86aa212a861c0170681002638086a90011211e22e88851276226442380a91a0e0ba41728d8b1af61c0486151b391360d8c8d8c1f7000e349419d83390f8e04e46c683551a2d46a622e84110417221c10582fe908f001c69281e904f646b4380839f108e362a44dc0071a4a07a444d893b110a11746b8917103f600dc425c0331a2e06e467c445d800e34940f483cb06a236343e3845d1b121a240fd91130076360c34f85910fbd11760fb87c71096001c69281e9184a309c34c845d03f6444c34786832182360c6c383670866012c2c8910508b5117634c80071a4a009c01d80370066360c68b8cf90866164422e489b9a6a352c44d91a8a35f1bf438f51ab814a02fa44dc899111e001c69281e906ae226c10786590d62001402b8d8b1a0e09ec1718d3ca35334d40fb91a906720cf43e38d8d000e34941cd81e9235634f41d783511ae146ae44c888f04f209dc32c8005042546a644c81f7000e349409c8d17235646a41cd80071a4a07a413c91aea357001c69281391132223c69a81e90cb2084c00291ab073646b48d7cd3d075e444a8d6c1e904ed46ae0038d250272345c0fb91a986761f1c8d3c3551b1944963b787369137001c69281e906ae0d8c69a822f04210f4605380071a4a00cc6bd81e9110a0f4413d82770cae1bfc1cd839f074642fc6c48d711aaa08b415681f71a9608f41178d871ac234d435e83630456005c19c484b86ca04ec19e43d187a234d444d884b1122244c4428275000e349401980bd1af6309461391251b120af416086ff0d1242fc11682331ac2361c21191a11b1a0d2c1aa88531aaa345c6c181878d2a0e441cc836506ce061c8d2d1050b8e1aec37a51a19a6a001c692888500661a2485f82331b0e3584116869307220e640b191971aaa0e1c1a487f90fe6345c8d287df0b22360a8cbc69322dd44960038d2503d2465c6c68699234242fc32a821106b244928d0c699000e34946128c27045a08bc1198d4b1ac2361c3d182ad1ae2444c37886f7068619ac33786bb0d72355486087df06ca46762ef85c6a32f001c692868d06a242fc6b8822f055a352a1e8c88504ea001c6928033017a07cc8cb8d870d7a46746aa9171217e08b48d08d83234a36248d38d8d06a20d546b08d711a2e0d8c09c833907a20e428d3c69122dd469621880071a4a221401990bf045a244c46486ff079e1344429876f0882) (q (ReplayFast.packedGroup 6 0x43060fb90c0905b18f441648318c7a20c28ffc3fb23fd47363f891cc87a307d41e8512b83ea44aa86ec63f21b948f602184f6a47705ac20281cd8c7e073291cc157028e05d291bc1c10bf2142291ac4b509a548ce00b8152a463056c321c5d50c6205dc8ea864290f721ec47f522fa3d61ffa916c03d012d48ae33586f0a427051c90951738c7611842e3512386aa3bea64ac4930b8d24962c18c94919b448c46648d5924a23526c1c6970de523ee31e880d1b0521de318917311f623dc47e8935126e21dc908c5db00e61b5490846478c62191a914c5db00e61b540bb88691001193e31b8157038510563278414a44f04fc8e55225926a23520b9d1d502e5488e1c79020a44317640bb5211a42205da8f9c63523e52cfe2958b3ea3e7201c8f9521f900224bc4a0c9430c6a250440d52158c7a1d7c90a521d9a7a200290dc8070c6a0fa43f7881a9b0f361c2cf859d11bd48662e9880707d6361a90bc7e91001222631f840911114856205882ea1db18fc08290ec8b0f15cc2c352138fae23928f8c63723e148462d38800a41f1b4436a8b38a41b117c2434925926a2492428c00b11e22142441c6371105482e0ab8174a19318dc1f690c8a3eb18f48fa48d992862362904c6b70ed905e617d89d282e705e42cf8172a40f467c49145938af2164a67cc57919f124a6462841a924f24a449352058462350a69ac6371a69480e1ee8157082e349486150e787fa067c87391fea4030fac46fc63511bd0dfe2ed837e926324c43ff51718c6a45c28ffc63f02d6067c0e648998fee18f444c51fd8972186a44cc3fd113147ee17483990709226644c880d106647e63af8842a3cf479c3ff51f78ba6432c3eb8d7a86ff05d443487fe86fb0df42e2837e91bf237c0e151f587fa22628f9c7e707be45c28f8c1c31a4a1062498c6df1261450e2bc9142917324fc45c517fa2fe0d72458c943116147be49887fea3db1d8c8f451138ae6187c86587d7222545fe8bf88b0a3d7467c49748e79286239c2d451e98fe21fd433c51e786a605d28f2d1a5083145062bc9140918f17ec8ca455f8c72157c2f18652918b231c46248dd925223728f1c7e921ad47863678800a32712c48c951df8afa186a8c9c3f907860f141999192a3bb1af437951db815e00928ecc5510a4946f607d90f090fb22fc461894311fa21f447d91bd0385220e8b9815711fe070c4638882a3af0d4477c48b3926a22ca8eac8f723a724d443b51d18c52472a69acd350385466645f88c3128623f443e88fb038617c4323515f87c6457c8cc51ada35a21f28e7c80b101219e28e6c57d10121f3a2cbc5790c56165a8e5c5790b2d164e2238592a393036c3178549097213da8e3c6910e7147162bc8592a38723f447d51c182720ce2871d0e302e946fe0ab90c2814318f4205875f1061027e04f800d0141468e35b8691234546f62cf8646a36f1d8c3b38678a35f1d443ab86789b0f18d46c351ad928623ca6c3c64711e6250c43e89411b0d23962e7857311c946a686591a7882e469647d88fd11854686479919f928625028ccc6350fde0f8c40d51958c6a1fbc1f6881aa3270a3433c51738baa191a8b8c81b22bf25044a188bf082d45560a68149004944e623084ae9b13173c2b9861f1b11444e87b8588a18718dc1ee8191038536260a38d889b1b15cc2e48d898b1243dc86548e58b1205d443ac8e5127e21d26c3c1c30b4e206a6c1c4011059220647e88809af71ffc69ec8fb11fa24da69ac4171a4b21f44a188be9a2f058c3fb838083f700ec0fd4d078bbe18b42ca4cf98c56111c2ca4c278bb605da612c079111f223c49d885892371b1c36285c691332034444c7f7105921e60f986c7233121a649b88fd10f1211e34f919e8e4b1a44378464d8d261bc22c7c695220a1bd2214c4c50e410f4638680b105460a3a003c0071ac10dde0fb87cb06ee430c11543bb8f461a4435e824f0de109f60fb917284231c0400441878b5e16c43264009815209ea003c0090852211c0039113108e35c413e83631a6a0d846bd83570012001c69281e90422061c14b82af1a7a33e4434893b07a1061e6138c250012455442382110b1e360c1dd8d3d04fa0d8c69a83611af635c41ab80071a4a07a4434893b110a1c948ca8d8704ca061a392c007123634921ddc69b07760ef438684ef0e7d163e10888471ae209f41b18d3506c235ec8aa833306ae00240038d2503d210e4347803b0e4a34f42c78885127621a644788992325163e6b880071a4a07a40fd919506a208b46c38d8d0f461a442c7472584fa0d8c69a83570012001c692803b0d1e07a416582c91b16341c3588057042e223c49d888503f608b48d74211908e35c413e83631a6a0d846bd915506620d9c1b28357001207dc0038d2503d236243448869110a222449d892d111e226448b81ad232633e469e82111b0613441658d8b0dfa1c92108c3570866345c14582109a2f35c40038d250b2246b2108c0071a4a07a4025802500a2084410b86950d5e361a434c0071a4a21a448dc033227121a64238d71000e3494344827d22aa0ccc00481e9184a309c0fd919506a208b46c38d8d0d26061c8d4858f8fbe1bc437b858f0d7612a2423c27d06c634d41b0915506660d9c1b2839b0012001c69281e922e20ebc2118d3d108e36248b4889d125a22244348cf90372) (ReplayFast.packedGroup 6 0x458a534c5d314d14cd60ab90e30c9d4cce02588baa66317bc3234a698b9a176c53445738c4615ca997c6bb0d72171a996c6a10fbd4cae3ff90d10b9a29a2988c1ed03f5475e988932b23ae4002995c34706963c4a988cf39262241ea97ed2fd0c894ca634e82b522c524c630f8930a64f056c0ba532582ea475432353238fae188c4985321a45e18d298fc7ff263b34f43224a558fce1fa452a531b8bb623bc8e988010b4e05d298cc80d259e20b43e590c0a62f02a413b531598ca33441a18ca6a62717c42f788dea6230d0c808530f85020f12986c28105714c2e14083c685130a2433c530982b60dfa983c7d714d547ae86891eb24354c168b288a4a6070f840ae892d082d4b3e0cc92cea603113c0a88d06a5ff215439052fd928223ca97dc10521e149260739248a5f31574098442f871210ba921c30f24854bde05a8024a24f1c3489352f58f52194a979c54f0ec21eea978c3f525df1fdc97348c7918e23ca976c35d116221ca975c5470a454ba6030922ca5cf1d7c41852e5906e4b8e1f892e18ebe43aa96fc61f0c894b763ae851ea5b717140e652d98446009296bc3e7032223cc88b91c09b0f06441f588071b0d4b563f387fea5a7086413646eb8dca1bac33c52d18e0e19e2966c00f25994b3e40683c2a59b18bc069914aa59744f422052c9851a0f12217c30f085d4b1e1fa91cf10594a2e0c8928aa58b003411552c384763ed2960c8d111194afe34d8458a57b03940068106909b213449b52bb91d2251a95cc937256f470c32352b58f8a1f6a959c80d10654ac62e084aea55f118428f52ad8da2200a94fc55d253d4aae0238456a553185c27d52a78d3e116a8ccc45f2331161e30f85c90a6e10ec2c352a58c5e036c8e484b908b61a6c27d52a3839a4a8607e810100494a7e06d84faa1d3151c874529d87fa20ca488c76112214a6e10d806ca35b46b432252998d4622ea94bc8dd11f14a562969198a527039c17c8130a5230f9c0c891c0a3c70f9c8f1528f8e0e1cea946c5c10a4d24c64988572a5170fac3275289808e1162943c75f106549862a59260a50b1dac923528382d61fdc2048380a503185427e527f8086026293ec7f7081220ca93dc5a30ffd49e602e8098a4ef203441648e5828e2392928c5d524a149d60ba92738b4e1ffa938c4bb0cf149be2fb8818a4db17ec31a50c9815e0392463d117233e231c864526b8fee101c416493d8bba24f23a9c4bf0ea6147a934c6fd0cfa1b6c39088f11215499e1fc9084a4cb00fc04c525f81a6497a931c7e70c69489e3e892268a371c3c28d84c2a4c311842905251828e494292fc4bd09ed49760ad8176a4b7117c28452598086115a49dc16d127543de87b8584a4a3187c92845878b0e1b7c47a8644a1b71a4c86d92578cd61f6a0b2c165004949562ea85888fc71a7c22c47dd8fc619943ee51ef8ae6239436f85a723dd082e10590bea4a71a0c85f52518c8a23d436f9168a49f059409e524d88ee239a925c69508b149263a1924784320bd290cc219070945e610f9178890b23bc242921908721f442cc5245908647d2921c21904e1490645482fca1f7013487d52379a7a162290cc6cf1005476688b88f30b11121691288ef0d9e12142d18800a33312d428351698fae15ca8a7c04b08b121d643a8586a2670f6410c837ca247136c30d4d8d8016219a693c88b167745140644965807e010c2ca494382da24fe03185c6927b1894329493b82ce009249ac04b229d18ce319923692671a1c4b2492d8c62466243ec63110f9067631f819c9243064490c491d8c3e363248ac3532245244631d91d883f71a3c0fd400983d60022480c2351a4d23f611c8b3a903707b4899464b83da45a20e2c6370389083e0f5820e8b1318c4325432f83de0cba109c1eb0425085e0f5821684f707b413d427783da09da13cc1ed04f109fe0f6827e888310c422044438862110a21fc431087d111621884448a1318cc28445738ae616222c2c5730b09192631886488c6b18d440d41c18c6e07020e3c637038d207631a881c903318d440c450f8c66143a286c6330a19141e31985068a1718cc285484d91fa2132005c92d00152176496885c909324f442448cb927a232a443c93d110d23c649e891491d324d447448ef926a24ca46bc93f11ad17f64a185fc916f250c45b48bd917a2482476c8bd1221238e45e88e291a322f446848e191e22382438c8f110e1217e478885e8cbf24ec32f484592762112475c93b123921b649d886c8cbf240432f45fd91de17f22d4c8eb0b5123a647485a8909b23b42d4400b909a002a900c7e7100e0644900421583d6085291fc6930fb547060ae81c38c6e070a322c6310c89164e2ef862b0b25207e31a881ea1a31fa486850cf8c6e433a89ac1f72381341e2bc8d0686ef1b141bb511580724452108c1ed042143ce0fb9134a1d718f487550e58c7643ca6aac1f721c91156219845488b710cc22d47cf8afa1f3a09ec57f0279081e0f88206845707cc11546538c72194a2ccc5790b3116562bc8594898710dc26144578866115a22cc43308b1148631d852088db10d4236428f83ea0a3a291c63b0a45147e31d851e8a4b18ec29245278c76149a419c63d106520ae31e882a905f18f44174007800e355219fc1f7067d0d060fb8340867b07dc19e433983ee0ce219dc1f70675)))) (q (q (ReplayFast.packedGroup 6 0x1652a22c16b0709483614b873a91ab14cc90688d50f11510e3128594a88308641fc8384910717bc2fd8882a87f0054072511b808e1a6c88d47558eb61d5433c543d83ee07d41e3543b8e3219e29e2c057278923f60f588fca53716ec2df929aa5d3047c974543980c2025aa1bc6211b0d4e8602293a0a86b1a5ca19c045040d50c68d9820ea85f0644327542d8c7a18e441e542b8d2e0984020820698d3095463454298e9223ac484542790be222aa06c4d1166519b614282830cda503411554258d7a315aa11c2ed0d861db2646c6c30455315e3cf87249847323462b823b18455086251809aa83f00d48d5466d8cda089c012541d8d7a08aaa0cc06100ba0bc296cc28325b127a61ee89e8a82718f431f941328322a84a0dcb8d15695066a09863d0c7e2a5c5b18b5187d62d4288ec88522a208421e7c687079d31a635e8c4d80c208aa610c6ff04f5307688e82109837306c6348c210462314a60dcc1d045e08d460d4c1d983a08ec62654178dfa1c82649c50521bd31b601f809a98bf324c62f8c4d047a31b262fc237045e317a649cc53192608cc634541588de1592a09c63f28262a561f283e307be2a52a09c63d0c7e504c5ab83dd153d504e31e863f07b60f845535411a68202faa07d14523554c2e306860b0c7a18fc985840ca81b006433c540b8c7a18fc9fa863d0c7e502c53d8afb87d62beaa05c63d0c7e0f74546c3df15192a861f683e91541502602a93f0971b0f9c5c654078dfe4eeaa02c887114a0c02a01c0a904f5500602a8214a7ff120c36d53fd8e0209ea9fdc77927f31aa436d43b5876a10329fbc05727e14fd65748a7915e30f9457853f380ae084a9e1c00527854fc63588212a7df02a498253ed8ede4eda9f5c72d0cf14fa60568106a7cf015c3578212a5bf172496f51ad8c4246b29f2c07927c7217445353e184261b6c9efc8ed112d4f7602e8106a37346e413d4cb5996a323411e8c56a7b708f411f8d42a7b300d4220913da27a03029ebc02d217d4f5634e829d0e7d4f4e34493cd225a1c829e7c6a9279d4f460539304a79f1a0c96093cd806642fa9e5c49722b54c163808301260a09ea9e3c057278d4f26180832d01854f1e35793c586024f0e8bd8212a783195432c8720a77f01e49dec8d110c14eee053827a9d2b4eec74a834f1ddd4eee1a283431cf13fce08291fe97cf3a8c77e83491fe52f665ec8bd10a622f9a9dccf0106923fd25e5c53b17952f3e2978533179d2f2e29a853d17952f66296853717b14ede3838736a76b04542b747598eb2119c28f53b38c5612e42a3872f2763114427a4eb7893a1a54021845a9d5b3a447568eb705660adc73f8dad252f00cc11e9252929317442c448198c5e038c0de459b8a6a1d142cd88190b3a168c32292970a0d166e4a4894b11ba470c283859b0c89469e8d38646a75f010c34a849d08b14eb681b8fab0efe40d29c8c70d0d3a0a7439d520f853a4e427a6c14f0b293b2623786ee9aaf11e45e84d2d9a5a08f411b82411a3534b66ab823f046634b26abcec91a392d26237844095c32b8c9078ae1169134be6ab823f046634ba6abcf4d0462355a9d5c03f01394ea62e9853b263d4e9e3c58724a74b060404b53a3834a186a9d0c69d040d4e7e11982371dc54e7601b803b006636aa9cdc3a11f194e66310921c872b0e341ca539786963b1298ed31d10013b2611c8ec8a43b174c368921d0c8d4e5612c9130a7273fdc74a83551ddd4e4634e8200a71f4d0485f538d8d721fea4cac99b0a7626529c5c4a704d212a29c4c5d30c8d4e1e2f68644a70b04fc9b353838c4219129c0c56726ff1ef428c87b4a6fb01242cc533f809201342ca53138c5a4712984c447267d48de0ae87e90ba60fb498988c7918e191a913c8ef23a6489a8f0c5d30a7a48dc8f04cf98bbe164c67c87d1027e4c229bdc1eb03de0d7a9bcc5db02e9489e2ed90d1244e05d2984c7e926114dde3e391b0a6eb0cec3e687cb10594dce3ed869f0b294dc6302860707894dbe14082baa6db0874364536b898200929b4c5250a46170c30b81cca6cf177c67c53658e16130a9b1c5df095d4d868f48830a6bf03c407a8024a6bb02240408024a6530114994535ba39e47b641691ed105d4d662ea8646a657199419d52c18db647be476888c94d3201c97e4a5588d203dc2904a218d0642fc210d1b304250e3651092c1071a078c534932b08421f5c30f814723dd10862108a21071a0e240e98a5314ae470451f442188561084995838d14424b041c48a54a4ef004419e4a55a3ee1f9493b8a54a67f024c99f532b83be288a992c64711ee23bc8e991e694434c940ef8a20a64b0e3499281df13394c96960861f0b920e240a38b8502b64c92960c1e326563032927d2c10881066e0cd924ea657078c1c6932b26af077c4cc532b83c64cac0e98ad4a657078c1c4838d180e2df40a381570fae29a40ba885712721fa499553558db601e49a9c85f121d4d4628c856aa69f1f441bf51c1a3c64704948534d85020efa0d0c615105d05a60d0833c82cb05a40b2484d909a20029a5c75f0f69478e0ae91e2a6930654261861aa68f065419c51c1910222d2871c15d21c647029a2c28f05c6202c4195343a15a40341a58f2ca68344a4433533f8dda158c255533d8fd21f9c5c3533b826e05ba919c00d24654ce602493378d42) (ReplayFast.packedGroup 6 0x8a4038813f02ba4de4439911725222e62871c69d22c50fbe1f690e2845301c411483ef21eb077c4cf498781f6441a226c0b101c90fbe2e9813f291908a69ab94b321ea4b94a59807121ea30445be87e702ae176c09f817506fe215c3e8893910021b2c1149323180d08a64c28987062a0fbc0cc83d30c5a05440a5844d17be48a458f8389045111362ef91c5089a464c3fc8463044a1d6c3644229a3e608648e2837d04da0ccc35182290eaa0bba87ad0f5106e4bc45be50f5a1ea2e628f1c6a112cd43d60ab9201182143963168993a28652623ecc6990fb1248623485268dab450c22c85988c8b18b430d463183be26ba2fac28105e501c603885f383be28a22bbc63b08c246722bac28105dd13563168395a6e64502191c103004901c6a628323296601c42e986210c8e191447988b123c6295a038c3950ba6524447b91d32416497401588ef21a2485c3f4815d11e622c49bd88f511ae445c31088c70c621b5429b807108ee120447385f50be615d42bb81c109aa02941a6884906be224447e46d597c64a4441b92e3171d0e56a4888f711de43443e8835722860e542e9949111ee474c90588ef21a223cc88b92910c42231c36a83d329811b56963883706a64082322c5d30c424b944638a748647264ca5989210ba6188426289b506462a7455f8537296e191447988f711b223bc8728ad115ba18b43f387ff10021f4436586d50b322a2c8ad838925a543961fa88370fee20c43a1875d23322b324c9d4b312424a2c4c994c703be188453094c30ba6188429b864511ea235c31684c507a606640de80bd297e1f448a085990b5e10e48ad9289008e43d434d8a670ec2439418a946305760392a5fd4bf0ba6191447b88ef25aa29d2a63ca61296e29aa4c9c1df132552de2e98621296d4a2e0ef94b3298e524447991171242532497794cb146a4a2c4f354cb8c5a524447b91d302ae174c0bb88ef11ea235c47986210c620f4c0cc81bd017a282429b8a350fce200423b848111ce17cc26a54c98b4e288aa63c1df13b5248649094c49af71f9c6bd54c583be26d2490c1df124153062d38b94a58f169c604463587d618d2490c62113b653048a18d0708661134a6294c714ae1f6c49092c714e9531e3e885d3292223dc47787ff0fce1f6c51a92c78fe619dc3358837258d53161e9819907de526aa60d4c1133d530e52b89212985517e2a5945ea9874bbc53a54c182ae484c51154bd91ee23bca5e54bf906e47d2a5ec5d325a952ee395867889ff16c427f46358fce498c31a880714ad4b6617a92d905e54bbe1fa883725dd52e62968bb2a96f1f5c87b54b58ba6191c47b88ef23a649d2a59d49d17854cce34d9332a9631fa43ff54af849a52b6030809aa1ef14dc21d90f70c8952ae35087daa9531dac4198615294f148c29384610add529630d870f2941528e09f920aa21b18f4406910d078952863b584c2a93f0a6c8b0549d83be28baa4dd2b50fb60ccc1e15499a2b61662a4bc537140952563e894618bc25182921c3892485524e2ed8177100201bc3658270845307d4146828b045118d64418634a92318849ac548f8baa5236310920b291747549ac51f38b6216cca204b57a8f22752553c3cd23e52a7e1f083dd16ad2a5654a8a9f154d169e99185a72425522617d8ae2a90f0f3490151e782ae1f9c1f291e7290b445c8cf9484a32b0f9469a85fb22e1438e0ad817521c621cc2fd919f2329479e45f91e7082d484e3119212a3e3052c0a88024a3cf176c497887323cd25063f383e5083247c445f85fb128152161f29483a4c617ec3275481a0ee194483341c5a22e467c0e285fb24c551fe2688fc8a8fb1b8c37491cea8f71d7c20382f4a8f310044068f8aa0071f5c5dc4f8b83320f549874f7f9efe3e2c80183a120a93dfea3c8f87073a3dfaa3cc3a3073e3ff29a4c01b0afe4d22a3bc0cd01ae0092a3ac2d1059a20caa39cf4d0bc21f8ca305471a06641242688df8a8df198c33486f4a8db057c09e546ba06637e4265903c953f0f7454f5469895e12a434a88baa8cf017401e809a91f7100447d91f9256551967ca900d074241aa33ac19503ee0d0433a90f8900714ec2978a1880ff251445c83a680fb01f4000807e8ffb1ff42ce8802a433101c3fb816307164862872c0ff21c9518e145828101c951860a79140a8bf1d84883545d8fee1fc419e53238bb6051c99153c781f61dac2924a9f87b60f7c54f53ad846e4f1a90ec7e92439440e88193aca68b02d49a252ad8bb64ab228dc6030a354836386920c95430f8c5504bd997962f625e7c535179d4e9601f93a4a7ab1c349ea545b84764f5a90bc5db242d4a7e317929ea4bb176c92e52e9849a4ba29d3c6b7274d4e560209394a4bf18bc92f41fb83d207eaa21c5dd2885516640383df24c54dae292852308d24daa8cec5792339515e298845f0a0d515630d851b816e146aa29c063091a11b2a28d01b1bd2134480a48d580e623529d4c0fb0ac9427e2938564a13b411c80d83511e0110de21984370c5e036c2ae84f69e9b18b47a646258bba18948e24f47a13a3f543ba909e9dab09641034d378c424ea2480cd2d1e8e240476a823b1a6d513e31a81c38b4e070a1dbc3b70c3551360a38ea89e9b17847a6544b8326186a96ec437086a4b727a3cd2d1a9a3ba41188f46a893096ca1a54478c5a)) (q (ReplayFast.packedGroup 6 0x14f4ada4ba18a6a2e828edc5b902c2476aaddc20d0e860bc29b7c30b26dd56e63e894b0a97314eca5c54b58c3e051c3eb94b4ab6f086413555b58a622ecaad9c69b117550f60cc943c971b2d445c68b62aa3f0864a8f529d8fee4a7210fc21f00d956c6a4885f2ab0b14f42c4492f925e561449b548ba66a482c2f8948aa2f70c048bd820e95e322f444b47e387ba2bc22cac5950fc6472a2fac3f90be94ae695b88c2a43f1f9c90f88010bde4ae290fc7e7243d56be0249130a54b152495255a98ba656a2ad6c30b05020bb20e3c15d07c2071aad5d1a521954c36185930cab5322fc4619585a33e470cac255a783ee07cc1c34a9f87ca2a7aad0d5a111e556963eb922f8fce48bca2c55a3846a502220ac2fb0da21052ad0d1172185567e8f89142aaef23fc46290d886bb174c1f093032aee0d1c1ae47878da20bec3c353c788c24f1aacec1f703ea0efaacdc04923c556661b4882c922303ec488559786c60bd2acac733063a0b0aac9c6950de15646032822aab1f1a6c34c91c4909b176c3f4884ca47b18bc30b923d21f1563630b929eab17155c22384f6ab131eb4421558780ba0092ac2d33124c5560e5149581a46e276aabfc50514cd522627392aa969752245a5557d843251ea939d273082d55ee8a38720a5db1fdc20392ecaaeb2034ab555078a7a1212a42c13f263505e60bc9489138d153e22989650a9d1d7605784c28a9f4cfc0274187830e1d742a786030c0a147c2e0882aa33314ac8cc50cfa36e54c25c0c2190fee101c1c2496b8ba60f943f38157290a220c479957511bd1ff644993f0882b10543fe48b5888e4d9c92f93012a0e47c21aec7e902ba0d72146c80d081e0f845b5896912d62dd447d862b0b621f943f887f5238a47842288b81235e19e439484bb051a1c621aec35d116a470c44090ceaaf32dac5ba859316d155dea58892f126e445c8e190cfa19e55d62f88646aae7024c1cc556f8c2a181495a84512add55c61eb873301c613eaab7c69909e955b645e888ca63f174c98f556b8ebe54c2ab4c2650ded24a6aa482fb125224e2939d2731a69559e3b087b4aacb08641cc556385020af2939c8c10b3e49ca86cc3dd21b155662e99302a9df175c36794ee9a2f355468b4b5187da2d422f9d55903ba17caab0c7d72a65538e7a694730c5a053ca71555f85361132aaec3d503790ff63fb83fd2565556e34d8454aab317cc0ec8a28aaaf1034aaad0071d6a0d2478d55538fae301aa99c19107ba0f34a99859f1a6954ce1ee8191079a436469a9273118145fe3e887fc8be717cca99917eaaa3224c433554f843209baaa6c8c521b154cea99954b83c2267aaa4c6d10ff9551e38b84c2aa8312c430d527391de49caa35c52928d554cea99954103c22d5aaa2c3650b8d4b8641a91d188024b82425c5dd23a110d621a884aaa870dfc5c35541aa5607848f38a34a9d753ac51a553f8726413aa9ec7d12286400aa9dc7e7232954e61328398aa6f1f4409f9140aa6b219442d5533aa56521c0f089e6aa631fdc2038832a5cf1fdc20392e6a9d7176c3f383e529d5061e41a875d0a9e061c329552f84320c4ca3d552d906a157aa95c1e113f154a63fb84071061549e34886eeaa4b1d7c178552391fa0154612552190be01e2a86c6052a19540e30b81bca5db20b48fc8832a2ff29bca90950286ff0f840ab951b082e1fa40ab837f06a60d1c976937886ff1fa40ab90d122fe0dfaa90d51d23ce3044a3c8b46aa3f0fe417a5483a22e467ca41551d8be62efaa8dc7e90bb622fc46088b111de474c1ae90d1069a05d2a8cc3cb082d545e10c831105d954562a69106aa0717cca8155138cce19dc3ed5511a1ca543e35092b4aa1b18640de550b9d563fe41a48f06aa1301148f152578cc2495aa83c93b29b9541680f834f1e093a5674a8efb1fde0d2474f550394de2e64a438bbeaa03183c29354ff923608aaa64c661299153f614d9338a8670964a1954fb82c60e12a7cc2970e7945fe1a2917ea9ef0a9c9ca4ca7870a0df43f9833e989731946258349194d53d68cf881ea533013494c54f388ae11548ad80430d2a09caa78c78f105553be3f3880707d6487a331c6630cd21bc2a76c04912cd53ae3ff892f222e467c936864ea9d33ecc1a88edea9cf128c37b4195832a0d02a72c04921c5538e02381bca9c304e419f50398ef240e22f9c1e30be5537e3ba9038a9bb11948ce54db83e207d415c54d986863c1236ad2c70da9534ea69869b0c36204439b524b892a492aa6bc139070153560cc880d078941167d790450ef640daa69c69b0e161cdaa68c03b0d1e110ca67c8cf111607eaa66c70d0e6d532e34992570de153263348736a98f01240a954c58f8a204aa61c465010e12b21bfc15706fd530633186710fb552fe90b91b0a96f017404b54338d420a9ca19549985521cf2a46c37d070a059c19f53b9852a11329bdc04711754dce9dc8ea4a6af1fdc41853239f6a41343bc9042a6330abc39e52f18b5a186a895c63d225602c430d880b051d4b1e34c869b0b31485e33286710e6d0fbe23284ae845303c48f8407180e252cc11483ef258e04fc8f98357242e48dc53a52c780e208a41f7813f23e64a2e8e08a56a4bb14b49c151f382ba52448ea937887df29bca598071045204fc2ed91f325ca0fbc608521787a620dc1f89318a3e7) (q (ReplayFast.packedGroup 6 0x48445dc8177090a2be40378bc30642157427081311716039c0cc880d253a07042a387430bf2515c5db49f180e223dc8e985d3174e297ca5a9385177111de0388bc9037e190403881e70fce27c447b91d311de23cc2e986410c6e297c41e815723c205dc4008bc308ee120c2ae8cdd11cd27c63f389df974e297ca5a8157061e2ee24eec0fb0a92153e25c852289c3064452f8157242207040738bc915f20c5cabe428d8a9e0d742a78071051a27740ec84e121962ee414685d300e2153c4ee81d909c2162429a9585174e0d7c67c8a5889c3174c47b88ef23a6277c27085d313e204fc9058a5e93e34d9c5d349df8fd247824eec28d00e2174c4ee90cb0b12561429a89eb13e20d7c4f749dd837e190403881e70a9e174c47b88ef13bd0a3614680711785164eac28ba68a9f0a3403885d313b607642a7813f035e06945b0859313ba2d9447a88f70dbe474c5ed8a4f0c3e45a24eec28d13b607642a781af034a01c409f8b610b26052c2c0862f098a174c529896b090a522c4ee9579170e0f648dd92ce8b2704fc31785d314a22dcc59691e717b6522c2bc814b1706474c1ec863d101a23dc967861b0b1246ec25c859316de14c45b3454f80e2276c0ec80db051a18bc5268a490c5e2cac4ee854e965b2944a438b5296570664aae4a49872619045968a4910861f745b4904e94934d9c3178a49090a2caa526cb5f149a52d45ad9367090a2d625b2c5d321961624ac28a4f0a5214d45b2896b16da4f1c5bb4bdb82ae4de25b9c5d322262dca5b4c7d716e9161630f8584851b01c41468b6903b2294c1ae8a5e96d301c44fc8a0b86ba276a4efc4e12b725182270d00329610dfe317857909c23d32146c0710c8206fc0b881e7051a24e41bf89dda90e2d5249ccb6123822e2a42bc1bd10731cccac6428d886e157406d8641051a1f9447d933c8a8b24b4a458417063f04fc1e581bc851b066431785d3051a15141c4813f037a0f2c98194b517710a3618f819902ae18bc2e9830f051a191c2c485f10bd611d41e585032ab225a45b485470a622dc2281c97b174e151c2988bb688eb055c18781990c5e18dc0de813f24164cd4439885707b2445c47389392b3a070440085470a0611d45ed428d82ae066418785810c5e13142e9864111ee23fc47791d3118a1ffc90587d1027e16640de845308a20f2c1ea916310725564aa18417051a2da241cc17710021ffc0b88393174e120c1aa8efc8a8b174c90591d311ee432c5dc837f16e90c7e4b5827da46e2d820edc22505dd01c60ef81db133e076c13e81df063e190420781bf0ede01c450a431f8a8a077c18f9580871352d45ba431f83be09f42a28839033218bc0ab87e70ba6253c4a9910d0a8e287c1878a09245214c44e48589063e0e2410c88f711de474ca49486989724baa41cc157102a46b22a3c5790c7612e42a3875923bd190e31d91fc8a9f4a2c529454583be28d42a2827d03be20dc97195bd13b51516977827d84fa52721afc4b90a8a56fa13ec27d03b643d213ec35f03be09f4191c64106450fce34f949a84fb077c1af910d04fa18b432187e7090a153c1e9864110720fcc4e493991429153e0ab81df061e2822070c0e10a9d190e0ef8a3484fb18b40ab864304fa47cc24286d11416177c43489df2b6223dc477931b2a6e4ab2434c5d326ce164c09f87d1241621a4aa446438c5a055c2e987e7240212144ee830f13be56c469b88f70fa2474ca519142861f4d9c2c9813f269d09f61c4862d02ae174c2428a0b04fa277c310853b2b62190c47b806f11de474c18782192486482c13586cb027e45fc872427da6ce164c09f827d2266522a242c5d30d9e561429e88f7290a1212886c1df22190c8eac18a3481ff03fc19149df93be480450b463594ea18d452b52138c5e185c0d384fca3e7272c90089baa35b279c9008a349163170403644b3a77e11021fac22505e90fc6465890a86bf0fd41e983f1259e0c9c0ed81df133e28bc0ab84b313b61fa48f08a09235a285431095b123e634dc90e88f311ee04fc3e889c9116223bc8e99143071a0d7c106830f292546b60ef81db133e1fa48f08a0919f24436a5a8a228967076c0ef899f03320f4c40683f1078a18f494e87430e2652d451185790c5a443430d94a1096652d4511862d0ba6570c25c88f311ee287c46c88ef2b8e14d428387d124f50fd60ed81df133e077c517927507ea279c2e989db142a4a4429d91ac87eb077c517927502ae174c32087f707ea279c50a81910a764e0c47988f7222e236447781c101ce52a450f9213255a2724187821905ea1d0c93d9294a427474c50a81570ba61f44909920b144604fc31691432b8949d60ef95c124ea174cae192d713b549d631781df0ba6570c47b92750fa2571e8e985d3296a482c511813f0b265716a838a08ab87432c2c49585144614a429a8a09143e12e4adf527587ea23dc47791d3255a27241c4821917020df42d981670ba649d4a5a90f3027e165c51155c183be279aaa0c62f01c61cd416186a309f94e1e91e81bc90ff1cd427e442f8972151495743f387e610ba284c87f222e237447993870a11477e9d995408ea7151c25c87590c7611843a991df0e5e112487451df8cf212c48ef55bf8c5e111c9b381ad09ed56f68e089e6a70b4e149055503aa0613da488c46112210cc6198813cab6b) (ReplayFast.packedGroup 6 0x640e088f723a623bc4799117061e0764320863714be055ca5a817724162ee431683f3102a09f45c5893925da202426a85df174e138424294b284fb190444c827c87e720f45e487e70ffe20043e8953d06aa43945d38c61249909f60ab864104fa2d8447d85b1244d0f5e06c828126e22caa191c7d128c2400a187c1bf0c8201c40f380190ba627e41878a0b0fee4bb447d880906fe0c8c310864711fe231486c89e686472e44ab08bee861f27e42e98641107a0c8c18786210c8e23dc47f88ef118a43641eb8b9f0fce47dc3ff949517290f5e2e986210c8e23fc46288f711de0fe451a87e707ca1ffc20b83531d690c3e5fd87e707ca56a455391f7082e2e445f783cb07e50a36370867884fb09f45e441c18c8e18845d7401980320764146830f038201c41eb813f035e101c3fb85d30c8223ec976863503220f7499a8955079a10dc42190588c6b185406d862f0a06295c4b990cb172a10dc5cd84852b162e3a21bc615080e1fdc21b8317253e1cbc39991cf0c6a08949a2947a8a0723dc8e98bdb14ad0f5e00c81d9061e07041468071080e036c3fb862f0c8223ec97686150c32202440581bd07960f5c3ac884310621d9c281920312ae54cc42b93068a07202c40486150fee140c47a90cb12ea215c5ca45038c5e202c40486150fee1b7c4ba8857172a140c21c84fd0e6a25cc8e748578c5e13542d995a70cf2114443f47598aba55c223ac4bd017500660e0801907ba0a340df864100e2079c18792ed10121d4c1bf84752a9a23fa00cc1bf0c8201c40f3830f051a174c00c90cb0b1214a43fb88fb25da2e54ab7946080330a3418780710c82006442191f5037e079c0b187f70382101c97688312b4e1854404876b12ea46dc42b87530eb1215e31780e30e6a13ec27e84490ad91d6632092ed10120dfc3ee8843243247d419289e10fae2d2c7f64019851a06fc320807103ce0c3c00c87538292060c2038d1725d9006647a86df037e190403881e7051a0c3c3fb862f11f64bb49738615101200640d995710f4a13f421c850313c20dfe2f084d48033190497686190c2a18440b187f7080e569c3af92e711f618f431781bf037a2064069837f2256278428184390ea61e943d3863505e6006496e81068ea713d487487b105de0bcc11181068a07174c28146358ebe4b9c203872f0f4e076c8e745eb81c627d22c2c7d71729114e8658c08861f0c3c0ec84530b0a076451a45858ba611d46bd85478fae288a23ad0cb1445114e18781d90382114c51a43f387f206647a683f328c1114ea3087d106bf174c3f383e5297a191c2f79320861f07040388641037e079c187835f08a629d4a5a854688a725ac3f383e50a8e29c4865847529ea23ca1afc58514ea161418781c10c5e174c2f58589182a14d42428c0506be114a2f5c1c10b0a0c3c31788f723a62f6c09f936723a62f6c09f85d308a6541c60a4585861e06fc320807103ce07042e9896b0fce0f945388475103e252c8e185892b0a14d4229835f14cd11d63a1874513ba299a187c1c108ea432c187854794d625ac604430f837e190403881e701b60704317830f08ee21cc2a38a75173e2f6c901813f169e0f2c42b454788ee22fc4b590d914ad0c3e2e984750b1206fc320807103ce10dc2ae81c1051a18bc0cc8585131e29d42a38157180a14c4229844726ce4c04adf830f24be47c449d86090fca53722c2c62f037e190403881e70332174c23a86470bde162421b81c112d60f9431a92630a62251c22991d30bd5140e3eb858488eb11d447981bf0c8201c40f3855d03820a3441e84770a061d648cf896b0fce0f940e2881f01ce1d0c4348a670a62499a281c0710c5e07040df864103ce1574229847511fe231447b88f3086e066428187530eb33024a5a8a748ea7467c4b587e707ca07144aa881f0ea655fa281c1990c8201c441e81bf03ce036c0e0828d0c5e174c28183cb035e164c75e8c09028e29d223ac8f723a623cc0df864100e2079c21b81c10c5e11d423b81990bd6114c298863512d6263c2a38c048c6b25542a38a668bd7157406d844726ce13e409f873317b6292a23ac64100e220f447f88c511ee474c47988d9222e06fc0f384370aba036c0e0828d0c5e174c23a845308ee066428183cb0b26263c53a854702ae309c602841b00de117c94986328b270f9420b4503a3a623bc83581bd027e2f6c53a87e707ca1ffc842903d068e0d848064477a33e445c31a815712d6430c5cf44758aba4c241cc903c88a72f8c4b58a60838301c423b84750ba60704865828d00e2114c5dc87f70c7a1624294897d12f62f0c45a859288a706fc320807103ce0a3423a85d3038216248658bb9086e1fdc31e85290af225ec45a8ba70a622edc8e484b90eb24ecc52a8453253e473c87c84ee88eb01c423a847783b227e223ac1c100e211d42e98bc917861f9cac289de88eb06fc320807103ce11dc2e981c10c8e17ac2f88589219618bc21b8475035e06a452f8bb91792055c9b392010a062e2a23ac4370ba6297c5dc8bc902ae1f9c9008475171517e62fc89ea93eb13f427c84b90ad927c63d294f086ff51847a68451256a0dfa2fcc53d13e907060e081d900e227e223bc07101c62cc20e0c28d00e219040df81e708ee27c440a80db11ee474c47788f311b2445c31785d312fa297c4bd94b502ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc05380c721eb457413d50e98afa0cfa636c06118d9438e06c82bc82f305e459850d98be6269a867cadb0fae2b42866c48127b13d0e9cf8f42a1971d7430d50c389a24f622a3c5471465400e8018bc4a14707cc0fa82f09fff057c8ed4ff78c7a208ca52470f8e1e144c2614f118d72441437b4915922a4334832877120cd2456834906f0efa41ca434c869122a5412777c3511ddd3bde1a389389de33bec1a58fee9d63096c8a94e9f84a650720bec18b02fa171a740c1851d013a6e0169401236642fa100c25704013a5e15293949d0300fc1318113296d39f634493cc9cf714ec324407f900e0fa4194807f243516762ce92b69cf30f7c20b4e77900e457a6d2c255013521f617491fe88a722fc229887d233e35ee2ce926c965b10145964d378ba214f43c4892b23865612146c5d5051a105a68bc17b026e054a67cd2db106533764b28594940345f400449c38af615f430786112875265e4cb89c300e62802630c69508b5309e37f94029813132423d844097df16cc1b7887897c71a549bd400d801a259a100c2a504012ee635e88789743129464a4b9f8e6613e243cc879045601a42e34b2f893a2cba5cac6b1045e4f125c7c015001e026a5c3c29d28552e0e5c78b83170e0d441a18e9a971f2e3c5ca8f11069a3bc25cac34506a63bda5c7ce771cf60d1c7404b8797063a5c1a58eb097070d541a783491ffd2dde00a800f012d2dce3ba941696df0db4134841f07212db63b9941696d30dc46344b67a96e01740e7810696cb0634252809e96bf127c37b4a4f805e293c03c4b5b815208440758871113d2d6644b88a116a7084c002827a969f05ac2868b4b8c32073259dc40b0ed604149b44b2f8d2a1bd2596c16b020a2bbe0c981cc883b10741c94a9f86c20ce254ac23104763d2253aca75152a3a0c1a28ef8952b0d3c1a18e9c94eb3c4c7598349200129c66bc848120c5298634f9288897f12fc2934a598f06120c5024a558ef21dfc85c4a5189a24f4a392d4c90e49293ea1381fa949b174c98e4a4b920a259c34b84ac94931a04240807d277a1102505c27722ce455a4facadf057e44c24f5c9eb1fca1ddc7ee49eb8ef61de485149e18f8e0cea4efc05313bb00a403c49918cfa1abc241877d0db525f634088fd088225d6465889092af098c2d2c189012d167e2cf85a5090d0a3e38a828e92733fdca6c901e8b1316248d094588b13174c2c4450b91b2467c285493380820822498c72116762462497c061048e0272496d39d125a369401c8db8925b00c401a8e7c92433b7c77f82371d9523be73c834d1e09168e2bc857d0fc114363fb88328a17143428585a324dd237e34992570de90036008800d067a19ac11548c7805219f426888818902110243fc29d21c521a674f8ea906a239e242bc15b2a36105a400d1cf219d1ffe8ec942e8ceb066433a4759953e2a5228dc6170a351d4e08494668e5f1754992466d83e619b22e6c5cd12611b9e0f689328dbf4a3441846338f7613943da45f589761c620e1c3e50e8a070a187c30f0b4307642fa45738e66155427d450983320f5440c431f91e6142446c8632861f0064539830f0c5e06642d080190c8217d40ef80db0ae60c7c9229479165d17ee20092b28b430c3c31780190c8206fc97281e701b629cc5e2880d03320c7cab58b848387445c8cf881d103e17ec0e1430f8ae606fc320840f03ce0c3c2a2c01914e5114e1f288bf118624b48cf91c326621682187c0db033218bc0ab85d5063e15141ec83e50dbe04fc0ba91d311ee114c0d7959d01b605440a58b8713220c3c5a746df8c5e0fcc5a745458baa055c2a24637857e2b7c15c45738ae617d231ac139298d17d600c8a328b0b0a0418582be8ae7077c281c019178911de2bf857d06790c7e23b831f0baa0f84a4544e1a4be47c223bc5d526050e2643991d3222e23dc1c443f5897224821f6c3ed2b6a2e921f6c53d17410f5e8e1888107134d642f8864e864717540ab83ed0fde231c44185f111bd0a368d2858884fb174c49741c587f20fd48c941c18dce0a32038c0452abd006600c80710c8209f409f81c503820c8c0ec814f0306282c3a985d307ae23fc46287dd0c8220f486c8585209d0c8e2e983230c8e18842708a62864755dc28141c184fa04fc00c80710381071613e813f003201c43208323038a07640a7818314161d4c320883d07f20e221ebc647219618845f743898fba413c81487d707ca30220e2c5d30c820d741c48a6314a6188432388f311fe23140e2889914e907168cf87e707ca071440f841901ce1d0c17c85f514950e26320815712d64de48e988f729222dac44c8bfa864704fc0e0c5d303822ebc47a88f70dbe474c1c48a5f029e0c8c2b98bb88713174c905430f87f24d7c1858281261a0afca8b8ade84fb006403885d3061e076413e838907ae298c52b86212aee191a1ebc35d02ae0f5c23b84e12b6223dcabb88ef23a6309c03794b5172a25d44b9864125da1814404951109aa177c5c7848524222e6c5778317043251f413744e1a90e2e4223bc15716d62d54ad095b087af25ac5fd847711e656c21c4c30f04fa0d740ec838914a60fe41eb8a4a871309f41ae80710c82138440688fb25da16c43f884d50711138613e896b061e550c1fc83d7169d10de2d9838687af0f541eb43f381b22caa13ec5d300e2) (ReplayFast.packedGroup 6 0x4ef436d86dd0a8201e403e85430d521ab435585db096a056447488db0a1d1e6e60f802d13aa31d43cd93e1045a0994125944318fe319c445888d00aa217c47693ff18fa120c4c889dd19020abc61653ff8ca2321a3d3c57908de120463d84e52ab51e6e016876f0f4e3204344943b18fe08fca21888d11da321c3cd87b1190631f435493fea87718042d587ad0f5e194a9f0d403190e194460f802d27c250eca21d0bf0d1a1a0c64286f918fd50ee63e860f0b6a2214445913f10be509c61d852100a627044e3853300f1509e16b82cf190650246335403861627529f0cc1f0b6a16ac11f823118fe319c37b86bd2b2612a29dfc579277d15ee2bd857f03e6018401286130c1e4ba404b811301754f7e2bc92f58afe49ee0c2927a92fb12044be47a78c0216ac3d392f48df315f42bc86f8a3b3476463352d18afa15ec34892d0a78f00f42da85ab013a025c09084a6a77f11bc240848318f6522463e53bd80a601e29d9c2e919054e860c08152a5e300f42bd857f015a561a29fc5ab25e10f0622083c10a7d4e7e31784faa73b18ac27d53998d624fdc5788748a72f015c28292c1a7ee424644a887101d53bde354802d047e120c778d2c1217d3bbe34c85a28c8b15e43224df39ee642d411c8d969bdf14dc5134bf997f2384484884cd21312fd623d8bf48a3f183c28f4bf997f2429c2658e1e97f313242688e18942f285c5fc4ded9bde37b46f949399dde3bc449c4ded899237b2777cef71ddd4e4e3588e9aa71311bc95f5167841e459c32543b98e0250248b3827a876f0ee41db489b8fe6226a9c2c479218d4e0e2408442a6fb1e8c98c524f8f3a4d42229c3e508a52fbe2e28bee92fb00bc4be4a49805e292290fc5d3243d431e01d924e98131a1c60449578252255a754c689218d007e3108ea8803b007c00e44458d1e1112893c29d224d1ce63838738a4df0d849374cf780de33da5b2c26916c91176345845c925f0104497537b8f8648fa28dc60f0a354de61539448a1470ad49d040b98172551a0e2d0a303894b6685192d8a59b1754a45401d803a4b32373c6ff0dcd4dc606e9594a6d31744ac24b5187ca2d42222c03b08894d8e136818904dd4d3e1128384a68b18bc31688baa49f1a3c92781fa8bcb1794421533d800a000ca1890bea66b011c88d84f126c64afa998c689217d4cae99593411cf94cae01984cd01854c9611a9292a51b0d241a68f3881c318ac0704f699ed24a3477382371e494a36119822f1fa93da67b48f45047a3b4a826c77320993d569468d311e7e09047aa528da51a08d411b8d62a51b350c11c8fac92434a349928920a51b4a347655325845e08cc7d65321a72e3a0a98ec52d14354c6e7618349201d4c2634493d6a60716e430d52fd9126083a977d0bf0caa4fca975c86d10c54b961a483551f3a27847d952e382d6329a96ec46f08d948ae332922aa2d3102c3b58105034245a44108cf8a5af074451151998ba2466446c92d6931b097ca7649618bbe4c4a426c15b1099254e4a9898d03a245fc4b052db82d62bba5cfc55d01ba2e7a87bd443267218925a7c409169d3aa62e490f691df3aa49c9834b11dd4b5e479925c9ddf24e47778ef0837706ac0dd52cfa2ba3082782c19908193aa69c98ea906923c12499c261126544b6308860b0b8d1d3637e86890e3e44b49eb474b8e9619643a652b78c4e194a959c7312975486e45e88a0a3ab19fc240845ca3670a4476a50d789ce34925a3c15b26f247549c4490783d61ac44834a938e661ee24a3d32b12cd22ce69082351d990fa690d894711660fa43f790d694171abc50549d593aa07848d98b471525061e41a8186a1af056c86b45cd8fae1fa42e651b383a227525a6d1b328112d1e5a38019169946ce8d993d6a55b10249ab529f939e14dc4e6529d894615ba7a5cecb06923d2a949cd431a6208bc68f52918fe20cea440c02f11014a367aa823d1e7d4a2e2ab84faa44301cc9104ecf847a3b3a93dc03f02a549d62a592ae967f19ac37a4b37966e14c459f4b37966e14b459947398d221e2c39c526f87560cea936c7070f221cea933c49523494936273924aa48b1a5494452438b8e0dc4a7f52298d5e48a291bc6a90db6476448452298db64f7c88c522791d61d228e2c5e1238948763d88842a42300f408f80ad0ea60b5c5b3842f01c9117601c845c842b015435782390429458634b9160a403017c0bf8096a3fb08cc357805727c147ce24b8d250131478612791dca287011c22c91431175468635791a09dab010476a51df80864afa8edc029099622028ecd13f11f92fd626589fc958f0ecc3e6833e942f47645fa8019158e074450b51d983c2285a73ccd8b0902423a692d47308ad071e07381c696ff01349be46df82ca171a2fbc807103917b62e987e70bee17b497e41a183421b7a209c4131a4a46fa5bcd5ab079a39e24a0c15712812a6e0e7839293b3276454d81e116f12a6e0e88b7f15351c4638884c296ff00645bf51c98d4245bc1df51c183ee07cc1be48818d0222025a9c6b10e022d4a8d6d13f22a2446432c8008a34b099437951a184264f7c36c4e6b9cd6398c2408d08a32736548598481213533de0178cf6a2ff00642f9517d8d221cda8b4c40b020a20cc30a86190a4e170c0e6417382e6191a899c6ff1cfa029c8dc512b879a2a92889c033221b)) (q (ReplayFast.packedGroup 6 0x183c2bc857f0c024a648ac804d09f6054c2aa8557187a266c0a38a228af731fc2a1807d189e307c2da85ab21f631ec25684810d563bbca728c850af630f2355cc7b185a183c3008c8109fa50322bdcc1f00fa313c63a90fb18f612040ac8c71048215e42c191d515fa232412291d88a8705646388c1f048201f462781f918ea011415893bf04064ca40dc9163266e43ec1228c81187a19ec6428c7b18ce1dfc8ea86af07e30fc436d4427808a0ac48b14423822252da0fcc6130c2215f42bf81f9078a0f1c19e836118e910862bc857f00824e82102c25f041108062bc85b50b5612b425784e7253107e663b857d0afe0cfc639807d189e15e41a3932d1909056603e8c4f040201f46278159054a184c308857d0afe31d40fc833f067a0d841e241f980fa313c0ac82a518ee31cc03e8c4f068a0d1c61e959b1909056603e8c4f02b2081403e8201189d056603e8c4f190a05640fc820184ae31d20fcc07d2b5e313a0acc07d189e184c3008c7504ae056463f8697286a08040de4159987a01f46278c7504ae44bc63d858302b215e40ec8a2282b316d42d581590d9612b460f8c7b0902183c2bc8601132e048c0978c2d18fa13dc2658bcc82b331d403e8c4f272a01f462781590c26180415382a50379056602085790afe06140a9407d8af215fc63a807d02b249ec61e4159884630ec01b815918fe07e42138c6704661abc02b84212885109e03e812918ea0624131809f084e05642da85ab0af6010c25386130b720b340e693ff03cd07e663a807d0312108c61d8355190a00dc0ac8c7f13aa07e463886ab047a00f408e9443110a44fc9f38c6704a250e2211c355190a00dc0ac8c7f0d0601f44ea8c7503f216d42d5805d0f36108c0c487a718e208f4a21888d11da1aac01e92f1278e49e40f9846f2716319c9fd85430616320c3b793ff26a11e9e63a89d50c2216dc169842705ae0c34419883b190d108e63a807d06aa321402e80370af2010c953846f12ae056463f868318e208f4a21888d084623b463393fb27651e6e08981090d573bbc15e45eb808656ca211c15918fe1abc119807d008622344768885227e27540fc857918e24fcc61d842308b611bc24b830b0f0631f2211c6670d364bc415e430b8d0608cc35786da82b3056461e86f906aa32120acc07d0af24bd463a407d8c1e16d430085ab183e108c2f58c7d061601f43488695190213d463d84a9099211ec4fe407d8846307c03e823118ce1af40f9815918e2275435583090f351aae3d18797138501f618585eb18fa307c3558c3b00a616d4307852102b231c463a842304ca01f401694431382271444585312a410c2e4ea8159061631c2355cc1f02b231c41678c67046200b435545eb82b231c460f802d0bd60b3c63382310d5517ae0ac8c7118ea109c60f8c3b00a6108c0ac8c710f5e31d4132807d005a275430785b50c021e9c3cd94431116217c40b8c7b11c211bc2b7856d0a4e1adc06185ea91c300b4309860f0b6a16e403d90c702e213140f3856b039a0b5429348178f5e183c2da84950d2a499c2b686b70a4d1e9e0ac812f18e11e6e60f823118ce0564638807d0c2216dca3a8841190d108e2118c7e8d57510c442913f284d108e63a8c1f005a0564638823f2886222c42f86ab18fa221489f807d13aa07e43cd93bf0f4e0b04211921d190d1e6e03c8053284e30ea355c48300f2014c02a8c3b059e319a287c7770db5056660f802d0476510c44388a502b231f42878c830ae31dec180450f983e056463e802d0476510c44688ed1116217c2878c7f0d061e0c24186db277a1abc61d82e918cd143e60f815918fa00b411d94431116217c2bc86b70a1e4b440f9801318ce015403c846f08f6318463d450f983e056463e802d0476510c44588cf05f227540fc85790b6a16ac64082bd181231ec34a804708b6038ca344159983e00b411d9443110e2294445885f110a44fc17c86ab08de15c463f81590f3630ec0298075102e143c633481782e231d410782fd06ae103c1c9479b983e0be4355857118fe05643ca846f00fa1464356c1190ad9056660f82f90d5615c463f846f02b2320a355cc1f005a08eca21888b10be0be44ea8c7503f24ef461d86ad057a01e402a8c670d5631fc34887a112051ab660f823b005a510c445885f277a30ec442913f00fa31d408786ad18fe150c3cd881711b71e549a8481798fe14a460f802d0476510c442913f00fa31d430885791906568c6338c8704a6019474f87ab162e0da4a988b1b16462c8430f8c79102e29323cdc76f26a2320cad1877518ce321c640825328491ab611d802d2886222c42f93bd187622344768885227e1a0c9fd8c8305d223f463346ab98e230b41748c830ef24f3a2b8c9d503f24efc3d382bc80fb1e6c03e8c1e8a87131427390c718f501f663893ff00f9143e3ca8c7504a61bda0acc02d0476510c44388a5110a44fc63a95a318ce094c35e80c319021dd418040c38d221e84379407d805a08eca21888d11da222c470885f228a221489f86411832183c2b885790c0216ac63e865300fa31fc0ac846f08f631ec34a8c6108aa011c26284fb185a1e7ca9380c30d4e1af4002821318cd056663a802d0476510c44388a51116217c9de80791876015463382530d7a0ba462b8c8319021dcc180407d847600b434187830906) (q (ReplayFast.packedGroup 6 0x531ca5881e30c61531ea5881e3297b17cc60654b1a97a52c40f08ad4a97b52f4a5881e114de480c5cc54bda96252f40f08aaea97b52c40f094bb8be62ef2a59d0772ab6418aa58c9b52962267ca4389e6a96317cc5e249e9a96652c41f289e8a96352c45e454b3954a2acc1ef8adca9630fac1f28b8aa9530b7c82c540f81f6222ca078e5c83f34e4434e8f89276e029c0fc9078a2bb45749fe47158e2a204a4b2c96504dd525611a8ed6a69f1fe49a75307a60e29ca8e5c5e1292a472a144c4b1051149c63b6851905d92a664998d7890af2a64938885699af18fc66b54a785f62a2a3a8d47d0dd21d4441954a58e024e0e02a925b8d62084c57887468a174afc16143c58e8a142a144c28907894926299845f24b6492428350d7808e435a9b5c6b10e913a6e1188e9a8e1f183c387514d92a64daa067c0cf229932be33e8caea6571a049c1524f814a4caa926c11b249d324e3bb8c9297df16e45f74991847226421e4c80d079132060168c80990f13446434c09805e302200ec01500391d5e023924c8a37182428d47518eae1d44a51c9530cf15286068873ca93b044c5b35237847248da7ffc5bf1ffd1c3e301870ea3fb1a0c8fe4c858d523212a4dc435095d52563e38b20a92714149cc549184320c44137548b88163182a44c30d2ac545362ae914ca8eb12d4a3a51af8fee05ac20495a7235d47b68e7883298c331848f654858ba2191aa3ac52b24b5519e206875920b105a61df81690789250e4a18096a8b347348db535f8af2563c8c5530f92a64d7a938c3e307ca2a62224d3eb09f213ec2249270833f067c1ff930ea8af0b247c454498d2a1bca9f5c73527d5511634d84aa811b02341374b4b8fee1024a224831908620c2201c831105e17145a543c98806067c1e454439e962b8a275c4dd09d6186aa1dc2bb277e0afaa1cc2bb2a120afa8dbc953236d3fbe7f78f5106b2404aa1acaa507b62a72a13c21d239d505e0ab9194a81b1ccc3db52ad90864ab29ffd4a70ad54f9e3bb8fbaa7c343cc83d52d78c0a185427b52b985c604c28d7c6e928fa46bc286515fa5862482285c5350a152fb63968285057d2fae27382c295830f8c2ea841722be17bc95c4a4394864b5c5604a4394862fac00c8bec948707845114a41948629029efd4cf08894f1e0208adea77f011410453b383ee07c45c14f4b9af23c4c11f90709d0b3d2c74253b1899a37b20b9c5d502e54e8630383c6a72b3fb479c823b1b2d1fee3e187fa9ff34e547fc4b3f8cca2cfa9cacf070696413a9aac0550d5e4d529c5c5af0b621b229b0c6030c0e02ea9adc48118f54cf63aa82eea5873c1c9618c691f6a4cde1178f56a65b3c1c961d2c31ad52d0e43888a8967b195432b8748966f097ca1a4b35966e2d0c59e8537166909f613e92d48eab254c3aa52f59c7a02946e84e279c4e3a149fb8ea6a5a304c417187b8a54f08ec7f24f83866a0e1a7bed13f28113a2e7458f83069a3df2951d32f0de93e7676f8e8f06923e72934d04f1d573aac1aa8f06a4cf0ca4803521d8d4613949db520783320f128ecc6970de145de3b387f50bf5458e40487c3106544f61df91770789282e99e8a0aa1d3271c29d89bea0030124a70866512cd2916330866926c1290e521843b14893bfe7d6823b1dfd1e1690387849d3f20341e44cd7a8aa0732660c16b080a4a8a657c771282d321e3438035088132163b8926899071a741548ed509ca320a447c075111e5022641c2a922b244bc12d84ae99031a0c11f90be98ff0154118807898f708e463d4c7d814e08c41dc4c7b8052548a377c695220a1bba315c62b0c8531e61b585c698ef1a5c12d86f298eb254c9ad876c98e7015447e848300563092638d185184d319e30a860527613186404880b236e4d8262cc6af140130ee82c8c3b2001313e3be9048987b07cc0fa82ee98770e8c7c44c2d9272060c5c14c1f8022026a60cc3db20b12f361658f8896ab19e4112948c964717741ca4b218bc20e5258dc2e91ec52c5e1ee83e116a92c160248208949b15fc874459d900e0f7c20b91710b3a230a524c189013d0cb61968300945b311c672858319ad266e3ba86fd09a21c82481cc59047a3302474c60f0af2180494c9159092a13ea470c23727cd196e02b81eb227e211432d93f2919308dcaa893e6902f46b443146ab9972160c657465d8d62455a2a1c65d04f5109e38093fd0ef21aa445088bd0e8d07e68c193fc82b344f488a407d80fa313c2a1893300fa313c2a1804102b231c4307857d0af215fc3008c7f084e31ec0fc8c2d0b4a321463a93df04ba30f456f8583190213f42688b05046e0d346338c7306c60cf22d2c57d0af24cb22bdc04104ba16920fcc1b303f1109e03e8c4f03f21a8c213857900fa313c8ac8543092e4a640fc860f0c0213ec15990fa8a8707e40ac8c7100fa313c307857d0af2180460f86ab02e2205c63f857b0482150c1598c2d19021dfc4648c7b2532456427d85550aae4cb45168a230fae3212464c4d11491205e03e8c4f03f2205c63a46ab80fa313c0fc8c750d56205e34b86f904be0814642820322a62414a768027185a0acc63d8c3d1902134488a87a791a221ac06446ab80fa313c0fc8c1f02b231c463f82410a8630b42bd82b3190219f43bf86ab18f6120446384d10f37233c48c890f27821b6a355c07d189e) (ReplayFast.packedGroup 6 0x108e5208b0114fa2c0c4a08af2851f08a40ee86290abe027c6bc876f03320e6c83b8ae308463d8c16782cd05a20b1472e90791f12014c05486fd03da09fc44f88a110aa0a3c89791c920c643dc83d8431005e1b9c4cb88511c0a160c099804502a63aca147c76f1e263d2c34487af051e1c8483586258992418a211c23104723c4c838937904ef56bc0de422983ba18a42af809f1af206641cd830d05023f047c482290e6209dc11d8f13214653b40de42778ede460489f9151262e09dc13c8e5d000a1964380821304cb2c6c83c42299f123f040ee86290abe027c6bc876f073641dc32591511146282c18041798452078c19281791f8108a63148199199a334414082651f8208a48c4842308de45f48c5862520e21a74a6e46258332333466894d32316418c34c869d1479108e1148fc103ba027c6bc8423047608d41208f131ec641c434e91dc884708a414081dd013e18a40cc8ccd19a246248be94d3231641c483186990d3a29c483d86250572257457e42299f820a047c481dd0c520e6c83b82bf0576192c06f889d1126250c2f1865313922a446bc8423012e128c72e8061045241c2548c2811f82282e120943b20e1250e0ee809f1af2272411a82411ec641c4184c6bd1b0509961408f8903ba18a40cc839b199a33441848265055e0aa48c48e05037a3c4c0538277113a44a44a18d79013e4e942f180610ca63d8c251849720e2418c11981fa92870e6c1408f89055e38140538277113a44a41548f13190245f483842659f1207746668cd120ee192c44e889f225244ec8a2826508de178c5058f130582037c0d68eb3006e4cc453a90212a720e3c7a583671285282e1538e05190e24148314265813e35e41328f1326121bdc7a54265854e456c7029063014e00a426880c6833f02840ae8265033e0c4c0ea822d0c5206641cd8ccd19a2282c8c48a911f121cfc374869b0d3a4bcc8318f13262222148a89317103609dc72e8e0501464af2548c629033233346689189151e18a40cc8ccd19a24624189873f0dd21a6497980b90c360ef48eb4a8f8d3a1cfa505c15d01420754132819f0c52157c3b7822d20ee40845058f1322b60974122825f20c635e47b190710d0e015453891a10be62a3a505c39b045a1dbc1898a0b20ee3f045488e0528c6009ca029330952341dc1898fc10ede08b4a028e7c941741dc7e08f89230a192a35ac0ad1cb9067e1898fc10ede08b41cd82811f12067c17f88a7114644a48a8881b0c9609dc13c8e0520ee000c32b82b5217e3c4a0cfc281062607541cd819f2b3a40847c586b5101e41dc398933d0eaa086c129824521de4bcc9f482b8833f07741fc819e8b0b456c831426582ba02840f1826516620c1c14081dd0c520e6c2c290770332333466891891f1208b454894d3231645f4237906303fe41c478982b914e24c4406f9279013201844428e5d235a3d8a2c2c3071f823e24116864b22a245d2132c2650b0a0d5c1fc8219204227547b1822d07360a047c586b50aea3e244089077276e45f433d81ff20e2282c7894a91845a06646668cd129a6462c83181ff0d3228f678982b920f653444aec1ad0b063aca35acf890e36192c15d889d048a097c12e88931ec641c447e8d788c6341e47b186fd27310996132858583ba067a147c695248a453c0de426586ae0994810419f881e533a0aec15d03a216140ae80a10c62073c0e986b51fe60fec1ab876f045a08647b1819f051e11bc37690710d5e455c44b88ed06161b6c789868110af43ec831428f8ace2f94835419f862656744a9819f050215d4407875b0eaa4acc14746b587324082318c15d039e074ca67458582ba02842c281d11fe653c2132c26304ae09941258d791e2641c47b186830d5e3a6a2c2c0a102ba07444ea94f103320ffc082828121ba44f20aec0a10b0a46540ae45cf8b9e48e22d3d1511035016e35a805b042508a64708f6282bb18c48e8815d07f24164ace9021171225745618ad303b228f41cc82190b4e2b3c548862d2b5a0fcc07a822882bb4c348e88857181e05745bd48578c62474456b8ad303b2215c51e530da9762aba90ac4cd099652ca8cac1df0c6105760ae87ef232939de01e81bc971352ec1f28c0e8b0b02840cc839b19a2275431880d91c0a0a042c2930d1f121a74053881b113e451405f8027006200a401a8eb31af2418c8a7933309364d149af4631a96226ba050c63103aa18c40e880a096bb4eb47b140a18c6202840e98b5d080a41644f989e307be28aa5aec0a10c622e245ae89e313ae39dc5154b5d83a62d725c4c1cf0c61100e01e94b681432e2497380a0851f07fc15d40a18c62064c5c480a10ebe073c205921522d216c42e0840312a6074c07e9223062630f4810948b28fa1ed43dd87310d36159c14784ad04a20bba5f2ca0f143214ac5014bd794e241c25c4c63103aa2e225e7cbcf17ae14e45f24b89971253c40e8863097132e2431855058a72283a5c4c1d3039e2cb4a674b5d97122d7452d83e9178153d60c99168a9e328942b5906b1006283aa6cc2311ec5519e0ab953a93cb45fc90189e4971b519c5c694d8a9cb17cc58e4c0f8be6303a5bdc5f316f5537611e8f12971b10345c69058a9b32ad42068a9715424162a67c3932041531e1688f628c6318c4a6381dd15a9531e31881dd03b252c62f98a268c63)))) (q (q (ReplayFast.packedGroup 6 0x49e22d3c18102f23f04702894312ba169c5474acf814a238402b90908b4f01043b785a720d61e843c7907120f22b3c431914522a222a45798e5d00ba2bf4580c11501352bf6116830095e71a741088f8906020a741168206959f1aa402080352356397402e8115013608b41238f63017e4f0c18045a7806a169c528886710c644ec8a88acf20e21a04569c47908812b3e3c58b8720f22b0e7c480a727f92a3e4ae876f1286381401a818102f23f04789899b1116221c8a288a514a241ac3d09071047a0c024cdcf1303f64a5c116822f20e23d8c34886bd0de925764a18e05030205e4050864113364e447c48a8f12ba41aa547c0a7006a2944498886320e245443d993fd20f1266e70280351f8202843208f131336222c8a291ab1cba29449da906a94a3169c064499b83f64a5c116822f20e23d8c34891dc928738140c08179128641ac5288a8f025641dc3438fc1006a02843208567156e39748d5886b10aa266c3b09078956f010402e937f04c2026a547c94320d638140bc8181058604ac83b84d1139d29464a1906b03020284320895d825615ba3d9c6b70f65250e702907709a21a1c0bc8fc1006a060405086410f02265c064907910ce44ec643847920e21adc4a1893305861d8459a494396820b0c3d9c2611b0506064ae906322b61ecc6bc81791f822574831915b1e2608ec4a1906b0302381401490772612222c8a291ab023239724aec94320d635e40bc8fc11c0a294483b8a8f0ede1e843c7907112ba41e2547ce0502f23f046bc894314a241dc83581810052028432085650a022a3c9c88f89014e02fc431915110da4ff483c85191cba2a4602980ea951f38146bc80291f823c4c11d868f281e42fa53ece0500523f04789823b0d1e4e3c0644a51a0d600a405086410d0e1344064886710c621ac89d886d10aa22044cd907120f21e542b285010a32397402980a501d5250e0c08e051af205e47e080a10a5204c40e8894314a2418c8ad8f13047629f43d9d55b0d364afc316914f002206f40cc8eb30f663c4a53ecf130ede14a470290770f7213349e982e30dfe3e22528c47b09962adc00c8bd2928703ec5ec418182f23f047028d79014219040c0894320d615bc3d0878f0ede41c483c824112ba418c8ad8f131417501494b495d84824f447c4802909021a049fd9355121e3d8c42f89df05b639724a1ce0517ea418c8ad955b0d364afc789862d229e004494f8b2b1d661ece1aa93e114e910fe4a1853b292d06067028d7902f23f04050907712ba1dbc0c0906b087e418c8ad8f1304761616a029308887f02846bc895d005210e4268868713fa0324538886b20e221543ca899b20f106067029077099a4a7c4fe82c308f616120bcce0502f210fc0c087a30f520c54838906b23be24c48314181887e1dbc0bc8e050142190483b87b320d604b43ce856720f21bf40c08f131416418c0218d25013e2906131902083030964020809f0136018c02e85270c06185c0c081bc94173814528822d140b292481047b3a0ee14a42d38a0b022639740528a0520e21ecc1688f631262418c8ad8f130466493a498c4791261282e2d39077141641c44fe847920c6010c692809f0636273a51ec2d71cb9282e2d38a058f2e4ebc83c9063006a1a1c4cbc0c9228e2db221fc1791c0a0284320871d20d6169c21f471d825a15ba21fc129128505e67028179087e41dc18b871c9263132c463c68127b11c766bc87a920d61e8c838848313fa132c831915b1e960c4e18989bc887f1dbc6bc80a10c8210fc83587af0f3a41c483c871d0a02159c18e832102363974052884520c6456ca2148458cfa1344866471d8dfa41c43548d790e3a418c8ad8f131e964c2491388848e3b1bf433e84d1118e233c48c871c887f133421f831713f910fe266876f0052120c23d907120c61e5c8ad90791e261bf4344893082f30284320817920d60c66097856e82f338144cb8315087e41c46bc80a10a522f6424188450a76132c90a8a0520c618b48ad869b229e06f40bc861715fe045c2918319251d211601480c110ce44a489d91db20c6456c6408f12862b029c0528314887f35e401480a10c821a4490691e11f123d8c0538055087e41ac2b785650236140472e80eb10de21948d5443f814210fc29d853709962814831915b02f22bfc18c8b38887f35e434891e11ec601549068f89014e07b401480a10182219c431913b10ba250c21f906322b605e48d681171cb910fe6bc843108f610fc422844100f201dc0a0868b02f23acc83d82a92671265e6bc8e05014241dc4ae8997025e41aa4cbd077099a265c838877d09062f424cbd077099a00a40648867225244ec604906322b61a5478991e10d1253649e6495d8c8215bc83584cd1287284429e89fc8dcf41ac83b87bd09921b9a4a0c69b25112146241847b20e21b9e92290628c97042c72e45a7899a132c83b91df20c5157e2d3886288471cdc8be9444862b515c72e428f899a13448358277892e418a114ce5d033f0b3c7b141799af23c4c7a582310d2247847b1415d85c63972050c15d03c205740ee8629014206640cf81790abe027c6bc8229051e3f04571823b04823c4c8109071166e09da147c22925c20774314855f013e35e40cc8ccd19a20be418a828f0f521e8c8c4893d20d60754838955b0906418c2118a8f1e95) (ReplayFast.packedGroup 6 0x6867898d79199a33441168f4b04621ebc7b190210ad615bc16786bd16be2fbc23085c706e248ac9c682d1059a06820fcc77127f1067e831906b024e19046bc868903f62234476819f0ade11bc0fc8a4e833f1dbc3d7879d20e241e424093f883033c4c6bc8ccd19a214a40cf9063008e06041168f4b0462491434a849909163d8c81094690d7a2fbc8ce83710de253fc18b830d287d06063448d79005a4c24445888d10be23b4114869520e2120c3be89910db63d8c3548180845335e4944846f00f207e602980550451067e78986891af211ec2648c09218e233c11889191ec62db40c0c2d120f105e6702817908de067c83181810d3607e424b8043275e41ac83883a510fe3e2405389311f821e0c3818301114e228c486915104f6195c32c86da874b3c4c0cf906303f24ebc8388e0502f2125c8358043074a3f0411e878314150e963418e0500660c5405f8867225242fc11990211ec601844ab41f99c0a05e40c0819f20c61a6c0fc804d10fe3e240538d7907763f04381934503e200a4219846f074a41ac24a9071017e219c42e8a5100f219fc028907b21fa452a1d2c1811af207e40cf9063009a0eec7e087031c0a05e4014846f01420e9445486d710ce21744ee8adf00aa40841228f628e0708b456f46d7819214ec18043bb833e418c0fc8181055243ea0fcce051af200a40cf906303021a6c0bc846f1e2607e47e0823b07763c4c85f868d20f643f453a87c7222206f431687e0874b00a41d244c780520a3e8d59535277907e66bc869b08de381418a8f13005202fc4338863225221748a88c8120e207e472e82cf18fe3d8a0fcc7a3241a3e247898e0513be084411884c68303067c831817908de381483b81f9092e4ebc147906b20e21df40c086d70f7a284404989048daf096448245fd814e1bfc7598721006245220c0d07120ee41ac3be8e051e261b5c7b1818105861ef45a041818bfa060236bc233061647bc73e45fd806619f492789970466131ea63907883f341dc0cf9063086605e42378e051af200a40fc81f1009a1a8c94c9345098e3f042fe8e5d0dae41ac24a907104821dfc33e93551ec601948a591f1016a0afc87d46d79af238140bc819f20c641dc0fc84c70bfa3974351804d268a4a640f88029086611bc26680c910ce21744b390fb045a0afc4ee80b500a247c48a544c7833e418c702817903f235e423780a10c82131c835849520e219f42fe8e5d249a41e43b892371ec6090c48245fd833e418c351804d1c0a00a40bc846f2356219c42e89df045a259a263c19f20c638140bc81f90d4601346bc802908de1334064886710ba259c116824313ba01547b141f99af200a42378f1303f23f0411d93090777222c1d2d14510be02fc195c00500f107e67898d79005211bc050864103f241ac24a90711e96320444591452356397492690790ee24f3a0fccf130d1235e401484cd132e032483c8867225242fc1168f4b0d2a1e5c195419f82f207e4237819f077638147e08b1b20ee2cdc25190710d0214a401a8431014219045bd8f8903da029c9ec8621074a397408a87d520f21de438086a927fa109c44e890d2276448436b84430fd61f4c98f43a58d02029c9ec84c70c4200d46658ccf2356219c431889322764544470844304f64ff498b8f6325be1c0c83c88f305ce17f41d2905896f7010443f4b379c0a41ac26580350a4e032432b868110c641c48a88b87166b4eec7c44b1b88de23421ddc19f03f20eec83b8afd8d3a24c61548ed4877707e40bc846f1c0a0a3c1dd906b094641c464388cf12321a1c050864127b232bc0529079249a397248ec0a512610eee64388cf12321a1c9ec8b6d014e02940aed07902ba3e220cfc1f91c0a00d40bc846f01421904789868f077641dc0cf8fc10a4e41ac2519071252e08f4445888d228a23b48d593fb1cba41e408a87d58f1e4d42293c03509964b2c064419f9c0a05e40fc83bb20ee0c54789868f08de028432093d9099641ac09687a90922128c2b5907129f23e243d390790d52149c3ea8233033d1f5638091b903f5149e83c87010d1e07a470280350862397429382110c06185c44e81bd2276448409f84430faa24723d3d24d05a239747b18233235a22140fd43bb806a11bc14787a683f338140bc846f07763f046bc803503f241c4120868114a2219c8d580bf1cba001405380791f1221841718af391da4fec83c4a518482243442e93fb00f24ef483c85a780aa2c6c72e41f99c0a05e41dd846f1af2169c52888d120ee00d43d081f894a311bc4689077006a10e483584ab09960324433886322764544220865727763e249c886ed241d234601a84d10f4f1e9c64345a79c0a3f0401a8f13047607ec527888b000a45aa1ddc1790776169c46887a9293123461548a508b4f381401a817908de41dc2688c8711a221ac2d34a8f85c641e2528c4391d6212aa2d3d1ab018e39740539456877735e4702803502f211bc789868f0b4e41dc18a894320d60c540508641077641c46408885111645448a291ab1cba4934164907912bb4ff47c443bb862a02fc433912927ae08c41dd8f629287132c9ec45a79e2635e401a84d1190e431c468823110d63d8c8d58181859e39720bcce0502f23f040c085a720c6456c92c8043275e3c4ca39907100664a5c44591452356294472e906b022a)) (q (ReplayFast.packedGroup 6 0x8ec016810f1cba082483886830d6a1a6c95f846f0ac64ef49478af310c11ad67898d7900a63f0411d906314e2293a104cf131f821a443d087570e764a3c831870d20f21a3c7c4911d28b507e66bc8fc11e2608ec0168ccd19a207e4835820920e21e0c241868326aa3d8c0f986b5095610cc023911b0d364cd4316846308c2119487c91890cf21cfc06884352b3e1f149a446b5a0e235e48358483087e27f43dd852d0ec227fa104cfc11e26082434884b7276e41ac25b8691199a334483c877b0dae4abc3018617231512de237823b005a1dbc3c586ed20f22b8c1518f89260a0c0400293e484133f048358f13087e4914428878b20c641e4347823b27ae293c4e68885000a0a8c8a8895c83f335e47e08f130c8207e4838820908de3204341823b005a222c446885f11da4ef49fd8e5d0faa41e2104cf130d0635e47e0823b0ade1e3c83c894120c629c49fd890b110e07ea0fccf131f821d5c831868f0c821e842b7846f0a5208ec016871b017a4f5ca6890c7110a222c30f92df227e454442f88f5277a235c72e84d70faa12dc83c93fd2b4606847c4418182f202840c0820929ee00f408f9077199a334478981f9045a1ad4838823320423d8c90092e900c206140c694ff06c629d235ac6411e261ad4835822d007a047c9dc8f890d121bfc66693af20c600ec26486e708de129422088cf12321c8429a9021141a48048b9937b20f625842a346e7a75e418c264803d023e4ee47c486ff087e1d4c3b787971cba1c8460e90788d6b08b408f803d199a33442479071046640847b1920125d201840c6809b29fe1244318c3710b8d07e683b811f0c8207e48358a4115c60c3487441f9807a047c9dc8f890d121bfc24790710c6211bc24b90630f4e07ec83c888d11da07e2318c48f20e200f408f93b91f121c743ce90790d5218c43a9809b1cba01845008f628c6300f408f93b91f12093418d8f6301ca280435a448f8f5e128c38e420982f2060401e80a11f820824247822d126641c411b8f63204201842bd80d9226100e622080391d651896900809b09221284921448f9f8241dc320848f20d61e0431880d9285641c43de86e7012644bc3128b068dcf456c83184c91aad18c683b8fc10c82123c8358781007a557c7c486ff0c6211bc37390710f7a19f41dd90e9048e3d8a373d06b20ee4ebc1309063099226fa318c641091e41ac21f87bd0dce09844df448f9f8200f483b81212796418c343955f1f1218c423784a3091e41c472e877f24523d8c030857b204118c609090770ade159c2808ab71cba559c3b78261074a1e54030863084133f040c08179199a33447898209045a08f4117902120e23d8c0308c6916d20d8c1b78ba1007a02740c28a74874b00f40909420841306040bc811d20ee3f04789818102f20284104846f074a41ac3c0874d20c64ebc3de89d320ee3c4c7e0820908de41ac3a69063275e1ef4838878105761f4c72e93ad0dae3d8c16e91068fa73f04835874d20c64ebc8388781142214b454786890dfa1aa4a1493fa8e9b132486343a588de1a2424b84a320c641c40fd877f111a215447686db0cb21c7a104d0771f823c4c104906b0f020e943de843e874b1a249d7906303f61324114d16d1119082683b8f13007a19042b785670a02559c3b793af0f2a418c83c81fb0dfa2214475936b1ec601846d2418182f206040228209054e08a4132c22d226108a6091907726f241c41538045277203947c480ad0dfe3974571824318b23d8a104c179030201146bc80a11f8208a41168241041241c2114cfc11af241dc320822920e21dfc1d2906b0f7a099425592990bbe44e436b80d90e072d042968b448daf4c7450843a5a0ee41c433e8fc10efe0e94237848f1cba4eb46388f631f120b7483c849fa7f64644180448fa0ee41c433e8fc10efe0114056810f01ca0a6c7c486ff07763d8c17490790f6a4fec354856b1212140491343bb8d5e1b6c4768b58874b3f0483b90710efe456c53883bb1cba4eb41d28c711ec603647c482dd0f6a2ce21ddc10f270215ba114cfc11af241dc34b822920d61e0413283bb1cba31c4a4f8f888777042c83583bb21d2097c81043bba0d61ee437689bf0a5a1d844e04265a2b6214483184c9166603644fe42299f8201146bc86410eae418c0178125045211bc1dd8e5d277a21648a88c2704c90eee3208d790452127c247875720c61a1c02288db20f20eec7b1824914950eee37e87752b462244478871e845308a472e83a5808a15bc3b78c7104cb557c7c442298d2e0114087856f0ace236c3b7850120f21bf40cf8f630492259a0cfd5a315e24daa0c0cd7920ee05e40508f13005a1a240c08fc104764c24445888d10be23b40cf846f277a397411490710efe4fec1858264845308ec9848887114a08a418bd06b0f020c02114c02d04764c24445885f08de4ef472e8641021e236c83c87750e99068616d8f62833f35e40508179030205e4789802d1f8208ec83b93091116233c42f819f02f204947e0823b2612221c45280a10c8215bc3b78300833f3f0483b906b10a230249de90631cba491483887bd021629620c0d0771e261a246bc8641030241ac09381a12612067c442888d0eae011c47588ed20e24ee47c4822908de07e483c924d1cba46b4a634229a0d619042b785670ede1e7428090df20f1) (q (ReplayFast.packedGroup 6 0x4cc4442888b111a45448a28855280e05720bcc07509460184634825520420d8c0bc8a7482bb46ac5b9815c82f306149d5405ba0ee3f04789868900ea028426284e720c600ec02d90710efe08f4114933080b73c4c01d90771f821a2436580ab1ec608bc99890c727be221444685cb227e21545b9907900b60aec061cae304d2408202dc52900de332c66782e31cba015c9f9805b041e1acc24388d311ce0d6c17090588157018412a83a480eb05e40558d791f820284262807520d6030c70280290192219c431889310ba4544104831320e2090424189dd098e169a189c0a1015605e47e08d7900ea030c7028029098a0324433889310c6454410483131f124eec32c840f1ec6015411a8212881f1e2c35b87070d3a07c4174824923460e36878831785ce31d2189c179014202ac7e08d7900ea030c7028029098a0324433889310c64544104878b224d08267028d791f8241e4ad18f63158641e4835829d05b63974098854f0a0a2742061cd7900ea41ac05084c509e20ad4851906308f6030c25580db1399030e017822d04923d8c02a807910b2216c89f88cb0882195410940758142131427284ed20c6381401780c910ce218c8a28893227621748a888a9110241c40618f6300aa08d4ad1907900ea3e240c7d3bb0cb2084a061c4ed1c0a139483184c50d7a0924061846f0882195c9dd920f1f1105e60558d791f8241dc0bc8e050052028426280c910d621544318867112621748a288a922a2501c7c484c5041241e403ac86d00520b8c72e8053014a0b747b18235041e196c03a82fd01d2056c0c783e11a6908265b995a3195e1a1c3428f6320e2418c83d8249009a478a0bcd0771f820284104906b0f0205e410587bd22c202aa105c0db13a5082683b80ab1af23f0405084c509ce418c343817922c241c43bf824114e21e6c440418184924efa055cd791f8202842628f13005a08ec05581811c0a29f483180c909ca219c431914520d644a4449915111524f5c32a86570ae241e459a82e305ba39749f98f6283033f04789823b098a13b4278906b20c611ec86340ab9af23f04789823b005a028426290772662222c8a280ab01923812055cfc120ee3c4c6bc802d04764cc444388a5062e02842628fc120ee3c4c3448d79005a08ec998888d10aa2dcc83c8887114a222c467888510da454489f8ccb199e14a427390630882111423f84730b0205e40c08e5d00a6309c7c482dd1ec60b849f9820f05fa4164359835b07c216a407480ef11ba02ac28341819e263f046bc823b15c600b4998888522a244fc17182e91f123d8c13586ff00aa0e3413c820f16620bac60c417981c60282086c02d28223202072c6872185032e24a915a81671e543d940a1814205e40c080cb0166039478982592145039605982af019600f408f80e5041241c405693b91f12043410587912631082e341906b1cba41e43bb85050e02437c48f890d041608b45bb81892041082e35493990db63d8c237824d171d08263d194a0821b02cc065803d041102ce99480cb023a032c086906b007a082c07280ad01664a7c4e7852d0a76274493089d28417032c086906b1e263f0401e8641054603447c4831320e21e0c11e8683096e1c1c26b846f089a418c219911b0d36103c7b1820b0e6d103e11e850e841707cc03086c321f2009495991f12b3e1f1c759946d033600dc0f3840f0415143e34186af06162424485913f110e084c00090be889b11347e044d7847a1e0c8ef844d20c512de83886831f8208f483590790f7610fc23793fb1212242c8a8888727fa000c85f431385463e249d79063062641e43c584b7045a4e9a25bc43f08de4ebc83190c70a761132189c03d199a33443bd831309261294226822d045e40847b18b692402171a226d40526210c4e01e8123045a08bc04d80611ec5048e9888885227e45445a982111ec6397412a8752821b3c4c7e0803d0c820484086844d1f12048c83c878f0e7904363208121021a41c411e85290e3602f41518f89024641e43c793510ade397423784970152418c98894d1218e221430f92df22a223d413d88d70e0a135a091c10d20e21a0c11e812308de125c9fd90631216221c9884123821a41c43bc823d0ace477c280906321be55b4988410d8f424a72065c0cb055e043402290a326f21a74116824320e249b483c820920d61ddc09190791ec60114aaf80e51f1202b438094931cb9082615781270f525284072410d81960abc6bc8f13005a082483584b720e23d2c24186830626043472e805300f2216c43088cb11da192c831869b24da41e4354850e8c97120c99590d30db61b7435487d720f241ec34c926c862712dc8388f4b041241ac6bc80cb055e333466883130956011c34d934521921c2439f431389060c4c21f44b7a6fa032a104c0cb0f524c62065d329019507e6017868101ab4ef49a993fa81973f046bc8ccd19a23c4c016823b03f2035406580d9041241ac25b90710f06120c34193551ec607cc32584ab0866446c34d9335268a170c2318465086a43e48f8959f231204f43e386788c9707e46bc8f1301aa036410489410c9512de0fc80d501b208247898fc11af21ad4348906b096e1cec947870b20f24abc3bd87028d6b07e406a80d904123c4c6bc92450c97418c83588511f8208ec52780530c9508266bc8fc11e26) (ReplayFast.packedGroup 6 0xa448a94075a0ee41e401c80a1098a3c4c03a8d7903ae381401981c5040f44347c441e5a59e031a0e2c0a1007241e483b8075038a35e20ebc2671e261a2437e84c5038a3e240eb8e5d0422228442a8b6d0e4241ac3b794e683af1a2402e8753074a11bc24e906b20c62db401d88cd0881071678986890dfa131416482c51cba3d8c35880c320d61dcc5b68505244e244a061c2670f5e539a03acf130d1241e401c80a101863e2403a84c5059e397410888a110aa3aa2061c68900b201d67b182311699016616280399f82016483581d720e21e0c0e280c3007201d405084c503ca38141038f89014e0314431914522a222a440d8301045a08dc7b1902100c2323417383631875081e34e8041053a0b8c1038e5d048e2d720f2cfc10f06131427890a320c608b4123868108f23d8c35786db1212242c89f88cb0426000422041d786b607167898fc103ae41c411e805920d600e405084c50389075e7898fc1014201d401c80c303ca3d8c11784c503ae3e241048e050066032443388632252454485f8657277508267e081e51ec608bc3c586b7098a13c483190c708de549a0f2c78b0d6e1a4438381f304aa468c174838c83af030c01c80751f82028426281d71c0a00cc06488672252224c1718e5d05ba3d8c11792ee83af07d43c586b70d221c1c6668cd109c613cc1e883b705c631d481090f104d2468a061c05920d63f0483c877b007201d405084c50186079483882091f121c040eb84f12146418c116824708f21a041dd8f628413030c01c8b7b00e9079601c8075014213145c3942b1f120ad40ebc7011c0a4eec053820b113d030e02c906b00723f0405084c51e26030c838823d038b082470284f102474e1483140c39e2601648358fc120f21dec0618e5d02462e547b141239e26030c01c869100ea31a409182f306d24082091c07500c207cc83c8fc11cba016483585050ef6254c01c80a1098a0b6482c81231c0a02940628863228a21b447588a901da1d2c1f28302824700f41e8918f0389030e02c906b1f8241e43bd803900ea028426281d71ec608bc0f28e0509e2030c8318f89218e11bc09141e580660cb406440c38546030a0ebc95320f200e403a80a1098a333466882db1f12075c702803300b5075e12a8c690d7a07cc348803d015a1d4c49d8493094a1bc42e387290fe607020d0d3f702bb554406040598072016434e8075008207c405084ed1c0a139483180351f8213140ae90790f1e1c1c05990710d0206847c480a7018e4f64433886308de224c8a8827b103619641cd82ff1ec608dc47091571cba0d5c08a851924f2254c2b681d703ca2e341758c6085ff01040f88061048e1b0c04d82e70a9231d20d0c07500b2057483c80b320e200e434e8041014213b470284e520c600d47e0829d05c6081c72e8247235623247b1415d8072016434e8075008202842768e0509ca418c01a84c500b63e2414e820704ba408202dc0a722ba031a02cc039014213b470284e520c600d47e084c51e261a3c02c8867225244ec5a4899a80b3016483c8039014213b470284e520c600d426291ab018e3974053815c80b300e405084ed1e2638142729063006a3f04262805920e208f494b86a9110a222c89f91452356031c72e8005014e3e2410981a080b300e405084ed1e2638142729063006a01d47e084c50946266c442888b227e45148d580c71cba00140538f8905b63d8c11793f080733f0405084c520ee103c838877f0cfa00e483580591c0a0bfc83c805b08990bfe33e8caf132e2464001820ba28a03120aec2e31f11016e105907680b341dc01c840f0f7a3f04838877f02b900e683b840f20e219f47e0877f00b601d405084c50072381402c82ff20f20dc4226cf63046e1abc0bc8f8905c64eb472e437180820184123809b0aba2b8416e82be85ff41dc050807500b6103c01c8e0500b23f04838877f098a1bf43548caf1226246442a913f22a223ac8a288ab06e23d8c11b88e116a619743a382ff1cba3e241f194a886e3010405084c5048e08a472e80a50189016603a8b1b04ed00e683b9071098a139c01c81210cfa3f043bf84c500b23d8c11b86af02f23e2414d902104ba2b8a02cc041199a33440308247191a026c04b8163092212842e38371204100e6831907720e23f046658ccf20f200e47b1823703d61aa437e84310cfa1dfc6428caf08fa11c4489891710aa44fc475865f121a22ac32e82130e8e1fb440286d905fe0f8c02c92bb24c500e6090804120ee0184123809b012e11bc33e8caf122e408489d81850071103e02d835b926601d2114c05d160102ce25180b2841300cc693929682f31bfc97f8b5880b741dc7e0805b20d61e047898689014213140bc8e05006603244cb886710d641e489488551cfa1c8411786ff04123d8a0bcd0771f82016c835878101423c4c34484c502f23d8c117822920f20c4c72e82e31f121bfc3908913122e45448948c2100064cc2189c781278a0c043a093c0845308bc3448b6d1226245c89f912927e200049984179a0ee3f0402d906b0f023c4c34480a1098a05e4105c2e905ba39747c486ff223e309a0bcd0771f82016c83587810f72057605080e30415016e83b8fc11e260284262805b1c0a05747b1817920e21dfc11e93d30dfa1bfc83c820985ba3e220aec0331f821a2405084c5045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47a41f84123855e048c7a0444d837a064c0f3415d82ba3e92096c12d1dc2351411f8fba888b09242518041295910ce90d8c92883f1c8c32b8726881f1bf492d43f58b8a22c21f8d47d10550f4602f893e876f2d94900932e855f048c1578ee0871b01544ee43838c0a43121b8c60525010d6e30392a8868315b41fa856e865b1a5c42743259ea2356c1188efa862b0c5482e84831add0c5623c847b1ae50c0e0c18152859b54a41668a4504550bfe23184670acd0b561708c60856b029442242af8462351213fc48111a109de31f86de84cb05940e6424f836a1d7401c4209a27611720fcc3870fe61d520f4c3bd0f9a0d020d0c93b0705032605281a0818b031400180c883cb16dc01c41d7999232fc2c18c40838b45445a9415da03209046ad414380c200f40908624825b04b469082411e1504b611e823b1ae5048e459823b045e34ca08fc36323750286237845880eb12040fc405988de11ec922905e807306d40d3861a801300e402c800900ea2bf41548d791d6241c40508239298d028601c8059001201d41548eb120e22bf46bc80a1098a047c702831500520b447b18055024613948358483018254d403c41238142131401c8059001201d41548afd1af23ac483882d104123d8a08fd0a304ae408203ac059007200247898075045a0b447b18233274e41c2051c03d023e480203acf130012016401c80a1098a01d46bc815d1f12028c702803303ae219c89490bf03f61a0c831907104ce12748d140a385a23d8c78982af05ae397439c90710d5e028c4ba911880eb3c4c02c803900121e4405084c500ea3d8c02a812320d605747c4812d1c0a075c0f4886720e2217434886b713ba11bc8d29020825b015401684c509e2418c347847b0965048e78980090142131427284ed20c63814347815d1f12075c9a093d68013016401c80a1098a41dc00490710cfa07147028123028608b40f28d79025a41ac27c877d0d4646cca7685fd1f1104b602c803903ca35e40a1822d014241dc0049071038a3814262812d05ae0b2c72e8f89014a308444f9145226e00d413b8a04828700e402c90770012050c838420b8dfe28020f2c00920e201d47b180a10072016483b81c51c0a00a426281e51cba02940608867112623f20f2c03905ae0162091c00920e2016401c8f13024608cca634123814200e402c9077001241c40e281231c0907160e28f13008a0a9c13281c51e260b2c7c486ff098a07946bc82d11ec61abc1538259225e418ca19907b05a23d8c1658f8924220b5472e80a9223222448b288cb04fe44541cd8c3b20023aca0f2c1c51e260a9c26282d11ec6082c0f2906a84171314273820992fa418a0f2c9911216232c4408856838b0b447b1823302870b447b186af05963e2437f8a011479002683b8059007202843cb86b700ea3d8c0048e05038a31dc0a1803900b20b2c7c480a70142131401481e4838b028401c805900ea3d8c0048e0520ee1314789815d22263e220aec039059601620a1cd790166127427c4123898a39f4445914503ae2f32004c6b70f2e41dc26293791e260b2c7c486ff02ba08b481082311af20b5c72e80570152002444e81430246418a0a1c03b028505769bc8f1305963e2435b879705ae39748d68885261207ec6bc906304ce048e24e944880eb0164168803880b300e405084c520f201d402c8afd1af2048c83881c51ec608e41048e05062a00a40ae9408834300a40d042098d5235e426284ed09e241ac8318a710eee1a041f88880838b048c838803900ea016457e82a90142131412190a3225e38148318a71062a231a091c03900ea01641548eb081471a0c26284ed09e241ac831803b15a501667898075014213140e290710d0601647c480a31ec608cc0918e05040f075c9a093cc8247131427684f1024641aa051c07503d235e483c87010072028426290210146018401e895683d302842628c811116451446781d7110207a202ccf13038a41c4341807520f200e405082c91cba01647b1823327ee224444381fb279a07a683184f11c09071678981c500ea41e401c80a1098a1e8c0f48f890e02081c11682091ec640841188d790416028e70283150145082e08f83252422107c17b420980ea1a4401c87a320f2028426282cf23c239742378211113a227c89d914503ae3814278906300761a3c22042079f1241e45718267049e35e47b18c7d2812381444884f1110e07ec83141e9807201d43d18f13038a1c348e34143a27607a4218844500161604099814324f63aca0e2c07520f200e405084c5055e0a5c7028f89062a1c04051d0f503ad01d683c90770dfa00e405084c500ea41c43548771195e244c48b915111d644ec0e282071af2096402082091f1208449fe87491cba028c280949c841309648d982910d421a8c83d9063222a56bc7594207838a41e405084c5195e24648a289172276244c89f888120c6081c47e8f62840f00e405084c504860b148978f89054e38140538029018d071683c80a1098a32bc4899151227e00e478981c51f12084472e82cf1ec608cc5a941d7806644da0e2c0a1098a32bc48b91291e2632046bc890d122644fc3b8803903ea01647b18233061639f499893f703f611bc70280371cba418c08f80b11d660174219915524fd01d683b8075153200e49bc8e0501421314014820704b6) (ReplayFast.packedGroup 6 0x20f41f58969072617340a789808cbf197ca1e860513aa253c1f9831d12b9256e0fa81f70ce70f541df465f8c4a0e244b9819912b6257c339865f08a6263a32fc1f503ee197a339c67303e2199c1e589d5061e1cdc9b7894e92b707444a746258712251c3128959839e2552312c3cd0baa230c4b483eb02d610144c795a7100e0f7c3124947928e257a4a6c1af11dd251e1c480191315104e0b18386879307d40fb83c9131d0e261c4898487d71fdc0f981f7081205ac1c343898712003c20983eb12e607741e68947240625524a3c1d512bd104e406943c87d7074c4a681d303c225e21c4c38903a625ea1c4c98503aa257c4c783eb130a003c4a382f903e2199c0fb8959082650f420c8389027e4ad45c144138826479c4b84413879a104a4acc98503ba2552183c30713a90fae4c2800f03a607d40fb83d9077e0fac4bf897707ba07544b143eb83ea07dc4c2800f07b20efc0e9895912da0fac0ea895a92b307d40fb800f07b20efc1f283df03aa25624b0d28d2641251e4a3895d835e06b44604947928e26240e9897903e207dc4ab81b70366260c55389d5165625ba4abc83d14e9251e00788c1035a2042460d4db13a90aee15d89d48c9f3e2c4ea40d981b227521c4c8c123a622fc8cf91170c9e35ec905417792a607d497b41578baa055c1f0838902ed250617182be927f51e44ea42bf857e275248cc8750c910b0616089d491870f6c1948417117e230c45b91c31232191a1e9c62d07a623ec0d7879082e704fc0b94593872609c2229c4530b2524c60a5930e8b9f172430f864711ee474c2e74873a90621cc5ed49198be217bc1d34435a60210d48ce431f88be14c42e88157063e252246ec2f911ba239a48bc06b0ae1244e4f58feb21661e0c855490d8f2e3f547ef87731fc11e5e3cb877d0eee3f9a3cbc7971fad239e7a3877b0f0242ba46ec7790f06429246dcaab11a700645d648cf897613ea466c55d2819008e0088023027206820e9c1df03a510fe21f8a032a0a2892463cd530686347a459c5e1120a4cfc8f191c483a7078c0e948b1a3822d520e9ca33145200640e989b49103038c44088189157006454e48818e660d6a43ed55318190fbe3be8fba866f021c1f741a3834612c48c7802507860cdc144487b969621f41fe48758c42187c52148578c4229a2428cb9916fa30441f48a6e909f2e5c2f98aa290972dac5c883e917f5206e514801913692046a8993b2901f11744a34805a736401a285c04b0a1520064028801152a5252402c8011a5608bc69c48019aa22a54776428789ca2faa0d1c1a300360a1a3f6d4bd15a91faea728a848c6f18dc59547d781c6206431bc63700920ae23e9c33d12711ece2ea815710f64d623d4d34f10011e9e383876c8f47005c60f479da25a20ca3cdd2eb01d51e5e3b88fd88f2316c43f88394850f0a1c89e462b8af218aa3aec5b10729142e8ad850a8eb3087416e91ec8ea70b7416d8b4e862f1d7c18b414384a2050a287c2330a1d1d3602191f28c97003ca4044b7863a192a23fc47f096d1d2601491aa80eb090403a421f82da087a393c00f1085100e17c87268213042420140a384c6028a3a0c5bf17dd1cfe4a992d88e7b08e49aa473b99064a6239cc23918e51ca611893928e4f0834992472392a64a8238ec8112591114e1f284528e1f2ad400c8bc68e0b28e44888a3a88a722fc2299117233e17c42f7944e8caf041450f465592a61c12325c55d1525181e20492da801f078c00745fd8ed654a22cace291c9a0d2471b400f801e078432a400f8c52192c0ee86070bfa18e42bc893d0bba07540d481af09aa511c33887f1101220ac416861b0a261c3c9a48015001e16542449109080e05ba32aca3303aa192c0ee86070caa47d438e465583aa27e40ee86410796195432b471d8726192c32087dd0be6433c82747039bbe1c0c7f4441387ba104a311c5d90c451c2e6c28cfb09a2364a381c4d11fa518963f291708c0f07843038a328c47188c0a3843b10ea48e2303c1e303aa077432083cb03c2181c86c45fd83ba07840f189f9133e07542fe83cb0c4a192c8fa87030fba151ca9f45fd83aa0f2c2fe8a328e0b101c63047038c4e1c0c0d7880f16451c0e3258639127a17740d481af0c8a1364a2346798eb219e2373d42305e5018e02f806322111b7e27a82b709ed192e0f084250c9627e236bcbc90dae297a36ec1ab26bd1b6653d8afb15d11b5e5c583e916c119e633c941b16c519e65a886788d6b36b41a48de28d670d24804467995422a5a334c6690cd6204a32fc4011d3d192e0ee864b0c61196e1b68c788cb352441cc46578be628fa312c6251369192e32583d587aa2752325c1d50c9607841e581af10961f4432a8a572a6628fa325c1d50796192c0f0865593ce480c4da464b94ae28fc98395328c630784519462593ca267a303c99f0bfb26d4a338a348b971a242d4c4cd132d169e29d89ec8b0311bc37a44878fee566218ac315090d15c61b786308a331b5c5124507940e37bc50944f3914623ac3a544e3805e4caa26bc0db01b21cf218bc6c303e61dac18b42d592a607d416a44b797b22f745f8852b17f912ce09d8338890f41946b8848120b511fe5e58bce88fb37246ff8cf512fa37ea239c04112cd11c6317950288cf064c78242af8d220aba22ec01106710fc63179386855f)) (q (ReplayFast.packedGroup 6 0x28540e88ac492b316844aaca1f12870744566447f801e074c5df800f0b422a54211c1d115a90fb60078ad703a228aa1f5c3170e0e1ccc3b6866b07d60f5440943eb8e660c5c1f587070eda0acc15b82ad03a6495c1f682eb084628ba1f6c00f107e28bc294813103a207640d783ed2ae649a21f5c3170e0e1ccc3b6800f03a620fc29482b3056e0ab423f82eb07d604c44a180930122495c1cc875c928707441f643eb8cd60fac20283ff0676073c92b841d1ff111fe18b87070e66074c15082ad0dce108c1f58a950a6a195a1f5c00f07d6168455585351359108e39982a1062e1c1c15686e70eda1b0c36086b7001e074c41f84c50a520acc15b837f01f203d41f684230b5616b423f84ab089625a4277447f8bce11bc0e9809309360e644908954884703d41bf84a7095e112c0498091261e0e642bf895912fe13ba18bc1d30ebe1c9c18b43eb93e614d44f743178ebe1dac38385290566003c0e983170cca1cd434c842308fe0fac049809107323fe4934813907aa0cfa18bc75f0ed6074c18b8bc3001e2efc29a8bb6862f074c3b5875f06fe266c1f6898b05d6195429482b7055a168456c894315560c5c098809101260e3a4a1c53515990fb600783ed0b42250c6058abd0a622b2a4a1c00f12862ad42998aba928714f429a8ab8862f1d7c3b5870705420acc15b82ad06fe003c6fc8f85014e0c5c33d87350d3611fc819846f12850c5e78380330caa262c18b915f05d63d5c72891ad10c646aa211c735084611fa55ac00f159216845d84aab801e26bc2d089f295433e041a48e8c95133e049468e8c90230e447fc45a195121684a438aa08b4316844084aa38ebe0c341794aa18a8a2042188c21906220bc2536c79f12c5204654483dd14da064400783cb154229bc40892729543521c5444a99a90e29ba54ac00f14512a4e1b482f094db003c5448a93290e29b2549c00f03b2289a408c7d128c22042547c14f16412a261ea81bf001e213c542c019173929f600781e694e329c420682f494e30bc41d682f494d31fbca0b41db861a0dfc15081db13111ffe2ea87fe94b30544070490d8fa2518486748e78cfa1abc11c86da91bb243446e877f11cd294636494a2948b1a04240873c9483379c6d8834d1c4502ee14180ba947b25ec3da49d59826006456c444988922752466c8cd13a9142e28589d48ae715cc4ea41a38346275251dd34d13a9220644089d48c6f18dc4ea47d78fae2752143c28713a920e641c89d4947352244ea44b7896e275236fc6df13a90a2614489d4932326444ea4a25a8762752508d43913a9283e5f689d4931326244ea4a0d973e2752505d0e313a915d62ba89d4940b4dc44ea45098a1227521f9c3f313a9280659589d493ff55044ea473f8e7e27524bbc97713a927f698589d48cdb19b44ea4819903227524f6cead13a91cb639689d485670acc4ea42a9855227520fec1fd13a90ab615689d4854b0a944ea42b7856e2752158c2b113a90a6e14d89d4853f0a7c4ea42a7854e2752155c2ab13a90a8e15189d481c7038c4ea40df81be2752150c2a113a90a7614e89d485330a644ea42918522275214bc29713a90a5614a89d4850b0a144ea429385262752141c28313a9034606889d48e571cac4ea431d863a275218dc31b13a90c3618689d48e671ccc4ea42c38586275215ec2bd13a91cd639a89d483ff07fc4ea47318e62275215cc2b913a9033606689d481af035c4ea40dd81ba27524f5cc0b13cb078451749dd83ba210a4e9c1d50cf127463f58a8910ea2c9c6c38aec939f1af48ec497d99f638446e5897d1c35071689f81c492a71c4ca51444992a61122458c9531161068e4a981a281ff254c07f47a992a61ea23acc9530eb10b364a982cc855f254c15743f192a60fc24e6c953284d06864a981a084ef254c13b426592a60992144c95305111d464a987509337254ca45499792a646ba4c8c95327d5263e4a98cc09317254c630489b92a6226a4c4c953256526164a9935c82cb254c0b2498392a6567a4c0c9531ffd07064a981c0916b254c45a497f92a648f24bdc95328f925e64a991f092ef254ca3b493b92a624ea4bac953231d1bae4a986ea92e7254c8aa497192a647a24b7c953239d25b64a9914a92d3254c87c44b192a612c22c8c95321fd06764a9819c804b254c01244e192a60dfc3ee859109c1258e007883e92bf53a47d2428185022752379c46f0de50fb61f68ba3176214cc5dd495d907e542a4acc00f0c7a20fc65e49559e0e431c8194947908643aa492c83f1ff121f662a8cb90696326a408c00f10f9200e6488925187d1f8630d86430c7a1db23aec1af24d119de7cd8e8d0b063e3a333c1a90c35197e31d856b07d6337a312cea51fea0d3482345cd93c249a228cc3551d490fee62d8c5d0c350fae28c880307d614d450743eb900628321e4c37f035e066c391437f83a60dfc4bd43898baa469a1bfc6770c4a25cc1c4895507920fac4af837f033207d40fb83d907ca3a7c4c743eb871225621e4c1af07d50e261f581af07120f244c094b513150f264a3862d0c4a25cc1f583cb071219dc0f981f707922b044b483fb02d61d741c3437f86fe0fac1e58389235226021f5c67703e2199c0fb865f102225cc1f5895f290e25540a787e118590fae408813f071219040e981f103ee544c4c591d71272) (q (ReplayFast.packedGroup 6 0x3e421e4c2ad07964a5c35989ec83570acc03381af029206ac18b83d51dde1cac3b782a1056e0ab40078ef51b763b6462e8ee71e4a39fc01883c90f761d7ca6281a9036e515471991ab275a218c769915105ce4c5c1d18f148793074c3c68311102a20f218bc06705661e7c796879f00ce06bc1e441ab8566019c0d543119b763b647738f251e52029c213414980ce0acc0e9851d02921c9ca5f9342835706bc18b418392020fb20a4c51d0566003c0e98149108652fc0c187d482930524295851d03920a84159800f03a61c9c2f287d507aa1c240d581510296197c2ef83930c860c442b7465f8c5a003c1bf935f0c7a197c36e930f06211b7620686790c5a555466a86dc8bcb074c159851d0e4e485c3ec81af08fd0526295851d05420acc15681d302920bcc17885e50e0a1c9c3ead4bf1ff11c161b4838e8bcb14ac15682a102920bc4179851d03a61c142f287d48e0b52fc38247d5a992003c4b188270c7a101c43c860f03b24ffa382c2b303a63fe41b4870482931474159800f03a605244218709a97e11fa1f6ca8b0b422be20a6c11903cd05260a4800f0c861474159837f03a60fb407880f512f2485c3ec872702990fb60d59217001e15ac31d83ed0fb2210c0a6c3991ff105261bf800f0292053498780ff0ad51c160078843102119663fb83868a574edc34c851d0566074c29587271ff2463423fc9611df211fc808452ba76e1a64383917d0a3a0724159800f03a614ac0f381af02561964477452ba76e1a6400787050ed6258c49281838a56060c4b04705801e07642b546df8cf210348458f1b0696401a321d3a90add14761ea81c905420acc15681d30c861c9c28e467184823bfa28ed217067e006c00b94e1149a19c400794bf24d20d9c1b182ed05de1c1c8be86df0cbe041c28e89948dbf076408886588ce3101c1b08963297e49a2321c3d5242e0cea2fcc679085f422c78d83551d690c5e18b8f2b1dea0d3473f4317885e402c1a48eba83f3124413b41c98c7e019c159800f03a60c5c0fc9217039206a491d85f9039e07440d7856f07da1f641c988ee8bf317e41fdc1cf24760e4a1e4cebd069240320e4c10501fa4d941598067062e07e407c800f0ad617e40e481cb0c7e0a8415b82ad03a60f540e781b7035e0f241fd8eef0c350f261e480f9001e04142b580fd242e18fc30887092316204c34d8699009e190c1778ff72685190e12883988bf306bc5f341f983f20c5c03382b3035e2f9c3d2950a83f3190c15682a1080a05ac398831706fe074c0e78aef03f2559417741f985d207e218bc2a1055a0dfc18b8671080a05ac1b182ef0dbe1cc43aa857d0f9a06dc2fc46df801e19c420282ad05420c5c1b182ef05da03e43ea81c901fa041438380670566485ca6493b70eda1a641ea8a4d29c206dc7fb85a68ce30c5c321c1d315350c5e31f82a105660ab40e9831707aa278419c91350676064c0e781d1036e005c008866b0ce2485c3e693490ec204148b4945f05e20264115827314da49a218bc3d5080a05ac9a783170c7e019c1bf800f149a064c0e881b7035e2bbc8c48b2d01ce03f4261861b0f9a0cfc40994a3131200445c0869b0d224b1c2b58b67123212ac47988d9142a195ca3a8a088bf30bbc17681c919ad169e79690ad06aa3af2295cff920223be40c1847f86aa3a72217c34b06aa3a621fdc61b07f6327c1a58cda87db18b42ef935e862f003c0e88a2880cf14ac1f6847f0b4225fc0338317085e14d450f442f862e1ccc517406787da0c5c0338529085e04142a78a14885f0fb423f85a1062e019c2d385f9085e26aa2d3c3ed08fe16843998ac487db11fc2d0831700ce14a41f685a721da26d22d3c52b0a5a0c5c50f452b862e2a521f6c31708fe003c2d385a100ce0a8415681d31556280c29583d5032628644f19169020a0fb417981cf080a26641f489d68b4f14dc504447f862e108e0e989f887d7003c5df431787d6168418b800f08450fae18b800f2a390c5e03381d303a20c5c1f585370a7614b4294847f0b422af44c38aca88ff14dc29d85292972261c5d243eb862e188429b852d055a074403382a103a60fac23f8019176a24445d3447f955a244455443eb83a20f2c2d083eb07120f6417980fb12a90fae0ec8704862f074418b8733158a0c5c39981d30b42234a18bc1d103a60c5c56c85a117850c5e294806703a614f429a831701f60fac2d08bb687d714d44a1431783a20c5c5db85a115990c5e2a7910717a9019e18b83eb0ec2074c4ac847f12c61da429482b3056e0ab41bf83d50b4e12e44c8862f0dbe212c4cd80668bf326a429e89b080cf074c1f5876112b20ab415b852906fe1da44c884b90c5e1b7c42585f90b4215f423f831712c6140415082b3001e06a40d786430f921f343e28ff914822a2405380c510c621b407685950c76019c0828994933715f4317863b06fe003c87884610896040c4b486430f921f343e28ff925f626560be81e6909715f431784b901f646f40988521035206bc02185af0c864a943e285968b4f1d844258bab0b4e074446d484b8b422b140e881cf132a2cb4425495983a60fac007831707aa2efc0078959039e2cb442849598b42003c56a447f88fe0fac3b081d30a762f0c51785a103a22b621f5c1d307d611fc4ac899b0a5a2eda4cdcbaf12b316844ac852d12ff) (ReplayFast.packedGroup 6 0x10842568a4b0dda1a5c3ef81d303b215e44ee854719d501c60d682a703a64ca402284fd03e21844307857d0b6a16ac03884ad0952292c3768697040a1bac372824905360ac438c8121021e03343b441218c2615f42bf85b7024202b49a880250ec60bac144917913a632aa090c0d10ed101c627e85b50b5624cc2538121056201c403e81f125e24ca4022857f01a2009404294c32a12259c33d81d70ca20e6465d41d78c2616e40f381cd0fae28b40eb8803068a311461c877f0e3d0d161a983450d56328c1b0838e8faf15e4511471f8dfe309c45088550e3d13f60f886130c1e180407184fd000e0a7439682a91032012430988190afa15e42bf85b50b561f5c0a986eb21a907ae0f581ed03de3cea488c869027224e2469c24705e1233611386c8918743a44e2410388d2040c29047698b7216d42bf876880db16bc2d9806c91631ebc3d082c2909729342e348278a5a48d2409c0b926ca0aea408c6211cf50b4658b94348047006c01142cd85a20b323f0c9f505711f6e3bd93d08fb300bc52247d5863a23322fcc1d313f90ef63e683bc878707d42fc433387f2567425883c30e3a0ccca5141f783ee1f1ca5147c586fe24d21ddc23707750b360f982cc876f09a41db4289ab3a0a22384d55b25324aac161463188223f72313c6310c8217cc0f081d51369156630293a083c7078ca9586270ab2078451a8a330d5b0754356462783ba552a2acc559106a24f4313952d0e111da603680248e2b28348ac8a048e131c248ac871181c61ccc27c4709801e038c3998705861a0b0a1dec3bd0e291b7602e81768dab441c3d1914c8d6b037c359c1fd058509ceaa7839304e51ab68f389b48ceb499473b80988ce302d40fa81770ccf24ec7c1465f9312528c37487b68c87015461295a2886f16c421b45f98d6e254a2f2c3cd1185144e28987108adb44a4998452b929a24e2274c057258111de094811d057910be217877b0f0242e2217d0a70eea42aa1e0c2371d9d0276237809c876711e401a868109960f021d8cf1f090234a21d5c96f10650dce1168921120206141c743179fa611e47ee431188f21a0429342ff801e1684172c50329750ade00c89f68567003c31e883d18950abe3c5879f055d0ab67978ebf06aa42d2150d411217d076e76d8e8d06aa3e6a0e4ca4d194a318c1a58cea83573bfc338823f1dbd060e3e191b082b300d40ac406599d21de46714007835e001c39981d30e4e0192046c37f12e2202441288b10675019e274912280cb001c39687350e660a8415982ad06fe019c27484db00ca06ac8b79269011a19ac2be87cd03061f841d8934683070d8c32a836124e10236003806709d2139439a81d3055a0acc150873300ca06ac8b7859924d2136c1bf800f132249bc35f86c30d6e1da436082ed030618fc07c856d03b60d940e78399039202342e3857f0e45076e31f847702fa0e4a0c1c18306760e4c1d883b30a7e076a0c1c599001e060c0a681db801e062425686ac830707240c681828393003c1cc85e90942553a0d5c4db09d206aa0c1c26f03050196003806709b613a439a82b300ca06ae23f8c4b1dde05263ed87c50ccd0196003806709b613a427282a105660adc15681d3029219ac2be87cd0f8e1f2c415926903b606ac17782f3085e0194ac88251009e072433a861a8393074c1ea941283570dcc31f944a8293001c39a82a105660ab41bf81d313221f6c93481db24de0bfc1774067800e1cd403382b31e5a3af41aa8349215a45bc806400780ce0acc1bf81490e6206ac003878d0eaa1e3c3e381af0b4d001e00381ab05420ab40ed81c907aa44d20edc36306c20bba0e4c1ab03b61f2c3e387cd000e05243b781c900ce0a8415982b7055a074c1c8839306220eac1b9882b13e20c5c3cf9363045a094417281310a8e385c7ed8f9327a242a2188c1d30356076c3e587c70f9a0724159800f106620f4188437387561032188c3d50bf1076e00381ab02921cc415082ad06fe074c4c4926f267a076c17fc21d0721001e0d581490e6245bc0d5814900ce0acc18887a50f1a0ce409c8007067e43041d581da800f001c15082ad02920c443c682b300ce1e9419c81ab03a650b41ea82fe86733bf4751835520750bfea0c837f027200fc17f80248623001c0d5814900ce0a8415982ad06fe49a465e903d027200fc3c79419004a0f54a7082ff8f9a15f489a81bb016e0bcc1b982f0800f052403380070f421e7c81e400783560c9c0a4806705660ab400781d304e60bfc3d28007107a05243c687a50392019c15082b3056e0ab40e9881506223eac11d83ec862f18b419c913500221b5217fc1ab02921cc48b782b30eb906ae0a482b303561e940d7950b05fe06ac0a487a50f1e1cc439581c905420ab41bf800f03a605341ea82f305e20f2418b870485ff06bc0a481ab0f4a1e3c398872b03920acc1bf800f03a611fc7778c4b07aa14ac0ec89711056265417f896e8a570acc0a481ab0f4a06bc625847f1dde1e3c398872b03920a84156800f03a6531428e81a903b20f243ed87dd0fe626543228517016e4d9228ec6792aad109e0c4812b03cd0f2654982f2862f10344b889cd105506ae03382ad035e06ac18b8fa106923a4218bc1ab056e019c0d786b50356019c0d78149062e1dbc15080330792222c4439145114a0c0405f823d014e)))) (q (q (ReplayFast.packedGroup 6 0x1f72057c425001e210c3c987ab0ede20f431e81a9036e06bc17f807f01b20ce41d38007028a0dfc47782bd17ce3e749b9923f0df24ad43ee925722c602bc16c82df1d0a04c41f586f5165e341a1f5c22d01262614180813d114a16cc4328cdd098a03141898d9e85ff0bfc212837f001e0e641c9883d108625ec97642ff83b201fe17f8425001e079c212807f001e20f491f88430f26102c8b142ff884a0bfa03fc3eb084a2a542a38a231b1227e44cf85a100fd0fae0d78145001e10941f5883d239a18f442185790c5a51848a0879107320e4c2d7899713290fae0d783ea89671a1c2688721082f451c06243eb884a003c421814507d647341d3837f03ae25bc20b94a283af051447782b1099e0a6474580070c4a1dbc371890503ad105e0a288ef05323a2c19c8425001e210c3c980070c4a0ac426783eb03761dbca3785f521ca53cc0ebc3cf11b506ee0a291cd0c7a001c1bf846f03821bb440581bb11de189414c82b1120a075a0ddc339028a2c140dc800710fa0af438b81ba83af3a2c26781d711b50fae2128344874f06bc3498697084a051400788ef10861ba41bac32707310ce62128338828b10940a24339801e562217fc1cf05fd05160a28327839e076417fc2ff1369072e48685a12005051600788430f260f541a2837f028a0e641c9836112f623920a2c145068a0f5400788430f260dd4ac48007064e0f2c0d981d103962bbc1ec899f13f2105c45f88b714520f2c1c485f10bde0e9c4f341cb8f26072c19c88e509660af20a2c34507aa001c007958910861eac3c983270366079c0a281310672172c25988e507b20fac51f85a114ba006452d43eb8a1a0fac2818ab28a1b003c2d09519117e22dc56a85a107960e242f885ef074e2a92259c6971016023219cc79306722084404882506760b6ca46433985be23920a2c00f0366465c1a283d5000e562442187ab0f2612cc4998339124a16a41ea8007096624cc19c800f03ce04440d9850d07aa001c259893306720af43b7871107061274472953105b20cec59f890f045a0c0445388a51126219471380c5028a14646db492594be168451f45a9898a14369d785a8896744d409c8d552a610dd609d84b306ea355428645cb941629f22d4c92d124a146628c90471bee172c82545198d1a0d5428c8ea70b5236a2492c92d124a36dc7818f010d0a16a2492cdc11e6e3ccc79086870b512466342872888871024221490f9dbe4b9474740af815e443c15e48e992e220ca0acc0a702b10dd61ba84b291cf00ac0178daa91cb20cc286929091b740c4750834d1fe122ae12489ce8d6700a405f44cf915636a2221c16b0cb111063d6956882b7374497a8fb31d1e3ea47d7815989a2056206bc0d70d6501ee33e877f0d5e0154017848111ce2424485890f227e232c42f94010882110c03d815b099e23921dac361076922d66058019136122ae6fb834d1bc120fe007883f08fd207e16a882a885f24ec32c4413885e3fa47f587731fb90c0e1818412900f24ec1c34803800a293a1a3c8031e320d1c779480386a20d0c80247e583e207d415d47df848e31323c2c785103d1f5e007895c8fa70e4ca854769937a14dc4e24763a832025a39dc01915651c7e07f914c8e33064c4c7470f91b62ea2375c39112221f4a355d1bb1d29119e23381bc85cb0b9455945b9950a2a922d5cc1700322b722d2c8ab1709141e40d85068ae700644d6455392e220aa27ec2c9058112b67978ed7047234aa224d00f069a3b0a210cf811d1a0d347cd441380fa27ea1d0c39108260e621a2c00f10790c0e03e85a1136d0ade3878bc0856b35146e98fbd1f7638fc15a8fb685133b7c9028f3e84030f3452b419183aa26d4a43899e82430174012410f8c260f444b4407d87aa01f203fc1cf136901f61e5807d13ce043c0c8807f13b5043e03e89db136a279c1f48095839e267a03ec9e7012a288c0e9807d021e27dc3f391f6821f02545118b7900f9025640381d300fa0dfc1e580950c7e073c08789f7133a0f7c14683890a5245c431087e5142622d45038531165a2872087caa713f102560e98095134e2a9c4d9409580fa168415b407d801e074c1ea89f313c62a9c513407180e215e494c807d0562183c300800711d24a2c2b982a503a6003c04a407d80fa01c402685792532184c2bf8303103102564218ce119ce325c3bf8a2e80fb025403e86010af201c494c860f092e038c27d4095821e01f4100812080fb16d42d5810f00e215e494c84e5095e446c03e804d0afe18041448095149a054c5004289920a01c2087c071092a15e494c81f10afa180448286e501c6112203ec57900e24a643098611021e0a24272829d0e6601f41e38345196632a464d8cb107421e0c5cd43458af201c494c81f10afa1cb43758904851315e4038929901c604860e9857900e24a64307860109f615cc2a98120821f01c40878c8b0af216d42d5873b196d04864218cba821f1c6c0878071060e2412087c1d30c0215e403892990c1e325c07184fb0ae6154c42140cd81a20092038c0cd00e211bc2be857f0c0204842d28007053201f4500833f021d075e3438288824318040388613019a06f2087c10f02421a1c0eb8289814e430a0ebcc2b18660d346184121988e33941a68ca0821f3364621834d193903362be85790afe16d42d5804902a6) (ReplayFast.packedGroup 6 0x1fc3c8882b10120cec59087d2815f074c14983ad05b20b8416f8283053202bc1de8a71076a0dac1b680e10532074c1bf81af035220fc159813d086a436a1dec1cf080a1072150c80b216642c43ba8fe484e700cc15041cb80fe517454f882c81c303840e594610a261dbc14c8007053e0a4c0e9807f07320e4c116821906ae09cc1f682e105c61d8496d81d300fe51841c992e7073218b414c8007053e0a4c1fd81af035211fc8a083bd086e02e429f44378aba4be413485ca87f7074c53e43ed845a1dbc3da826907da3fa47768d511e9224647f543ed87da34e47b785851dad0fb61f687c10cb90fb66ca805522f509ce85d8e231e723dcc1fd8e7d05c6221485e913f0cb9072e07085130532001c14981d300fe09cc0e58357086e3fb485d8f390d1212b417182db0f6a42f47b98729045e365c13483ec895b01fc14f8e2305323ce4019800721761a2414981d31ce6029405f886722524f34116939508db06241cc4437a006168486743fb9ce63fb47b9805722f5072e289827301c20a14003829303a60dfc03f83910726072c1c5934b12f61d7c41586e912e10e2e03f840d0cf2422a139c1d303260fec31f8285000e0a4c0e9837f00fe003c16f82e302020b6c08281cf0f6a0e641c986e90dda1b8c44d816b0bd211b42b340e18fba0a14003829300fe0e2c9a594c50f6a0b7417182e10f7a144c0d782830532074c007862d01c212b421b91cb0732109c139443786fe10dc1ca87c30742259440344ad85320a7c0e989e10a3a0e4a1c5c513035e0a640e9807f0d264dec95a881f22de0e2c25683928717074c28981af05321a4c8b782b3109609a4129829f256a4dec03f881f05261f74003838b096e0e1c0b588b725a20c0a45bc29303a6003c3ca814d05e912de003829303a601fc17084050f720c0c0d484b70aa202e4322484b8fba4dec1cc88df07223d340b1848b2339144e14c80af117e22dc14282830532001c14981d300fe1ed49a587bd05c60b74a62892104da1f7407081bb20510386316837f03260734132884b035e16cc0708512917f0a643aec07f0eb922de14c8007052601fc17080af0f6921f699b8f06909718fc0c9930303990ebe03f8ff924d20ebc89a47d783120e4a286c07f1bce370c1a48db087a7074c1e943ad875a06bc003807f05c21ed414182d905321734206850d06c20dac3eb81d906051f5e1bf800f073209cc0d481e7027a2612286c00700fe1ed49698921264614322e6c07f039e101420e85cd0fad202e52a8fe90ee21dfc7f545a982d60da40e682db0b511cee03f8ca518c60d24624472786c211fa37ac04904091a1e7dc93e71f7d18962d892b089d702c40d3803909d6551a2fac86900fe49a22f2c1d90731172e18e87bc8b530b3c15e451d800e01fc0d78a39061a4d2c256c1cf0a39112603f84ad1a5e11241a482331d7d112669783491d0e08fc68742ad80fe0ab42568df306aa08fc68c44259dae0d547b944179c3e1dfc70d43ef9f321dfc7cb43a7a1321dfc84a437580fe112203ec07d14690d162d48f1681db03b400280ee864f0c9c3c083ee864f41943bf8fb883373ef4836877920e5056e7248e410b063892046c35306aa3c3203fc425011a01fc5e2408d8b4201fc0468ada80ff0c9c04681b7035e003c0f3815b033601fc1e58843107a105c2d08ad5147e52d45688791068a2b14310838906ea0b44003952f0ebe05343db4375801e23ea1a2c75f0fa9056e0d7800f02b6210a101c0292219056e1ba83d50532001c1d3890504060d140cd808d064e01fc007876f0ebe1edc1cc81e7023204ac55182f1080e203c0ad91e324ae4b121d3c08d07d90dd61a2819b011a0c9c03f800f000e0dd4393875f0f6e0fb40d583a703cd143654385a115ed133e16d813082b7056c74584cf048214322d4cf65045e3f122b3c84b070d14666f684cb276240ba0cdc30d0e4d02360e8808d064e0e64046832703360a6412283930e4e0c340078405107a1d7c177419b8366001c393830d03260c9c1bf807f001e0af4141851924760864aa7883d25da0b8c22187f71aaa1edc008819b094249e228cc08d07a70c9c1c941f98b6a15f4528419b802e00442bf81f901310236007883d0a321c9c3b7807f001e06a40db81af036607443c883d3000e16a4186916908161edc4198809101613542ef856706e2162c228808d033516a63af872687a7003c1e9451983a21f7419381af133e151ca268a22899f354c6b4834d1a25066e003837f035e06cc31288ef099e066c14c82f31d161c8c1e7804d11b5143681f8df1079e40b2281c33b10121f2c94344c38c0618bc9ff441f93b60bfc4f344178e762efa1f5c7d128c2072a1d3c12b0673358c9ed8d1e85ff17542f241d7882e107a0ddc6d90b4205165468a78816f02dc3be87771e6102de79387711e5102be0d7807f24d2465ca85807f835206dc0d782ff00fe036419c83a7000e10940a2837f001e20f442188150c7a1dbc3d58793015e24cc14c8131037608b4376824903fa1b8c4bd89c30c3602dc0eb94c101f6130c26283eb1f62350c7ba94a51e7d0fae18088a7114a224c43280c51b8e33ccad18df483af001c1bf8625099e473474594a30dfe17d4259845911b506ee212800f10860bfc1d3890503762cfc37a94ab03ad06ee212800f108620f417f81bb1a0e)) (q (ReplayFast.packedGroup 6 0x6cc0c5c24b07220da40c595550b52245ca0182cd13d1062e0c58398836701fc7a783491d1105d60a382ab02661434003807f041a06dc0d9955505a60b440ba80af00fa01fc76d8d2b235a218c3a441b3800e02bc03e807f02ea3b6c6958f351df201541d1835922cd05d60ba9133036506de03f8133189600ac057822d109611220d9c07f263505d603e807f154104ce0a382ab000e02bc03e807f02663b6c6e18d2b1e6a00a48b7869f221a13447914133828e0aac00380af00fa01fc0998d3f19f6364c8b780330d3e0566385910c826701f401583d513c20d8c76390f302660d5c0a382ab000e01fc0ac8f3d1ede372c344916f0d261a7c7b68f67047e13441034159805a0aac003807d00fe015411881591f32387c053820f112245942a1884882b308c402a94312611051e0d981468243001c057807d00fe3e6c6cb8e23053242ea015c0af00fa01fc6b58f85000e41240d982991bf1003e007807d00fe3e140078121015e01fc0158d6a824301fc15881b91d5500ae007817500fe001c14c9048801f003c15880070fa201f403f81af07a600ac1b181c8805706bc00782b1000e1f44057807d00fe00ac69f8d1919f6364c018910d098a1c2c8729298805706bc00782a50562001c03e807f005608b44828159046a3dec6ef81211fd100ae1e981b7035e003c15887d107aa01f403f802b040a097c0088b7f009a05640dd84210cee0d8456381cb15d62bd458c83df1f1906ee02a83d306ae06a40db81af001e0ac400387d107aa01fc1078891112e21944658293186a29046d88e1f1c220d941b08ac703960cfc34286ff0862445470681bb0f7e241c2628cd71c410566003807d00fe3cf47b78e891b9605647b3402b854a0ac400387d100fa01fc0158993098a076c79e8f491ede372c7b686850dfe0a4c3bf957a83b70d5c0ed805506ae001c03e807f055900ae1ab82a50562001c03e807f005601540ed82ad9ef60fbc8bd41db800e01fc0ed889110ca23c48b282150526387c20b868521c10a4e05386b2842b377ca038fe883b7015410741c988420dd452080a7280e227c8a286b3015e01fc68c834d1ab100ae15282b1000e02bc03e807f1e7a3d2469c8f6f1d12372c7b686850dfe1dfc01580a7017e0a4c435929910aa10a2007c7d100fe06bc0d9847f028e003c05ec24b2335003e3e880070366051c03f81af08fe01f40ed80bd07aa0724057800f042a0af41ab836506ce0dac156823118ca370c79a8029221a131426884cd1e46169c88287af06310dae02a820f1122221c8b2836b0d1a4f5a1b5cdc3280e3cd215ec3070721085603f82151d11080e1e984c506ae080c062427f84fe3e5a149c0070fa202bc03f82bd0d160a4c67d8dcb1c36105c3ec4293800e02bc03f80a7006a02fc433885d0526364c8588f6f09020e3215ecd851c22426414cc029280e029c8c1421580fe1092101d551042904863818202817b02bc03f8d2b1a320d546cb40af836602f40578174817b06cc05e40ad807a02b409040bd817a0b920a3c07d053102f603e826304ba0a62057c07d017a001c0a382bd015e098c172c1d308d90b4603f8594815f051c03f80af05ca0b443e381af06d60f540e790f3002e004404c87dd0bbe13521b5c1d3001e079c0db832996421f72172c07d017a001c0a382bd03a60b94131846c85cb051c3ae42d1800e051c03e8476853f10cc1084299800e0af2149c4d10531051e05e8e9703a6051c14942998dfe001c03f80c510d6215439083a700fe1bfc3bf885321690a4e03e807f1f6a3e1400382bd209224cc821877f052624141e790328527412433e877f0dfe08b41238f570d5e0eec0bc846f098a456ca38417580fe37e20a3c18904ba0e62070c25d08e501f6140807c815f06bca85407d8532168405781d300fe003c03e80e105a22b5454e8aa505fe0ca451f900707d64dd44f0838a81c301f414c80af00fe003c0e780e110a22df45cc937507b6499a070c29901c201f40e8841e81c30a6403e80af039e074c03f8a5314ae0f6c1c9902880fb0a642d080af01c201fc00783cb053e01f46058ad9173605ac57782e326ae167460a407d815e01fc0a3816b00f9051e14c85a1001e2b54552814715a217240ba8add2b4a2b6a0bac07f053216840a38ad1001e2b542fe8acd0a6a26d40ec8a3f24a22b6a0a3c14705321684552829307be05d456e4293801e0a642d08ad5015e001c149807f07963f1c8448781136a0a340ec8a3e82eb18b40078ad5015e01fc9ab87f7105a0b74404865915b62a3ca708a3f072a12142ef8abe828f0a642d08aa5001e2b5414f807f079616cc0aa8163147e1754323859d11ee2b7493591d30c0a20240ba813f028e0e54568429f853216841bf800f053e16cc0b58ad50c42187c5628ad114b20a0c49d429f8532168405780e1000e0a7c1bf807f001e0b9456a8aa515b2188430f8ac515a20dac56e87f7105a0dc4228865486d717bc2f88007052609d403f83cb07be3f1c84483a90eea22e44a285f685cb02bc03f807d83a22bbc171935700f90a6614c800f0567074c172429983a607444fc413d814a09ca057c0af05321f7409e81af00fe1c9c934413d815e1f7407081d305320a4c03f83af035e11fc93782d90cca1f343e582e1103e0b7c2e68a70815f01fc17080af2a5206bc0e9862d0532) (q (ReplayFast.packedGroup 6 0x2f616d82e31ebe41cc03ac2350c8501ae1719072805f001c05e8007036e35d4035905f00ea419c23d802f0252035c17c80cf1cb204c40ba80ef20ed05d60038d7500a60be482f906708f600bc3b7906d09561edc12093bd05ce0b743af885920aa3e1c581886d015206a41f280e881df001c029876f0f2641cc2828203277a2164430885f10da23ac47188a901de1d2c2a084530609033e17c8075036e04a4085820a80eb001c035905f036e35d40e4907720da1ec43cc8fbd20e601d408c8e5880d70c34003820720da07ac02381b71aea04a40f980d71f7a09040fc806b041e1ef43db842b05d21b0c64682e705ba1d7c3a0836320aa06741df8f7f27e901ae0db820703d604a4067806b00d204940038d75198a08547868175057508568ad92990c4a4672107c12503d5081e0f5810b000e07ac34a818b0f5a330c662812901ae081ca0e87930d7a07cc4bb81670b1e0dec44d828505e5081e003818b0252035c111901b085607641cb4203800e08ec786829b16b63e1a0f5c007036e04a4103820320da07ac105c007099e0afa103c007019e158c83b915b0f620b0a101c0070d9604a41018e5905d20c743db4203836e039c18e8130836f0c340958007036e1edc08e81b992660b0a0dbc00702520b7408e82be8253001c0678f5f037235d4094905f275e0c348368fbd046e1abc3b793c5036d04a60038f5f037235d41018129000e41b40dc8d751f7a06dc00382370d021abc0dc8d750ede238444b88ed0db611e409590668407001c7af81b91aea080c0f580dc8407001c7af81b9126635d20e5d3c9060200143fe88a68373001c0dc823504723ef40e5906c8373001c06b80cf040606e4237820720be456c105906d0906419c83b87b1041b0494161420b800e033c8ad924503161eb41614207800e1dbc3ec847b20da07248334203800e00bc01682028373001c02a80d70ede01e443088ed037241b43ec830b0407417c4828f0c837306e40f5c00703971eb483b41b9800e3ef432181b881af001c067822d06423ef406b8f0d0586072c83686e90dda0724944906720be00ec0f58d7508f6042c72c93bd10b244fc0fc82531ebe568c0dc41f9800e406a0f5c0070642035c06e41cb800e0c8406b82c3023a072a0edc2511ebd072e00386cb0642035c16182bb1e1a35d409281748393001c3d5907681af001c1908fbd0ede035c6ba824704c23d7c83693ad036f044472c40d7800e036470081ff0642035c067901b04be09148368f5f036e31ea0ddc11d1ae906e6839879320ed06de003846f0902116482f41a9860a4f8c9de40cf81b6001c067870482eb001c01690670ede41b43db84830d061cf40ba40dd823a0b0a067c00703e2283441c804d0d46259c3178819019e0374049808112f21c5206ec007098a0374700831d018a219c42e8a0d009a1a8c4b3822d057e15748338d7525f206a416d906d1ebe120c1c641b39ebe06be3e095a28357001c11a81788353001c0c7c25f2035062e003907682f30b6c7af417585ba3d7a0acc00700ba044433a414986fe528a0a3c5b703f104ce3b489be8243086c03640c7800e475a05ec30d1f7902be0038704803b001c00e407f8476100c765407d83560ce203dc30d269500ae6b28d5f09a233ca003c1d3035e001a007c055031d001e057807d00fe001c05e82a50266051c0078d931f323fa47b78293046a01544338863112645440c7400f828e04cc007802b017a0484158807d00fe031c482814900f631bc79e8f671096029c4228f6c80f7001c05e82b1054a04cc0a3800f0056031c48281490242478c01394ab0f8e056403e807f046a0a6403d8c891095056603e81eb00fe3dec74987031fa63d247d180a7226e10c402a81351b19031e15282b1000e01f403f822d04be031c0a4802902b23dec3818175226d056603e807f00f63cf47b68f67014e211203dc07d00fe0a647c7807b1f2d052600380af00fa01fc69f8d190e1600c488640c784be07f409086a1054a02bc03e807f018e34fc68c8d511a72364437f80310cfa1dfc88683bb098a0282063c1fd02421a849a2825f045a168c15282b100fa01fc014815919323dec7f28f49014e1abc1dc820b1fd6392c0ba80c7098a146c0a4417580fe01f47bd800710c6454410a415984be01f403f815905323e5a0acc07d00fe19f43bf815905323cf20acc0290e7a11bc101915a828f04cc05e82a50562001c015800f015e01f403f8cfb1b9e387c6ef8dcb0dfe08d40a3825f082e386c33e86af00f60eec0bc91871c21051e05e82b1054a01fc6ef80af19f604cc6e58235000e387c61b800f00560484482884b1c2201ec70d4133801e00ac05e81210562001c03e807f048a0e44a55835706c60da43df81331b9e387c6d88e0d1bce1bfc1d18135065e22bc13c4133805602f41228391001e04841b4836f00fe543c24391e3004e2414158814702660ba457785e50605051e00380af00fa01fc69f81591b2504ce007802b017a04841228905000e01f403f813319123e647c7884b04fd04ce05382992172457414941218562048205ec0070056003c057807d00fe051c15581331f36365c79c8e2308fe42ec05e8f73046244ca099c1a9028e0aac003802b07aa01fc099873b189605d40d9818b1dad06ce0ba8147055604cc03f8c4b0e7606a4003802b07aa) (ReplayFast.packedGroup 6 0x229c451912911d62cf49eb409f910e027a035c0071cb2016401d8d751e1a01ac00385291f7a08ec016802f013e222c443885f114a4ef4180846f0ede192c071856e813f001c64081fb20da1d5c82f403b800e01647de806b1e1a028c01d805100c23d7c11793f11122221c0fd905f09ce125c53080d68077001c051809f00d600f402c8e591f7a3c3401781c920da1aa401d80ab013100ee003803a8157001c3f28fbd1e1a08f415d80b112e63abc01b9253000e330c6628885227e4fcc06a40a3800e027c035805905763ef43f28e591e1a1d0c01790670f6e1414055854f03c6286405e80a3143a073c2b940bd800e396402c8fbd20ce1d0c786806b0fca0aec04f87b70156153c017850503c6286402880611ebe08bc9f8889510e2287400c80ec8157001c3b780b1275e02ac0308b951ebd02ae003905f007a00bc012896901463d344b98a231d5e51b42c1910b20e9028e01e80990dda48b204fc00700d600f402c8fbd1cb21d0c017809f20ce14143bd8a1b220e14942a7843f08d2077404c409f800e01ac02c8fbd1e1a00bc294809f045a02ac12a806120da1a0c071874d20be07ec44688ed27f611bc05140ab800e027c116806b1cb23c347af805727e2224444380070a5200bc0fd905f09ce125c051c64b0add027e003806b00b23ef472c8f0d005e028c7af8057045e4fc4448888703f6417c24b90d7013d028e003806b007a01647de8f0d005e02aca56906d007711bc24b8683047a4fec82f890b0076221c85f4059800e01ac72c8f0d1986331405e8d75052a3e1c108889d1126028c83380c300b2032406acf5f0286406a02cc007045a093402c40c9800e4fdc11994e720d9030e00387b120ed028e1868007017a35d403582951f0e396410888a1117a324c8368267007a00bc6618cc520ee028c35e8c69295e124c25285710c9a4272051c0070e8600bc6618cc505ee406c0518b6508822dbc64a40bd800e3964029806b031602f4003802f052a038c7c38b5b0a02141483387b10ad502f60038053052a3e1c5ad85050c9501ae0038e591e1a380416182c1017a01ac0618d750f5e001c0298033014a00bc1628f5f046213a49fb8501112a217c03c846f0ad2131406440c3800e0b0c061806b800e0b041618f0d20da0354119806a81ab001c16082c3058a001c786906d1c0200cc7af93f71122221c92940c1800e10b483b40bd800e07d472c8e010e86419c28280bd1aea030483689150766417c06a901a81b71b544e040d5808600bc13186d5061a286a060c007017a35d472c8e0120ce141401980a5058a3d7c02b80eb203621bc43280d520be132c06040d5893a11040c540bd800e396470080a5000e419c05e823100d502f60038e59272e01ae1628f5e805f500c0174059a7ee3d7a017c007017a41cc7de80ef058600bc3bd810a805f00bc03580d5000e03bc017806b0252419c78680dd1aea00b411682c3017a41cc7de8f5f0c86036c02c40d5800e094c80d406b800e03bc786802f01ba35d4016822d058602f48398fbd00d63964836868301aa120c085c12520cd037600380dc805f001c07782c31e1a02f48398fbd00d63964017810b20da08f409490670a0a2c3ca8a8aff090606ea094c0070419042e00380ef058602f4085811d1aea0494003907300d6396401790670a0a2c3ca8a854f00b22bfa085c00701de0b0c7868fbd047606ea077c00700d63ef405e80ef1ebe0bc40858235046e35d4499906c8217001c0358e5900ae3ef405e907327ee224444a886510be21c4085877b20ce0a6c09580071aea419c0358e59005e3804052802913be192c075846f0a0222b42b2410b800e01ac72c80bd20e61ac49e28fbc81df001c0358e591f7a00bc06c8e01014a042c0ba812901de2bfc184906d031e35d40ec892e831f001c014848120be456c26293c882530364085817501de001c03580bd2a2a11bc7008e5920e600bc587850520ce04ac0944175800e38040358e591f7a02f4839802f0ef6066c8338249061211bc2518129898e35d2085c007017a00bc08588ab0335042e003822d1f7a00bc085830920da09046ba901b031224ba085c00701b20afc16c9055017a3ef4035802f2a2a042c0958d75048222ac836410b800e0afc05e907300d6396401790670a0a077c5d9828103a22e4c1ee8aca81df001c122901a817b001c05e8f5f05ba036415f40bd800e03bc0928e01025635d40148fbd046a01ac72c82c3017a00bc08593bd08de063c196410b90b621943a440ef800e02f403580d9037204c202cc00700b1035e83a8007011a06b475740cf8d2607da05ec00700d639647de906d11c208dc89f88a3017a0afc09280ce817b001c83680bd1aea3ef40358e5911c244fc45182370256033e8338783060102f60038fbd00d63964470889510be22444328237017a38041618029014a277c9ad846f20be22b48ad40bd800e01ac72c88e1112e23b411b86af024a419c39c878309063abc8fe86db1e1a19fca7e907480d70464035407580aa223a035c007022235d40858e010052045c15f90671f7a01ac82f847b017901ae00381111aea042c7008029022e0afc7de806b08de033c839807502f1033e003811702162502035c007022e042c15f806b000e045c08582bf0586456c2628e01022235d48338fbd02f21dec01482350395))))) (q (q (q (ReplayFast.packedGroup 6 0xe31381d3000e41dc001907323f2001c41e90768007001c022800300d63d7a001c007007601d46ba8041008a000c700803120ce01640178085052209647c394b7038a218c062830d03ba13144614085800e000c700803120ce01647de877b0602229c452889310ca4fc40008005017d01d600380031c0200c48338059007600a403a8f5f010a3ef43bd8643039611bc23d84c522b6417a042c00700760a440428f8680eb001c022806b80d60b3c7de406b800e011400182f900d5011600380031c0200c4833805900761d0c0178e59014a14142748f5f008a35d40298b5b1f0e0a447de877b06022d0c548404583e2010412380da8007001c018906700b200ec153829b1f7a3e1c3bd800327de3962001c00700760a9c7de829b1f0e00c4833877b008a01643a1802f000635d403a87b70136091c7af81c52301026ea5b80e303ba230a03ac03b04c201d2001c00700760a9c7de829b1f0e00c4833877b00b24c141808003000a229c451885d038a01e47af8483030241b204bc29b05dd00c60038031203501ae16d82be8063001c0358d7500623ef402c803b0e86025c12f8245033606ca04bc059005e2722035c007007601ac12e901a80d7001c04b8f5f013601740188fbd00d63e1c38082bf007601043a18229074a11bc24b906d0336417c34083ba8137001c018806b1f0e00ec0208fbd00b200bc72c80a92b763d7c12394ad088a11bc24b906d20be1a049fd890922a24ff2035c00700b200ec14d8e01012e3d7c35881f9013639649f980a511222194035409b805e01742bd4097800e00ec02080311f7a01643a1802f048e52b4222846f092e41b40cd905f0d02127a018c03b0522001c01d8f87006209641218d75010a3d7a018c0070e0200ec1538e01014e09ec44e889f1126451404b8d75006222b400380c1005e062c04b8d750e0200ec1538e01014e09ec45088bd0ca21ec4247856b20da1404354874f102a2102018c00700b200bc0008031006a4fc4757905f1ebe125c636406b800e01ac01d4097800e1c0401d82a71c02029c13d889f228a02147af82cf0e923962042c00700b200ec15383b9014e3802035c0bf018a00d426293cb20bd016600380591cb201ac01d82a71c020a447c3809720ce0c3404240978422227c8a280a50a0a02fc0008b5a810b001c116802f00d6026c06080591cb200ec1488f870422227444982a7008207c43a1809700a201847af86b1042e0d5c042838f203502160ee80850681025e003809712d207749d284c30379026e003806b0076026c1488f868137001c01d806b00b239641538d751c020236108889f228a1d22035c007045a00ec7de806b011a35d4120906d05362892046c03b00d601141168743005e023414d8762811b00ec035829b000e406c0c6822d005e00ec035804524023ef402c8743198633147c3808d20da08dc7af8061079253fa046c00720360614757818d045a00bc01d806b008a48048f1907500b239646618cc50d2e0edc1088b2f2546227482f846f041101ae003901b000e00ec0358d7501c2001c01d80591cb23ef40358d750e8600bc34b906d03364eb47af80610af501ae00380591cb23ef470082bf0076014c12082350052406c8368f5f0d2e1af416c898d000e3abc11680591cb23804052803b03e21d0c0e98281050a528c0358363101d01ae0039055005e25447fe81ef026a212443780e9037e27a48b191cc80b3001c01d80591aea02340358fbd03560afa035c007007601646ba808d045a01ac80d809b0d2e0c34378409b800e00ec6ba82cf1ebe015404f8e010cd60b241698f8720aa1c04053827b113a224c10b835706b23ff493b820480d7001c02c8d7520da08e4035408d800e02341538fbc811b001c1168241277e41b203ad3bf00750166003803b045a00bc02094b70312406a01dc0071e1a00ec02c808d00ea35d402e809b09fa0b0a04dc007045a330c66283a520da08cc06a4075800e08ec1188074811b001c017803b00b20234161809b1aea01747de8f0d034e06d4071874d20be1a3c0fd888d11da406c0c4815908de128c9fd906c8137001c051809b1ebd028e003803b011a0b6c15d409b800e02341618fbd00b23c3404d95a2813f001c358806a811b001c786808d1aea016401d82cf05923d7c16094090137027c448408d800e406c003805900763c3474082631d5e00dc046876f059e0b247af8f87038a539c442925320d902360038f0d00763a04757803700b2023423784a320da1a0c3548ef0811b098c0178a4880b3001c01d8f0d0e8600bc83380591aea01740fc80a301563a04131808d1d5e41b448a80370d061aa4929888d11da1b6c23784790136010c82f40ab800e00ec02c8d7503f20b0c05581db000e00ec83380591aea07e47de82c30ef602f4786906d007a00bc0c4927908de143a05ec2690157062408440a3800e3c340518fbd057608bc0bc40a3800e08b4786808d20da08cc035408d800e3a04757802f1986331416482c1007a0edc83b87ad0c9a023483a40759f7a01ae1678f5e80b3001c786806b00b2406a035c00720ce1d0c83689150d063bda02cc00700b23ef401d8f0d059e3d7c11881d3005a01d40b8953880b3001c17c82bb1e1a08ec833877b00760b6c0d9403b800e3c3472c80591f7a00ec6ba823b00d6419c282877b0602) (ReplayFast.packedGroup 6 0x2ae1aa80aa84570d8c8da822a86af3db42408f66869b0044879822e86930a0c10541bd837a02b423d80c083cf074c0f3434183a60ed4acb433b8326099219cc351069e3b120c7cf39031e0d4c74143338f1e092a018c1d300610cbe14082a483c30cbc57281e113710cbe1978a7703a226e2197c01915cd0cb60e9838e86530f344f343279f8a351c2408fc2864b185c0bc4321a05640dc2688dec803f007c1a98586800f001c3434315800e0c5218ec00708e10c6600383268627001c23342b5800e0ad2185c0070fc90c260038910860b001c3554303800e11f2180c00711610bde003833285a7001c40942d1800e1c22167c0070ce90b3600385588587001c40c42c1800e2f5a15fc00708990af600389568577001c4af42b9800e2302158c00729a90ab6003850a8347001c0d142ab800e28ea153c00711010a960038636850f001c1434299800e1c720aec00702b904b6003812c84ff001c1f84169800e05a213cc0071fdd098e0038a1084a7001c507424f800e4c52126c0070fc1092e00382be8473001ca284231800e2e0a117c00714e908a600382c28447001ca864217800e27fa10ac0071d29083e0039464841b001c2fc420b800e0ae2104c00721cd081e003896c8407001c6e441f9800e37fa0f7c0071eb907ae0038f0a83d3001c82941e5800e415a0efc0071bf5076e0038e528393001c80a41c1800e41420dec00720c506ee0038d6e8373001c7db41b7800e3d620dac00720b506ce0038e548357001c83041a9800e41a20d3c0071f7d067e0038d76833b001c837419b800e380a0cbc0072039063e0038f12831b001c784418b800e0b020c3c007057506160038eb28303001c7fd4179800e06f20bac0071ad90596003906482c7001c6b94159800e3eea0a2c0072031050e003901e826b001c7704133800e3ee2094c0071bf9048e0038cf48217001c7a84109800e34ca083c007202d04160038d4481df001c72b40ed800e3682075c007078d03a60038f8881bf001c68240dd800e3e9206dc0071bd1035e0038d5a81ab001c80940c9800e38fa061c0071c090306003906a817b001c83840b1800e3d8a057c007204102b60038d788157001c83d40a3800e397204fc0071f81026e00390588133151451f4085800e481a01bd1b7006d01d636c87e3028901ae0af8024808b001c15c84ed0575002600380088077065c23a403988d6171c03486c8806f25c4418402f800e484c40c4001800e000440a876f00061d7c18682c3007206b4035803b005e04240228075006e3c3c69086fd270500de003876f006e4c2404c88851efa3efa01bc0071aee345437e86b1006e02143a340998ede161203ac007008a1dbc7a08ecd0b0a34ca022c007024500ee003881505ea20947e08f131ec608bc03a402f800e000c017830d0fca0b0c15d80b1007200040d6806b0076202430c8615050a1d7c04c88691d2a1f440f480170136038c0e7810724ea538c09980448137001c192892103821e8a04cc007061a0aec001802f058602c401c800100d600ec03dc1d3072100ee308830d0ebe18f43b7947b0fee101ca7d8163070e355407181cf002e05f40c4810708c2140428b8507000e41a437e803a80d7001c0178001061a1f9416182bb007206b440486190c0a074c05882d905b6037c13281e706521bac5c1836310d10166203842e8073001c3af9531061a0aec14281d305861f94000802f01c600e43db806b00f6079c07180df0ebe54c431e81a7036a093c0d689810e3e51b402c8693221625c42bb947280b3001c0d681d300b101ee31e8b3b049d01ae003857d0df21baa01cc007061a0b0c06f82bb01621f943af88150ede000c01c85b70afe33346478cc7106600943d582d900a2240c2078c6a8073001c18682c301c60aec142863d0072064c8b481b5219501661c888688073001c31e830d0fca0b0c15d80e301be1d7c01781d30002079c02c87dd05020a1440a876f000613ac01c81ad0a9614542888b8310d23494524817d12e20ddc35287ab100201d202cd4730a9613aa022c7eb10ea2c9400c931f0fd229da000c0af0002001c18682bb05be0b6c05887e50ebe18f4142828100b201ec3db826f008a00f4978805d020a05949b1809909d61284248882122590166374897b11d10116003830d05760b7c16d80b10fca1d7c3db826f007a02b402e93dd0a96026490c89690a060112000c007061a0aec3af80af045a00bc40a876f000601641fb840b05b201d40008fbf1cb63d84035809b0f6d01ae003822d0dda1ba43d5906906261314264928920c10006003822d0ede1bf40358e2f1c721ac492d8747000202162b6891e80d7001c116876f00d63d040428f5b0f56026e137842704d9021628284f3060101d600390791cba3d8c035c057081d0166003830d0fca1d7c02c8a3d105d0166003875f061a02bc15d87e5005e20dc02c86030c2a185c38b883319f225c43f886e90f6e137405c945f035a079c86b83290d49016600388370ebe0c3417a821b2a5e02bc15d800701621f9401781ad034e0164404880d0d6a009413281e7067651b202cc63d03ca20ca022c017013225cca36403b800e35c48348f5b033e3ee2018c007244500be5198007106a333c66586292a5a07740ea8187133e00bc4d689a908be01ec97386cb109a268a017c6410be5)) (q (ReplayFast.packedGroup 6 0x6ae02a818302b21f640dc41838f824fc205ac097061a000406c81cd016a09bc8ad92990bbe0cdc02686a302620ae49a28931040d02d604b830d000203640e681310572073c3db8905041602d40c182ad2666012c0a5858d2935060e18686270002036404b8131039a073c3db8905044606ac2d886250306450416841ab835620cc1dc41cf8f1a11020e6c7d50e664ae412541bd84521a6404341b78f4a0faa0d5c2df0415067e35782331441064e31e83ea832316cc49d8bb882d725c41dc414f846e058a0a1c4810371041e0e4810708f20512084c1bd074904063ba877102b103f60cf81ab0902067204dc109036e12040f7409789560c541bd40958ac60dea043c229299a082a018c08706f500065198423000228d40188a290d5a0252018c09502e200c41c98001146a108c04a896b136a05ac0c9864102e2253c04b8547154e1f4431689e723fe03f4080814e806302540008143145e026c0c98a3508460754514803107c6276c91d80e7078a195a018c09b000228d40a181d5145228bc51984232b52487c01884190f0616244f34143813600042118627061a0ee47da80af082240a41ff8328812b025404dc9b51466000451a842301360e2a018c3ff03aa0fac81440018002064451484230062267c49f841e806300044ed84230322073c1318a32800300c490c80008063267c018819108a500c651981cf133e0754018809681ab11841bd400194660644211842706520002018c09b03ce181c20487d10326253c21185470c5a0824194836b101203f4080800112f2260c167803102f1026e0ee81cf1035025e21181710bb6025c06a8a2903ce52d4511827d146a102410483290712026c0f2836b051a1884207875f22c64ad48d8852918ce285206ac42303aa0644a7589b4812f108c04b80d503aa06444da83e5146903560cc83d90bb605c44a78a2903ce52d40b581cd1446082451a92d5126e195c8e180fd0202495492e89790a620ea450a409787b205c44a7842313ce0ca41ef83dd146a26d40c8860706d6040406a8193145218144048219296a110c51194e1072a088c2ef82cf00630dbc3af80968003189c40d81d50002073c1cc846c8003108c0e7814301aa00c415f8365073255ac404861502d60c343af8c3d0fa24a0c3d48731042e00042a394e121c90afe0e78143065a24fc4ed83a313cd00c60e78143057e103c01842bf832605ac214923b0fee10b20a7c979057e166419880470e31050e0e78627080a0cb4205846c81ab053c0e7814301a9053e06a842306be053c233892906b9119e49489d886bb27ac1ae89b081ab0d7c21189b908ce272c06a89a106ba29a44e281dd133d03560e7835f1372108c23389cb07c6267c19691eb01aa0ffc4dd44678846053c4e3835f1372119c4d081d5039e53d44e2899f138214d48688d3d24a9119e4dc835d07c227140ee8467065a03521afc42306be07740ea899f08d226849019467137624fc4e5446986be07740a1c14f0732050ca6581450da228ba1afc14f084611a41af84150fee10ac238819302d6073c216923a88e3053c2118469125222d220ac3eb00110d7e1ec8405080e10544f58a3106be26c2234c469029e0e6420780ae88d3271400c81cf1341098e4da835d1451053e131807b028611a43ee862d1166053c8e5821488db0ee405744698c4e098c03d80af02860ee43af81e70816458c8d894ab0001098e313830d08d20e640a180af03ce0ee45a592830ea64ddc13144698c4e073c234846d2aea278c00c89a488db073c4da842308da0d7c51a446d8c4e28a2234c1cf0846189c2349533135e26dc2e9922e88d3073c203956b0c0a202454787dd03ca0f744da419183ba108c5ab819113cd119e0ee899f0846102c4da94870802279a22cc5e306f5114e0b881e6878b14d41e288f324a90b5e17182d7041511463478272889b1ccc1f644498abe0a4a190c51906411116134832c88830b8c12541d383a61f5a01bc1d3006d0ed60e983b48627074c18943a183a60e8221fc1d30e1d0ade0e982b686e7074c1b9414d83a6053221bc1d3128d10d60e986de857f074c15f443383a619e203ac1d300e910b60e991fa8857074c418442983a64ab2213c1d3113110960e988fa8843074ca16441d83a6504a20dc1d32815105e0e98bb0881f074c421440d83a62eda201c1d317890fee0e98bae87ef074c53d43f183a62be21f7c1d314bd0e660e9839887db074c41d43eb83a621021eac1d317910f4e0e98ab0879f074c55743cb83a62a5a1e4c1d315650f1e0e98a36877f074c20643bd83a62ef2034c1d300be01a40b08592877707dc10a439383a60e4a1dcc1d310790ede2bc807122b10ece0e986d6875f0a0c125409181220dea1d6c4ab06f50ea69b3837a82d32034ab58401050205a21d2c2c10f4a0c521d1c3db01a90e1e125820b0d3a1cda1bdc387157e189c1bd4397a3ca49521c8c3cd08350e3e1ee87fe8717479c4cf438783a228221bdcbe100322f7a1bbc30704510dd61f2887286e318c48424097861a1fdc10c8751012e553a1b7c1d3108600221b5c1d3111247e493e436583a60e6443d41bd8f3e1e840de4361837613440914359807a0104114425183a609441cb41958332065215ec1d305790d26068834886ab11ac46641858e66038c11440ab8156061219cc339031d) (q (ReplayFast.packedGroup 6 0xd5a1bac39f05ce35721adc7931ad508466818d3b0422359a0edc357081e244a0e0c2db02620b74499829d090905d60ba8481038103b600180ed03b60b1e37e84b285170a2c22b425784ae120a13bc00702ca1de40d4425784ae2012121c457149a090a132c77906ad095e1cf839d1f01090e652839d19a5083e1c9910283170e54215932e82f70c6c0ff822881d714f482186d30f061b3c58e83071f69034e29e853302da2b2420b8c0317fe0dd45324039a4ae00e407184f88073099401c86b70316128c1ab825b04be0cda01cc265031607f406984a306ae198431780e306b60e0c27d82c30c1212f421a80390d7e1b040bd858d0942108c31a836701d60b2412540eb8522095c0758457041e313c821417b86fe171c13b893b02f64cec1838068807309940c580d303fa038c317835b09f6182421a84bd0586128c330837f090a090c12c938b092a4adc01c842328c20b1a21ac62f01c613ec25e860906b60b0c0c581fd01a6128c330837f081e0fb416287f5086a12141218038886b128c3b383ec86ef092c24282c985c604c2163c3570d7e1fe420783932092413481e42c588b2177421142658316038c1bb418b8946038c27c89050316116c1ad866b06fe4e7c161860f0c1212f402582c705920b2c162828104ca538492b84a7271600e43fc87f507da10d2253c04b08320f0499783e71a2d00e602586610d9200e41af84a592f2108a251c30d0945005627c8015003612f49ce87c48947128c37180e308b7116c27c44a38eb6121219bd045066e537c7d544a1853e178421141458726051224fc6b71d9110062008456893b24fc22b449b8502115a05dc57f0c1e184c05d802488cf1e8435e86f282c30584233449981e2009224bc3cd080617cc1e4449586be0dea100c20107dd124e3c7921c89230a843da8356891f1d8438f448d86f60eb413783652531122e35b86f285630f641cf82b108ad12260c384f10415121e14e826109090ff61d1835687e30f341f843d187fa115a115c3d1013900f601e80d1127500361b1800d0cca1984115448591ba1edc1ab44838ce6115a153c44f054d11fe3a29294865317fc19443258c060c9222bc45702da16e2039c07326d214f436988f7244a474c2cf922088fb12e41ed447b9f5a1dec81a420992e2082223bc0d5078a149222bc62708ad00ee078803a88eb1e7c499822888e7009449d94d688e307f4adb40ff888e03fc098446f812a0eb2236c09506ad11a606a85250ec20d5a233c3610b8d1196300861302f1118e07180a088c30c341ab445b920a08a222bc16d109d115607d813086af05b41ab43db81aa1482000c3db00010f161e280008117022c0004095812a0002049c0930001020e0418000812302440004453a806000206cc0d90001113e2ae80008897156c00044478a9200020e8c5510001046608c8000824f049c0004117822e000208ac115000104ae09580008113022400040fb81f6000207cc0f900010206040800081eb03d400040f781ee000208ec11d000103ce079800081e303c4000411182220002089c113000105b60e8800080e3183c038410f8c1a043a034c16d00d1110e46380d6801f08d40074305860a17d2011c621104d0086010802283cb0c34a3d40d38c02079201dc0d3007500a601488e6885b0c34105442b88de17a2214c46f08a9108e237845a883f11bc22b441988de1bda1bdc4af06f5102e253837a881312a41bd43ff889e0dea1f9c49506f50f9e223837a87c7112c1bd43db8aae0dea1e2c54d06f50f0624c837a8117022c1bd43bb891a0dea1d4c48b06f50e96244837a87471bb41bd409381260dea1cac6e506f50e2e370837a86d712741bd436789360dea041c08306f50d962ef837a86c311941bd435f88c60dea1aec7f30ce108260f9820886af27944ea8c0a86970f84966813f07e600020ecc1d900010d1e6fc8d6b08923e12198c16706610d163b7840e867316d4a80408f811e000218cc31900050cde3c087731f610cce16d813182620002194c60d02f10c56792835121410c261b3954483cb183c1db84f4814712ac1bd81e50612028c6a5430988f2120c6a441e589560dec7ea8d4d08f63f2a0c6d0b11b26120484c4181868e07940c6834b030109f6142827c85a31b8c37483bb061106863f9804100360cd407081a0859f0c3419982f0857f10ac1f58912855b36f46cc88e11b65063e3f58a7f00322c22055c18f067202aa14fc5e706f50a36186952485130d141e08f4284fb061c395820b030e135c000426387da244a11bcd91254e3cba119cf751c7a3eb47d8829f1f55085e35d86b70a4901fe03f828880e316d4038909e81d70664075421387b60f9c1fb41018202000a05ec0bd0425082616c875883df12046bf41e780ae015468641cf840e0ebc4bc41cd86ae34e20e5ce711c423dc49f980bdaaa20312058c39304e1028e7e484811fa9016e01480c510ce21740518f3d00b63dc2051c2350719027e06080b10146027c05e8783275906ee1cd94e08237046c000412f825e00020d5c37b0ac2000201bd22b07d6198c01b41a78ca20faa0acc55506f5048e41183ea820304040d3877f033902d605a8123024b04940004143820a050c0ac4123816a1e9400187990f6208a4000876f0aba158c8ad837b013603f40d58105024606ec1b080350395) (ReplayFast.packedGroup 6 0x1a6c34a8484823719a488040ff8d7e4402078c707097d02560fa820880b7061c88d820a809b005402d80950002013202dc45301b2016c00a828704521a6c05084290086012c04380d90232088c3168a0102f20ae400a822904161c3434d871b050e05b4294843903a20c043c787a50aa603c407f880104de01d4011c7eb031e188432488f511ae008c2698b110bda2c5207fc22f03ee1f1c112819481e3082c2fa8231076a0d042198f1b1c1a39848438d81014a043202dc05b0d36139432880a1019618a40258a01002a028421485dd00960d348a040cb808e118a02dc453002a0a1c11480470142107c34f85dd035a4502026c125025e08a434d8086800f09dc00387830ef6067201cc6330063244c1ab401581b21a8c02680150142241401c82a90c4e00c41d183f3081e0d5c9db805b00d3337c64c877b19d100c63138039055200549ea81f1009a1a8c9a292990142076448283b700d200ec0658723029a00c424c40cba76e485c17882f3043608644b4833d041a462a034c62700720aa400a93d503e201343519345253200ec05081d9120a01a401280f1012a02c6049813080d3086c01882cf0e46053202dc6a3009a028494c9345120a0edc1d194bf23160694872403186c200c410d848c80732414183824b03e201343519345002a4a6401d811b120a0c1c125803903e201343519345002a4a6401d80a103b204c406583a50506009410f821b016100ee00b814b040d00e600a92990d4601340509345120a07c412c8031039d00564828015010200ec161861701c600e400a80170d46013448281f100d2072c9cf80010c4e0c1c07f842300b604842cb405b82b2103c071824b0446207c071825306ae495c3b6805a83970aa4272813082b3086c1fa406981ea005201dc0150072038c351804d268a24140d28627060e02040c181f1120a0c1c0408017009a03fc0ec923307ce163426286a3076e139426c811925360204183803b0c36056433586a708d608842e38069060e092c1ab822d040a0f0c20781cb20921dd47da415986ae07c44b7910107d6016e76482a0807707c42e285bd0b820fd410f891b0b2100e600a80f501c6241418d80150102113c0984015809a038c351934503e2081c01c842312f2016c0718015053a00ea0a9c21108ad016e0f8804d01c61a8c9a282070072108c4bc84e5120a0c1c1d740398002013407186a3268a07c41038159098a241401c82a9053a1cb40a981e30b5a18e431e85bb0c760fac1bd8c37193230a4124920900b5078e02680e30d464d140f8820707ce345c0ec896902b200e4154815302620a7431a83b709de189c0f1840f06ae002412b82eb1225078e48283b703e20e5437787c91321054e04989048073013407186a3268a07c410383e702b20d5c0ec8153120a00e40f1825904c2091c0d0820e83c70d5c0f1825b040a092c09882e3066d078e183837682b307641f3863501c61a8c0269345120a07c418d81e30e6605641d1824b0f7a121401c83830e2605ac42387ce84230f341594039807213ec25d814883af0b3422b41a78f3e1c920c1c0f5026103ae075903c824f0a6c164411b81ea05da06bc97107d9033e37d827a804f009c69d80d919e600ac1ab80d71a86033c6b2829d1a3e03946b1807d0f061a0c1398d610232029468140e581b2009c69d80cf1aca0a7406b8d4300560d5c0728d670ef635846b58691010e112c20740cf81ae350c01580cf06ad035e06b812f1ac1035e0138d3b052e359401583570ee61df46b381a71ac5033e3ba877f1ace03946b1402b81b233cc0138d3b0ede033c14e8d6503ae009c69d80cf053a359406c8cf3098a13340158d610d4601340508094819f035c067844281af0c3406c82291a3e350c3b78cf31a624a4c6b5879f0f1a358c6b386830306001413940cf804e34ec18680d904521c346798d1f0066350c067888b228a46ac16d8d02819f036467980d7252e0d446b18d690d7a033a013c0d904ea114c013811b03e2092c34e81270d86084422b84b105ce0212108c37501ad049e13a8453049633cc01380e50236358c6a18f551a6235ac3c683570f06358424981191abe340c40b941e8237036410540279ace046c6b08027061a0d5c3b987771aca358c15482b0804f046c6b08d6704ea350c06c8cf30fb6029c11693fd113e451405f80270499046e6b3811b024a350c13a8cf30416092c053869d27fa227c8a280bf018a009c01a84c51abe032c0508d63012a099208dcd6704ea0c3408d812706ae340c1088cf30152227c8a280bf018a00cc01a84c51a3e357c15480cb1aca1dc46b142b188a609d46a181870ef60d5c3cf8d6a834f0b2c072c0e5034e347c06b81ad069e344a0d3c0e501ae0a6c69d8d6b034e20a41588d5c834f0d6c3ca81a71ad50d6e07280e31a8635841ad83570f02359434893b681cb350c67984351aca092c11480e5073e3582072c69701ae1adc3ca82e31a0602941708d5d0822120c22d80cb228a357c45480e505fa08b43794483898a000406286f3228a08b49204435892a10d43c587070d22350c06b8cf30d6e03148a288a90906000422386f3241208b46b582fd105210446ae44958f161a4426293b689071a443c593b688b7507c8d58d5f004e492a21ac1310e0e0bac6ae878b01ae0b8c07d8d3b056248221cfc78106b6)))) (q (q (ReplayFast.packedGroup 6 0x24c204407f8316528a009c013063901f602488d315bd018e1cd912b0791017e02f8063046501ee31380230e22103a035d0931f9e1e0c84740638f0640e202fc47b20810176011804b0e66137c34d80e3057218bc00a834904160b5c17082810c4e069402e86110c16048c4c5811b08fa040c252405d8c4e016c20781a501c6011c383805b002a082c34d82b906ae0b5c170864f13160b74098805d241218ac75b405d813e090c2778c9919c61e0c66f405b81c6113c18687110e66011e00a8228807b18bc071872d119d00e622b895b09620212013c41706760f74564402388a6004e02680150046004c013804303962402013c04d0026008c1168121002a09f4013866b00721b1c3628225007a016c023807d02fa0cb2023c0150046004c013827d0072089402d8227045a0134090804706ce128404e405b845a01ec65a4047809a004c2428121004608b4013866b002a09f401c8225007a1b1411386c70cde171c023820b019a057c09b813b04a20852023c2a30cda04dc07c403d802a15fc2bc866d00b500e6337822d009a048400a8c5f120224849c5814700721b240c4822b06bd00e633781210ff200e40ee832c807305ac01840378f760d5a013c04d0026008c1168121002a09f40138c5f1202248401b8039065a12840bf803d06fe051a01ec5c70776514c05080fb0a9d00e600a80130046009c480804d024209f40a4857d007a082c01c82f500ba0d7201cc0150026008c490890118be01342428121080e065445d80a1007100f600a8013004624844808c5f009a121409084f122360a8c05082ef00730d941dd865a806f048403d836d0fe630f4a514027809a004c2428023045a048400a827d03e6528c01385c10fe6564462693350261009e00a804d0046004c013803706ae048413e81f3294615f411681db058a21e401c815904c500e616c837906d212242e3807d01420eea01bc357045a18e42de8cb5057e0da403d4027809a048400a827d03e6528c0098485004608b43dd8733117602841b280370842009a01bc5c10fe631341bd4027809a004c2428733004e048445d80a106ca1eec00a827d03e6528c2be8023045a171c43c83bb00fa04b41b4836302b20aac01c83b8804f013409088bb01420d9400a827d03e6528c2be8013004608b42df85c30b8a21e41bd8379007a059c10586dd0e7d004e011822d009a048400a827d0c4e004c02393af117602842bc8037004e07cca51805f00c616fc3a08191265a0a0ca12818680c715e4116858f0c7a308c03d83630772093a02fc89b0f961f0c03d852a804f08b41d483c1002a09f460d880118ae0c2c0c38283004e05ac2e340279836171449d802702c201aa013c22d065a01fc013403780260134090804701424ebc01b4047804608b400a8047030a1062023c015004608b40268121008e0614378404786d600de00a862700461af41c5840f1001004e3138023045a013409080150026011c02181cb0452073c400879f006d00e622b864103aa125a018c7bb0061008e0ce803905de01340118485054630f400a827d02420a0c02f806312e20564474835512f2088a02fc19d00720bbc0268023090a0a8c0908c3d002a09f402f822311d2018e03180870f7602ae31383b880c701340ca848480bf067401c804d0046121417a805f0aea115c999873303c60d5a02fc015022209ba011c023035a005413e804d024200e461e8023033a0bbc15180cb00be0e541d1815906ae0fb4209405f8046038c02681212286005401c8be301960f040ce84d50f861f1c1d082148047005413e804d0242067401c82ef187a0bd42ba828300be03d40318023009625e44b981770846345c2bf813907820ea43ce88070b8e10cc1c98cac8047005413e804d0242067401c8c3d05ea15d402f80f500c603ec114871b044620cc31380f9015619ac01186e307d600440ce80390aea005419f822e8047189c21c8075021e0f8c1c58023031e1fac29d8356821f189c20c82a70046035e0c785370fd502ae0268121007230f40ce82f501ea03e40888627002a09f42ba805f00c6088c4198465065203ec11494a301ae043c0bc81f702de3b243cf80aa82df0f041ff83e3061205bc23886f082f3005415e416f874627448bf8a8a821f00440ec862708ca088c194845d02de1f3c2e3858b08560f0207cd345040d035e96e83a880c725c435c889b271a1fec21987cb0301017e0ce803901f20bd201cc19d00be0054026812104fa00e40e7804701c622ea01cc01500b607d4026812100863adc9a28423117612140a383670776038c39980390c72194c06b810f0b8e345c0bc4039890a010c090803901ae0fac087863d104a13ba02fc0d903a2010c316801506920134090827d0572082c01d8281004a115c02f80a10105017e15c801504520134090873300be24f406b806280bf0054114873306ae017c02680810326078e1f8800683270d5c1f38579009a04843798f11032601a20e8c0d9039f013400a822904160a8c16f8130833b0054026819d0397011c0218333041506760f9804d024200549a280d904160b6c0ce820700c204c20cec01504160b6c0268121069207cc0ce821b12f2108c058419d802a082c16d8229009a0d240f9813103b2189c030809d06d625e42f58733081e00e20cac44d007105664b883aa8243) (q (ReplayFast.packedGroup 6 0xd5a0d6c34b08ad068e3b78ec882f705ec1ab419d88ea0d5a0ccc46f06ad0656168835683271dbc0de4191851a0d5a043c76f010d062e3b78386816b02d41ab40718ede01c2084c10906ad061e3b7836e830b0e6c1d9416988ae05a41ab41838ede22aa0c0c42d06ad05fe32f835682fb0cc422b417985ee115a0bbc4570ede10da0bac2a508ad05be14c845682d70e6c2194075873601d20b3c2af06ad05863aa835682bf45dc22b41538ede31d20a4c76f2315051e2138456827f0e6c971413b93120d5a09bc5fb08ad04963b7917c82470e6c54f4121aa3e115a08dd52f06ad043eab5835682031dbca6440ff8736329a07cc76f242d03d60f2835681d7109422b40e3a882115a069c97508ad0336406845681971cac1ab40c58f560d5a05ec7a506ad02c63cc8356810b1e341ab407f8f160d5a03dc75f06ad01b63ad835680cf1b8c1ab405d8f720d5a02cc73106ad01463cf83568093066422b404787f2115a022c39b077d00be1308267045100266808e4109023912000c02f001201340ec816d025e04640958125008e113c1ab84470002112c2948051008a016414084570092017483f82d900cd017601381430ef203f2024c2290e360d5c036805d05b2012202ec05d064d01b603382d900c20c9a033c2290e360126137804880c335f47048e5f1e2e029411d845080bb1de40f7405980120494097805104521c6c022802f03b205b40958047089e0d5c2238001089614a416e826f0502012422b4051805e002402681d902da0494097812b008e113c000844b0a5201441258357050201641708027020101661258281004e00c2028c009025e0464223844f0e361cb489380510dce0024227844b025610541f5802f009a07640b6862f025e0464092804706ae111c0008529098a009c284832f07f204fc11680590ba2252418788f723a62a749938a3e80b3009c1fc8c1116fa1fbc02c8745180101668c9878505ce1b340e6897d03ce02f2028c009005e07640b6844b0a5224fc0138009089e112c1b7404980ba1b4c0248a46809f016c024c059151500c60ba81e8805f05b43178009025e04ac0928047089e000422584c504a600bc114804509b61cd4140803104de553c04a843280630a04092812f009a05b415c811902560d5c01882dd00921b4c20782368093115c1ec80750426056411281e08063115c1ec816d0572240417a80750836084c4c591b7024615f430d83f1034a026c181804f018a25a4433805125f900be1ec8009009a04bc08c803100ce0bb414e802f29da002402683d9025e046403382ed053a00bc02480310502400422b828305ea049412981d902da0ae40958047088e113c330876d085e0cb47aa806080cf0024097812500da092c34e806680db00240978047089e112c14e82dd081e1242033c009025e049412983d905720464227844708961b9c207898a80c3084c0f04031801204bc092825307b205b415c811903fe07f40188219043a086c0d18433083a25bc05d8969012a019c12540318012113c0fe81ff025e049412983d9009a076415c81190256011c223844b05ea0bb4138828305020a740178031081e0e4c63a87f9100d011e004844f0002114c023869700c2092408c806d07b2127c17a406d808e0184124816d01c6114c12980090896111c227852903b20464036802706dd01b649f828124120bc2034ca9915a90186023869708a60024026844f00021bcc24581190d7a0bc414e8b05005d01663ff8b1e808f05b407184530d96002422783570896111c00085290452011438d86910502115c023805908ce076408c82f507b2017602e8b1f2a3a29bc60082fb0bb2235202ec9491a6e23cc88b805b285e529c1e4405b948e0bec1f74059808e114c00480450502038c1148691089e0d5c225800100b20dbc2078ec90d7a09ac02d952903b20e4a02dc45702da0f3403183d529de100a02cc12b0011011e071845304521a44004844f093e0002018c04903e204e48798635004a01b4989402788ae018c10083cd0ffe547200ec29f01221022004c4530011004e18b8fe48013038c013831d0012004c024803f05ae04c2009c0e30c5e009c27b84b90c12183c18e81a525ae0074313800900b6004c39a870703b20ae40188047241224fc207898b05aa49ac175820b226a02c4acd9458808f0ae41d6809301060094126887f065e04e416e82e108ae011c02c80ff100d011e1b9832d07e209e40f0403181c618bc01384f709720c7496b800900b6004c39a8030808739848438e0d210a2474840403d82220bb41238061013900c609f83570c4e0ae4207803105c20bac105813101c2127c07540318c4e103c1ab81d902da193c4c580d302a60302013c01d01c6189c004805b00261cd41ab82b902da137c00a820b00621424170845705c60b74098827f0086040c0418081081e106416a80271ed201d484240278a6614f40138289161900c6071805d00250076071801324be017400e4013808e13e2004c0e300f6004c01883570012104c02e925e80631ccc3dc4009807a038c03d835708261cd40048015053a00c4a0c81828063038c009804903b20ae44bc824d0c6a345c018400981c6082c140862700f605b40a980088063038c31784f70c1e4b5c313807b06ae01a4009803103b20ae4270807f0cd61f3c76485b10b82) (ReplayFast.packedGroup 6 0x40928010817300047fb40b5800202e2058c1c3002102be3c38010815b004400081008157000407c801081434c8c008409f8b36004204ec01100024fb204dc7790021025e17d8010812b1d14008408f8efe0042044c775002102160009125002102060008b0a80ff00045f4407b80022fca03ac001148501b6297801080d314e400840678f06004202ec77d002101663bb801080a314ec00840458da60042021c53d002100fe1a28010807b00041fd403b8002298a01bc789002100c60008b6a80570004562402180022fea00dc01f14dd00660009388802f036415c401381ee25e2008c01108c2004c0b686270042036400b804d08da00ac11480190d2e03142c0825f042202ba00cc0010022004c0b681d90c4e008406c8017009a11b400c811906fe118412582850036084401882d902b205ec1cc815d0472063a00dc00100420364230824b002205b40ec8627002e01342368019023214a400d83d905b200c41e68037087e0adc2eb917f0fce215c1e7403189220ad407e809b016a03b49d6823502c5006e000801b079a00c40b583df248e285c1cc82388037000401b843f056e45fc1e783c70c4221dc1f483f7248e0f2a00cc0b104220b0200bc02101b2004423081310032005c00a82d700450066230801101b204c400c807f088100660118019003500ae10881088037008406c862703b205b41fe83990422036c0e488d1015e0144001401980220084011846101b204c407d80e70c4e07640b68211003204240d481b502520b1c00140198032006c03440218c4e076400980110092118406c849b0042092c02c817907720e4c7c28df9089200aa010c07b02d21fc409b401383b2004a00dc0010a6e14c45f44019aa3a0fbc1e4831f0819004e000862702da004c0af806d00221184011849b01b2060492b83b9003600841a987ed007600642d587e7158a28fc86786210e5e18b49898b4702aa05d42d785b1153a038c12f936c807700045fb8a73291e2b6a010c0e9015a1124061401b9b2e3e6c2248e22802701b4008802302da189c1088013044a1af41c9814503320724240802a8027189c0b6821101b201b4008802308c2006c0cc801701fa026c16081090286004c07693ad0289006e033839901ba065c08580e5046a06ba00bc0110232025c1e681dc80270044011819908c20bd41ec840501b204c429480bd004e02d404d82b5046a053a008c111023a04ac0088013002e0084021801b015640f46fc803b2065006e0008461002a008c9d7820b05c20b7400d892100e900ee72880a508c23ed418880350996410c9e4807f18d24b0c5c382f0804300840c48013073100de1e981bf0779008600b80590196004c230811d05720444010807f113600dc17982f50506089409d858101161cfc49d8335070100de0008017023a008403f8013034e101401d8001002e044423082f127aa0004009811102561184313903d007a063c3f580370a5a11a45408019162100f643e8fb4806f000406b4021802e004c008811d0256118401093c704160b8401b403b85b24f1c0c04021802e004c01093c708c20474008812b04160b7401bc0ab006d008600b805908c2047415c811105ea0bb41be808502c2126c19a813f007d005e009801108c2047415c8111025608a41258359004201b417082dd007600f424d8015050624ec17284ff070a170420580ff002e076404e404383120cb201ec01308c204740888011004201b401d824b05ba0b8424d81d303b605b40b5403b8002092c16e82e106b208a415c93af0d2e0f0c2c0849b05060244041802521ba06840b58445204e408c4688dea80430474230812b090a067402e4013823a04ac230803b002600bc24240138076004c04480810022118408e82b9022204ac0b686270772032c02c803704aa09a413082f506920114012889b0042065201dc03d04ba098401d80130126023c008812b002a041c1e68184807b000401d801301120204049801108c2047415c8111025608a4105808500fe0b841418059004a028486e816b008500ee03680890102118408e82b9043200ec114820b05c20a0c09d80250fe6199a01dc21900260224049808f023a1184130803b049600f40428405007f044409586270422027a01dc21901120204230811d05720a0c0ff802503420582009c11d00360004095811d0222024c01d84610112098412e82470936092c042869d0142004c7288f57275a410a01dc00108c2006c1308247090a4f54178401b88c2126c105401180f6118408e82b9022204ac037816d03b207740f2803f0022006c04a9531080e03d4302822305e61cfc01d813903820e643ee852a812b00642d2815714e500fe03d8461023a0ae4088812b023600fc04a8191050a121c114816703a609b204ac2d9048e060201fc07b08c20bcc17a8285043a0254332817e803701ec23082b900de0044087801700360e6404e8469007e54c420387f708e6088a087c07b08c20ae40de81e1007f00045628a3f159a1694310852d246100460088041007e088c087832d0609079631381e382da1fb20f0c4070e7d0776313816d056506fe00081bf087e50dc15b407580fe076c0b6807483b73d4c7278fa7275a40920eac2a30591074622c840a839f1dbc3d340278736009a0e6c76f091500ae015835683971dbca0a41bd891e))) (q (ReplayFast.packedGroup 6 0x18b430e89690c76088c232862703b2006c5358c07290e038c3d9803102fa23cc0378b75222e071c098401b804201a421d8623003606d2022c02103ba01a404b80451fa9015e10b85808077189c01d803f004201a4007869d00ae51ac01040578dea03841d6403b80060a7401d80fb00fa04c2021c5b50a3d00ee001869d0139000e01d81dd0042000c125841100ae0c8437a82e10909000e0218002807700ec6eb4057804241f484184d11c0d010e010812909a206d201ec0e3004100ee010947f1fad00c6069802501e6130414580d126c2186a015c0fb07b5008601e816d0c4e01ec01d802b00ae00841f2832311060f5c018894b103a1d0c04a807f01f611dc039804301020e3c183812080af1904a4385cf00ea18b402b94870359015e0a380308077076401d40558936011c0b780ec809704b4043820b045219ec00281f901de04f40f54033862a0592016c1a50362030a011c06b0136423200cc69901090046348809c801f005c1258229002a1c0c5fc800f01ce384484c86970112426c17180b3002239943858501014a028c3a4400f845200545fc87030496005c0078e1f011e022470d8e210d2e1adc00880f70789004635b871305c20312007c229002a2fe4381803509a2003c08c812b1cde1c2c3a4805310ce224c42e801121620634120807880231a5c00880e51edd004611a93f1071a040485c400f89a208a4007825f2091003e114801517f204ac38584d1049642c4248818d05ba31ec7b740079b1e0a747ca80a70526219c431889322a2003c9fe8f6b05d242aa002c49b00461a0c004823d000a04f404d82a300220064003819b025201340ef81fb110a44fc47082dd04050066151829d052e03d2003c0230d06002411e8005027a0a8c00880191c2e0134003401986a2008a003c0230d06002411e8005027a0a8c1a783431b5e37dc6f28e0f027207ec09188871c16229420882fc800b001c0958007009a0024011823d01360a8c08c8019000a00b42408c81110a44fc16e88fd1c7500b600382970546046414e80f50046037c1a88d0a800b0a8c004809b004608f4003804d0232006434182dd005a33b467f803304e600140cf402d8d063204016888b10be041c03c80551b3500663658d091cc639ac6d188030219001e0048023047a1a0c04d801100ae019c94b80331116217c003810700ba362a003c00901360a5c008800703aa39e2003c0090046026c14b80110d960064025805d000e0d3c75c40678546004402e8e1480af008c151829d052e004408881b301ea0d4473440238e1a0424004809b05460a7400880571e5236ec78e82dd1da6008c0338e328047044401140578256008e004809b05460a740118057009a0ec408c82dd0121028e029879a8123189c00085010122120467e8cef159e346a048ced11b722b3c71840578012026c14e801100ad008e004809b053a0044011805780ba3ca2011c00905460a7414b804d0232008c16e8d2d00ae33f46918cef1a36019e01a88c92355015e3658cf700ae3664715935b1c61015e9de885910b644fc43291ab0559008e04d8f1f1a5238d46df803504820a3a004c2a3053a0a5c00880091dce013477280231a3a12041e280b5023201347728d1d090206ac07a8eeb1b6a31446298e2d0e92219c89d91d51cea015c0d893a280af3bb409a80ab036e033441281bb1dc60e7476e4023852e002414e801102563b9a004c2a300120a5c0088dd7004604ac6784023852e002415180111bae01346ea8481047e293c02981191b39002614b86cb00ae0024051805d0045002602b8683053a0a5c365804d00ce002434186cb021a09cc48093db069e0d0c1a88d111a82353c09c811e80130a5c02b804d014a024400481191c81024614e82970d9608fc48082db1a01002605280050d960a5c02b804d012204640044091852e293c08c8d0080cf04b408281430372200c1394057852e0a7415180f50d060a7414b8057014a09cc116804501220e6415d4057852e004402b80c9022a04ca02bc011052e015c0958e4280af0a5c08a83511fb50046033801100ae0a5c386829d02123b940dc835106863f449bb8f9e80bb0a5c0ea405780ce004402e80571f9a005402cc0d90451015e00882910596016402e8529212e02dc001834f06a23b0442390b68023019c02e85290d9610e423c83ad0022015c06b82e31c8e247408e8dda80af1b2c21c852908f20eb414a801100b2017408982cb1cda247470e401188f21a040338059052e0a8c2938ddd05460a7414b8479087214a436581f505c60a0c16e810f0216043c07a80ad0d9610e42948479075a019c06e80110c7a020c04580bb12d2208c05c8645036224b408d8dc51b6a367402b819e823710e403384cb123a056c03a410f80ce377c48e8e4a82171dac06a81d10771042634d8084820f0cac1394011839e0042027c04f0021016e02d801082030734008405f80be0042035c06b0021000600880010395001e003801081ff11fc008407380e6004207ec001085103e618c801081ef068c00840f5802200040c940878022000404340ed8002062c0084071800201c400840e9830e004205bc0b70021039e1d3801081cb060c00840e39022004206ec00105a50196032801081b705dc00840d78f2e0042065d249002103160a98010818700440008148817b) (q (ReplayFast.packedGroup 5 0x2e00481d902da0084008801701d1001e00780d9041600240ec816d00420044005814d007e001c70c400b801e036407687070416002400e81d902da008400882f105e609241ec805b009e2a2c58f8b13093a008c4418025013e2ca2004c1d901b205b400780ad0e3600840088027023204ac004820b0d3a002c3658037124624ac88b91c3007a2b546008a6f005e00ac01c84011821002e06c800f004e013408c812b0012082c076870700e21a740188035185e36746ea8cf11b9a00b405484310052014c0f680cf1b4e227489d885d0016138c0a08076806b009c08c8035007e392a01ac0d9001e009c02681190256002407680a5006a218c8a880cf007e3dea01ac0a50e9202fc01a8d4880633de47228dd91a9a02347f0400981b21c3414e8009017a0064774804b06a23f8a013c021002200c2007c0d9007e003a00bc01f004e1272008c011002e3002010c3c50005003e007802080bf03fc010405d85fe077202cc39703b9015e1c881dc80a30e3c0ee404587120772021c37103b901062ce81dc80774664010402fa37e0772015c0b103b9009625a802080471884010401f8822077200ec09703b9006e1f081dc802f01b4010401380d20082008c0510041000e0088117004207740b680030c4e006c56a8051002211dc3a180e311f20c1c4938a8b015e2b6a008c02103ba000c313816d0036004c56a805101b208a41058087000a004434880931faa025c54540138042000c31380d502da006c56a862101b2005400e8a3f002201bc08883db02e60c92008c0d908a9000e22980d908aa114c00d816d01b2189c0098229002203e402080030c5a007a001c02100d2114c06c80130452005400b8003064a040c103401f803e0082009c011003605b422980d9004a00bc00980fd08aa008c07a802a804700840228069053a008c7ec8dd71f923ddc21e843b014e2a0c05f824710c607147a2402380420114034802308760444541825d00bd00be22980d9004a0272015c021002201a422980d90416001401940258d3a00aa008c0d9004a004422980d9004a00ec1258229005e049a009c0170086052c0a8914d01e6004a012c02500870c9407d8522804b114c0128043007618ec0d281b101f604c4061802e8077114c01280fb00ad0096348869700b1007e568801f15a9006e22980d900360094015c02100d208a4105870d000a021c05e867b008a3c94709813d01f6399a012c01b0572189c07d813107b6020c04584c1064a009409c803f01ea031a00dc01500760c94015862722fe006c0ee805d012e2c9202ec02100d200c601f8fdc803707f401081dd00760c9408182b9040e) (ReplayFast.packedGroup 4 0xc4e000c09780070092000c06c8005000218ec07d8055093a126c1dc824b041603b4056876501e20ce417885af0b821f7c43c8245068d001e0028003000205b400981e30012014407d805d153a01cc545802300c601040228add07b24a12001c16d0fda000c004816d000a004c011948500e623cc46c8007077203040058051001a2c4c60283070646010c0238b70801b00140b68023290a23cc46c800708be017c2d5400b800a2b3456e845f00bd001e0018023000a521447988d9001205b40398013000e0be424e805100ba2b345458a9d004a101c0654007800605b400480050026002c003803b0e860034028805d1539003620080da800f05b40048171000e2b3400d8b708017000c004816d000a004c3fb800b159a0144075400b80460014a4288ff118a00ec3a1805707a1002600481d914dd00260ec816d013100163138004800f0044600805914cd001622980210022003c0b681d90012001c386829d000a02f400c80850d36002c0a681110759002e24d801d03b203640b680330256012c00f804f04de0b64030907e800f0364007820b0d3a001c049808b12cd001e00780d901da1c1c105869d002a002400e81d902da00840088007075a0464178807105e60f6400583b900ca00b4050824506d2003402781d70625)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36967 : (runProg 6 (evenMask 217) (s36967,get4 s36967 0) p36967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3077 u28 28) u64 64),(R Z7704 u64 64),(R u1 Z3 1)⟩,⟨Z925,(R Z4870 u8 8),Z925,Z925⟩,⟨(R u87 Z1613 87),(R (R Z5845 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2314 109),Z7005,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z173,Z3465,(R Z7802 u64 64),Z173⟩,⟨(R u87 Z1070 87),Z5201,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z7200,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3765,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z5387 u124 124),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1996,Z6736,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7449 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4686 u62 62) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1409,(R (R Z5703 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2155,(R Z6862 u64 64),Z2155,Z2155⟩,⟨Z2856,(R Z7587 u64 64),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3238,(R (R Z7740 u28 28) u64 64),(R u65 Z31 65)⟩,⟨Z972,(R (R Z4891 u8 8) u124 124),Z972,Z972⟩,⟨(R u80 Z1657 80),Z5984,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 Z2331 45),(R Z7035 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z193,Z3525,Z7835,Z193⟩,⟨Z1130,Z5258,Z1130,Z1130⟩,⟨Z1881,Z6518,Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R Z7250 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3825,Z392,Z392⟩,⟨Z1246,(R Z5412 u124 124),Z1246,Z1246⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,⟨(R Z2757 u22 22),Z7472,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4768 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1471,Z5754,Z1471,Z1471⟩,⟨(R u43 Z2221 43),Z6892,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2878,Z7637,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3315 u124 124),(R Z7760 u28 28),(R u65 Z64 65)⟩,⟨Z1008,Z4943,Z1008,Z1008⟩,⟨Z1754,Z6198,Z1754,Z1754⟩,⟨Z2435,Z7111,Z2435,Z2435⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3616,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1146,Z5286,Z1146,Z1146⟩,⟨(R u109 Z1931 109),Z6582,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z7287,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,⟨Z1306,(R Z5484 u22 22),Z1306,Z1306⟩,⟨(R Z2074 u8 8),Z6818,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2786 u126 126),Z7503,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4792 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1514,Z5782,Z1514,Z1514⟩,⟨(R u107 Z2238 107),Z6944,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7659 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7779,(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5027 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z6345 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z7151 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3694,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1189 87),(R (R Z5324 u22 22) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1976,(R Z6686 u64 64),Z1976,Z1976⟩,⟨Z2660,Z7425,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4248 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1387,(R (R Z5670 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2093,(R Z6842 u28 28),Z2093,Z2093⟩,⟨(R u87 Z2823 87),Z7536,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4853 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1578,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1578,Z1578⟩,⟨(R u107 Z2272 107),(R Z6982 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7679,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3143 109),Z7718,(R u1 Z14 1)⟩,⟨(R Z933 u90 90),(R (R (R Z4874 u8 8) u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1617,(R (R Z5862 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2319 109),Z7011,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z179,Z3491,(R Z7814 u64 64),Z179⟩,⟨Z1077,(R Z5205 u124 124),Z1077,Z1077⟩,⟨Z1864,(R Z6448 u64 64),Z1864,Z1864⟩,⟨(R u49 Z2529 49),(R Z7214 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z380,Z3793,Z380,Z380⟩,⟨(R u87 Z1229 87),(R Z5394 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,Z6745,Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z7453,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z608 80),Z4706,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1444,Z5712,Z1444,Z1444⟩,⟨Z2178,Z6870,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7604 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3246,(R (R Z7747 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z4896 u8 8) u62 62) u126 126),Z982,Z982⟩,⟨Z1669,(R Z6028 u64 64),Z1669,Z1669⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7052 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3550,Z7840,(R u1 Z206 1)⟩,⟨Z1134,Z5268,Z1134,Z1134⟩,⟨Z1885,(R Z6534 u28 28),Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z7255 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3830,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u26 Z1255 26),(R (R Z5417 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,Z6790,Z2049,Z2049⟩,⟨Z2763,Z7476,Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4775 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1490,Z5763,Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R Z6907 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,(R Z7645 u28 28),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R (R Z7765 u28 28) u64 64),(R u65 Z69 65)⟩,⟨Z1019,(R Z4954 u22 22),Z1019,Z1019⟩,⟨Z1769,(R Z6230 u64 64),Z1769,Z1769⟩,⟨(R (R Z2459 u16 16) u64 64),Z7116,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3632,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1177 87),Z5293,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,Z6594,Z1955,Z1955⟩,⟨Z2626,Z7399,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z486 78),Z3884,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1315 26),(R (R Z5503 u22 22) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2079,Z6822,Z2079,Z2079⟩,⟨(R Z2810 u23 23),(R Z7511 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u80 Z752 80),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1518,(R (R Z5788 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z6950,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2930 113),Z7667,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,Z7784,(R u65 Z128 65)⟩,⟨Z1035,Z5042,Z1035,Z1035⟩,⟨(R u107 Z1828 107),Z6356,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),Z7161,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3719,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1193 87),Z5363,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1983,(R Z6708 u64 64),Z1983,Z1983⟩,⟨Z2667,Z7429,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4506 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1391,(R (R Z5678 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2098,(R Z6846 u28 28),Z2098,Z2098⟩,⟨(R u87 Z2832 87),Z7552,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4858 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,(R (R Z5821 u62 62) u126 126),Z1585,Z1585⟩,⟨(R Z2294 u124 124),(R Z6992 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u43 Z3009 43),(R Z7684 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3151 109),(R Z7732 u64 64),(R u65 Z21 65)⟩,⟨(R Z958 u23 23),(R Z4879 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1627,(R (R Z5868 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2323 109),(R Z7021 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z185,Z3500,(R Z7822 u64 64),Z185⟩,⟨Z1122,(R Z5217 u22 22),Z1122,Z1122⟩,⟨Z1870,Z6466,Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z7232,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3800,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u87 Z1233 87),(R Z5400 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2023,Z6752,Z2023,Z2023⟩,⟨(R u113 Z2719 113),Z7459,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4732 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5730 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,(R Z6877 u64 64),Z2201,Z2201⟩,⟨Z2870,Z7618,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3262,(R Z7752 u28 28),(R u1 Z40 1)⟩,⟨Z992,(R Z4900 u8 8),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6058,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7075,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R Z7845 u64 64),(R u65 Z226 65)⟩,⟨Z1138,(R Z5274 u124 124),Z1138,Z1138⟩,⟨Z1889,(R Z6546 u28 28),Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7263,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,⟨Z1292,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1292,Z1292⟩,⟨Z2054,(R Z6796 u28 28),Z2054,Z2054⟩,⟨Z2773,Z7483,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4780 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1498,Z5769,Z1498,Z1498⟩,⟨(R u107 Z2229 107),(R Z6916 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2886,(R Z7649 u28 28),Z2886,Z2886⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z7769,Z88⟩,⟨Z1023,Z4998,Z1023,Z1023⟩,⟨Z1774,Z6302,Z1774,Z1774⟩,⟨(R u80 Z2481 80),(R (R Z7136 u28 28) u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R u78 Z281 78),Z3641,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1181 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1962,(R Z6600 u64 64),Z1962,Z1962⟩,⟨Z2646,Z7404,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1325 26),Z5653,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2085,(R Z6828 u64 64),Z2085,Z2085⟩,⟨Z2815,(R Z7522 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4806 u8 8) u22 22),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1547,Z5792,Z1547,Z1547⟩,⟨(R u43 Z2247 43),(R Z6972 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z7671,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z150,Z3388,(R Z7790 u64 64),Z150⟩,⟨Z1040,(R (R Z5052 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1840,Z6402,Z1840,Z1840⟩,⟨(R u113 Z2515 113),(R Z7171 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3756,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),Z5372,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1988,Z6719,Z1988,Z1988⟩,⟨(R Z2676 u124 124),Z7435,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z565,(R Z4542 u124 124),Z565,Z565⟩,⟨Z1395,(R (R Z5691 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2102,Z6850,Z2102,Z2102⟩,⟨Z2841,(R Z7565 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4862 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5828,Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R Z6996 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R Z7690 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),(R Z7736 u28 28),(R u65 Z27 65)⟩,⟨(R u87 Z967 87),(R Z4884 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5903,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2327 109),(R Z7026 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z189,Z3517,(R Z7829 u64 64),Z189⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨Z1877,(R Z6492 u64 64),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z7242,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3816,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1239,Z5407,Z1239,Z1239⟩,⟨Z2032,(R Z6763 u64 64),Z2032,Z2032⟩,⟨Z2731,Z7466,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4746 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5745 u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2206,Z6886,Z2206,Z2206⟩,⟨Z2874,(R Z7629 u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3311 u124 124) u126 126),(R Z7756 u28 28),(R u1 Z44 1)⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨Z1731,Z6102,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7086,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R Z7850 u64 64),(R u65 Z239 65)⟩,⟨Z1142,Z5278,Z1142,Z1142⟩,⟨(R u109 Z1918 109),(R Z6562 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z7280,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),(R Z5477 u22 22),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R Z6805 u64 64),Z2061,Z2061⟩,⟨(R Z2782 u126 126),(R Z7488 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4787 u8 8),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1507,(R (R Z5777 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z6939,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2890,Z7654,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,(R Z7775 u64 64),(R u1 Z102 1)⟩,⟨Z1027,Z5014,Z1027,Z1027⟩,⟨Z1780,Z6314,Z1780,Z1780⟩,⟨(R u49 Z2495 49),Z7141,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3680,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1185 87),(R (R Z5308 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1970,Z6646,Z1970,Z1970⟩,⟨Z2650,Z7417,Z2650,Z2650⟩⟩,⟨⟨(R u43 Z521 43),Z4210,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1371,Z5663,Z1371,Z1371⟩,⟨Z2089,(R Z6838 u64 64),Z2089,Z2089⟩,⟨Z2819,Z7532,Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4845 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1572,Z5798,Z1572,Z1572⟩,⟨(R u43 Z2251 43),Z6977,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7675,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3437,(R Z7795 u64 64),(R Z164 u8 8)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5197,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1849,Z6418,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z7192 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1201,(R (R Z5380 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1992,Z6725,Z1992,Z1992⟩,⟨(R Z2680 u124 124),(R Z7443 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4570,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1403,Z5698,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6855 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7573,Z2847,Z2847⟩⟩,⟨⟨Z883,(R (R (R Z4866 u8 8) u62 62) u126 126),Z883,Z883⟩,⟨(R u87 Z1609 87),(R Z5836 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2310 45),(R (R Z7000 u28 28) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R (R Z7696 u28 28) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3078 u28 28) u64 64),Z7708,(R u1 Z4 1)⟩,⟨(R Z930 u90 90),(R Z4871 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1614,Z5846,Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z7006,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z174,Z3467,Z7804,Z174⟩,⟨(R u87 Z1071 87),Z5202,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,Z6438,Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z7201 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3767,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z5389,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2003,(R Z6738 u28 28),Z2003,Z2003⟩,⟨(R u49 Z2699 49),(R Z7450 u28 28),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4698 u124 124),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1410,Z5704,Z1410,Z1410⟩,⟨Z2175,Z6863,Z2175,Z2175⟩,⟨Z2859,(R Z7595 u28 28),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,(R Z7741 u28 28),(R u65 Z32 65)⟩,⟨(R u87 Z979 87),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1662,(R Z5992 u28 28),Z1662,Z1662⟩,⟨(R u45 Z2334 45),(R Z7036 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3545,(R Z7836 u64 64),Z194⟩,⟨Z1131,Z5263,Z1131,Z1131⟩,⟨Z1882,Z6526,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z7251 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3826,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1247,Z5414,Z1247,Z1247⟩,⟨Z2046,Z6786,Z2046,Z2046⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z7473 u64 64),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4772 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1477,Z5756,Z1477,Z1477⟩,⟨(R u43 Z2222 43),Z6898,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z7642 u64 64),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3316 u124 124) u126 126),(R (R Z7762 u28 28) u64 64),(R u65 Z65 65)⟩,⟨Z1016,Z4944,Z1016,Z1016⟩,⟨Z1755,Z6206,Z1755,Z1755⟩,⟨(R Z2456 u64 64),Z7112,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3618,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1147,Z5287,Z1147,Z1147⟩,⟨Z1939,Z6586,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z7289 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3881,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1312 26),(R Z5489 u22 22),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2075 u8 8),(R Z6819 u28 28),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,Z7504,Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),(R Z4793 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1515,(R (R Z5784 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2239 107),(R Z6945 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z7660,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7781 u64 64),(R u65 Z118 65)⟩,⟨Z1032,(R (R Z5034 u62 62) u126 126),Z1032,Z1032⟩,⟨(R u107 Z1818 107),(R Z6346 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z7155,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3696,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1190 87),(R (R (R Z5325 u22 22) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1979,(R Z6688 u64 64),Z1979,Z1979⟩,⟨Z2661,Z7426,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z548 107),Z4250,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨Z2094,(R Z6843 u28 28),Z2094,Z2094⟩,⟨(R u87 Z2828 87),(R Z7538 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4854 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1579,(R (R Z5816 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u107 Z2273 107),Z6986,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7680,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3145 109),Z7721,(R u1 Z18 1)⟩,⟨(R Z934 u90 90),(R Z4875 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1618 87),(R (R Z5864 u62 62) u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),Z7014,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z180,Z3495,(R Z7817 u64 64),Z180⟩,⟨(R u87 Z1082 87),(R (R Z5206 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,(R Z6454 u28 28),Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z7217 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3794,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u87 Z1230 87),(R (R Z5395 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,Z6746,Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z7456,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z610 80),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1447,(R (R Z5715 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2195,Z6871,Z2195,Z2195⟩,⟨Z2867,Z7608,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3258,(R Z7748 u28 28),(R u1 Z37 1)⟩,⟨Z986,(R Z4897 u8 8),Z986,Z986⟩,⟨(R u80 Z1670 80),Z6034,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 Z2360 109),Z7068,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3551,(R Z7841 u64 64),(R u1 Z207 1)⟩,⟨Z1135,Z5269,Z1135,Z1135⟩,⟨Z1886,(R Z6538 u28 28),Z1886,Z1886⟩,⟨(R u49 Z2577 49),(R (R Z7256 u28 28) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3831,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u26 Z1258 26),(R Z5445 u22 22),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R Z6792 u64 64),Z2050,Z2050⟩,⟨Z2764,Z7477,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z703 78),(R Z4776 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1493,Z5764,Z1493,Z1493⟩,⟨(R u107 Z2226 107),Z6910,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,(R Z7646 u28 28),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R Z7766 u28 28),(R u65 Z70 65)⟩,⟨Z1020,(R (R (R Z4964 u22 22) u62 62) u126 126),Z1020,Z1020⟩,⟨Z1770,(R Z6232 u64 64),Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7117 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u78 Z275 78),Z3633,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1178 87),Z5294,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1956,(R Z6597 u64 64),Z1956,Z1956⟩,⟨Z2628,(R Z7401 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z492 78),Z3885,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1316 26),(R (R (R Z5504 u22 22) u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2081,Z6823,Z2081,Z2081⟩,⟨(R Z2811 u23 23),(R Z7512 u28 28),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4798 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1519,Z5789,Z1519,Z1519⟩,⟨(R u43 Z2244 43),(R Z6958 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),Z7668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R Z7786 u64 64),(R u65 Z130 65)⟩,⟨Z1036,(R (R Z5045 u62 62) u126 126),Z1036,Z1036⟩,⟨(R u107 Z1830 107),Z6366,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),Z7164,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3721,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1194 87),Z5367,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1984,(R Z6710 u64 64),Z1984,Z1984⟩,⟨Z2670,Z7432,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4508 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1392,(R (R Z5685 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2099,(R (R Z6847 u28 28) u64 64),Z2099,Z2099⟩,⟨(R u87 Z2833 87),(R Z7556 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4859 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z5823,Z1588,Z1588⟩,⟨(R u45 Z2298 45),(R Z6993 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3011 43),(R Z7686 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3153 u126 126),(R Z7733 u28 28),(R u65 Z22 65)⟩,⟨(R Z959 u23 23),(R (R Z4880 u8 8) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R Z5869 u62 62) u124 124) u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2324 109),Z7022,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z186,Z3501,Z7824,Z186⟩,⟨Z1123,(R (R (R Z5220 u22 22) u62 62) u126 126),Z1123,Z1123⟩,⟨Z1873,Z6476,Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R Z7237 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z385,Z3810,Z385,Z385⟩,⟨(R u87 Z1234 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2025,(R Z6754 u28 28),Z2025,Z2025⟩,⟨(R u113 Z2720 113),(R Z7460 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4739 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5734,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,(R Z6880 u64 64),Z2202,Z2202⟩,⟨Z2871,Z7621,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,(R (R Z7753 u28 28) u64 64),(R u1 Z41 1)⟩,⟨Z993,(R (R (R (R Z4901 u8 8) u62 62) u124 124) u126 126),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6094,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7076,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R Z7847 u64 64),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5275 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1890,(R Z6550 u28 28),Z1890,Z1890⟩,⟨(R u49 Z2590 49),(R Z7264 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1293,(R Z5473 u22 22),Z1293,Z1293⟩,⟨Z2055,Z6797,Z2055,Z2055⟩,⟨Z2776,Z7484,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4781 u8 8) u124 124),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1499,Z5770,Z1499,Z1499⟩,⟨(R u107 Z2230 107),Z6932,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2887,(R Z7650 u28 28),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z7771,(R u1 Z89 1)⟩,⟨Z1024,(R (R Z5000 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1775,Z6304,Z1775,Z1775⟩,⟨Z2482,Z7138,Z2482,Z2482⟩⟩,⟨⟨(R u78 Z282 78),Z3652,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1182 87),(R Z5304 u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1964,(R Z6626 u64 64),Z1964,Z1964⟩,⟨Z2647,Z7405,Z2647,Z2647⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4044 u8 8) u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1326 26),Z5659,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2086,(R Z6829 u28 28),Z2086,Z2086⟩,⟨Z2816,(R Z7523 u28 28),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4809 u8 8) u22 22),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u78 Z1548 78),(R Z5793 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2248 43),Z6973,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,(R Z7672 u64 64),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z7791,Z161⟩,⟨Z1041,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1041,Z1041⟩,⟨Z1841,Z6406,Z1841,Z1841⟩,⟨(R u113 Z2517 113),(R Z7172 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3758,Z330,Z330⟩,⟨(R u87 Z1198 87),Z5373,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1989,(R Z6721 u28 28),Z1989,Z1989⟩,⟨Z2677,Z7436,Z2677,Z2677⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4546 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1397,Z5694,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6851,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,(R Z7566 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4863 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),(R (R Z5830 u62 62) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2306 45),(R Z6997 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R Z7691 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R Z7737 u28 28),(R u65 Z28 65)⟩,⟨(R u87 Z968 87),(R Z4885 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5972,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2328 109),(R Z7030 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z190,Z3519,(R Z7831 u64 64),Z190⟩,⟨Z1127,Z5254,Z1127,Z1127⟩,⟨Z1878,(R Z6494 u28 28),Z1878,Z1878⟩,⟨(R u113 Z2554 113),Z7246,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3817,Z389,Z389⟩,⟨Z1240,Z5408,Z1240,Z1240⟩,⟨Z2038,Z6779,Z2038,Z2038⟩,⟨Z2734,(R Z7467 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),(R Z4747 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R (R Z5748 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z6887,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,(R Z7632 u64 64),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3312 u124 124) u126 126),(R Z7757 u28 28),(R u1 Z45 1)⟩,⟨Z1001,Z4930,Z1001,Z1001⟩,⟨Z1742,Z6118,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7088,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z244,Z3599,(R Z7851 u64 64),Z244⟩,⟨Z1143,Z5280,Z1143,Z1143⟩,⟨(R u109 Z1924 109),(R (R Z6566 u28 28) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z7281,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1302 u90 90),(R (R Z5478 u22 22) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2063,(R Z6808 u28 28),Z2063,Z2063⟩,⟨Z2783,Z7490,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z716 78),(R Z4788 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1509,Z5779,Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z6940,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2891,Z7655,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,Z7776,(R u1 Z104 1)⟩,⟨Z1028,Z5016,Z1028,Z1028⟩,⟨Z1781,Z6326,Z1781,Z1781⟩,⟨(R u49 Z2497 49),Z7142,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3683,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1186 87),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1972,Z6666,Z1972,Z1972⟩,⟨Z2651,(R Z7422 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u43 Z522 43),Z4214,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1377,Z5666,Z1377,Z1377⟩,⟨Z2090,(R Z6839 u28 28),Z2090,Z2090⟩,⟨(R u87 Z2820 87),Z7533,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1573,(R (R Z5800 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u43 Z2252 43),Z6978,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7676,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3439,(R Z7796 u64 64),Z165⟩,⟨(R (R Z1065 u22 22) u23 23),Z5198,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1850,Z6422,Z1850,Z1850⟩,⟨Z2522,Z7193,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z336 87),Z3762,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1219,Z5381,Z1219,Z1219⟩,⟨Z1993,(R Z6730 u64 64),Z1993,Z1993⟩,⟨Z2681,(R Z7444 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4582 u62 62) u126 126),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1404,(R Z5699 u124 124),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6857,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7577 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z906 u22 22),(R Z4867 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1610,(R (R Z5837 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z7002,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u124 124),Z7697,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3117 45),Z7710,(R u1 Z8 1)⟩,⟨(R Z931 u90 90),(R Z4872 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1615 87),(R (R Z5852 u62 62) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2316 109),(R Z7008 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3488,(R Z7807 u64 64),Z176⟩,⟨(R u87 Z1072 87),Z5203,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,Z6442,Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R Z7205 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3769,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5391,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2006,Z6739,Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z7451 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z605,(R (R Z4702 u62 62) u126 126),Z605,Z605⟩,⟨Z1411,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1411,Z1411⟩,⟨Z2176,(R Z6868 u64 64),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R (R Z7596 u28 28) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3241,(R Z7743 u28 28),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),(R Z4894 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u80 Z1667 80),Z6006,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 Z2356 109),Z7041,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3546,Z7837,(R u1 Z195 1)⟩,⟨Z1132,(R (R Z5266 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1883,(R Z6530 u64 64),Z1883,Z1883⟩,⟨Z2574,(R Z7253 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R u80 Z394 80),Z3828,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1253,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1253,Z1253⟩,⟨Z2047,Z6787,Z2047,Z2047⟩,⟨(R (R Z2759 u22 22) u62 62),Z7474,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4773 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1480,Z5757,Z1480,Z1480⟩,⟨(R u43 Z2223 43),Z6902,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R Z7643 u28 28),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨Z1017,Z4946,Z1017,Z1017⟩,⟨Z1756,Z6214,Z1756,Z1756⟩,⟨(R Z2457 u16 16),Z7113,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3619,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1175 87),(R (R Z5290 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z6588,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7292 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3882,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1313 26),(R Z5490 u22 22),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2076,Z6820,Z2076,Z2076⟩,⟨Z2795,Z7506,Z2795,Z2795⟩⟩,⟨⟨(R Z748 u16 16),(R Z4794 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1516,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2240 107),Z6947,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),Z7662,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,Z7782,(R u65 Z126 65)⟩,⟨Z1033,Z5037,Z1033,Z1033⟩,⟨(R u107 Z1819 107),(R Z6348 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R Z7157 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z3708,Z296,Z296⟩,⟨(R u87 Z1191 87),Z5358,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1981,Z6694,Z1981,Z1981⟩,⟨Z2664,Z7427,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z551 107),(R Z4337 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1389,Z5674,Z1389,Z1389⟩,⟨Z2096,(R Z6844 u28 28),Z2096,Z2096⟩,⟨(R u87 Z2829 87),Z7541,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4856 u8 8) u124 124),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1582,Z5818,Z1582,Z1582⟩,⟨(R u107 Z2275 107),Z6990,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2999,(R Z7681 u64 64),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3147 109),(R Z7722 u64 64),(R u65 Z19 65)⟩,⟨Z936,(R Z4876 u8 8),Z936,Z936⟩,⟨Z1621,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1621,Z1621⟩,⟨(R u109 Z2321 109),(R Z7015 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z183,Z3496,Z7818,Z183⟩,⟨(R u87 Z1083 87),Z5207,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1867,(R Z6456 u28 28),Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R Z7226 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3795,Z382,Z382⟩,⟨(R u87 Z1231 87),Z5398,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2021,(R Z6747 u64 64),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z7457,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z611,(R (R (R Z4724 u62 62) u124 124) u126 126),Z611,Z611⟩,⟨Z1456,Z5716,Z1456,Z1456⟩,⟨Z2196,Z6872,Z2196,Z2196⟩,⟨Z2868,(R Z7611 u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,(R Z7749 u28 28),(R u1 Z38 1)⟩,⟨Z989,(R (R Z4898 u8 8) u124 124),Z989,Z989⟩,⟨(R u80 Z1671 80),Z6050,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7070,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3555,(R Z7842 u64 64),(R u65 Z221 65)⟩,⟨Z1136,Z5270,Z1136,Z1136⟩,⟨Z1887,(R Z6540 u28 28),Z1887,Z1887⟩,⟨(R u49 Z2578 49),Z7259,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z398,Z3854,Z398,Z398⟩,⟨(R u26 Z1261 26),(R Z5450 u22 22),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2051,Z6794,Z2051,Z2051⟩,⟨Z2770,(R Z7478 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4777 u8 8),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1494,(R Z5765 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2227 107),Z6911,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2884,(R Z7647 u28 28),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R (R Z7767 u28 28) u64 64),(R u65 Z71 65)⟩,⟨Z1021,Z4992,Z1021,Z1021⟩,⟨Z1771,Z6296,Z1771,Z1771⟩,⟨(R u80 Z2479 80),(R Z7127 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨(R u87 Z1179 87),(R (R Z5296 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1959,(R Z6598 u64 64),Z1959,Z1959⟩,⟨Z2634,Z7402,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z496 78),(R Z4010 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1317 26),(R (R (R (R Z5506 u22 22) u62 62) u124 124) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2082,Z6824,Z2082,Z2082⟩,⟨(R Z2812 u23 23),Z7517,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z776,(R (R Z4804 u8 8) u22 22),Z776,Z776⟩,⟨(R u26 Z1520 26),Z5790,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2245 43),Z6959,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2937 113),Z7669,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z139,Z3382,Z7787,Z139⟩,⟨Z1037,(R Z5048 u124 124),Z1037,Z1037⟩,⟨Z1833,Z6384,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z7167,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3722,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1195 87),(R Z5370 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1985,Z6713,Z1985,Z1985⟩,⟨Z2673,(R Z7433 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z558 107),Z4514,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1393,Z5687,Z1393,Z1393⟩,⟨Z2100,Z6848,Z2100,Z2100⟩,⟨Z2834,(R Z7560 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4860 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,(R Z5825 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z6994 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3015 43),(R Z7687 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R Z7734 u28 28),(R u65 Z24 65)⟩,⟨Z960,(R (R (R Z4881 u8 8) u62 62) u126 126),Z960,Z960⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5871 u62 62) u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z7024,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3505,(R Z7826 u64 64),Z187⟩,⟨Z1124,Z5247,Z1124,Z1124⟩,⟨Z1875,Z6486,Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z7238 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z386,Z3811,Z386,Z386⟩,⟨(R u87 Z1236 87),Z5402,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2026,Z6755,Z2026,Z2026⟩,⟨(R u113 Z2725 113),Z7462,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4743 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5741 u62 62) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,(R Z6882 u64 64),Z2203,Z2203⟩,⟨Z2872,(R Z7622 u64 64),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3298,(R Z7754 u28 28),(R u1 Z42 1)⟩,⟨Z995,(R (R (R Z4903 u8 8) u62 62) u126 126),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7079,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R Z7848 u64 64),(R u65 Z232 65)⟩,⟨Z1140,Z5276,Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R Z6552 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),(R Z7271 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R Z5474 u22 22),Z1296,Z1296⟩,⟨Z2057,Z6800,Z2057,Z2057⟩,⟨Z2779,(R Z7485 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1503,(R Z5771 u124 124),Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z6934,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,(R (R Z7651 u28 28) u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,Z7772,(R u1 Z91 1)⟩,⟨Z1025,Z5001,Z1025,Z1025⟩,⟨Z1778,(R Z6310 u28 28),Z1778,Z1778⟩,⟨(R u49 Z2490 49),Z7139,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3654,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1183 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1965,(R Z6628 u64 64),Z1965,Z1965⟩,⟨Z2648,Z7406,Z2648,Z2648⟩⟩,⟨⟨Z512,(R (R Z4114 u62 62) u126 126),Z512,Z512⟩,⟨(R u26 Z1327 26),(R (R Z5661 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2087,Z6833,Z2087,Z2087⟩,⟨(R u87 Z2817 87),(R Z7526 u28 28),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R (R Z4811 u8 8) u22 22) u62 62) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u78 Z1553 78),(R (R Z5794 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2249 43),Z6975,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u26 Z2956 26),Z7673,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3433,Z7792,(R Z162 u8 8)⟩,⟨Z1042,(R (R Z5056 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1843,(R Z6410 u28 28),Z1843,Z1843⟩,⟨(R u113 Z2518 113),Z7190,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3759,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1199 87),Z5376,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1990,Z6722,Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z7438,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4548 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1398,(R (R Z5696 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6852,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2844,(R Z7568 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4864 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z5831,Z1605,Z1605⟩,⟨(R u45 Z2308 45),(R Z6998 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),(R Z7693 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R Z7738 u28 28),(R u65 Z29 65)⟩,⟨(R u87 Z969 87),(R (R Z4886 u8 8) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1652,Z5976,Z1652,Z1652⟩,⟨Z2329,Z7031,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3521,Z7833,Z191⟩,⟨Z1128,(R (R Z5256 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R Z7247 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3818,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1243,(R Z5409 u124 124),Z1243,Z1243⟩,⟨Z2041,Z6781,Z2041,Z2041⟩,⟨(R Z2755 u62 62),Z7468,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4748 u8 8) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1467,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2213 43),Z6889,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R Z7633 u28 28),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3313 u124 124) u126 126),(R (R Z7758 u28 28) u64 64),(R u65 Z62 65)⟩,⟨Z1002,Z4932,Z1002,Z1002⟩,⟨Z1744,Z6182,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7108 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z247,Z3613,(R Z7852 u64 64),Z247⟩,⟨Z1144,Z5281,Z1144,Z1144⟩,⟨(R u109 Z1925 109),(R (R Z6568 u28 28) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z7282 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R Z1304 u90 90),(R Z5481 u22 22),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,Z6812,Z2066,Z2066⟩,⟨(R Z2784 u126 126),(R Z7500 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4790 u8 8),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1510,(R Z5780 u124 124),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z6941,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2892,Z7656,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,Z7777,(R u65 Z115 65)⟩,⟨Z1029,(R Z5018 u124 124),Z1029,Z1029⟩,⟨Z1782,Z6328,Z1782,Z1782⟩,⟨(R u49 Z2500 49),(R Z7144 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z289,Z3684,Z289,Z289⟩,⟨(R u87 Z1187 87),(R (R Z5312 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1973,(R Z6669 u64 64),Z1973,Z1973⟩,⟨Z2653,Z7423,Z2653,Z2653⟩⟩,⟨⟨(R u43 Z531 43),Z4236,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1383 u28 28),Z5667,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2091,(R Z6840 u28 28),Z2091,Z2091⟩,⟨Z2821,Z7534,Z2821,Z2821⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4850 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1575,Z5807,Z1575,Z1575⟩,⟨(R u107 Z2269 107),Z6979,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7677 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3460,Z7797,(R Z166 u8 8)⟩,⟨(R Z1067 u22 22),Z5199,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1851,Z6426,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z7195,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3763,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5384,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1994,Z6733,Z1994,Z1994⟩,⟨(R u49 Z2682 49),(R Z7447 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4584 u62 62) u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1407,(R (R Z5700 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6858,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7578 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z921,(R Z4868 u8 8),Z921,Z921⟩,⟨Z1611,Z5843,Z1611,Z1611⟩,⟨(R u45 Z2312 45),Z7003,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7701,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3121 45),(R Z7711 u64 64),(R u1 Z11 1)⟩,⟨Z932,(R (R Z4873 u8 8) u124 124),Z932,Z932⟩,⟨(R u87 Z1616 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2317 109),Z7010,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3489,(R Z7811 u64 64),Z177⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨Z1862,(R Z6446 u64 64),Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z7210,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z348,Z3774,Z348,Z348⟩,⟨(R u87 Z1228 87),Z5393,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2017,Z6742,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z607,(R (R Z4704 u62 62) u126 126),Z607,Z607⟩,⟨Z1412,(R (R Z5707 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2177,Z6869,Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7601,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3244,(R Z7744 u28 28),Z35⟩,⟨(R u87 Z981 87),(R (R Z4895 u8 8) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u80 Z1668 80),Z6008,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2357 109),(R Z7043 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,(R Z7839 u64 64),(R u1 Z200 1)⟩,⟨Z1133,Z5267,Z1133,Z1133⟩,⟨Z1884,(R Z6532 u64 64),Z1884,Z1884⟩,⟨Z2575,(R Z7254 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨Z1254,(R Z5416 u124 124),Z1254,Z1254⟩,⟨Z2048,Z6788,Z2048,Z2048⟩,⟨(R (R Z2760 u22 22) u62 62),Z7475,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4774 u8 8),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1489,(R (R Z5759 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z6905,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2881,(R Z7644 u28 28),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R Z7764 u28 28),(R u65 Z68 65)⟩,⟨Z1018,(R (R Z4950 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1768,Z6218,Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),Z7114,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3620,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1176 87),Z5291,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,Z6590,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7398,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3883,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1314 26),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2078,Z6821,Z2078,Z2078⟩,⟨(R Z2809 u23 23),Z7507,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4795 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1517,(R Z5787 u124 124),Z1517,Z1517⟩,⟨(R u107 Z2241 107),(R Z6949 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z7666 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z7783,(R u65 Z127 65)⟩,⟨Z1034,(R (R Z5040 u62 62) u126 126),Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z6350,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),Z7158,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R u87 Z1192 87),(R Z5360 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1982,(R Z6698 u64 64),Z1982,Z1982⟩,⟨Z2666,Z7428,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z554 107),(R Z4338 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1390,Z5676,Z1390,Z1390⟩,⟨Z2097,(R Z6845 u28 28),Z2097,Z2097⟩,⟨(R u87 Z2831 87),(R Z7551 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 Z828 80),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1584,Z5819,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R Z6991 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),Z7682,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3150 109),(R Z7729 u64 64),(R u65 Z20 65)⟩,⟨(R Z957 u23 23),(R Z4878 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1625,(R Z5867 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2322 109),Z7020,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3498,Z7820,Z184⟩,⟨Z1093,(R Z5213 u22 22),Z1093,Z1093⟩,⟨Z1869,Z6458,Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z7228 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨(R u87 Z1232 87),Z5399,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2022,Z6750,Z2022,Z2022⟩,⟨(R u113 Z2718 113),Z7458,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4730 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1460 u90 90),(R (R Z5723 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2197,(R Z6873 u64 64),Z2197,Z2197⟩,⟨Z2869,(R Z7617 u64 64),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3261,(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨Z990,(R (R (R Z4899 u8 8) u62 62) u126 126),Z990,Z990⟩,⟨Z1673,Z6056,Z1673,Z1673⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7073,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3557,Z7843,(R u65 Z225 65)⟩,⟨Z1137,Z5272,Z1137,Z1137⟩,⟨Z1888,(R Z6542 u28 28),Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7261,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3858,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1280,(R (R Z5451 u22 22) u124 124),Z1280,Z1280⟩,⟨Z2052,Z6795,Z2052,Z2052⟩,⟨Z2772,(R Z7482 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4779 u8 8),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1497,(R (R Z5766 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2228 107),Z6915,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,(R Z7648 u28 28),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z87,Z3322,(R (R Z7768 u28 28) u64 64),Z87⟩,⟨Z1022,Z4996,Z1022,Z1022⟩,⟨Z1772,Z6298,Z1772,Z1772⟩,⟨(R u80 Z2480 80),(R Z7129 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z277,Z3639,Z277,Z277⟩,⟨(R u87 Z1180 87),Z5298,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1960,(R Z6599 u64 64),Z1960,Z1960⟩,⟨Z2645,Z7403,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1324 26),(R (R (R Z5508 u22 22) u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2083,Z6827,Z2083,Z2083⟩,⟨(R Z2813 u23 23),(R Z7521 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4805 u8 8) u22 22),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),Z5791,(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,⟨(R u43 Z2246 43),(R Z6970 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,Z7670,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7788,Z141⟩,⟨Z1038,(R (R Z5049 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1837,(R Z6400 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R Z7169 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3733,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1196 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1986,Z6716,Z1986,Z1986⟩,⟨(R Z2675 u124 124),(R Z7434 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨Z1394,Z5689,Z1394,Z1394⟩,⟨Z2101,Z6849,Z2101,Z2101⟩,⟨Z2840,(R Z7563 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4861 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1599,(R (R Z5826 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u45 Z2300 45),(R Z6995 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7688 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3229,(R Z7735 u28 28),(R u65 Z25 65)⟩,⟨(R Z962 u23 23),(R Z4882 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5872 u62 62) u124 124) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2326 109),Z7025,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z188,Z3506,Z7827,Z188⟩,⟨Z1125,Z5248,Z1125,Z1125⟩,⟨Z1876,(R Z6490 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z7239,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3813,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u87 Z1237 87),Z5404,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2029,Z6758,Z2029,Z2029⟩,⟨(R u113 Z2726 113),Z7463,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4745 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u124 124),(R Z5744 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2204,(R Z6883 u64 64),Z2204,Z2204⟩,⟨Z2873,(R Z7626 u64 64),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3299,(R Z7755 u28 28),(R u1 Z43 1)⟩,⟨Z996,Z4927,Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7081 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7849,(R u65 Z233 65)⟩,⟨Z1141,Z5277,Z1141,Z1141⟩,⟨(R u45 Z1899 45),(R Z6554 u28 28),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z7278,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,(R Z5476 u22 22),Z1299,Z1299⟩,⟨Z2060,Z6801,Z2060,Z2060⟩,⟨(R Z2781 u126 126),Z7486,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4783 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1506,(R (R Z5772 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u107 Z2233 107),(R Z6936 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,Z7653,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,Z7774,(R u1 Z100 1)⟩,⟨Z1026,(R (R Z5010 u62 62) u126 126),Z1026,Z1026⟩,⟨Z1779,(R Z6312 u28 28),Z1779,Z1779⟩,⟨(R u49 Z2491 49),Z7140,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨(R u87 Z1184 87),Z5306,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1967,Z6638,Z1967,Z1967⟩,⟨Z2649,(R Z7410 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4116 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5662,Z1360,Z1360⟩,⟨Z2088,Z6834,Z2088,Z2088⟩,⟨Z2818,(R (R Z7530 u28 28) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z810 80),(R Z4844 u8 8),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5797,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2250 43),Z6976,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2962 26),Z7674,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3434,(R Z7793 u64 64),(R Z163 u8 8)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5196,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1847,Z6414,Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z7191,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z333,Z3760,Z333,Z333⟩,⟨(R u87 Z1200 87),Z5378,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1991,Z6724,Z1991,Z1991⟩,⟨(R Z2679 u124 124),Z7442,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4550,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1401,Z5697,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6853,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,Z7572,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4865 u8 8) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1607 87),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2309 45),(R Z6999 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),(R Z7695 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3236 u64 64),(R Z7739 u28 28),(R u65 Z30 65)⟩,⟨Z970,(R (R (R Z4887 u8 8) u62 62) u126 126),Z970,Z970⟩,⟨Z1656,Z5978,Z1656,Z1656⟩,⟨(R u45 Z2330 45),(R Z7033 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z192,Z3524,Z7834,Z192⟩,⟨Z1129,Z5257,Z1129,Z1129⟩,⟨Z1880,Z6510,Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R Z7248 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z3821,Z391,Z391⟩,⟨Z1245,(R (R Z5410 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2043,(R Z6783 u28 28),Z2043,Z2043⟩,⟨(R (R Z2756 u22 22) u62 62),Z7471,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,(R (R Z5752 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R Z6891 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,Z7636,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3314 u126 126),(R Z7759 u28 28),(R u65 Z63 65)⟩,⟨Z1005,(R (R Z4935 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1753,Z6186,Z1753,Z1753⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7109,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3614,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1145,(R (R Z5283 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u109 Z1930 109),Z6574,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z7286 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R Z1305 u90 90),(R Z5483 u22 22),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2072 u8 8),(R Z6817 u64 64),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2785 u126 126),(R Z7502 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z724,(R Z4791 u8 8),Z724,Z724⟩,⟨Z1513,(R (R Z5781 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2237 107),Z6943,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2893,Z7657,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7778,(R u65 Z116 65)⟩,⟨Z1030,(R (R Z5019 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u43 Z1789 43),Z6332,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),Z7147,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3690,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1188 87),(R Z5319 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1975,(R Z6672 u64 64),Z1975,Z1975⟩,⟨Z2654,(R Z7424 u28 28),Z2654,Z2654⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4246 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1384 u28 28),Z5668,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2092,(R Z6841 u28 28),Z2092,Z2092⟩,⟨(R u87 Z2822 87),Z7535,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4851 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1576,(R (R Z5809 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R Z6981 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7678,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3464,Z7798,(R Z167 u8 8)⟩,⟨(R Z1068 u23 23),Z5200,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1852,Z6430,Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z7196,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3764,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5386,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1995,Z6734,Z1995,Z1995⟩,⟨(R u49 Z2688 49),(R Z7448 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z599,Z4586,Z599,Z599⟩,⟨Z1408,(R Z5702 u124 124),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6860,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z7584,Z2853,Z2853⟩⟩,⟨⟨Z922,(R Z4869 u8 8),Z922,Z922⟩,⟨(R u87 Z1612 87),(R Z5844 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2313 109),Z7004,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7703,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36967 ok36967)
