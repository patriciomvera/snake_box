import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s30226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 8707800059272789360708) (lf 57349)) (node (lf 57727649128457) (lf 8264961083723387158552) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 14966636582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 127554355527716) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111943) (lf 1080971123154092056) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040386703) (lf 7600923336363444011038) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 140753327775852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347121) (lf 129756331606096) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 936845489248239752) (lf 1008916280780783688) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 8855274924974350483510) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 9003056017858387312648) (lf 8120967257) (lf 8120967257)) (node (lf 141304358887615) (lf 7231916401692590342182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10335977612) (lf 100065222426678) (lf 10335977612) (lf 10335977612)) (node (lf 69823350956063) (lf 1080969471202000960) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 8781478918390379118604) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 1062946276330930224) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3375485) (lf 9003074085033454960744) (lf 1089541)) (node (lf 128104984289417) (lf 864774699392434200) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 2097375) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906717924) (lf 104465013653546) (lf 15906717924) (lf 15906717924))) (node (node (lf 1006739467) (lf 878304193193394216) (lf 1006739467) (lf 1006739467)) (node (lf 12953460881) (lf 8855446048566051340318) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353743) (lf 127552476479496) (lf 132506252353743) (lf 132506252353743)) (node (lf 958579) (lf 8560036937906308562980) (lf 958579) (lf 958579))) (node (node (lf 1253525) (lf 1008919579315667022) (lf 1253525) (lf 1253525)) (node (lf 66524279136297) (lf 927841584031563830) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 101164465455116) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 8707908129171172032550) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552427150) (lf 927847086018904128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911309471) (lf 109959216463944) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 1153049057351761932) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 8781713125362212110384) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 92369916657704) (lf 11074183301) (lf 11074183301)) (node (lf 2885984269) (lf 1008889887468552216) (lf 2885984269) (lf 2885984269)) (node (lf 7181295691) (lf 122606955495466) (lf 7181295691) (lf 7181295691)) (node (lf 16175194319) (lf 130853695766576) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 837761897721184296) (lf 12550824083) (lf 12550824083)) (node (lf 186922882859028) (lf 8707610875103090622472) (lf 186922882859028) (lf 186922882859028)) (node (lf 13872496543863466164280) (lf 8781442902787499622436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282224791) (lf 864774701003046936) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 7600923351756606799930) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 8781388846397831544844) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 1153022671085568042) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1008919575893114958) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1080987063388209228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 1153018271159943182) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 140749836877880) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208417415) (lf 131952335257712) (lf 11208417415) (lf 11208417415)) (node (lf 12819243179) (lf 7379517371482252951582) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 127557509644348) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 13153894460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480967) (lf 900825489529700416) (lf 10671480967) (lf 10671480967)) (node (lf 134152768077988) (lf 1008898681950797864) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728711) (lf 1153018270757289992) (lf 1728711) (lf 1728711)) (node (lf 1144052310303654074) (lf 8707718976887310499876) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 972878684850651272) (lf 1080950781652107294) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855786745484361882) (lf 8855364999165921312826) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 1153014972490792972) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 8707908131370195288106) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1044957718224109576) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 792714902304587796) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375457) (lf 1098986069003108412) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 9003074065242245660740) (lf 1138821)) (node (lf 128104447402149) (lf 7084387477402337886232) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 14966718512) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 17181212708) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001325701) (lf 878301993499017246) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731369614) (lf 9371810767442782191646) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 6272523563778688778248) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 130857453863016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 109959216431171) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322675) (lf 864791189114060854) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 1153055654153191432) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 1153018272770555942) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120956615032972) (lf 100065222787126) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216672799) (lf 8855365002464456196160) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 882782497342455820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 8707718983484380266544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 1153055660864077932) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 8265042148516679974936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 1004399484933111844) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574799) (lf 129753781469226) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476770955) (lf 1008913530189774888) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607913) (lf 6863008542915004121128) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085524113) (lf 6125057697579801018376) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147507) (lf 6789167521225479897124) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080579607) (lf 1144027568137027662) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023577) (lf 1144014369366573110) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 127552744914956) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 792726996932493354) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 1144019868133081152) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 927851482454802504) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 1153055654421626892) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 1153055656837546032) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006706695) (lf 102265521307706) (lf 1006706695) (lf 1006706695)) (node (lf 7315218445) (lf 1143997876692516888) (lf 7315218445) (lf 7315218445)) (node (lf 44535388921925) (lf 116010288382000) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 104465550524466) (lf 17114718415) (lf 17114718415))) (node (node (lf 87420906365067) (lf 1144014369366392867) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 765686707470549000) (lf 729159) (lf 729159)) (node (lf 13872496542763149099064) (lf 7674674287159932289060) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31337759285257) (lf 1008889889079164952) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399027) (lf 9371810782835944980538) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843297) (lf 6789149493632830849036) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 1044928579018129450) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120682653817520134) (lf 1080987065535823968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452080) (lf 139646433427532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 66528037642281) (lf 1062927584633257998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 8560226100085774745656) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 13087408248) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879637135) (lf 8855256897381701435422) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 17180647484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363565) (lf 15972810812) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7600770206283894702214) (lf 927848738507571264) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134152767963284) (lf 8265069178910537269288) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023647) (lf 1153022668803866632) (lf 2023647) (lf 2023647)) (node (lf 208915397443644) (lf 8560226089090658467876) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 3959676955) (lf 837761899331797032) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 9371954898024021098554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 7231916387398939181068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 1153051258388316202) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128487) (lf 7379454317788934766616) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167980613) (lf 14966423564) (lf 5167980613) (lf 5167980613)) (node (lf 1080992019110461640) (lf 1062930883168141332) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490145) (lf 1071971067906097212) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 8781695128555888640080) (lf 1138823)) (node (lf 101716705222821) (lf 8855274908481676066840) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 14966833214) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 11140562982) (lf 7584194637) (lf 7584194637))) (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477609) (lf 8855337962174994251806) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 8707493781512778776584) (lf 53331750395977) (lf 53331750395977)) (node (lf 8892402629997261095088) (lf 17181802604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 123156241842252) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 864791192066850870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 8707502790911056789516) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358772929) (lf 8707691956389057855526) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777399830) (lf 102264245682234) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117051) (lf 1008911877701107776) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258181) (lf 1071933684510588940) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1153029268558086192) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 927825091357147160) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1071979317867429924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584177088541540430) (lf 97868346441776) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7600878305864728363048) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 738665109706276872) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 8707628904894762926116) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 1144037461594194016) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 6272631652368769122316) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 8560081977201117233194) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1080973871396290632) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 129751902421006) (lf 7449944167) (lf 7449944167)) (node (lf 3440973) (lf 1153055656971763762) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4765048839) (lf 107215269789760) (lf 4765048839) (lf 4765048839)) (node (lf 4094042125) (lf 7379454321087469649950) (lf 4094042125) (lf 4094042125)) (node (lf 44535388872717) (lf 140752455073840) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 104465953177656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 900827140340645946) (lf 9731956871) (lf 9731956871)) (node (lf 12013838485) (lf 9371810772940340330536) (lf 12013838485) (lf 12013838485)) (node (lf 974919) (lf 1153014972222357512) (lf 974919) (lf 974919)) (node (lf 1007723) (lf 855774093315112996) (lf 1007723) (lf 1007723))) (node (node (lf 10330573028832560988168) (lf 756691608480841758) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064487963) (lf 8855337977568157040698) (lf 33539064487963) (lf 33539064487963)) (node (lf 193520556818512) (lf 6567806579146423091212) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522841) (lf 140748897353770) (lf 3522841) (lf 3522841))) (node (node (lf 100616656707719) (lf 1144046256412147824) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197695665) (lf 1144027563506466894) (lf 141300197695665) (lf 141300197695665)) (node (lf 108807751488355205487820840) (lf 90169885884436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424599) (lf 1153051259327840312) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 878304192119652376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468623) (lf 7379535385880762466334) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967755) (lf 1062965523690389572) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074417) (lf 127556100358206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316510998665) (lf 1080971125838446656) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638441930791) (lf 9371954888128416448552) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1062924286098374664) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1532059) (lf 927833891879370792) (lf 1532059) (lf 1532059)) (node (lf 499771) (lf 900825483691229248) (lf 499771) (lf 499771)) (node (lf 1876163) (lf 9002803818478277361676) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 828759092486406192) (lf 3326251) (lf 3326251))) (node (node (lf 31339370061861) (lf 8855193843688383250456) (lf 31339370061861) (lf 31339370061861)) (node (lf 125357748953282) (lf 116007872462860) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080992018976014504) (lf 91270471270436) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3195235) (lf 1099005860212703292) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1153051260938453072) (lf 1335435)) (node (lf 128105521160357) (lf 864774696439644184) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 15839420524) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957302051044) (lf 96768432144426) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369155863667154984) (lf 86869472280606) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12396716465226540220488) (lf 93467615510536) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577896691) (lf 6494001601647080685604) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 10939727948) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 8265042165009354391606) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558312547588325402) (lf 90169349013516) (lf 1558312547588325402) (lf 1558312547588325402)) (node (lf 141304291655872) (lf 140748628918310) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 105014032031887) (lf 102264246042682) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 1144019866925072448) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1153035865627951152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 4094042155) (lf 1143997876692156440) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443769480) (lf 1062965521677123622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192058063) (lf 107763951239216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482449645572) (lf 100060658843683) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289920815357025861650) (lf 7084387486198430908456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990867) (lf 1153011673687425032) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 7010555471708161441828) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 711652313672171544) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 9372026953419035902006) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 7010501415318493364236) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1153018273038991402) (lf 3326217) (lf 3326217))) (node (node (lf 11342749829) (lf 123154966773836) (lf 11342749829) (lf 11342749829)) (node (lf 35738356260913) (lf 1008919572671742028) (lf 35738356260913) (lf 35738356260913)) (node (lf 6912794663) (lf 8707601871202370748430) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 1044936275599523896) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 113262785069134) (lf 13355786375) (lf 13355786375)) (node (lf 7315365925) (lf 756691606870229022) (lf 7315365925) (lf 7315365925)) (node (lf 12248998395249496195084) (lf 1062965522885083192) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856716849) (lf 129754720993336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892722831) (lf 1008913531397734458) (lf 13892722831) (lf 13892722831)) (node (lf 16443187365) (lf 8855337967672552390696) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 7674638242969750470664) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 1062939679261163556) (lf 17114816747) (lf 17114816747))) (node (node (lf 972861642219094152) (lf 900806796556959774) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 1008908577555447866) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764496) (lf 8560054939110678544396) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490079) (lf 1153029268155433002) (lf 3490079) (lf 3490079))) (node (node (lf 8486322021408760414342) (lf 7379409281792660979736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922736) (lf 14966390792) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751488355205353373736) (lf 129752305074196) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391835) (lf 936856480001851452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92918464454791) (lf 107212584878104) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819193999) (lf 837756400163045406) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 1099005866588143720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347177) (lf 114362363281476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936828446616682632) (lf 109962102145096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7084387493895012302902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729161) (lf 9002893888271801679880) (lf 729161) (lf 729161)) (node (lf 141304358985967) (lf 1153052357497307172) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12550627475) (lf 1144006673993547816) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 900825486644019264) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 7231952416195958210572) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 855780690384879664) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999397) (lf 7084369463003828371480) (lf 57728185999397) (lf 57728185999397)) (node (lf 125357547602052) (lf 1062965520066510862) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960491) (lf 11006345252) (lf 7449960491) (lf 7449960491)) (node (lf 3309929) (lf 140753326932028) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 9002947964452679057476) (lf 90117)) (node (lf 57728185999369) (lf 8855256894083166552088) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 14161362986) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 129753378816036) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122371432581) (lf 107212585238552) (lf 84122371432581) (lf 84122371432581)) (node (lf 855780697633505422) (lf 8265006123018195828766) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 140753462091886) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 130855843250256) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1080973874818842696) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 837769594302578742) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 8781713103371979554824) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 7674638259462424887334) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120956615032972) (lf 927841588460765238) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576148511) (lf 105561169952832) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 9002839847275296391180) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1071953475719888944) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3391869) (lf 1153051262549065832) (lf 872488965)) (node (lf 128105521160329) (lf 9371810764144247308312) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 1004393987374891044) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16108069092) (lf 107763548586026) (lf 16108069092) (lf 16108069092))) (node (node (lf 2885804043) (lf 878307491728326696) (lf 2885804043) (lf 2885804043)) (node (lf 16174817457) (lf 9371954882630858309662) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573265) (lf 129751499767816) (lf 123709085573265) (lf 123709085573265)) (node (lf 991349) (lf 8707610890496253411364) (lf 991349) (lf 991349))) (node (node (lf 10268876933) (lf 1080977171206242382) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 1008906378532192310) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 9395732492) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 1153051258119880742) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 1008911879311720512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 1144024264971223112) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443613413) (lf 8781713105571002810380) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 9003074054247129382960) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 100066498052150) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 9371954879332323426328) (lf 7315218469) (lf 7315218469)) (node (lf 15772278987) (lf 1004417077522071594) (lf 15772278987) (lf 15772278987)) (node (lf 17114718443) (lf 134152230699056) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789794827) (lf 1080963977066709046) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308986035) (lf 9371783751342576058408) (lf 16308986035) (lf 16308986035)) (node (lf 186924762071060) (lf 1153012773199069192) (lf 186924762071060) (lf 186924762071060)) (node (lf 13872496543863466033208) (lf 9002803831672416895012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282159239) (lf 900803498022076440) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 8265006138411358617658) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 9002749775282748817420) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 855777391849996330) (lf 3195157) (lf 3195157))) (node (node (lf 10846928731713944436742) (lf 1080977169931173966) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1441187619047702584) (lf 1144037459110920268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 828740400788733966) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 8707718987882426777656) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 131954482741360) (lf 13356032135) (lf 13356032135)) (node (lf 11879669903) (lf 819741998700740638) (lf 11879669903) (lf 11879669903)) (node (lf 44535523106831) (lf 129756532932668) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 13959299132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955783) (lf 900827140743299136) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152768077972) (lf 1080956277062467624) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023635) (lf 828737102253850632) (lf 2023635) (lf 2023635)) (node (lf 7852630077) (lf 7674728330355460833316) (lf 7852630077) (lf 7852630077))) (node (node (lf 1269787) (lf 86871083253790) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 927843785873408058) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 6567833600744187363340) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 1153049059365027882) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 6715371531134182948888) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 1062965519663857672) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 8707655917696434176020) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408225) (lf 140750642249788) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1153051260133146692) (lf 1204357)) (node (lf 101716705222823) (lf 7379535382582227583000) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 14966784056) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 93469628776486) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 878304192522305566) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731336846) (lf 900806791993557022) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412361) (lf 6493884492663606050824) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419117745) (lf 17181769832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 109964249989192) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7600923349557583544374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 6051171644292049518604) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 828753594928267302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14765162636) (lf 1144014370574942262) (lf 14765162636) (lf 14765162636)) (node (lf 106115691405495) (lf 927847084408291392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 936825693676208140) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7674728336952530599984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 8855337958876459368472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 116009483075620) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503584177088541573222) (lf 130853293113386) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13624254603) (lf 1080971124227833896) (lf 13624254603) (lf 13624254603)) (node (lf 132503030800529) (lf 7084369471799921393704) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 6272631650169745866760) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523817079) (lf 765702100633337892) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 1080987066810892384) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 8265069186607118663734) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 129751768203276) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 7010555475006696325162) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 109960827076680) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 9371873840927309676616) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 8707691962986127622194) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617319431) (lf 102264245608506) (lf 2617319431) (lf 2617319431)) (node (lf 4094042149) (lf 6715371534432717832222) (lf 4094042149) (lf 4094042149)) (node (lf 59928820162635) (lf 122607358148656) (lf 59928820162635) (lf 59928820162635)) (node (lf 9372026984762366017742) (lf 129754318340146) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731956875) (lf 1144021519950659638) (lf 9731956875) (lf 9731956875)) (node (lf 12416606373) (lf 8265006128515753967656) (lf 12416606373) (lf 12416606373)) (node (lf 974937) (lf 7231889363602151653384) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 10330573011789929414664) (lf 1080947483117223960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 900822185156345914) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457315920) (lf 747674507984289804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408153) (lf 1062942977796046890) (lf 3408153) (lf 3408153))) (node (node (lf 10847144912192639614982) (lf 123154966970464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691389105) (lf 8855446074954330406990) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129453998121) (lf 140747018305550) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 8707800052675719594040) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740061028098481635332) (lf 139648916652158) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040468647) (lf 819742001653530654) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 17181696060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107217) (lf 16375513148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 9371873823335123632168) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 882780298319200264) (lf 1826967) (lf 1826967)) (node (lf 208914994790460) (lf 8707800041680603316260) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1302683) (lf 864783497096069160) (lf 1302683) (lf 1302683)) (node (lf 9224227823600260169882) (lf 1080966173204283450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 8560081960708442816524) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1153055656434892842) (lf 3309863) (lf 3309863))) (node (node (lf 31338833174537) (lf 756688305382555672) (lf 31338833174537) (lf 31338833174537)) (node (lf 6778626117) (lf 950350790235832332) (lf 6778626117) (lf 6778626117)) (node (lf 1080992019110461608) (lf 1098959680723976212) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3514795) (lf 140751447654460) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1153049061915164752) (lf 1204359)) (node (lf 97318121808009) (lf 837753101628162072) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874311) (lf 14161576004) (lf 57729796874311) (lf 57729796874311)) (node (lf 925805) (lf 127554489745446) (lf 925805) (lf 925805))) (node (node (lf 110512261243017) (lf 107212987531294) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 900806794946347038) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 6493920521460625080328) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107209818288) (lf 134156391448686) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677893651) (lf 123158389325900) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 6493920523659648335884) (lf 1007691) (lf 1007691)) (node (lf 141303419248833) (lf 882796790993616934) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777399822) (lf 927843787484020794) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 9371954901322555981888) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1098955282677465100) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 8560226095687728234544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 1008889885857775640) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 140752454975524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735787) (lf 101166881374256) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624500363) (lf 878307492667850806) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 8264961092519480180776) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670224) (lf 7231862342004387381256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114783987) (lf 1153014974101405732) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 12416639145) (lf 1008906380142968886) (lf 12416639145) (lf 12416639145)) (node (lf 2056347) (lf 6493992581253686394892) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 8707655929791062081578) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 109960827437128) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 1080973869785677896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 855785088431390776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 109962102702152) (lf 9597689991) (lf 9597689991)) (node (lf 7315365937) (lf 7600815249972386922526) (lf 7315365937) (lf 7315365937)) (node (lf 59928820162573) (lf 116010422599730) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 107764488110136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431687) (lf 107214866579514) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443138213) (lf 900812289551695912) (lf 16443138213) (lf 16443138213)) (node (lf 974871) (lf 6789194527430081380360) (lf 974871) (lf 974871)) (node (lf 1007675) (lf 882795691481989156) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462601) (lf 819742003264143390) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 900822188109135930) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345474257) (lf 6789167508031340363788) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359007) (lf 8707718980185845383210) (lf 3359007) (lf 3359007))) (node (node (lf 12282290311) (lf 139647641436280) (lf 12282290311) (lf 12282290311)) (node (lf 106115624272048) (lf 1080987063925211232) (lf 106115624272048) (lf 106115624272048)) (node (lf 108807456308923179341512744) (lf 93468420816916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473751) (lf 882809985133166652) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205152083657170950) (lf 878307490654584856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819194023) (lf 837756397210255390) (lf 12819194023) (lf 12819194023)) (node (lf 114912858300559) (lf 1062977069569114216) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363537) (lf 129755123646526) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114908697043081) (lf 105564055994432) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638307680295) (lf 1080956277599633448) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 1071931485487333384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544365527102) (lf 8781713118765142343716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579283) (lf 1008898685172187176) (lf 10671579283) (lf 10671579283)) (node (lf 532541) (lf 7600959383852160712768) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 1153018271025725452) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 7674674293757002055728) (lf 3178801) (lf 3178801))) (node (node (lf 26940786647049) (lf 756688308335345688) (lf 26940786647049) (lf 26940786647049)) (node (lf 109964384813188) (lf 1062965519932293132) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227)) (node (lf 3309923) (lf 140753058463804) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1153052360450097232) (lf 1597579)) (node (lf 128104447385737) (lf 7600923333064909127704) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 15839518828) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 97867943788586) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454317793297612932) (lf 107212987891742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953460905) (lf 1144001175227039774) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573321) (lf 96766150443016) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 6789149506826970382372) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876947) (lf 8053686339) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 8855337975369133785142) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 91268860657676) (lf 1827037) (lf 1827037)) (node (lf 1157564758318907584) (lf 8560226090190170095654) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 999886538786652302) (lf 1144016569598197818) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 927851479636213832) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 8707908134668730171440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 89620399390744) (lf 10000375941) (lf 10000375941)) (node (lf 3288686605) (lf 8855364980474223640600) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443753096) (lf 1071979318001647654) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194343) (lf 114361021104176) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 100060658950198) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 7379535391378320605224) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 6494001586253917896712) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365750) (lf 7674638258362913259556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671546515) (lf 756688309945958424) (lf 10671546515) (lf 10671546515)) (node (lf 101717107875993) (lf 1144014369366933558) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 7674584201973245181964) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 828755793951522858) (lf 3244301) (lf 3244301))) (node (node (lf 15369314469) (lf 131951059927116) (lf 15369314469) (lf 15369314469)) (node (lf 35738356228145) (lf 1080977167783411788) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 1153011674090078222) (lf 16040927463) (lf 16040927463)) (node (lf 3440975) (lf 1062950674377441336) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10134610055) (lf 123154966773795) (lf 10134610055) (lf 10134610055)) (node (lf 7315169293) (lf 9371702681051725103134) (lf 7315169293) (lf 7315169293)) (node (lf 12249124497688531386380) (lf 1071979319209607224) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129722695761) (lf 134152767569976) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480971) (lf 1080971125435793466) (lf 10671480971) (lf 10671480971)) (node (lf 16443187349) (lf 900812292504485928) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 8560081958509419560968) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 1071946878650122276) (lf 17114816699) (lf 17114816699))) (node (node (lf 972878684850667668) (lf 86871082893342) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 1080966172667117626) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564942040) (lf 8707628891700623392780) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 8560226092389193351210) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 711652309108768792) (lf 1384489) (lf 1384489)) (node (lf 140750441873584) (lf 1004392885984198664) (lf 140750441873584) (lf 140750441873584)) (node (lf 132506789404873) (lf 17181081620) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440987) (lf 1044942872669356092) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110510650499207) (lf 927848735823216664) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583339) (lf 9371783745845017919518) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 140753059438696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 129755526299716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638247921714299016) (lf 109964249628744) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730988573316399126) (lf 7379535399074901999670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991321) (lf 1153029265873731592) (lf 991321) (lf 991321)) (node (lf 141304358985919) (lf 1153055656032239652) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12550627467) (lf 837769595913191478) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 9371846814931498893376) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 7674674273965792755724) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 882802288551755824) (lf 3309875) (lf 3309875))) (node (node (lf 57727112224777) (lf 7379517368183718068248) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 116008409333780) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 104464611000356) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 140753461166140) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 1153035866970128452) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 819738703118647320) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 14966669354) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 130852890460196) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 1144021517937393688) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176731369638) (lf 8855301933377975222302) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 140753864745076) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419314385) (lf 17181573200) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 109959216431139) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 9371783759039157452854) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 9003074032256896827400) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 8560081975002093977638) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14765211796) (lf 1008906381753581622) (lf 14765211796) (lf 14765211796)) (node (lf 69823216705591) (lf 1144019866924712000) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990819) (lf 1153022669072302092) (lf 1990819) (lf 1990819)) (node (lf 3178809) (lf 1098975073886765104) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1153055660595642472) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 900803493458673688) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 1004396186398179364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 114360618450986) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 900827139132686376) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1080950780041494558) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 134149546344456) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443654372) (lf 1153012775078117412) (lf 16443654372) (lf 16443654372))) (node (node (lf 1220741) (lf 1080977173353726030) (lf 1220741) (lf 1220741)) (node (lf 35737953443865) (lf 1080963973643862070) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 104463000387596) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 6567833617236861780010) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1080969473349779520) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 8265069196502723313736) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 9003074034455920082956) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 1153051258790969392) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221798021) (lf 107214598701110) (lf 13221798021) (lf 13221798021)) (node (lf 4093992973) (lf 1080947481506611224) (lf 4093992973) (lf 4093992973)) (node (lf 13893197963) (lf 1071979318270083114) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 17181311024) (lf 16040943823) (lf 16040943823))) (node (node (lf 43432789794823) (lf 1080971125167358006) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816619585683) (lf 7379562412976084877352) (lf 102816619585683) (lf 102816619585683)) (node (lf 1531287650886516756) (lf 6494019600652427411464) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 113643491687329514818043960) (lf 1153018272636338212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6715326495144419672198) (lf 83572548010008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495894168) (lf 8855301948771138011194) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2089183) (lf 1153011673955860492) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 882798990016872490) (lf 3277077) (lf 3277077))) (node (node (lf 10847144912192706764834) (lf 113259362320462) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1441187619047702576) (lf 131949449314380) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500738633) (lf 8707691943194918322190) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 8707746009480191049784) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7305658333200028598407) (lf 10939924600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040468651) (lf 7600878300367170224158) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 134154579509308) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312604388730732592) (lf 15570108476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13892706439) (lf 105564055633984) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476094877844) (lf 92367030419496) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728663) (lf 8560117987306438590472) (lf 1728663) (lf 1728663)) (node (lf 208915397509228) (lf 8560172045895129923620) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2080595987) (lf 1144001176435408926) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 8855446063959214129210) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 6789194529629104635916) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 8781713122063677227050) (lf 3162407) (lf 3162407))) (node (node (lf 31339370061863) (lf 6862945483724127797272) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 1071979315988381704) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 1153018271562596372) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440993) (lf 1044949469739221052) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1153055658179723332) (lf 1335429)) (node (lf 97318121824393) (lf 837753098675372056) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 1728572) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613))) (node (node (lf 92919001391241) (lf 864780749256523806) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176328683662) (lf 7600959365160463040542) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434569) (lf 6789032397843495747592) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014928) (lf 130857722298476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013756563) (lf 1144024267454660680) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 6789041407241773760524) (lf 15101272217) (lf 15101272217)) (node (lf 141304358904033) (lf 7674674288259443916838) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1302559) (lf 864793392700719162) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9371873836529263165504) (lf 12953575611) (lf 12953575611)) (node (lf 7315726437) (lf 1044912086343712780) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 900803496411463704) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 122606552842276) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503521126143666995278) (lf 134151828045866) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403045515) (lf 107213658980392) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607889) (lf 7379517376979811090472) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 6493992579054663139336) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7674611236765148987428) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080563219) (lf 1080987068958376032) (lf 2080563219) (lf 2080563219)) (node (lf 11511308769138242404392) (lf 927841586850152502) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728667) (lf 17181016076) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 7231916403891613597738) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 927851484065415240) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 8855446071655795523656) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 1098976173398392882) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2617368583) (lf 107214867136570) (lf 2617368583) (lf 2617368583)) (node (lf 3288637453) (lf 6862945487022662680606) (lf 3288637453) (lf 3288637453)) (node (lf 59928551710789) (lf 1062965522348212272) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 17181327410) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 864793393975787578) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416606357) (lf 8855301938875533361192) (lf 12416606357) (lf 12416606357)) (node (lf 729111) (lf 7674611221371986198536) (lf 729111) (lf 729111)) (node (lf 1040507) (lf 8707691955289546227748) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560988180) (lf 83572548370456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399003) (lf 7600959380553625829434) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315920) (lf 8707610877302113878028) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 1071950177185005610) (lf 3424537) (lf 3424537))) (node (node (lf 12282306727) (lf 1144037460319125600) (lf 12282306727) (lf 12282306727)) (node (lf 141300197744825) (lf 9371954909019137376334) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500509225) (lf 1153035863346249742) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 8707908139066776682552) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 139651064135806) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819243151) (lf 9371765731446508404766) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 1062965523287736382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107185) (lf 2097212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015053) (lf 1008913531800387648) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638441930803) (lf 8855446054063609479208) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 936823494652952584) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 1153035864822644772) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 900812294115098664) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 9372026955618059157562) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 8707655913298387664908) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 801737494722134064) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999399) (lf 7600815246673852039192) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167947781) (lf 950357387305697292) (lf 5167947781) (lf 5167947781)) (node (lf 1049465172316979368) (lf 140747420958740) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539297) (lf 1062977062656868412) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 8781713142954398154832) (lf 1597575)) (node (lf 128104984289445) (lf 9371783742546483036184) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 14966980688) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194637) (lf 129753513033766) (lf 7584194637) (lf 7584194637))) (node (node (lf 6198790635083801870468) (lf 927848736225869854) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834161) (lf 9371846796239801221150) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 90169080578056) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 17181818990) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1677893637) (lf 131954482479180) (lf 1677893637) (lf 1677893637)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 666609714691473420) (lf 614427) (lf 614427)) (node (lf 141304291786976) (lf 1044926379994873894) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10551960982613777367054) (lf 1008908580776837178) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 1080969471739166784) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 140746884087820) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 8707800048277673082928) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1080947480969445400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 116009617293350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192090831) (lf 11811651632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7453250302387237781643) (lf 900819991971561526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 819747499211669544) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1080987069898621072) (lf 8560027915313891016712) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114783975) (lf 6789194542823244169252) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 131954482544752) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 9371954895824997842998) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 6789140486433576091660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 8781442906086034505770) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 1144024266179592264) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9372026963314640552008) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 6272631653468280750094) (lf 7047274535) (lf 7047274535)) (node (lf 3490125) (lf 882806686598266936) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134560903) (lf 109964250185800) (lf 10134560903) (lf 10134560903)) (node (lf 7315267597) (lf 8264898036627138740254) (lf 7315267597) (lf 7315267597)) (node (lf 59928551661581) (lf 1062965522482430002) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 114361557975096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671497359) (lf 927848738104918074) (lf 10671497359) (lf 10671497359)) (node (lf 16443138197) (lf 7600959370658021179432) (lf 16443138197) (lf 16443138197)) (node (lf 12618104422856315682838) (lf 792708305234821128) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 8523833403) (lf 936838887815741476) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094446217) (lf 837756401773658142) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 9371846811632964010042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441489) (lf 765688906493804556) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408159) (lf 7674728333653995716650) (lf 3408159) (lf 3408159))) (node (node (lf 15503646887) (lf 6862900447727854010392) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231119024) (lf 9372026976508780085344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108807751456828358694338600) (lf 96766955749396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490135) (lf 1062953972912341052) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152083657170948) (lf 900827138058944536) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11476983951) (lf 8264979101420431556638) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 1062977070374420584) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363505) (lf 134153170223166) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 114910844559501) (lf 107215269593152) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 9372026945722454507560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 140746615652360) (lf 1777753) (lf 1777753)) (node (lf 14093884494345342271550) (lf 9003074047650059616292) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579275) (lf 1080956279210246184) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 801717703512834060) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 8560118009296671146032) (lf 3162419) (lf 3162419))) (node (node (lf 57727649128485) (lf 9371702677753190219800) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 1098994316951322636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 96768029491236) (lf 7449976939) (lf 7449976939)) (node (lf 3178857) (lf 1071986461069115452) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1153055658985029712) (lf 1597587)) (node (lf 101716705222793) (lf 8265006119719660945432) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874249) (lf 15973736558) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957302051044) (lf 101166478721066) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454317793767399558) (lf 1144021518340046878) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653521) (lf 8855364983772758523934) (lf 11879653521) (lf 11879653521)) (node (lf 132505178595529) (lf 9127297032) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 747687702123823140) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 13087211596) (lf 1220755) (lf 1220755)) (node (lf 66524816023607) (lf 900819989085880374) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 93467883945996) (lf 1810643) (lf 1810643)) (node (lf 1157564758318907584) (lf 8707800042780114944038) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 999903581552459926) (lf 900825488254632000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 1008916274136842312) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443580645) (lf 1153035863212032012) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 8781695110963702595632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 107212585435160) (lf 11074117765) (lf 11074117765)) (node (lf 7315267627) (lf 9371873814539030609944) (lf 7315267627) (lf 7315267627)) (node (lf 1663051) (lf 140752454991910) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 127555160834096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940485) (lf 107214598144054) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 8264979106917989695528) (lf 12282388627) (lf 12282388627)) (node (lf 7852302357) (lf 747672308961034248) (lf 7852302357) (lf 7852302357)) (node (lf 66528306077753) (lf 8560081973902582349860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 819738704729260056) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 7379562422871689527354) (lf 12953526441) (lf 12953526441)) (node (lf 1040479) (lf 8560027917512914272268) (lf 1040479) (lf 1040479)) (node (lf 3293455) (lf 8707691958588081111082) (lf 3293455) (lf 3293455))) (node (node (lf 15369281669) (lf 9664659532) (lf 15369281669) (lf 15369281669)) (node (lf 35738222010417) (lf 113257751363660) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257831) (lf 765690006005432334) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 1071957873766400056) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 123154966773827) (lf 11208351879) (lf 11208351879)) (node (lf 7315365901) (lf 6863008537417445982238) (lf 7315365901) (lf 7315365901)) (node (lf 12249124496039062568972) (lf 140752455139384) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722695729) (lf 17181376568) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124955787) (lf 107214866939962) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443023509) (lf 9371846801737359360040) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 8707655911099364409352) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 1098968476816998436) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 927828394321231902) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 102262635069498) (lf 138001528610987) (lf 138001528610987)) (node (lf 1153045214564942032) (lf 8781415867995595816972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 8707800044979138199594) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 8264852997332330070040) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1153011674492731412) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490139) (lf 1062957271447273532) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419471) (lf 7379562407478526738462) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 1071986467847127148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856689) (lf 17181474884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489248256140) (lf 927851487487967304) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 837769591349788726) (lf 101717107957927) (lf 101717107957927)) (node (lf 729113) (lf 8560226073697495678984) (lf 729113) (lf 729113)) (node (lf 141304358953199) (lf 1153014974235623462) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10403094669) (lf 864791193677463606) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211743) (lf 927847081589702720) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 8560117989505461846028) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 936845484885508144) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061833) (lf 819738700165857304) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 1062965520469164052) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603)) (node (lf 3244399) (lf 140753863868476) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 1106053) (lf 3441009) (lf 8707908145663846449220) (lf 1106053)) (node (lf 92919941079177) (lf 9371765728147973521432) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 14161412144) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 134151425392676) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499205) (lf 819744752982736926) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071953479747289230) (lf 864777997927317534) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 6051162634893771505672) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419314353) (lf 129757942218856) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 109962102505544) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 7379562420672666271798) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 1153051256106614792) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 8707655927592038826022) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14765211788) (lf 1080963975791640630) (lf 14765211788) (lf 14765211788)) (node (lf 69823216705567) (lf 8265069192104676802624) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 855760899175579660) (lf 1597603) (lf 1597603)) (node (lf 3277113) (lf 140749300006960) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 1153052362329145452) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 7600959361861928157208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 950356289404665892) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929871) (lf 127554758180906) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403029131) (lf 927848736896958504) (lf 10403029131) (lf 10403029131)) (node (lf 106114751733905) (lf 9372026940224896368670) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353737) (lf 17180983304) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 6494019616045590200356) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 113262784872526) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 100063611813942) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 114358605185036) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 6789194546121779052586) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 105562780926016) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 8855365006862502707272) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 1153051256375050252) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 1153052358302613552) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 102264245534755) (lf 1105927) (lf 1105927)) (node (lf 7315365931) (lf 9372026936926361485336) (lf 7315365931) (lf 7315365931)) (node (lf 1053955576127045770) (lf 140752455024682) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718439) (lf 11945869362) (lf 17114718439) (lf 17114718439))) (node (node (lf 1216014781350232070) (lf 107214598504502) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 133603213631667) (lf 864783492532666408) (lf 133603213631667) (lf 133603213631667)) (node (lf 778329) (lf 6789167505832317108232) (lf 778329) (lf 778329)) (node (lf 13872496543862660726840) (lf 828752495416639524) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1253401) (lf 927825095786348568) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 864793391090106426) (lf 1531963) (lf 1531963)) (node (lf 1826975) (lf 6494001588452941152268) (lf 1826975) (lf 1826975)) (node (lf 3293461) (lf 936842186350624810) (lf 3293461) (lf 3293461))) (node (node (lf 10847144904496058220550) (lf 1144027564714475598) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047669808) (lf 1144046255204073548) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66528037642313) (lf 882783596854083598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 9002893914660080746552) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 9664659523) (lf 1122313) (lf 1122313)) (node (lf 12819243175) (lf 8264961087021922041886) (lf 12819243175) (lf 12819243175)) (node (lf 61028197523471) (lf 17181597756) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107241) (lf 15838576700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892837519) (lf 107215269232704) (lf 13892837519) (lf 13892837519)) (node (lf 134152365310100) (lf 1144006672785178664) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827015) (lf 8707691939896383438856) (lf 1827015) (lf 1827015)) (node (lf 208915397509180) (lf 1153029267752779812) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2080595979) (lf 819747500822282280) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998013082) (lf 1008908579166224442) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 792710504258076684) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 9003074050948594499626) (lf 3211559) (lf 3211559))) (node (node (lf 26940786663433) (lf 7084306412609045069848) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 140752454746120) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 8707691946493453205524) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473761) (lf 1062963868517138492) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8707908152260916215888) (lf 1597573)) (node (lf 101716168335497) (lf 8264979098121896673304) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1826876) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 101166210285606) (lf 7315742797) (lf 7315742797))) (node (node (lf 110511187435657) (lf 878307491057238046) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 8265042151815214858270) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 630578718649188360) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107210014896) (lf 134156257230956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 113262784528460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8855301946572114755638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 639588116927201292) (lf 14564270233) (lf 14564270233)) (node (lf 141304358904001) (lf 8560118003799113007142) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10551960965571011592206) (lf 900822189719748666) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 8855446067257749012544) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852597349) (lf 1062926485121630220) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 8707746005082144538672) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 9371846792941266337816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 1044957720103157796) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584177088541573198) (lf 17181261866) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 11476787339) (lf 878304194132918326) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564830864) (lf 819747496258879528) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1080987069898670280) (lf 6789140484234552836104) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147447) (lf 8560054952304818077732) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563207) (lf 123158389522528) (lf 2080563207) (lf 2080563207)) (node (lf 11511308765289750265880) (lf 9371873831031705026614) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056395) (lf 6125057699778824273932) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 7674638261661448142890) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1008916277358231624) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 1008916275747618888) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074085041038983332) (lf 9529950222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 8707908135768241799218) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 105564056191040) (lf 4764852231) (lf 4764852231)) (node (lf 7315267621) (lf 7084306415907579953182) (lf 7315267621) (lf 7315267621)) (node (lf 59928820162629) (lf 140751649767472) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 12348522552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365063) (lf 878307492936286266) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187379) (lf 864783495485456424) (lf 16443187379) (lf 16443187379)) (node (lf 778263) (lf 8560054936911655288840) (lf 778263) (lf 778263)) (node (lf 1007731) (lf 1153022670682914852) (lf 1007731) (lf 1007731))) (node (node (lf 84628054252196339615170568) (lf 1143997877900525592) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 8265042167208377647162) (lf 33539064487979) (lf 33539064487979)) (node (lf 193520556818520) (lf 6494019602851450667020) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490073) (lf 1098971775351881770) (lf 3490073) (lf 3490073))) (node (node (lf 11342766215) (lf 131951059992688) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 1080977168320561230) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751488355205487820872) (lf 1153051256509267982) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408215) (lf 8781713129760258621496) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152082650513412) (lf 878288798956634136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583345) (lf 7084387480700872769566) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 140752455188542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363561) (lf 107764890763326) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114908697059469) (lf 1080969474624847936) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 1008898683561574440) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 1044909887320457224) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269899) (lf 92368641032232) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 1144016568390189114) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 8781442889593360089100) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 8707664940288851722288) (lf 3309867) (lf 3309867))) (node (node (lf 57727112241161) (lf 8264898033328603856920) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 950360685840629772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110232232) (lf 1153029266679037972) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162467) (lf 1071984262045827132) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 9003074071839315427408) (lf 1204363)) (node (lf 101716168319113) (lf 7379562404179991855128) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 15571083368) (lf 57729796874309) (lf 57729796874309)) (node (lf 893005) (lf 17181229094) (lf 893005) (lf 893005))) (node (node (lf 7379382255801213173892) (lf 1008913529518686238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446953) (lf 1080950779504328734) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 91268592222216) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 17181868148) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243006692703223812) (lf 8053686307) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515577) (lf 7600959378354602573878) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 8707529812508821061644) (lf 1007643) (lf 1007643)) (node (lf 141304291786944) (lf 1062940778772791334) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 86441664369572064459407374) (lf 1080966174814896186) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117047) (lf 9372026958916594040896) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 8707718963693170966540) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 8781587024572645507120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 83570937397272) (lf 3288686629) (lf 3288686629)) (node (lf 8560262138234951729288) (lf 1044957720237375526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194347) (lf 104465416306736) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 9371765736944066543656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 8707601867903835865096) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 792723698397610020) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 139651063988344) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719529) (lf 1080963974181027894) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 738667308729532428) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 9002803834970951778346) (lf 3293449) (lf 3293449))) (node (node (lf 10773348921001831055364) (lf 113259361976396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 1144024264971583560) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 738668408241160206) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 936849882932019256) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 13087408204) (lf 11208302727) (lf 11208302727)) (node (lf 4093943821) (lf 8855193846986918133790) (lf 4093943821) (lf 4093943821)) (node (lf 12249124497688531386436) (lf 116010825252920) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856913457) (lf 127555697705016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124972175) (lf 1008908582051905594) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416491669) (lf 8265042157312772997160) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 7231916385199915925512) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1044925280483246116) (lf 17114816755) (lf 17114816755))) (node (node (lf 828746454143238280) (lf 864777999537930270) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550600218) (lf 927843783054819386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005191888) (lf 7231889365801174908940) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440927) (lf 8560172049193664806954) (lf 3440927) (lf 3440927))) (node (node (lf 15503515783) (lf 7084261376612771282968) (lf 15503515783) (lf 15503515783)) (node (lf 140750441922744) (lf 1144046255204139120) (lf 140750441922744) (lf 140750441922744)) (node (lf 108807751488355205487591464) (lf 9932603412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359067) (lf 140750239547452) (lf 3359067) (lf 3359067)))) (node (node (node (lf 84122371432583) (lf 89620398833688) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040419495) (lf 8855274911780210950174) (lf 16040419495) (lf 16040419495)) (node (lf 113813078204559) (lf 1071984269629177960) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191877809) (lf 17181425726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 792713258540826760) (lf 1144021520621748288) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104703966975552176150) (lf 1144006672785539112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794713) (lf 8560172030501967134728) (lf 794713) (lf 794713)) (node (lf 141304358985975) (lf 1153051257985663012) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12550660251) (lf 92368641392680) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 8855337980866691924032) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 828739301277106188) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 8707691961886615994416) (lf 3195187) (lf 3195187))) (node (node (lf 31338833158153) (lf 6863008534118911098904) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 1004396184921784334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 101166076067876) (lf 7315742763) (lf 7315742763)) (node (lf 3211625) (lf 1099008059235991612) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8781713156148537688168) (lf 7158066364012550996100)) (node (lf 128105521225897) (lf 8855301930079440338968) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877828) (lf 2097363) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16108069098) (lf 11408998442) (lf 16108069098) (lf 16108069098))) (node (node (lf 7379454317793767399556) (lf 819747502097350696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686377) (lf 927828392710619166) (lf 16174686377) (lf 16174686377)) (node (lf 114912858284177) (lf 114358336749576) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 7674593222366639472676) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 139651063988300) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 9371846809433940754486) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 96766418878476) (lf 1810635) (lf 1810635)) (node (lf 141303352131776) (lf 1153035864956862502) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459918) (lf 105562780565568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325111) (lf 1080973869248512072) (lf 12819325111) (lf 12819325111)) (node (lf 15638241477) (lf 8707908114877520871436) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 1153049059767681072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 107212988088350) (lf 13221601413) (lf 13221601413)) (node (lf 4093992997) (lf 8855446045267516456984) (lf 4093992997) (lf 4093992997)) (node (lf 5302231115) (lf 1004399485335765034) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 129754184122416) (lf 17114734831) (lf 17114734831))) (node (node (lf 79174300680324) (lf 927848737836482614) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 8855274917277769089064) (lf 16308953267) (lf 16308953267)) (node (lf 186924762071108) (lf 8560036922513145774088) (lf 186924762071108) (lf 186924762071108)) (node (lf 13872496543863466164312) (lf 8707655926492527198244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546503) (lf 837753103238774808) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 864793388137316410) (lf 12953526425) (lf 12953526425)) (node (lf 778271) (lf 8707601870102859120652) (lf 778271) (lf 778271)) (node (lf 3326223) (lf 9002839863767970807850) (lf 3326223) (lf 3326223))) (node (node (lf 1026913085091496068) (lf 139647641436236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11806208975238779568176) (lf 1144027563506122828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 8707628892800135020558) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 1098979471933276216) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 123158389719136) (lf 13355835527) (lf 13355835527)) (node (lf 11879669927) (lf 7084369466302363254814) (lf 11879669927) (lf 11879669927)) (node (lf 12249124497688531337228) (lf 116011630624828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129722499121) (lf 12751192124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706443) (lf 1144021520219095098) (lf 13892706443) (lf 13892706443)) (node (lf 101167016476820) (lf 927833887450169384) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777815) (lf 9002803816279254106120) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 140748494700580) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878684850667656) (lf 1008893187614048286) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001260109995) (lf 1144016568389828666) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564909264) (lf 9002776796880513089548) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 1153035865225297962) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 8855148807692109463576) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 116007604027400) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 1153014973027663892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 1071964470836232252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370119) (lf 1080953530968047640) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819161231) (lf 864777994974527518) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 1099008065611399276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 127557308317776) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936845489248256136) (lf 1008916278633300040) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 792724797909237798) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14832279693) (lf 900819990696493110) (lf 14832279693) (lf 14832279693)) (node (lf 69823350956087) (lf 1008911876090331200) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 8707691942095406694412) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1044931877553012784) (lf 3408183) (lf 3408183))) (node (node (lf 57728186064937) (lf 7600878297068635340824) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302181895) (lf 14966620196) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 114360215797796) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 1153035866567475262) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p30226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd485051658d86208e8b28822a2ef0de409483c3214a43228bad0cb0f2145b636d916ca2e70e1c1b1c53d06c545c68a486c2a1af14f486b516f8a8e05040bb81a2a12f1adc2a283a3212e1b6c8b4870aa2db05c487b516b887a14d28b4c63f0e3d44de29c86cd226d459e388833107ad45964128810a2c70aec186c36104be0c2e18584f106191f0e36686ab09f61a8c3e151618e1e0f5a1b1c3630321457e290852306c9457635184c2a1b7151c86d515b86de0f0a8acc0d101fd455e1d19096a2ab1434893515382e20612893c139066a449a8a8c191214a0f1a8a7d0a30789453615d833505c5452e2a0871322691f0e26187c30f9220943f58811106220a435f86ef0c9e1b928a4c5d91021451e0418077003d42ce29c8501216545161cd83d28eff0bd41aa877f0f1720943c5514387d212fa8a0c033017d1df6417877ca27f2044361513da1d2203a885c3fd0f9b20bc3e684d4a1df1acc35a85888ea70df43a9910aa1a7145c86f47998a82129c28585568ea71d4c1b790d28f2f1e643cb47e98fd20dbc877513b906a1ef640587bc82c314fc1c48160a2730cfc0ab51378de243ac2a75135895a157281cc547075240e2899c5050b8e1b1a898c54122550b1e82a82c6a25f0e2c1e9439582d60e522a5c4ff092e152a86ec4b90a690b1e1cf836506ce0b1c86e512d814e007a895c141075640b2894c4a508fd449e090815aa24b1b3486f512387d239e20b0c6cd02c240aa890c4e909e20e3c81c51018f1e1e5441787eb0ea61fa48808190a1b3436409487ed03221d6e3cc875a8f0320543c0511f8fca447640a874ca2371844814416182c2437a853d0a7032143be87783c2a233209441186e8a22f1e543f587e90a9d43561bf90d521cd428e851882ca22b151c1d29038a137151c1d2909aa22718f423c51118a8a0e740ce85330e09443e2a2839d205943d687a87528daf1b6436b85888eb31d6487783c4a21b151436d83a90e15442e09890c8a21314e43c787e110420f142a8865f0dd1394672883bd1c6d441e0a0902ca20b1fac3f4503fa07e0532881c1292191027e2a283b10c7e1c2204ec09d000e027a880c4cd0a9d43fe32186470b1143f631f8702a1f70aec1b050f98da60dbc37350f785760d9285cc53d217143d641787e0872b151c1ca8141033942e62a787e1105e1d4c41690b8a0bb04fc82e417582ea03240cd50f38a6e061285dc4fd217543c681783c30fd243be3f58794a17b42f43e150ed8d9a40bc86f90eb8fc243a6417882ca1cf14f4358837f0de143960888184a1c7032405e801ea1c304840c250df8a7a1ac41c486f0a1bb08cc2c450db8742050481c50d98a06153a86bc6f121ab20b4869c82f0f1e0f0a08cc11f0232007a868c5410a6e156a867c4030871433682586e6a197209441150c98a7e0de40b48190a18f1f243f588290dcd43163e190c3904a1e9a3e2c8150f89430629e86cd213a1bc485fc823217b209441850bb898605343e188250e9542e60c884d30de142de1d38704a16b04d40ad50b38dce153c825d04b104542c609c815aa15f0aec18750ad8fd61d62855c6c321531fa43f58818a14f0f0c852c753214720bc3c750a182721adc187509f86fa0c74728509d8d9a1b9a84dc13520714266194850902a11d9603785c18eca207439845bf8b8216fc27950978db6423e35b87048f0f06bc2e0908e8f0b20643a7c7eb0e9d15862cd85ea838b166c30e41b7836207120d2c1a5036d07160548234838706943c28787103a1ffc3b28761038a070c2b08001036d42563b4875ca12716d42ea5079815241e2848c405003d423e03181d8a11b17ec30d417b82f605e400f47218e420012845c17906c942260d382ef05691c8e39180048ee7169c30d42998ee60a62843c5fd0c4142163a08775903a1dd23a8c1510e5f1cbc3a8508380be13ca1fcc3e107f11da640e87648e4b1c943b450818bfa17fc29a47738eca20743b9477982060aca394c7290ef141fe0b88364a0fb1dd440e8784a0f715f430d43f787c201142d683f6a0f3180411a4747834e0712396c72d0e8d41de300861ca0eb1d9c3bbc81f0eed41ce26f8312a0e341440c4473b8e761e7e406879ea0df06b402285ad037d188e30580b30469187e30f856d0c4541b64178752a0d716ec2f449e3864e0c7419489e2a0d30c8419589f8a0cf012c2da81c6a0cb1a742ce86a4a0c70cf41ed40b1816214d2830c813102a1e4a82dd05b14a22a4c2e48a908f57202c3d5505f8a82142c2548558a0bb033c82b505ba0b629642e38a56a0b7172c2e68aa48be31a142f7c5f10ad617ba82cc1e903ba32d282bc16b0335411e2a190469eeb3dd4330865f1f993dd67ba865b1eed415636f86dd0b1110ee0ba801e886b10ec26d8434a0a70f842d483f88c0718143018534a0a305b40b7801ea09f1f8c2ecc8250f85175e2ec85610bad41360ba80b4a09720943f14459887e1162824c4450901133e26984cf0de1411e201847ea08b100c2a0849b08f5410e36d8706a08309f41b3503f8ea620bc3a443638de205863ac87eb106d055e0b084df02ad0d861b1853306c140f62d885f90c5940ee2ce85e8a07305dc0ce5037812610da81ac50906461b0a819c37d205540c61a0815c898f131c261502f8a7213dc2a7502d82d60672815c1310321029e05380ab0a69) (ReplayFast.packedGroup 6 0x14f409586b10f4620dc37752638c8211e289dc46922761bba930c0a5017d497e29b8186a4bb13c40ce525b894e496629b92578a16156292ac14107560672929c14120ad494622d924f8a261b92926c2db03090d8e0b48362a4831b343559240a4970ec4924c6db0e09491e419812b0f9d491636686eea487134c36152418c521bba91fc5130ddd46d61f391b4a47b029c05f50d3a0da43a4815d0d3205548ee35b83ad0e0948e6221863508f148de0548360a4271aac36687cf0f4620cc4138819242548d636686ab0ddd48ce86f913d20691e1690c8785232548c60bb81a2a45f00d404b522d8b3a40ec915c5770d4948a686284be857b04f415e52278eae1eec4095225a4321e1481a51b789fa04a429f86af206a203c40887cd0bb20fec8db84bea4230e2490890dea44743bc3815221806602fc0088096a43f1aac37851938646464a90ec40308f5486e1f49206a43304ac1918150a42f1aac89b52158ba21f5e3eb87f6902b050c40a52138dde1afc37286250b8618343485211906e42b40ca520f81b203fa906c7e10a9d482e320847ca4131b3437252078d4640bc827d04f097d4816875854ea40717643f1854ea4030fa4260845723ff1ecc3e351f9a0ba03bc05d80bd23f147f626085d90fc61532067c3e9019e1302861c41f2186115a8fdc0f320e314dc83851f9a0ae47de09d801ea3eb0dd48f9c6ab23e31b3437851ef8a0615328f6c4df20ad47ae1f48e7aa3d3209c37342bd857a043a89fd149097d42ee27e86a3098642ec2ec84d3227d479e29b855886c71b541c18362a3cb1abc27e86a3206a203c40887cd0bb2104425f4fc98b8e3f228f1c6a30a9a413c26151e18276043a3ecc72b0fb1477e2cf83f4a3bb073414551db839a0c4a8bdd17b0d7d472e0e68228a35f181c11a51978d4640d28bdc4d1083d44a621f8468a22f0aec185511380860fd2880c0d522dd41a61ba9067839a0c2a82cc62908d120be0dd81b907f120962018430903f050c40ec05909e5205609e801e902714ec8e5480d8a72445a405c5392201200e28791ae8fff05a48bd47fb82d2465a3f9c49d22251fc62a191288fdf0c9c83447eb83ce41623bcc1ab0ef11f7e0f79066832714fc0c942b783560ada15ac1ab05690ae60d582b8856706ac15941c7834e071a0e5c1a7039508be0d4822e87df0f741f7446b8a7611aa2a8c5390aa11bc629e86f0832f14fc0cb418f8a7e063a0cac53f03291bce29e86f28ddf14f4377446f8a7611ba234c53b08d111b629d846c8fab1fac3ea47a38fd61e8a3d6c7eb0f591cce40687328faf207c3eb4723903e1c8a3cec81f0f391d0e40f87428ebf207c3af47b390161eca3e7c8150f9d1f7640a88128fa320943e847af904a1eba3e9c82f0fa51e2641787888f1b1e3440147db8f1a1fea3d0c78d0f411cf63ef873c8e6f1f7c39b47458ffe1d122b4c81d0ad11c8640e87208ad31fbc2b447d98fe615a23ebc7f10ad114663ed85188fab1f7428c47d38fae14623e8c7d90a3113563e984d48f9f1f4426a47a38faa1352393c7cf09a910063d18400800b1c9c00251d98d5645ce36a816922e5475e2da81c9834e07222a5c5390a95475609881918a7e06422a6c5390a99474e0b5813503391bd629e86f4a06b1abc81a50338a7e40ca8cec50f233941762a3905ca0af151c82b50438a8a410a824c54320910fc61f083f0821f12ec08741bf835a06fa0ecc1af03b115762a0855c8ab715042ad45598a8215622abc5410aad111e1f2844687e70f841f943f587c20fd223dc54308f5157e2a0855e846b06c411a447d8a8611f223cc54308f111fe2a1847e8903150c240470b8a8a1c2a381c5450e051c1e2a28706859306cc16441a18a8e06820cdc547033506762a3819c8e0b151438247098a8a1c228b7c3a122dd41e60d890788c4706c431151d1817a02ec8e7c01f023204cc0ac51358a6e44d28e6c1110305068e2a381a2a257151c895502d8a8e40b28e5c18f0a2a11aa3a8c503205e1d443f6417582ea007a8e4c0d5238f05dc1d2819f8a8e067a8e2d13d0d85441e2a283af220d470e0198094a383167435285770bd546fe05d801ea37b07bc74e51bb8f161d520bac54702e946e603391b787ce10ca8dac5c308611ed63f587b4a3671f2441450c3a1861eba85bc5450db642da067d0c5083d032606480cf003d46c609a90388a9f14e42a751af8956023c0ac84ef087145962809164a35b0c8435786c2a357208c373517b825245ea8b2d1650dcd46a640886bea34f14fc0948190a34b41841e051a3a1460f1a8d0c11102b5467e3c783c48f5320543d4474d8e9a20543c983c2a33b04d40478158905b20bc29e882d0de143f62a290fca33742a436351998daa14f41c286b10de142e685c84cd09960d8a89ac5412269465e28086d5070e42e28cac32123271abc363508f8a8e0ebc8475191887e116a8a8c53f22a1463e1fe8424900f19944098815100d46360d682e0a3130b848c482e28e5700143ef872aa2f30e8c8bc50d98a7e43628c5c129029940ae29f83892055455e2a29156a31301040df51138806444a8c3c4ef02b11f263f587c88f6f20bc3db4805a1d220128c2c14d223a1e4a8c1c797079120264058808a2f30aec8bc51819cee0ee4736517f8f1e0f1a8bec49d208d45ee36986ab22e5429e29f90a6a2f3)) (q (ReplayFast.packedGroup 6 0x2e9a203c639080e11e2401c08f100605642f084ef07f210ca083c4ff09161532056c107015a007a9d5c4ff0a994ea628285c7253d1326247862909921bbc26584d10a9a49e423444c9906a20dc3de910508d213242a6526f8c524164358926ea74f359c75b825b1f01422634b9088a74b17242e38ad69e1f3a34720865d1d113b2e2bf85710c3920264048ecb1d4207ac65a48099012077c0fb8cbe901333940f08f0e8fcf20243f35385855a0f6265dccbb03ea07a41008ca899774e140fd81e319754e869d093a51f0d4e169c28caca74b3b1412b8d72a7473b0c12b8d70a7434e8476f824d1b294e8612582511a894e7e9cf8f491dae08dc7bf539fa73e08e41258eaea73f3af411f8f30a73b00d404d538da71a3acc6b082571ea14e369c68245047e35129c6d38d1dbd4e6e174810905914e1e9cd93871aaa090c69b538784924e1a9cdcd8f1db209047a55399a732091412b8eb0a733356c11f8d3ea72f03b407a847aa72b140424a931ca5770cf495d53939fe63d8c11f8ef0a72324bc2e389009d733ae49c88ee104a63b429c8c24b049e3f5275cceb91f1209647bc538f8b4e06fa9c6cd9504823d429c5c5c71fe54e2668e823f1a314e1e12d8eaaa6374c6c363538583de3a628cdc5010b92466c2a75383929612544a2409f89ba027a9c0c4950a994dfe28092e9a5d2153a9bec17103114dee0d381ab05ed4cb699687e2a6f314240a6537782e2061a3dac43f0c52116c3da86eea6eb14842918366a27b1b34361913d0ddd4dce222801ea6e317fc223536f81a203da9b6c16b030d03269a880c8a6d7166c11340c9819210ee9a881a1033e04fc21d53698196034400f418b810a01e400f41818302148c0c553678da61b9a871c16b20ba4d440cf90e303014d9624e863d0d294d8e281854e8ec706942e987db0ec54d8636a882ca6bf01e4828535d82ee067a8eac4df09de10da87ad0f523a94d6e20480d308f54b7e04892dea6b31aac93653578d6244da8dfc0bd237d4d562558100a3c305cc8f053538d86208c3755351827640b29a7c16b03094d36855854ea697174c9a4c06f0ff31cdc3fc447588ea12ca9a3c52f0e0d47de09f91f6a0b3124c21f83fd20b1497606a819ea2231c4492e855b09ba137c88853458f461b1a92ec5230a420e7492e839d0e09442e29d910aa2e31a8c8b8468f8c7e1a3a9a1c50b0952157a9a0c6110da61ba299fc50b094e157a99ec3e91cf945c68b884bea6771f54414533987360f6281fc131207e475299bc6a3218e130a99ac6af26294cce11a827d0db21c2a998c6170dd14b7e2f384ab08691316262933125be3ca412b8d4ea66308dc126824b1aa94b7e11f82411acd13162628eb71a66091475344c5898a34c41288eaa8d8b08dc127824b1e95131e11f82431f01131611d82391a6d10567c28d71048a3cda208c0910869053e20887c10f9617643e6872f1022053c20a86c48823131c2628411029e1d2439787cd10364b7a208c41108361f3440786c4a65f192c143532d8f5e116a995c23f04963ce2416c82d0a994ca635586af13154c9e095814ca64b1aac98a532387d21302990d1b321394c7e85e9124a38b1b348e286f0a63b1b0c98dd0a90a994c6635586af16694ace1f492b2a62f12842ae531589f64c4e351926ca623142c2ad530fa06a44f48cc530d8d5e47148cc530b86fa4c2640683c2a60f05c496352e7a5ce10c2982c2bb22bd20b641687e0a6071a8c361530189f2480297fd0cb0dcd472e14d91caa5fb02bc00f52fb81ce120297cc6010ee54bde19190baa5eb12843208694a5e71adc97052f187224bbe31f8706a5db147c2ab52eb8d3e1f7481a52e9a1a61f82973c03907f14b961f28534a5c716ac35252e18c7e1c2296fc40f0d894b76387839125b718fc82152d9a32e42a481752d785460e341ea50f5a1ea40ba912c6a324494b561f48fd8a5a713c40d152d1872e45b2186c331061942be26f84dd071642ba962c6a3258940ae3c18781215a20cc81552cf82d20e1c36a90b8a59b1aac36145e5839a08922efc5df0bca1622965c5fb0b110c361c582bb061a0f52964c2bb258f1b6c1b252c58d9a1aac37286bf0c9e1bba961c32b0b921b22960c0b703114afe1198366a57b1f9488e87e10efa04ac0a681510222019c17182290562070417b52bb85360f52935c16924d537967c884bd1bc94ae630f8e66a56f0fa4805436382620d8a95ac8210dc94ace22c91ff097d1ed63da8836a56312fc8a4d1490d7d4abe36987d28f471e8c40c52ad8262449435887cf10651d6e3ad881aa55744142a752a98682055a953c6db0e154a962018478a54701f409b8158a543144c22d529f8fba1ea48bd524f8c22493c22b529da20a154294dc08f02ad4a661f48e52a52f10fc3e9529589ba13c40ac5293807e0fca948c4f102b544a61fe9128a3fb13dc24883e923f94a3e069801ea407480c261528d81b6038400f528b8d7a3962944c5cd23294a1e32087f0a50b073c0325283811a055a940c6b123e149fe2f384ab055610d4115804324fb16b41fc527b85be419417452798f7a1f9a93bc487225149d61c1816923a9473e09b91cea4e7100c259527189da12020cec3af033949be3de88350de949b68b884c2a4d70e1c8d35269807e0fd2933d1b30dc947363d785d908be130405b91cca4cb) (ReplayFast.packedGroup 6 0x11547da525d82d64972933c16b276512be07e80f7012212ba8f1cf5d1f2a08e47f35189854246228cdc00f0b0615c40909283037e1a941745189871a0f4a87bc5c9204142562bc85710bda302c2f5502589ee4cda808c6e50a26116c65fc0b7030132ee30b8613122932160b88391258d320e19f83d298f720c463bd0cb0dc931be24487b498bb0e1c8f94c5b86ea0f4a625c3930515311e1f283e30946036423d4c4587c20f8c2bc85710a1612a42188433012217aa621c6a3204931063708534987f1a8c5ed4c3d8242060261dd00f1f26194c8084c378d564d82619c213037d30c62998184985f4e444964c0b895630523f5ccbb18161fac75081f3197d30b61f083e30a1e10da614c3870de23096269819098470aa41ed4c21836a4e1c12c939886b70d6c29a4c1d8c6e0f625fbc6b717ed306e60d8487092223f260dc90f091623ea60bc487087e4cb42a84c1587c20f8c047850f0865304624292d49007143c4014c0b9976336c75e81e11e09300610a918897ff08549fa4bf7827213ca5f4c3e911cd2f9e1949378888b0334222847a97cb128c2ae4bdba4ce130a412c49d10491cee29b873a97b314048f14a5b8a2e4362526c63707a51d463a88a4d1882092c6124a4d847230b23a8cc4b185208fc61f4637871a41e2003c007002202fa293c03f0a4b16941fc451b8c7618dc2c444e98c021882176c4651615082e1058a4d04c2301460782450ea1082e526826105360a7c9ff829f0536293413785450a821c7464185410a8a0a6c14f820b042a1c745ec8a4d04c2146c274828f27be150c293852514b631ec35e8c8505a60da41764bd984160a6c14f93cd18b9296e5ca8629171529362748c108a3713a460893dd0a351d466028247047e2fa228dc4e90a360984608451b8a362f9c602451ba7be30dc2a28543171a15045c982a501ea2e5c2478c1489d34f7c5ec84e90a8a150c5c685411726149c28d8c37054a2e5c2478c1501ea061a274cbd918360dd49ef85430a4e14942a384e904d609a412f836717ee31146178c33070e311c540868b08ca310a274cbd906ea4f7c29385250a8e1d442748a5b14be0d949fe8c3c89d30dd427484eb06264ff418a475197b20dd49ef84e90a8213ac1c38be521ee0c4c18a8b43062e293419a82cb168e282435581290ea2466c0338bdb16892f961c483750a4e149452d836704ca2f9458782a512f92f961c4854327aa2c2a5eccc1b06ea0a845ec8bff18024ef45f28387071225ea5f2c37518024ef4151829b0a86151c602826518de292c5328a69181618a41e88c3b17ca316a605c5430a8e29949e98a6897ff2f6460d8bff1803097c6024bff85420dd42a293bd17fe266c1c1898a97ff15142a3896497b32f64293852506ea0d9c12f90f705421514610898b07a230f25ecc5270a4a0dd41b3825f04ca43dc151829b0542150c84a8389184630746188ab1181630040f581df03da2f645ff93ed182d30c6314898697cb07ac0ef81ed17ca30c49f68c76a12b150c2a3909518de299284ac54718de4f545344c6f984630f660582f11801308e1e88c209837149c2928375045a0d9c6078c23047e091c1228be997fe2fa49c78c1a986f15144d44c338a86151c1c38a810c522a12617c5430a8a2d245a0898d054a4f545a24c2386ea13a427581db053631bc52d4be797d209146074be1823a007a3efc03d27f1139e0d981b106d1069e0d387de843b139c27592848417076c10f821d041608446008bff17b2305c0d380270b261f7c84a81a497bb4fa41b24bdb97b61a1c61e8c3303c22f9a5edcbdd184630bc0f78bda97bb30dc5ee81e317c130de0f081fb186d501e02b8094a7fb0b349fe4c6b883a25b2628cc511866092c635540585ae0612a01c80d078d50060d882350afe007a616c23718594ffe9e68c6b188e08fc61953fd8a4e146c0c253fb8036003c05f53f98b5606fa9c7c03d271d4fde0548235007a15b40df4c6fa3b6293652d833314990bb663782ed18a14f7e1da93dea7eb16849f9c03d037d4fc613c8368a7df05a48d353ed8b42086c9f5c037037d4fa6130836885db13a42a284eb0a8e0bb29f3c4651341158633c8560a7bf15042a293de83af15e40eb801ea7cb16f40ec4a5b8a8a151c52d93e5070a4f3e9e78a88a7cb296c2a2854714be2c4c9f1c38715f14f8602b81d8a7bf1c6461053dd879e30829edc2cb06c94ef627484eb277940f6232903ca1ef149c29290f6a7b3012403743638d620d8a9ebd095278d4f563148c1ca7a718a46414a5b8a8e296c9e8c38106fe0dec52e4a5b8a8a151c52d8b0506f229b252dc5450a8e0ddc1be8a7a949b15142a38a4d0a8a151c52d8a4f070e2b4252dc5450a8e0de41bd8a5a870b0e241c28a6ea787012c9e153cf87062d22176c3b304ce0c4215ac35305da0ad20e4c04b03914f362a285410e354f2e32b93c98b62174a9e3c04d2785293655c8a4d07022b0a9e2c04d038d4f0e2db81c6a783029407445e5866617929dfc04d0b6a071a9dec33106254eee5658ac9090e2b1a9dcc1c7276f174c669c7db0ed91cee286855a817307d40fd8cd280c700ac1f7873b01710176031805d08f54ed62d38620a7670e6492e53b187fa122c23553af85420f4a31cc639173e122c5dd4b9b892a2e6a9d6c489091a2e725cdc48f092e2e6a31cc4870922))) (q (q (ReplayFast.packedGroup 6 0x4e419c818102ae056c580c50f1601401653b8b1a8eaf048419f818102ae4a443ab8139224e143c857929316020e5c38a83db01e212d4a4e8bad291e0fa48024b0180660f4c18980f1041a2bb602b80988eaf04840c0833f02ae1d5c38a83db01e2525c5988bd5224a20c441984fb0d4617643ee84bf235a0fa4576942d17591d5e090833f02ae14fca53875716622d940b486d309f61a8c5018811235a2bb404689c89407432c2ec84fb0d4612fc50187d094ef12441f4904f0a991d5e28094a70242060419f81570a9e1f84836875724ea265c94d80f32526527a3abd4a916010c3618689df0eae29dc53451378d564d3253bcaa1066229dc38a8aa70d56142489b837507ad29de284854f0fc645b453b86d321961a8ca56475795424b644ef430d861a1d5c19891cb139152f623e8481080612d23abca3f16621d5c5ea94b98d9a1a8c919521982224c523abcb3106461abc0948509297652e45b2927507061d5c3ee911d0f021b0c8c9921905ea0be434f82b103de0b8c19e8aeca977044485d54b982e20e4436d836516620c8c30f86170d463964a5bc2cf1d1d52d687491f2a967185c81454b18c2e1baa208c61720210c361868410a95314042a792070d4652a2186c30d295f0cc48e554ad8c2e1b92186c5010a9e481c35194a9295a1c541868996a95b45b44cb54a98fc6432c3f0853f02d21b4c3e98a03889a1b92208c5010a9e1f8c2ec94a9082204448ae44118a02153c3f0906d295649d430f87e50fba1f8c86587af25b2280c508920727ba1a8c1c893070c2e0f9c5159011235a3a3c24189f120ca1042a55c61f030202f405d88c3118a185c7338e9106e21c545808391260e0b0400f920727ba1a8ca1283e716363a3c241807b20ca10d2a54c94b25b2261aa53c39102e21b6c1b38121067e4a441e98265254d529603f91d0a8ab143c047807f28aa0562a51c16f02da048403b9147288a06b416f54a1892226c2a4ed49f259e52745da549f96a252762489122a3970e4c9d74337866e472aa4dc4830b8610d2a4cc50902a21b1c03385c30451525e4e8937f130d280e51f8a4726fe280aa4ad18b223e4d8aa49c1d10451524615080bea91f12444e4513390461b02067c4930b8e44cc26880cea8771a8ca1d548d852a0f1a8b9c12922e5522e949946907e552262e385c912d94fe61be837916094f469e893f914f5521e1e09485a2ea1baa867c50b0936433aa41c381214e145c86b503f8256053481f87490a2e43a486f548186da45da8a8c16906f24542a3fd21f0a2e469aa3ec39f222d51ee35f947990461b9289dc43f07fa44eaa3bc1b120e202a400f54758bba178c36b54738c7e0eb41455471894219042ac84db08fd51be75f84c71e6551b635786ab162551ae090942ca8d304940c04dbf9b9236e411f8dbea65f15ec0d88581265d519e79e86bd1ecd51961f184b709e5518e417822aa27f13ec89f4f9fa8c63e7c33d8fa4a8c71a1433f8f9aa39f137c8e75461858251726b8c4d709ca0562689cd71097a344aa2fc56d0aea17b2a2ec133021d516e26b84e502b54a4626e929083af075c0ec5459826e0192a2bc5210a66060aa2ad0950a1e023c05e91d10ae615ec1fc85eb23a9514e15284a5241d51460d981af062137867bd8f85097a37828c3c4db230d37b66f68fe3097a3ff2a27c40500c94256047909518594fe61bc93f8a89b10e4219859f07f1512e0298033013151260b78121068245040ab50b7874e42dc8b492a6a88f0a44559544582da06cc164858320a1510e24a8489138151062ad8559094e1c5a914c50507d21a8c03ad229083d01ce039800100e91b0636084cb0d9150fe32092a4a87713eca1d543d8d5e0c74a0c543b8b8e0fa489fd13f0d914abe0b492aea87304e4046833b02bd30fe27d8c3ea3b70eb435b81390676476aa1bc341250550d617482df0d3a0b22444c0bf0305037e06f9048910f221c444801ea86714fc4bd8983130e4cee96a86d302d210fc99d543186f20df44bd407f826e01fc0ac542f82e243828fdc50d0a6e1564041807723f550b604992a8a85704841a0815aa8530deca13c36f28354306355838121815096280854d0fc6432c3d786a317b20444808521d893e4872a11c641208d44ee35586d50c5244eaa10c36d052a0f02a0fc489283b10fc30885c72825506e35586a3218150668729314a82f142c24d8558a82b0fa48b85133a2660fa48e68810a827141435183e9253e1ec422b54118d460fa487c940fa36612faa06c4a32812502e26d8558a8130364324847ea7ff128c2ac84db09be11ec298819aa7fb04fc082801e93d317242e389e8a7f30ddc1bd8a6ca7d3179c0488333045144f6355913ca6b314049ac5333815e4cca9eec4ff24354b0e28492c28f0b14243c2521182624842067c4f9019d075e0d781d6870b0dfc1c24639973618e29d6c48f275902e60fc80b8a7ab18049da44c7846e131a903c4f7240d4b261d192c8a32714248c952198a124862200c3df08012f9629b8be4a7a71b3487350af866242ba8b6c3a322d906760a0819c8fe715143f953cd8a7a1f0a9dec53720bd4ece36a837b243d42e6366838121714dce23f847d08124dca9c8c2a926c31c3c1ea533785d20b7c34e86a4a65b05dc0cd44c98daa132296ac36f2681394672883b7077238ca942cfbb1aee) (ReplayFast.packedGroup 6 0x179636183eba92e20420dcc3df061a488c1f5831706561b4423a81b9066f1ffc4e641b991b2235c55e82a90bce0e4c2f28337039a06ec0dc80810616007c15f851b050a4d96057828a87d70cac18b853f15fe0fac0b486d324d7280c3aa522387be28f6532898487d72acc57f939124d62cd21efc3df0a020c3451e922307d62764248854d0fc61ebc86586a308210fae9b294c7055a1abc28090e30a9a12441f58a94a99715bc16453658e1e4d94a63c501298e15342488958a98f1f943ee90350d3e464c2e183230d5e1404a6589590b9a2542911d2d92446531aa6ad0bf2411531ea6394d3a24a533e5978830a98f4f7451752238e1e488c9b2c2ad2671488e96c85012492488c2a652498922250a911d2d925ba1f848369275298d28f61ef830d147a4b6449c82ad2492278435783ea8bc31fcc9b2852f0886178491154c58722410aa29c2c1003d28f6a6786a325b25314a6b94d50a0253642a684870262285451e838329a60c84a29809113e953663f087e321d2432c89292091429535e1569248a9a7102c35785010a721b0c407881110321df42ec910505ea0be42a684870e87130c25f87cd02060fb402885b9022e1d0c20054c5a5b2454c28f85b30d461404a62854d090e534ca6ad1250d9a525c41854d3a33a28f2a62c7e10fc61f9487485d90fba44948d694c513e9534683692e929a5533e35194cf25b21404a68920d20da43a489294d3a4ea2852a68c5010a9e1abc28087e10fca41b43ee86c3235a0c5c93a939113c9533e96c94cd8a024b742a787e121d244944a754cb85520cf495e54c9839a0a12a63d3dd1415531625f83e725bd530ea5a8820a8cf280c41891f2a8471274a1153e98f9212fa9b0c70f22ad4bce1cb9360a46f07449f443df87be0c32839c4dd20e5486e91b80bea4131b4c904447582da0af21efc3df08ea527490d833125e60ab48b092f128cd4bce3688964a437140490d8a60a5e30cc48974475a93a11d2597d0cb119111d61ef8475165e0cc49784b2f87be11d459782ad07b61c3c9794b2f87be11d497886d1165d4bce9ee94a916a94bc69ee94a915f511d628084750662454c97985b38a421c3c97844758a0216cc1568475225e4bce90d8b1e8b6729942d9487f8e1e0e441eb45b3931614042a787e50fba1f8c38785b30d461a9c43f43dfa5e60f7aa60d1f30d9a52fe85f9208a8cf29eca1fc6a30da60dc4859542da8ce3d82979c3310726487615183d2a2c30e5c8b0520986e24cc2597d4a913352996198838b02e20aec8af836105be06244ffc0a9186d1b461cb870f25e50f7e36883df206d0fae28086a31192208441390e90fba47cc3618375062e0f4a1efc487055a14042a787e30fca432c3ee83eb07be27fc994870f26ca0f6c2e186a3062e1b021f5ca6507d629b4464c6a328590fae38787f307b61a8c28f8531249a3a5a1efc5010a9e1f8c86587e120da121c156812924920f7c3558b2f0d4652a430b8b050dca454c28b851f031e030490e43df825214042a787e5081614e43e783df0a02153c3f190cb0d46481c1f5844f24122322994d49d140d49263879338a06f185ca124a5b867a0f4a3ebc39b07ad1b4681b86a726521c3c52d85b3872249221f5c5010a9e1f943ee87e321961a8c90386c30d7e0fac227832b0b661b942e986cf0da21f5a9c8c39b2721467624e943ea06f14042a787e50fba1f8c351887f90fe1b0a52dc953295225ea43fc3172196185c4a9893d0dca0cac3668a5b12ce262c1ba939088eb1c3c1c883d4861b0c3423a94ad171e04848e9919d10fe2c3c280854d0fca1f7435191ad159a51ac81b519d89222ddc8ce89a4a95b048409a905722720604a55c0eb00664982a4fc54d21c71f94598c7dd232d21fe86d8b31168911d61868475171e287c43f92d9161d30de01e80be966314041ba83af186e2e5a43fc30d028211d45c7850102d606748168b9706ea485a23ac39508ea21fc51f8b31175a1424191839516624016357941492571aac59c487f8a02486c1ca887f25b228aa43fc5010d46401223ac87f147e0e5459886af064648641ca8b310d5e0c8c284892b125a05ac0c281810a421a8c8b8903507ce2044865949f073a438c23a549f97aa50b636694ac88eb05ac1ce910f26a2067c26f84ef09e204fc052870b003e11d4a1653fd82d64ff4816487f8d4621fa9fec19f014a4ff2a16c033086521fe28083950a9e1f8c2ec915d022250b409f813b0a02153c3f287dd0302527ca5580bb017a40d443f8881003d527e4c39035129550b63f287dd0fc243a41ca902d221e0dd48f98b39206a291a939c43724e610d23fdc0c109010c361868b8f150a1c7c3fd8b0f285a2e5ca4ec6a30d9a14042a787e3292f432ca56542da2ae50b23fdc30d0d462e3c3fd8501206f29dc5bb47fb8d461fec1868b8f150a04c428786af0a0214e42a792070fc21f941f387cd0fba0fec8d686bf159a170c81b47fb861a287c1868a85171e1a8c9b187e50fc24b6458787dd21d21feca4b8b968ff7140435587fb23e61b0c5a28375062e0cac15d90671599525e8b6942da9522d123abc4dd24910c36186875715421404a4b942d14d21a8c53b8a910a1e449aa4bc501103244142a6849115222584a47c08f2273048489c542d8a021a8c53b91ad152251ac52b47d388921f4a827c6b7072e)) (q (ReplayFast.packedGroup 6 0xf441e693070a321abca4e86d3157a17241498f9a88c70ed40c682a90c22104441d8411076a0634154861108c6178630f84b58d463a3a231c4110e2a118c1da818d055218440c085e520a617848a98391260e4dd41e9906529b6099401992a709ba49cc25a45e18bca1a7c38a89dd1292414c2f2869f0c2212d472c8dd91cf60524651803322963a0421685e11832151435b881f053602528a5c611089228f44ca507b8066536a25ac4b51d02124c4d749dd8c220f4c4ee8e58a0a716a4812c03f07f117962f294ce88c70ed40c682a90c22104430f8e9108221c5430f83b5031a0aa4308902505d206048a282a701ea03c49fa906f086a118a812c7150c3e060405e9145054e03d407891c108c6414c21a4fb18da61b345b649f193e22afc3ff8af4860f0c2418384f298f7092c77b45e1853617824eec37513ba0e5c55186d30dca208483693ef24ea2802551ca0f06462bfa51ec6d307aa4ad24eec9dd0a2e05a437294c316d127764ee88210dca1b4c3668b6893bb41b487491a723e6290a41dc61f1d211eb663d91f289b3136429a46d18a8a188c05485350db208d22f2c56f20f51786191832b1565146657f8ab306e20a4c7c044638bde4e947434411876a063432681b90e26112c23184fb0a6e1c4c18b855d09061a8c35786c310221ebc865841088c70ed40c6864d03721c4c29b915308960ed40c6864d037214dc8a58713066239b41b8897a88970a8c1ed43d58a7e4aba1a6c2ad069a1abc19f9437297e0f6c1ba870f147a05a436983d5064213ec35185e487ab14fc57894c122490d36156833f07b61c3ca6942cda8a2451a0dcc30d03720aa42f0850102220b34357834d207e457498a87c1062e24e487494bf29c247d428c434d822240fc1ea89d4859b0b341a683518d9a04445ec8c3f089e481a1a6c34d12ca4d844a9434d855a53849788a6c859b0b34225835112aa1b34280853902220d32225c6cd0a0214e4088834d14b90d4628081110662118ca5f434da2ba409422587c1069a52d2166c2cd12ca1b444a942cd8a720444156883b0e1e1eb41ed8a5d05b60b3436986a3204a112c1a88fb090770f5453d45e193ba40fc53381110bc24d84a6f8aa28bc3044453a83d58da65372154c1b9061a0f54154926a87bf121c2a642a982224ca415494cd02224ca428094e107be1466357811123fa4c545178317064227d4048927e8553044499485010d5e14645ec915d262a121c92487c1064220ec41e89470552534438785e08a330444994850129ae14641efc3df22494ca609893630646447c9bc526b87aa06e41868111207e49ac96e8a43224a4a3e41885d9244713ec8ae503f8d5e044419193149cab0e2481f43d583720c341ea92231caa24f4947932929c31c3c1c89384a51f14fc08889f702d21b4c225c5010895488e18681b907aa39549479222a93b51e4361528f861a527494754db815202fa947c33126c20e2ca5f894ea447395408886d1293a1462066c0cd251d1466280853f142a05a4369844b97b2457461f844b0f8a1462154c2ad055224ea72ac50102224d8c3f185d922b90f560dc830d07aa280472a81112446283c0b8838b05760d94598c6cb29b90f560dc830d07aa4b740dc830d07aa142408894db16622734a6fc6cd29bb185c61f4b31855a4bc41e98b3508c70dd423143d582222cc438790bb07360a8c18b83d496630444a6e899516620e1c4e64b318a122cc436981690a7e280c3aa93eea9bb044428494d329b70c5c19893192625534e29f93af23960dd457f8b3502d21b4ca3354c1940620c2598cb6908c747cc1efd0bd22b906e618683df0372118c4ee8b3107d64b7455143eb8d9a1a8c1f59034966329d45988aa30e1e29d41b88e6c96634664598883288c706e41ef830d2982118c96e94d314855366252847c88c74b74a5c846322a5533e2d186a488c7147c1918509026214fc35786170d46505481a8bb1101e204483687cd0f5e432c37290110a2e063c8ce84631799178631e85e0a98f3d4479c824b1d655306a60926b941e05a4369853f24d649d2a60d4c1298e52e45b454c787361c3c9c28994a9830c8c979c5090d5e185c1b88a658d464d4a0dcc3df061a06e45338a6507160aec91bd15f22a52996198895f14ea0ab497983d315460dd4a6041b987be06e4500830d066248dc532838b297f0ab41e952378662283c9118a4325e60ab44a452238da60e1ca5f91f29cab1b445214c5d82a2107472a4b2b969e173455e47ad872e1c3c1ec41b987be0c340dc87ac8fa717341f4913e8f5b1eb419891cb0fa528f619b8b688fa71f4c3ff86d113991f4e53289948f5b142429f8b19130a0ab45958317067a28f45598aff0b9a01a40b486d32412208441488270f5a1f7436384d1084a1f4c2114b2b87b60f4c3878375166a0cdea6791f2837314241ef830d03720cdca57853f147a2bfc0b486d32412208441490e91656317459a4b2b96561f5251ed1530b662cd498c89318d46488a19bc181017602f4156831706560f4c1ed83750e1e0cdc23a912f246e53548f98af1126624c451e549783a2007a91bc8d911ae2af451ed237003d0cde55985e725be0244a3141b987be0c340dc8a3d130a0cc4a4b83371329525e1cb870f0d6e4bcc3848fc104ca19b49c8cf41048e3f42595c43d087e1fcc59552238d9a) (ReplayFast.packedGroup 6 0x162417a85df0f0604443a79378a56b06e44988b0d25e62d0c0b888ed11d60dd41c48b930db64c1c85b83670586137427686b504661624a5d85df961a1abc47688eb0a1248948b8941500ce0f9c5ba84370bbe16841a2927a94cb185c53249318372142495a916d17261aac49852b583722e1e5a187ff17261adc1d68b86a2d31c148b4870a970f06e45a187ff17261b4c9048829256a2e1c4d152b583722d0c0b4853f0fa92e1e21e843f170e192406c8709256a1c7a9afc7910a2e185c88c472b8e561daa9aac3290a121aac1c0932f101e4c0a997d06d21d251fa994c1cd13dd2da69948b4307022da2994c379070e2e4a98cc37d15fd4ad631e94d89863148461852af943a0de4507434d865252020dcc1b9069a14dc286915502420cfc89c942f02b643cc0c08033026e511417182df035a16ac82885830d49404630890108b7f16fc0ec527f8ae215e42f552738af2160c35d9464a4d706bc9974c418b0615fc1f28c408bd315c42bc85e8a4af04840c0913900660cfc8cd94a2a09f0484a1b94488af715cc2bd85ea844b15cc2bd81af035a17a4112434d83720cfc090834d07b6060489c926b076a49cc186861f0c2249fc8149257096a529c8279434a4ff3f4434f86bd05d2408c10993f4a4af1844090818122720cfc1ed80f107ae0dd492b527383720d3419f844aa4db13ec936521d867e48721a6c1b9067e0d328a2c6af26250d360dc8121227206041a68715294e413c8a2803324d650d410984b5037e532c171526b81e200cc00b80be896b084c3ef434d837204841a6838d0969495e3d689cc979b466c05d9146896b52fc25a434d8e1e1a8c0dc8121030244e4019834d179a4872924c53f02d21b4c5014bcd817e185c1ba853f0f5a2da427d81690da628f45018393087e4c6459a8bcd0262190406f83fb0e4d12d60ab818120f612d28fec08f26a9477e022927ca31315b42ba85eaa2c700eca6d442f885e17ba8aec16d059132960a48ca4a25f4e6c1704fb187a60f6c59cc39b0e292cc62b6856f0dc12bd67678f41047e3f0230ec5730b0218724fac56b0d7527a60be85348eb7180411a4757a06a1d6c93a45e58e220e443ab855a83731a8c0dc451987b60f4c1c8871485ab0f6c1e983970e2908ae21491de837308ac28c82d50372184459c42d595ea14dc0dc86110c9a04442f291c1024a0b5416d89e913ea05c40c380b71f620dd41c587ad16613ec61e98361015252424f4c71126220f5c7e8902313d20e5c2e385c906462ab24fac61102223a1c2e489f5187d2bd60dc861115ea2ce659c8e8e966313ec8ae8c3f0f8e176428987b31022117422d83e90906495c5984af5837219342f282dd0c22101457a86111cce380c1258e3e880b0cf42024519845606e430885191d1e08ac59cc1b91547193430f49dd82e21b6c1b345198a3208ac0dc86110c9a17948e082db13ba0e6c11581b90c22146432685e523820b6c4ee82d502224c1c7d88a0f157a17241958fcc93bb193438a83d720460dd42e487ad15e1146611581b90c22193428c833d045606e4308864d0222179459c8405072e0e445518fd1079e2772551caa31f631b4c61f4b398e2a3a4256ad3bd09462b52239c4730a692cc658f9035145d101614d83d283731a8c20283b5031a06e45988b39062e044419891890e223ec259cc3b5031a06e43898b310d463a5a202cb31076a06340dc840516721c443518fb18c3e52ca59cc111080a44bc7d88c3716724622897d4df148d30de1c59163225d2cc61da818d03720b6c2f082db05aa04940888c3716612ce619194df16714626495931496630ed40c681b90a6e3ec40b881872312536c5988368a31346247d8c6171f6230fa81dc4df09ba0c44a289496986f0b6c202c3b5031a06e4389844a81031014040843693cb014c04a47d7860a4fb474347ad8d9a1eb2208c3e9145d08ae11586170821178638887d688c70c1472c441188221782115c4630a6e454c208869f0bca06140b1853304560c5c19e8331238227943088e9107a20f3429b915307b21c4461b85c91d0d30de61b89f519ff13eca4e4c378d5e1aac55b49f18ada15f435249e5862e14dc4f287110ab6137499c83cb0e09279627d853f1f6224ac3618a03102124ae357892a8457118c29b818502da060420885e522a608ac14d91c10fbe4cdc16f89f10ada15bc16486112396279457ac3cf1d2127960c0853722a606dc308818502de0f5c38889e515e927d636986cd1585279605f8033060a27942e48eef03ee33fa4f2c9f513ca0dc41c38fd495eb3eec79e823f1d9927c629b818502da454c99b82df0ade0b241c981810a6e454c20891c1030a05bc0b185e507ae1c4461b89f10a7e02fc30b803323fa2bd481d832b070e28428fecfcd1d9a07ec6734c37a66e15bc29b818502da454c16f91cb05910c166ec8149194508ae29b818502da0604208915307a608ac3ef91fc845705bc0b68305186e00f49de822aa3fb4cdc16f856f07260b2261bcc37060b4cdc93d82df044a15bc18282c8a29715b411a503b9f62519c57aca4706562bd2115c22b035a16ac35285770b0640ec8288079039e08a2115d33724f608ac2b8857326bd207e2b693368a33187c74744b5a6ea454a231c4110c3e0ed40c682a90c22118c25a833d09f61a7c2f291c106620b3c74883170e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x251c1f486a30f6531764f786170821304e5cb80c30a6e4d6c27d8c5d129e250c1f486a30702304a62ec53726c1304e8f990bd097d104620883810d9a47cc41890cb06e61ba2208c4fb08220dcc351940f0dd52f9e35187ac972f030c4a08b6d818614dc9de8a1716da287c30885c7172e5034a0f8a1a972f4ef450b850514461aac36686a328f52db606193bd142e14144f793291445260e3268b6c905f260c80289ac8f87479491247b58e1a1e8e1d392da8e97142c201849b08651cbea4283c8819f0f8c84840c3819e030c351812902e214dc0c2811117ce1d2c22ed0cb031f0dcca5840cf8186033c22e8537218e142c9de8171025214fc8b6818f13491b1e3d790cb24a1063e284897d0d5e0c8c35186c7031d117606780c308ba1e8c326850b277a05c429b853f0e2e155c241849b0d561f0c4d086110d9a044496087b48d8f120c582445d819e030c363832b06460c5c28581710252142429b853f08ba2c3c5558b130d46537c25385e70222062414f921307f610c4417905305d1117629b8317277a1e8c15d817129be04440c4845d05bd1b1e06780c3025214fc363946d0e5e142c094853f0d461b340c79233094e2c3a397c50b172e129c351818e8d8f142c29b93bd0f461b1c25389a48d8f1aac09485090a7e063c34f8c1302224de43a4874b0e5e1f342ec881b07f613048da86c698270aec0b8818905ce117601e845c831f14240c747a3a77a26a20c7c18f0d860fec3d1445d873e486a067cc130186033c22e4b058c221a8c98986c3293a044440881890f5e02dc95040cf8db645b40b885370a82522c0c281110c2a033c1918b05160d033e28480cf228a2c1a067c6150a1214dc0674c13818611748b68c1318ba0c8c4be4c5d818611748b68c13133a1424802897c982714244f78b77161e1abc19194148f871f0c4d44b058a12124c1f49201182645aa22ec45d0185264e19981cd28f911760b88537030a04440c380b713261a8c22e4993a9be2dea22ec9930a26185c1f4922323fe11724c9c5090c2e2f6a423c6ab29051f2e24d84030a164b9c867460f8b4a166c218418f8a121b0c40888190bb21d3c25f91b902a1030e0c787cb0186183c58286a30652520462e8611132642ec1949481025225a442394310bbd42ee14b85c9100e4b0a4c9c489132531761949481132d2c1630780c30652520435193bd160a2db6308861f16c30dcc7334b058a122d445b083e90f67121421f84bf08af1f1c3d9861708ad183e30793bd0a16126c19494810a121a8c32492a50a5e212c4bd922500ce46da425c6b7075a1c2a307c0c30652520430787d8908f0ccc30f8e588fb3263ca1d89968c1f14dca0640c38a6e27bc863935b0185171635b83ad25c1030e1949481025214244258847131e264c35190bb07d21214a0a83fd087e044c08a84bf227e1ab435487c70f8a17143d9922708ae030c062860f0fb11f2e9aa832929021f2c5b6943b18b91f2e582832929022d543e584ad26bd31765aa8b05a77a4d7a3e5c6a306525204094850907d2505425f913f0d5e1f2c2e68b050e5e2b0c1998c5ca6c30364a38535f865252049aa899aa6331c349704b358c821a420c7cb3525e64c644c68537218e04a40b489a50d4649243088755147a063c21e843f018241144d05319a63226325a2c6d3168a1a8c3e087c507aa209c21f86e5134218444d2935b8e1a4c5a98cc509241220a43e48b45933a1a8c8a14b35a77a4c644f78b35167a2d14927c6a307d2124c9d487b18f62209c9274b358c2e0dc459a5319a77a142498c8b49167a4ca635188c907d2503a98cc1290a1247649048b7b10521a8c1f493e8a5e704a44c691d913514ad621f8a3ca55f128c9ad50c78e1a1e6283ac0c120892e2637588270fba1b245c4843f147a2d142e38b3c97132e242e38b72a0d308dc76f4b3593de4ae251fc4ad0e2d27be3869134809f013c0b28167000a1d1408b433793de06e419b8a1d06e6185c51f8a01063a0df409885de947f0aec8b68a430d560e0436687ad21ae28fc34f831705c52bc6357831d0d85283e500831d0ea6283a51fc11124461a8c86349ef866e06e450e8a0f255e2bc41b681690da64824410882b20da1df43c4879706ae0d5411682b113de2804357831d02620be4a1083c1032e070451f828f018218fc14349ef875a27bc18b832726520c2a4f7c3ad06da50841e08a3f051e0a4431f94c913dd2bc619b8a0f0372287452194d52765235e19487dd223a1e048c9903517ce426417a82f90d2e040c46b4765834e012c3b24a6586f24c6246bc2b920ea069a19bc509066e0ca446b8af103720de41c0837d15fe2cd485b86a706e6299246bc8d7066e0ca4578c1290bbd235e19b838106ea0ca40dc88d702e20aec8b683650e320dcc3658fc10c2e1ba4199882b15e21e5c5b4c2910791235e1bc8375065204a45b488d911ae0dcc35b861722d21b2c374882910561d3c3cb90990792019c1478291052a2af45b28333039a51d41144b8785d2168c99b49318d461b9a2efc3730bbd1e0e3c885172231177e1e1935f214d0cde0dc85df06462c341958acb062e1e0c15d916d172641a419b47838372177c1918b871619177e09481b912622c349798b43256a177ca5c8b928bbf05c458686af11da23ac36d83a7216e4c1c1b384dd09da1acc35a82b10466) (ReplayFast.packedGroup 6 0x64c062850d0a6e156439d81b90be2119c8aa942f0e2e51b425687b10d92263436a86f1249220c23d8c4ad13511b261c493e288cf17c40c980c50a1a14dc2ac873b037228fc36485f1018a064c8aa81b9031a14dca1783b30a1a156439d84670e2e1a143458317070239c472886bd2181119e36487b10be203140c99155037214dc28685590e761c5c27d853f09421f1c41786a3255a1b3489e846724211f1e35584fb282a25fa364c7b10be203140c991550372063429b942f076604849fc87c70d920c5c193831d02ae2c7c55b808907d20fcc73747c78a6e14342ac8a3f0e751b262f880c5032645543d884fb13161abc36447b18326031429b85f10a1a06e4a20474387d21d0a364d415136917c60c980c50a1a14dc2ac873b03721c34364812122aa1ec418b81570f8e12a4a1b80830c3e17c41f987d30c2a1f641f485c7200d1f66583832115891f4e587832115991f1e3d88193018a14dca1791550d921cec38684fb037226944be898d0d461844190880716891ec60c980c50a6e50bc8aa81210d921cec386850d0ab2120c0dc87c70952128ca1b87b10d46185427d87b3167a0dc45c447b18d461ec23e3c4fb134a25f44c686a30c221abc369949c8f632ddc3e98acc8d931a8c3d880c503261cec386850d0a6e156424187c70f660484a1786c9062e0c740ab87d9116a22dc8fd897e8fb3417ca0b94328d93064c0628537285e0484286855909061f1c3d987b109f61f6430886c910260d04951943702ae25fc42a885301124144a1e47d98326031429b942f024214342ac84830f8e1ec439d870d09f6417ca0b94330d5e1b0c40887af219640423e3c7b1018a064c39d870d02421f1c18b831d02ae261c46288c323f51f1e0c980c50a6e50bc09087b10e761c3427d88250fb250dc3e387d328222afa3e3cb1b15b22d441be87c68fb313ec4d894110fb1209629b942f20be51ac4c39431132e25d43e3c1310f8d204e0c980c50a1a14dc2ac896d1576317456a46c9852e172436448078a6e50bca35941715724ad456447b387d2171c3d947fb8a6e50ba3d8c0c522aa064a3a1c4fb097d1b2640386c888470e7c0e6829f05150bd6090914c832f41b4098816907060f540cb843d0ff504be35b83a3254d03160dc812f134613ec35182f512e60c9c06287b1130903160dc812f13460bd44b983270d46064c06291790912265217ac12f0d4613ec0c984230a1e102c0dc89a3018a051c29f809323b62614357831d06fa04c43619171101e20441f3877d0f9a176417c82f507f610cc21b85e7096611843a147c78d5e0c9c1b790f91042209c415877d0fba1e5c17c86c103d20f021f8c5a507e11ece2828b96884704bc4d781b91346108c4b983270d461f4a211c12f135e14140dc89a3018a064c8ed8a2b130904be0c980c5025e108c3d9831702424a6a3d9c1930242064ca1b90950f66143c03f808f02e21b6c0c084e723a11ece35184fb0326143c04781590272461c53287b30d5e45c436183e7102210cc3d790cb2492120c255901116c91ece57f944706de185ca434423818a04bc0c98423062e0c74193872102424a0a390c4fb15ae2acca0891791579108e0c981210d4613ec0c98423286e45b43908b190f630dcc30b86af26a51c86a0a83e90d5e44fc2e68ab28847064ca1b8423169e2b5c1bc836f0c2e0a44a43442387d25044595913e87ff0fa47f0412f832606e447588ed024250dc565812f02422dd427d85cd0d460fa425f9075227e1f1c26883170f56108c0338156866f428ca1040c5818a0cdc39089cd13921a8c1ff472183262e4c19b916b02420314a35945503010ffe30887b0866f06e40c988eb11da268c19b812116ea04be287808f00fe47440c040c58372064c0a3853f172645148b5850f2176216c42e89cd0d561b343d984fb0d4620c44198835106e1ec42ec8a030fba1ef485684bf098605940b386bf07ce00bc22781170b861d044128721138204bc1ff80c5102542ee090850f011e12ac8c38803086600fc85d516ba00a2ec28a2c8eb11da268c5ba808f0a1e048403f91d121770a948fe4b9383721c640c98b93066d42461b993309727102c1f4948b06e63f8a19bc9a317261aac090943715961a8c1f485cd20e9064e0dc8193066d41d627d92b08aaf142c24d8556a0a71adc1d69318972f12fc3e385d90f5620448bd4b058b921b02244c36f06f243e48ba83c28823182c223419388224ef45cb80c30a6e13ec3518193128e414c4a58611091231743d8893f129e05c48b68b051279414e9de8537218e253c802c38106e6506a0c9c0c308224ef435184fb0a162e5c29b849b0aae40149ad894b0c22064c49f916d127a1abc18e949d0d86145c407906d2065064e351816906f2492451e8755087a41d40c950058d4613ec38b894f0d561ecc41888330bb21f7425f86bf07ce170c4124c5d8c224ad2582c6af063a2c12515c6af063a50523d9c38123e51ec61c087ac88232e5c0618537145618443d887b318ba289c351843f147a282c0b8943d082245b44fd4c5d89f618442e3849307d21a8ca09929f0a260dcc8f447b189f6250c1f486a30b8e124c94f87b08f671ecc29b8be5281a1c5a609c8270fba208483686bf09a64322515c7b3172e030c515850507d21a8c25f87c5104e063a3d9cb970186304c27d8c5d1286)) (q (ReplayFast.packedGroup 6 0x444407848322a643a428f8521224a28e42d98391146a4a9c1b3848f04fa11ec518479b809e2d1422084690a2213d40c680c517121ab635189f90d5e4c548b88825272a04442278487061a454ca4e8a1b0a3e1b343f98a2288d311a451986a98d4628344fe86d30d5e189e1b8916488d3144427a8b9288832d1428884f509be13740278e4d02e22bfc2208b7f164624444898c5d0d46044481a91530302203c29080bd017643a48928bc307224c1c9538367058209f413b801f00f6513a220c12908164d8ca4a87e10fca1edc3ee911d02a2019c01286a325b2481c36186c1117222ec1f3859107de134435686a90b8610d43cd84830956127c2b48b251642189c22084689cdf4b645844ad982522b62726cb4515fe2e5c60f4c5da66a2c8a60fcb2316b21b4c3518371235640d25cbd3630fc6432c5cb86d306e224c25cbd2d915f92d1627a804f168a2e5c8b690af1446287450c86ab0d9a1a8c609d171104a113ca4e4b97968a013c5628b450a2213d40278b93831a031451e8b8985522dde24a8611284928f60628a090d46492440887e30d8615443558495090e288c1868a1b0c2e1fcc21e8a3c968b13d40278b4522da42bc5a88b8516fe1aac35190ab26c52d4615d80c5292a04442f8c5f122a52d160278aff165752bc5bf943f167d2c6e35190b295ff04a428884f5018a2b669b187e50fba44740a8806715931a8c90390370d820f9ca4d4ac5a95e2862561d1bb06ad28ae1998aba941f482459e40cb81fa04040658053003d281e27d930293ef1414a0a482f89f61a8c578882b904643e23c9c50525111dee27d86a323591de63518af08e5b0ef4736417982f25182390c0890246055a244c51f208906560e69472809f0ed40ca804f0dda2852159c6a321f1013e244872d0566051c0ca804f03262c8a244c72d032a12240c98bc289130acc09082b30e5a065424483270f86143c17591db0e422b82244c2b322f21cb40ca86a30912290a396c2b3032a0ed43968a1502421de40ca83b50ef61de4280854f13ee1f923bdc317252242da3bcca2b02421de4193831d155250dc4bd477986e614042a787ed0f2e06541da846707860dd43518c31105645a2396c2b3032a0ed41758a2b0f2645e415d87191c9a051c39681211bb51cb63bc81030ef61cb408b802f240d1e4e51582b30a021e4c89386a30a1e2d5453b8b5e8f2704840ca83b518621bc635b83ad22d10ace15981950de21e4c0278a008f27064c591850906521a8c1b9882e8de30acc50786f1009e281a378ca0f0a02153c3f287dd0de20acc5628a650f26481c4f183e715924f744fd92df127929961b98466941f1bc40ca83b5141e285638c8852941f14042a787e5065227de3ee8793832a0ed485b86a726051bc6159819513ee283c0ca8a650652520457f837307861bc43c949f7942a013c51589f6942b0dcc50a46f182521bc250ac5010a9e0ca4a4087e32196119c57e86170d461baa159cac5032a0ed415983290a12520450a8ad90a9e1fb43cb8b1b0e3239741998ac306e62da258dc3290a12153c3f2911d1636462a56cca15065252040ca8a4383262d6250ac19515b2214a159cac5032a0acc52185010a9e28ac3f18a150bb2488c58dc1111862204a515c5010a9e1fb43cb87e321961f843c4816906f20dbc5154a43832628ca159c2eb158a06541a382bb1636455c7268a430a02153c3f185d9240e488c01782b29637065456cc3b50e322b5e36d881295ab0a541e24ac9809e27f2562c3b5032a1c7c429c3731cd917c61cf915e832b06542f8850d028e15240279155158a1a8c87c8489104220a418b906d0f9243244299222958b064c57e4a2b8da60d5c1e2885d847a1ba20cac7fb0be1013e35184fb0a7e1abc18e837d02622bc48b89315101e0f74017906d0efa1f34819819526f6013a159c1030566421408b485b85220a544ba481b87ce170c89f47c3866a42c22f8d0050be11d660c989448be317c43e38a39065252045018b5e8e070444319c53722a517c69ef87c70eb21c3499f8c1f0a6e27bc9ad855b09ba17c43198a2b09f614fc42d812929022bf43e18b4a8c671b6c0b88703030e14d431980a7088d17c68b685f1065228341bc885c8be317c4a4089908eb31f1c3ac881b14570c7419489fc903714fc42d81290a1252045018afd244a479440d4a038a6e05c4a5d818490b714dc4fe85f10d5e05c4a0c47598f8e45b43ac8329146a28341b786d31406289428285c70d46216a3acd16d0f8e17c4a408b5b0d461d6440dca2b16951d662e386c110361e5c1b98295079117c6506816906f20dbc2f890a70f261f7435187d883231d640c84abfa6b618f4250851f0a4211e42768702957b12148944abb839a1adc1d68312884b14042a7415f8d460ff42828abb0d820c5c0ad815f0222019c91190c508492aee2828811102e17643d59223231e04440338158947f46943604a2ba77a26424e0c9c1173e17345714a03a77a25124e0c5c90b8e2b4a475c3a7260d235e194917690bb0eb473b485b98261b9a429c12723411cbe1b98613052a1cba417c37d15e241841e1482b8d4e1adc57f850126992096280931c902718fc4254807a306206a3ecc4cd24851f4e324884a8f8f15240c947b18c9212c2378c6af06fa235a2f8c37922b5119e280831d261506e631e812e8327) (ReplayFast.packedGroup 6 0x5c42734a3d8486387a519c4871d09288e70481dd1c2d280618e8329140107460e88064941f1c747364a0d86da2b521e2c80b0789280e26d847a8e5b1cb4722476d8f1a1db24fec3fd27561f843db927693f3064c5704179823605e23afc75f034927ae07b81010182120c235491187024fe247cc1e7278522ee14b85c9147d206e1db83bb1c69200e05e94688f5b394472f477f847e38ba313c26d0e150fee090943682bf036494340838a421c1202ec05d009e14fc041862714321a8c27d93bd16e21b1c5c085c702be2c2409886af0d7e203c87487cd224a0fec1fe8b8516fa128ca04415f9702171c286813923ce143424184a302be2df2363c50d095a479a210c3fd090a1082313c7c7010510e61d39042882708c414642ad8e323972062c6cd0d5651ea02ec083018a01740a3804f055a1a8c5b693bd16e2187c2e386131d0e48b474742cd86e20af63098e66855b064c5c040cf8a120c8c3579344818b031402e804f019e0c8c0c98b08819f020c02782bd019d0316041804f018a033e4f782ac818b01740418147009e1ffc06782bd0656064c06242bd809e051c04187ff1406033a156c0c31709033e5b68b3e818b264c563405d8a920172041c2cd00ba0314067841312262444090943722720ab461e8ae1010601dc5e680f116b20dc482882bd28ba0f4c0b486d316460ac41ba86af02620c843bf4413859a0cfc06742cd809e01740628b7e81a7104c40c405d819e048402e80d3019e05c48a9852109ce0ab60c0833f227205e45e640d380ba033ca47805d019e1a8c069833f227206040788fb081a7140421c854d0fc21f9487487dd055a140419f943723360604a5f83db01760dd438780d323e60b3457391ad165110e624182ad067e50dc89c919b297e0f6c0c080eb06ea1c3c05d82cd0872122c0699257030a147c9058b2115be2efc5ab86af06421b3431340d388ea034a21cd13900ee020c0c0833f233623e45698ba3169641445e686ab0d9a0dc415e916506422c52166d13900ee020c0c0833f2336140453b86170f5a24345aa8add20a22f3492482bd102246b458f40d3866a04e40ab929105990176067843902e21404027853f024250dc8a981790a3e14840c084e7017a02ec35185f100ba2c244738ac70d5e04c419091ad228e473c4129171101e05643e6850f081a2dc202ec0bb017a140453b90370906121c02e880328a901765b988e3003e451c069840900ba51622f8c1210be110e6067804f0a020484a1b86a3087223944738b3f158e1b4c1b886e71052209c88287dd0a9a46b42418b09066a449c23a929b02ae136c5b89147091611145be44398d460484280861714ee52a4a128b3d0906143c047929b230e10cc21c831710350aa6280818d0552184424a854d0d8e1f8a354d28f23e511064148413a20a10921c5c531030d0d461b886e8819f013c29f80cf062e110435484fb06a228cc50c838b0d4627f4357832113d60a9c28c83d329c222e41ba8a39144a1b34956882d081a104c83a4351809e06340628b89018a1aa427d8441019e0c5c02786a314ee285c1a887ef13ce22e45bb830c917302442f392df0556518a1a8c04f22da17c41a88a228d53013c06784410d52286418b88b9275e0e6c50689fd14721b4c3518371224a4bfc41848b9809e033c22086a911762862354c441009e06340628b89018a52a45044441819e0c5c191832b0d52110445c838b16462abc9b182a70fc214641e994e106ea4cbc59448b9809e2dfc58493630fc6176445c44418d52033c027818d018a2e2406293630fc617641958323009e22e455593dd2446481c583814907ce110245cc5f10d5b044491145f1857617c2354c0cf06461aa435688b9164622ee18b91ca91730c8c18b93630fc241b48e588b927de2bf245cc375275d1ab602786ad16fd21de08881808d5b4d8c3f190cb009e1a8c45c46a9819e013c0c680c5171203149b187e30bb20cac0279249240e4f749118ab907ce2cf40a48441a5be024438f8ca6819f013c29f8441019e1aa427d86ad146621dc50c887907161a8c4fe86af02624c548b886c3104a04441f3880f0906060487487cd017a02ec89283fb081a28e4512839108664c1c03d94528d5b1aa4067804f031a03145c484fb0d4629dc50b86ad22da288c3cdc6ab0d9a304a354c0cf0f3628cc067879b0d52013c0678ac50f37033c027818d018a2e243cd42d586620b523cdc0c50a0228f43518a77142d033e220804f0f3622ec4fc80cf0d460e2c5918c5d206a0444407915321d244945e185b307222f0430f93070c2652dc9d7438ba2da0e2c19894bf0e2a0f5a067c1710a1204a49b194950fca04443ee911d22a606040a88521017a02ec03384e7141e1a8c96c92070d861b041f3841b0d56170c58a8b29086e0e4406782c1260d283e15d838b22bd27e62848b7f26c61a8c73787e522da1f749668b8491771e6c027818d11760aa432686110c3e3a4472c8e67079a1c541e893071c7e0b2c1258e0291771424062804f11764f7496c8ad9160d22ee2848b508f371e6c45d8c1f0f362e5c45dc04f165522e659f86d306e21b9a3cdc5090252013c0c680c526c61f8c3f290cb0fba44740a8806717122b249ee8a0e88d3121c5a04441809e136c26e84f5168a110423481710f3627f45198a190d5e1a8c98a86c3104a))) (q (q (ReplayFast.packedGroup 6 0x3e8c6f18f9b1ede3ddc08186bd05de0ada380c11700b115ee4ab8193133d045e09092a880b304840c08059024214340ac873b0a8a045c37d857b035a00f43b091268af7151402c81211ae214dc39d81170df6029c8aa942f0a1a05643808137230e046c38692890af609e40c28531090229645fb84b1017a50025fbc50d02b204dc8ea8c2d007e51da52cd1c105ce08d42be82c88af7151402c81211ae214dc39d81170df6029c8aa850d02b204d4380813702361c349448a590af617bc9f2849b01d20a1a2bdd28922aa0164286811b0242056409b873b022e1c043888537285e04d42a28d710df6029c52c8157062e049c386857b096203a48ea8c2d007e180a52cc0ef017a075e0eb82868af7152424d861f14b215ec37ec6fd20b529665fb915114b12fde3f581d90aee0b245fb5151959e45445604bf78fd607642b585770d4a0b9a2bdcebd24fe3e6a238c5450df2029c2388534822f01642868121230e4a5408d91550a6e50bc39d870d25120614299870b022e00fc01e80bd0af610dc3d8457ba38216ec17394cb0bd5045e02c81210a6e0614299816f0a1a056409b91550e761c342a291470af6045c34f82e7035a473c3b0c571037d045e8aa850d0242056409b8537030a451c0ab81471c62375471e8e431936040c16c8025022e37d43a281fb0ec247f23d0c7a10e7201b2045c54517ed016695581110a6e06140b792ab0222060402c808b277a02fa446c16b111e223482852ad8b9626ca4e0c13710391bf60c989c080b34aac088818125121cec286803301e644a404c813700b2015c2a28c070dfa13ca955c1211ba949fe1218f308dfb1bfc37e828a8c071cec2a292ab224e1c04301457ba4fe15ec89352ab826604dc8939477035e0a0a893c537026e11cc8384603835e06c4143447382662b22238c60308e2111a0ccc19908e53ade28694389d5703b40cd44c79d561b142638f289d573adc76c823d1d552c0609c833f224e44e461e84dd160141f67fe86bd1fe518d60fb81eb1d390cbe31a92a4856f0cbc83e82b6a54304845e6529fa55620a294ec713267d4a6e2208350a21f04949fe439d873a1c3c97084f1221d485e27f84912412412e825854ca3f7140490b50d58d9a4352406c503101a47ea94bd2750da60dbc8369108a51f0ec48e952898a1a479a943c501240a4eca93bc3a123a5476e1d591da866f0cdc8cc50d5863643528b5cff91dbe090c7a85031a5a61c2a37ac3810dea467a728c4e509ae40c240dc4870a9a45ac3f047ad8f5a394440d8e4ea4e30e3411a5257889e10641f752518a1a157a24cc65108ca12623bfce090efe39b2921ce211cbe0d241a98e1ea47f399c11f8e28a44f092470f4e2186920d3c71040618f0e076403084f2a44b096471f521ba7ae0692008c01100120262909c465136d48360088009012934c69c3939904ba091c6985201897a3bea6f7c02d006237ba215c42b0bdd0ade34b82b68edf031c39e876ea3fb164c0d241c985de07228fdc31b22b147a618d9326a3cb1c4c98b417382e6066a8edc14101ce06828b4c4a322d147461d591d2a397040c08b51bb83c207cc78451b999ea106c7f1400d8032003405f517788861202703c5012635159e703917683931da43ba81c90ace0ada2a5c5010b8e152c85486bea36f16440d383ef0f3a1d9a8dac5990ebd42ae6fc82371c3d34ce8558d32a35b4d9411a504182ee1b6c820910ca34b182411a51a18a8e05ac67e51958a021532236c7b721d211b28c1c50906521b0a8bdc16b26da49840cd517980ae081c04d51779bea37dc0ff8e00a2eb05ac0cf50aba15645d4125824d1b1d45d68558d6d04ae4e9a855c25904b6093c6b34d33a2ea42ac699825d274d42ae12990aaa2eb3afc69f82511db1381e70381f503e2395a703ce3d03f238ca6e8ce071ba212f46fe42f98d620be28b5c53b252d13461da805c88df1adc385446d88de11b4268923ea2d3035c9ff851f0a4611ec8adc4ef033545661bb915aa29b18a47464bcd979a0b8a8a4c71107ad451e0b89444922324449e8505f8736417a8a2c4f7098544fe27b84bea25b13e4991512981d6512a03fc50f00fd053e283814ea23f04ac8f250dd89f64892862c53d255943069388708a1772e4c2a64c2982d243a483686d5185142ce1c086290de942c69f88364a15b04849be50a7a1a6429a612c3a7254d1bd683690e90de61bd428b8c24a157095469b50a78fc21542851d11f02951ba636686e895ab0dcc56a50758a060c6c985505f8e1e4bba81bc50325d1404694e88369cdf024c737500784963bb27f0c501265e48321e3c291078d3ec61a080930bce39be28791d502b90c5626f83149cbb1b2c8484e4d86e63fe270bc61708b533f625b92e498bb091479c4c1f86e61b9a609c32716092f3697182de972f3fdc7a7823d1f092e4e3f190cb06a12e26406948c96ef1b4c5b6c54f20961ba21a8c6d30c260d425acc37321652d5e2f3843096a34e447e04b4b9f823f4412c8ece968b174c1f78b3d8f3a1fda23ac11d08e92cae35186be96471adc0e6828b16434ccc1424aff8a86101c570c58920aa43722edc5db08690b16162810e95bf33f477481e11e352b7614e915895b34524261472186821c82564c4e5026e44b2562c3350242055a55cc5c92329046e099811b02b127ae05b89ea89cf) (ReplayFast.packedGroup 6 0x38641298e1e802328f46f980370c1a084c0cb80f1002202fa0a9c05502a60252587c1e30b6a01349dc4197832e348c68e82471a552b7e6f98e03048e37e2564c4bd1cf92a2e91f8a3d84b228f20ebc5b503ad29a601b8c3294b329646f982571c3d296612282411bf1175666985d4947f3a1c20d8e7a93d73a3c9458e86832f065c71482451ccd065e12e9226814f029c0cb88c304a223be11d8e1e9187348c11c8d1c832f029c0cb8e18903315f431041979a3e091471a40a7814e20640cb8239215520660538e191be6092c70f40a78ea600f42d380a710320fe471148198ea6169c40c89f10c412066053803d017e1d4c7168c03180a02ac0b785a70c4217f429a817f097a374a053c03d017e1d4c2d3881902fe230c11c8c09180e029a461c5a7181a303c053d087014d20663a985a70c4227c401e927d103238e411c8e60903320646ea84bd1c85206611c87d99bae12f473547538ea61f6471482391ccd1f66129823d1c3d1d4e70c8e3f048e38d23a7c74f147213ec3518753178640bc3f187e521961f7487c8af116be2ca493b804f15351d4e3a78a39009e2a6c28681210ff61d4c85a474f876a0ca428486a3009e2a6c40c8b5f0ea643e44778829104e2f0c3a787c90fba230c25f87d90d822e8c20d909890332e144f58a390a120ca486d8b290d461abc81a9313103204448828633084a2f0a4f5d2770ff62ca45e180d38d5e0c740698a06930f41748df48ef8a922f245c2832905591d4e5af831711de2f0c4c38a9b29021d4c51c8335165123be1b786d3205e23bc3f14987862e261c8988b28930f1b4c1b791590f2223be86586e70d462f22462c4fb0d4645648308af09187142c92d88b18e2e4342267c50b09364bb4952418390621d5436a84cf2191025e91780970066060a446c0d524a5046e1c0811a91130e04614836f233d11661fe843f13d61162289c5010916144c9d887b70fc21532289c5010d56144c416485b826a18123d9c31d22b11d862a3912b24e51c8627d86a30d56471237fc6a324051be69a390c08c4f141435192b2877f0efc85291028c0b035482b4603a05a09b482b45d1826a415c13691d286d70dac5878373164a187c30b8e66888f1814223454587d2185c73d44718e76002438b436b86d60ed459b830d16490dae59b8549044a29a40c98b2485cb05a486c4225930e0e6446188c510060322110c1b3035e0c2a10fc1770db60ea41b341b5836a3a7c0f78ade836b06d40fd8ade83af071c66985d083333d5420d8ccc832f386471a823f1be906561d880e70e1614bc299848109de068a08dc6cd06e6453c90f40dda51a09e49a8407f839a065431f8b20801301fc39d870d0e22002408d850d03ad01fe08d8093251e258c39d870d0e22002403f811b01264a248aa853709de50bc4cc89cf137a262406e92d5096220843248196826706cc0d8836a8127024c08d807f00121cec388870d251e013c8aa8537285e0a3c06e86a314e62a5c5318a8b06ee0dbc18e85c7147d024e944819909361cec2a48193023601fc00484830e1a143429b91550242024c9478133063a087c0ed942b0e42045c1068213068213bc278861f0c2e19247668f111bce3f347e780df0b2600b490d88891b8a14cc313421f8236002439d87110e1a0aba0ebd42b055d066639d870d0e22002408d928901ba12c2099ca6114d21a8c3d9411ba512046c004407f80124a2403f811b81ea30f203fc07f02424554004873b0e221c34157834128d6045c1068093023606cc2b9858111c223bc458861b0b8e184c7d78fcd05de3c8208dc0090e761c4438682af0a1a50ac09984ef02424a8c390946b251e01fc94485490962192406f801f111e064c473407fa2aa14dc004873b0e221c34286928911e60374588942f168e2e0c258807f150e0abc904864928562084277819681bb51ac15740938bde087c110815680ff15140b591d3026a066c06e86ff0df6066407194650976046400f81830066056203ec04f12a5016644c804f1269002602c873b0e221c3428685370a8a0484004818328ae05ac03e807f01260d04a35872125460894828829510c501fe0909437052a0a44579804f14ad01f6090854900fa50dc03f829317022a140c98b9480ff11c4527407d8242143403e834128d650ac390822510a2449a004c12100b21cec388870d0a1a4a24004807f254604dc0ac80f32252415c03e80938ec2216c4a840098a1a1cec94485370e1a1c4402c800902424554a17809301de50dc07980bd02b2046ca0082e5052a180c37c81d68c07016439d870d052222ac30142e58e761c340908093286e02f438880590a9243cc446847100ba0a4c5ca40938a1a1cec94485370e1a1c4402c800902424554a1782e5068251aca158721044a04cc049801e90b70a540278af28ec30a5c380c9cf009e2582238cacf03262b1a004c0bb001251ac172c85b00fb25ac00cc2931349002605280bb02de006c00c8017001204842a284b105ca412437c8471159201f46b842e5824213bc8c3807da856004202cc73b0e1a143429b928900b201f40908341286e51aca15872128b613bc258904f08e2222405290488127160c044c2c9179901f602c873b0e1a1c04049808900fa076c29b814722aa04841a08183044a451c83885710b0615fc2f486a50c360b941038cbb1e0e)) (q (ReplayFast.packedGroup 6 0x160c2b8848517d21a943519002925323c447383e125be485c47144c991ea24a4459832302561abc264850910a20d8c29d8a2b11c60ff49a24a2b8c9a23d41b18c4511da123c703492990a223d489589248993193442888f506c60f842e185c711c6311404888ed23aa123c473843f099223dc4938a2b1165249e8718550924b017444749218dce432c8d4490f87c20f8c28584a716ad027e04f90d0844b0e5411248fd89ee29da474ce5f1c42392246ac48f217522fe6108d30912b0764146487ba02246621e0c319052e0f0242ec6e10a6e4682379c37b0de520ae42e83568dff0dec3e881828de71b5431486f28a33218c96a885686c7249c415892906c621ec28c88e9065223f444a86ff11aa441c46288be8dff20ac49488a70dfd23f61b1887b0a3223a4194882b12521bfca4088d5114f1b6c43fc5410a6e05c467e482b86c621ec28c88e910fe209c3ee882a90ff14644748373213a1a8c493485987d233ea415c92706521aac50346ff8dfe24a41b1887b0a3223a4490882b112a0e047f089269057146447486ff12520d8c43d89210a06153c3f090e927a622fc493928711aa45bc06a88588dff0d8c43d851911d2249c49085030a9e1f8c86586ff0566235237fc36310f64b648b688be8bd705c41d943638bd6248429b887f117e20ac44a86ff12520d8ca1788d490ff17ac8aa892090571bfc2f589210ec3143409a87608f37281c351882a8f1b432c87c46ff8bd6002449045eb924e146447486a3009e22548e983750bd647ec49445eb8a3223a402788950752441c46a88bf06de1b4c357831d22c916ce28081110dfd14664938c0512421e3428c8317067a1a8c45385b3022245149ac93150bb224a4353881107221b6c38286c10e1e172449245b38a320c5c19e88a7124e1a8c2c185710d4a3014490878d02e215fc2bc8185121e1e6c49485b3124a18642f5861121ed1e6e35185010f3514666028921124e1e341f085830ae223f435285190d4621fc7e389290d9a1aac4878bf7140d23f66028921124e14043518c15022206044878a7711fa14649fd892707c2466c96f887b0656229a28cc78d180a24844938c150222243c0c086a30b0615c4352857f124a146430c84950c22405c07a84b2982b249c6028921181f140437f4c058f1a249c29b85e522a624a408886ab262a1aa49e6831706ea249456fc71307ad1e36493878d117e1abc00e858305921ffc43d83232432160c2b886a50f1a0074164800f179a0b9c545c33d037d1ffe2c1833f25411e363ff887b0f1a248419888d5124e0e5444a812923b224a48b0929b12491ffe3c6892111aa1ffc3ed89288fff0e5496788948f1b455446a892710f60e5444a87ff22ce1e323ffc927072e1e363ff89288c632a2c56f462f8906305460d4087810e04022b2c62f0aca18c23b8c78d0ee10f762fa83dc965701040df49f589f2171c59547a58d3227d435247278a9e132c8f844d58e2644d222cc48507fa0fa439387cd09aa1ebc3d287bd08b130063148e9497ef2044412844f18ed2f0e11a828894b70a9c52d4b5f8762497255fc70d157d2cde286871321a12c9629b85e49643133486442f9826240ac17c4b0181ae415a51ec37f21a60c6c8bf47db872e2c023d0d25b08e11dd607391c68edf09c413791748e7f0cc461b44598842019c22c407589f20fa424283fd00e91ce61f48e608e63384c0fc8df083e307c47b98f0d03ba3b220f8c1f11d76079474f41f183be07c47814667822232fa2fbcc0105c1051600a801d028a51922ebc635197917566f881f51c25173e24e92a48aef15dc2f645bf82d64db48bd803b030916b62cd86670c351656024841b00de1fe42eb4011947a00443068ade8ad3167c9344071814611943b7822e802301c400882470c1a065c730803d24f90c0e27983030b7d0f7632885b708ca031c316878d0e7d0ad601f923c84230124014859708321e8492b41c983d607220d3c1ef034d06a601980f124c101c6008823d048e28f43068adf1c6a01c40ed8213042a081464e8e651c22069e2da841b0052165c8db81a70c2a4eda038c60d147a2b7c0cb8011048e1f7c7358071097a375a038c247047a38d43ef8e6b27ea399416b82d11c9e391c038840b083632740788121013901c635e8247047a38d42cb80710c26175c2e781ed0b6238441358e6880e31a5c2cb83dd0bee06a43fa87750ad20ad42d88e5f04de39a2008ca3d0c1a37cc0088e1d032e387c1298e1904222c92008c60d147a37cc59b80711c4600442058a3d1be6076c70f82531c32084c1028c991c1600a40258bc280e328f46f985ad00e232645348b2080e3165470e8a3d1be641bc0ed8011081601c471682dd05a6374c70f8e1b004a052412981031c320814705804b0e61165651e8df320de08445904071947a37cc83780711c16081459040718b2a28f46f9906f03b60044205804b0baa374c012814900e21ce43ed8e1f04a6386410a8e270d7a424a2eac595147a37cc83781db0022102c1688e1f1c36094c1778e19042a389c35e85b50baa475a008ca3d1be600441fb8e2280232c8451e8df316be085471382051c16004464c804b042238740ed802908362f0e70f86e31c5a0b741698dd31c360524081873180e207243984b5f947a37cc3068b37832e2c963ef8e2d0dc6387a008c0111643) (q (ReplayFast.packedGroup 6 0x426c44d809f12161e5446385510fc2434c49b83a70f2a231c60590952136226c1e3834323350f1e47a837d0e3e39da04fc545125e13fc1b183fd029a21a4317891d00b2237429d83c70db6027c56b905f118e42dc09885510d4e1f343f0409f80b223741b18869123a05342a283c7074e1b6c49784ff07fa14ec49a9381013e1f94312812f0e16231c35381310f9d0f1e49784ff126e0f1c49a8629013d0f1e152893709fe0ff4205843f0a760f7c3f087e50fda1edc3cb93b1157a030431283c7118e04c435887ce878f24dc00785790ae2108c45685ed037e159c18b833911ea0e041e34545829a2474434805911ba0d8c1f085790ae2151484d890b1136121440d89370f26231c75b88ad0bda20d42569122906b24dc1b1857f0af224d432586290b963a2240dc545121624741f0857f0ae21ed449a86190c2247aa3c9c54512160e2493786c7126915166058c44829b24744348545125e0d8c24388830a0621a402c88dd07be1f8c3f287af223a206c47a91c911060d8c21f805911ba226c0948793110604448f4814d118e0c944c988ac90370d8c28183df0fca44743f187af090e10fc434805911ba472444d82a1071a0f4c18b918b02221e4e0c080b71c2d151648e83e10afe15c49de86210a8a242a02cc79300b2206c44d926710d1206e3c98835125e0d8c0b486d309ee206c48e4835906a1e4c49a80590a6e0d8c2bf85790ae2247430c861110ba1c4449b864b2299217649a861107c24c4495b890a906b01643c98713226a21a240bc3e110f221d424286a307d2400a3ffc39b26311f6e30c8cbb1d211ef619e87bd0b8e173445547bd9206172445247938b0615c435286a306e239aa3c8c583003a1f6c16487fe8dff0cfc8cd4519890e224a264c11117b1107e7a38f2f04963ab202cc4c90f26107c37f805906c615fc2bc88170a321e4444b91070c9624cc38e8c008f233114898883e8a33064c4898c4510ad13263c9841f00b213244608c45108913262648059083e1e4c40b87bd0f22432c28c8c4525aa244a40bc863188a24b23dec37714191e4e37f879309911e5628794392129107e26486ff0f26107c37f80590f2a025443e89130f7a24cc8838193112d1ef635591732256225a3cac7bd00b1107e37f80590992107c3ca87bda4b6302c42f47b38a8e04d48e983b124e51e5604a88c11402231204ad3bd0129107e37f84c906c614043ca87b3083e15323d9c48711791e563d987950f774414817478d8d46248204ac3e1001e0f8c00a850b121e129c04a408b8a1e022a37fc4c90dfe24bc1b180590f1a220c81787e120da440c44d90e90f7624dc36a90e7118e0eac92e88688f77132437f892f06c601643c68883205e1f8483691031136203488388c68f1b1e3449a8c0b10d11e36497848f0aa21f8c86592d512391bfe02c93bd10d11bee44b81278326244a04fd38124f22af202cc059013e13241b186fb024e160c2b88059013e1c7c35285e90dfe30bc62146ff86c6132404f80590df6123c27d90ba8df7240c49a892d0916154420fc6a30f1a1f8a093c92f1216123c5c993aa819f04ac06740598a820d1c25b853700b2049c0b58c40824f152404f8127113224d40c98914824f01642648363024e242c49b86f3106a1ef482c891c824f01641b1812711222274246913b1125049e2bf809f0af2016432585e9024e01741b185c71d1218a443641278a92064c47d4059899201640048875121614241a686a321f2224441391070fba2bc445b4059813e13241b183fd024e107c02c848d0df601742e3922911251bee29d889b2676247220fc5372342035420f412786c60ff4004853b102e44ac1d8902d024e20f44348863108a171c067441fa0ae45d426f86fb21a1027e2648363083e1bfc3dd809f102f002441e8869069a20fa04fc70d013d1eee43485370b060d1c2bf86e12342013c40b46ff93de15041a3853b096e1eec21f853718821b4c0b1816b10ba24dc37f889a90bb017440bd42911391eee1a38541096e14dc620891d00ba05ac44947ab882e398a3d4d0bf0dd1107e264841f1202242c3c9c36f08d71b4c58d441f883e485c23546ef82820682235c363083e11ac264407f875a1adc14f807e8dcf08ec69645059ea23e1c11e8ff888d7122c369836f27561f8c86586e708b31a8c48e441f92260d8c42f85790ae21bbc2f688a9125e1734242850507fa11643dd87a907d2107a22cc92f0b9a121421f83fd08d603040c9889720ae3a2c73f868b08b11bbe155892f0326225c3028459925e141429d8127028223043578458812b025421944c990a2132437788ed10ba28ac45188f506c6249438688f1188a22342e488e3116614141fe848d0f26205c3d58be9083d249645188f507c2003c2bc8571002a24a49a1887311c617b404d8be90b9a01a467b485d91ea1bbc4768925068e20b62bf858310b91bbe47a8363124e20b43778924905b121c47346ef91ea23dc35586d50a020d1c2bf801b105a15341ba87e121d2035437786250c5223c41528bc2924f13241b189271457223c02e88f4924f28ac471909510e623d488388e71166121c4934a2b914623d424593ab0fca1f743c991071165132642884c907f621ca494c8e724a24d0c24184ad11c6507447844c990a20d8c1f084c911e24b7c471892911da239c25688f507c2) (ReplayFast.packedGroup 6 0x1e560b4837910160f0a29dc3a90a751d963b289e713c627ca3b2c76515560c8c56747658636278c55a47058e1619d4382402383de008c3b2479389f613dc27e8a408f23490c7234779892a412c9a04747997a1d1c78a47618b4e4daa3a3c1fb1d391d0e0a080d503451bfe251920e8df32ac4575838914a51bde17583448d9318040e246a78dc631e2325c5b70e8d149601c85248b77164c0f185b50ba512de2dd84b68bf7078490d44c98836132225cc52d0a3a062225bc4b9096e166c96545e597f605245ef44d989ae136222dc44f08b517062db93c70b5b1db4316406b8b8201aa2cbc5970b5a1794129823d1aa917966ad82391b1d16b62cb8255047609447a545978b2e16b46a782471acd16b612e82491e51165e6b68f33048a3e022a1c35d1709126627c914288ef150c27084770a690d763a78bc886b70d741ad43dd809a0f7222dc45b08321e7c3df849887bb02841ee45799a2635a229dc177258d146687492348a271a8c3a144c9805246da016c02d23690066148801888b7165c92b44438bf616b2197c443065d108e01b91788823311c02c40b3816610421f5c4fb15b10f7e19388ba878b13ec8b8438f80f22b721b1c3810d910c4e0b4836f078907560ea831285e737947d442d585aa0bcc75d81e91dd10bce0f181dd1f250b5678d8f0303ea3a7a154cfab05e63f0a0cec4871385065678781950ca6195c74341959c7e193c71e41459d2a36cc2328e84826b3a5474286511d21049e3518a86813f40e4278910c812b19240ca40938762192407386f9032a1bdc8184059812a027c0498127028a04d402c86a3076a1cfc6078111030202dc1548518824f04d40498127013d051637f800f003602fc61e413580b21fec2c1809f0ae21a9402c887f0db61504049818d0af21cfc35d81450a1604d426a8ecb0bd232ec74387bd13d504d6049809f0a92064c42b4095812a024c027809e812b027c049805d10a1016602c809f0126025409a819d05aa22bc46f83630e2623648fd837505460cc41e94363833a15fc02c88df013e0d8c2bc88db0c9618a42c185710d4a1a8c74942d591be0f942bf8583096e4dfc46c85410dc205840b185370a69067609a8095013e01641b187110e1e236446d8501091e15343f287dd0f2221c40ce9197115d067602c8363013e025409a87110e1e1e4443888d911b6123c280854d0fca1f742c185710d4a2f64351811125860cc499b88a105aa396c1098ca4812b025409ac093013e017421140958846025402c813511b20d8c0ce88d1095628cc469419d80b20f8473e83e911a504d604a84d50845041e28590d0812b15fc2b887da8127027c0498059012a21c4284810711b2116c0b58537026a233c194838f033a22bc35790e526250e3e02c809508b6041c41688d8826b116c02c8107012a236429b816b0a8e12dc8888c40812b041c04a809f08b604d41ca88c1012621f4489818f07d624ca0c7c38f02ee067c8909040826b0254083809f012621f44768329026a230435786a3140e2044865818f122504d604f81070126025443e88ed065252ec00785830ae21a9415d8993037e0b9a04ac45b21b6024c04f80950a6e21fc36d9153022204d41ef92f7279a22121efd3cd119504d6495836b0d462204191926c812f1a8c89e409587be0d8c04f845b012604d426f81770a760f842c18571002a14dc86880950ab21c4c47186a5095a21cc4598be9012e1a8c88f8cf887bf116c09a84df02ee0f7c29b8559095a4fec0c343df914e0ed409a84df116104d688a845a8127116c84d845b020e027c02c88d901261d82083c45b020e52b409a86a3013d04d604f83950a020d8c81792030fc604443d781810a3202dc21f84871c2d041e22d810707be01644678871013e1a8c04f850100b2153c3f287dd15e2460c45786ab220e237a083c05908b60f7c467809f0a020d8c09a816b23a6415c1ba80c10992234408385130fca237c3ee819d0ef222ba264c45b0a1e44ac3d943df899217941b1809f0a021a9c1ef8b2f0fc51a9e04f88e70c5f1b343518b588bcb23dc48f8363013e14041ef87e321961a8c0c74545866a51f2264c583013e15c435285010a9e13243f287dd075215241b183e107c6474c28c84872072137c278924b221a1c7c31286730cde27f42188817232e22da28cc8bd25b221e2264c6db0a921bc222dc3630bca225c22d84c90c5e01644458545113a1b6c00e800f002a006c28c8887013e14042a687e50fba1a9c82f888e8d4f1abc18e8a068c5f122c41f8c0b1121151602c888b013e179422d84c9003a003c00a801b0a32221c2a2838d24391516447837f112e14049ab45198992016444582f50b0615c435244c9813e179402c888b06c6007400780150036225c4378545110e146431784c922a518be280854d0fc243a415d916d22be47d444e45458a021464a4f445b86c6179444b8899091e027c2a887e30f5e224c2a2843f08b6199c5ec45e58bca223c04f805911161a8c2c185710d4a21fc36586db113a1aac3178a071022432c60f462f801e007400d8015063a0ca444382f510dd179602c888b013e14dc8a985e509f6044444e86a90d564f341ba931311320c5c56f45cb875249722a2c611112513fe0ec82848847016442643c78b96463a0a6c6811d09027e434805911ba05342a2892f0c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31dc7ed841d19d531de20b841919dd30ce6198fec98bb32c467882431991310e6218c229837306c7f34c47988e3b5c65882031d8d311e62381f703f233ba623cfb903f6338a621c1ed03c63b1a616c2d703011d1e616874698833724687825b1b6d30de12d8d8698673b5c1218f48985b30b40f181ef196130be6db82431b7930b676b8cef03c23c52611cf151d3a07e47854c219fce3b5412d8d8a983f07842e04c1b9e8e090c76a4c1588362362609d1f720ad068e8fb81a2914700dca0340e981d2228c8414c0fa086302e8d28706980b042c1644bfb92e2251c03489ac967b1cec083809c91d317d42e048a380b603a23fccc6518be12f45fd41d383a623a23fac24f1fd9054e02b803301e6054a3cecdf90b77093c73343ef8b3200c41f78b3d0b75174e1f188a287eb102c1fa44278836109a2d6c5b70b5a4f0a2dac1b120aa4692216c1492395071e12d8d94818f012406340018b6a174c3fa87f70ed21e740e3800107dd10a621483f6884f00a42c88303a7b21fe49e5415382a60264213842d060506760ce89ba91d311d400f476d91f21db44744c018c9e4f22050c5a714d1018e050806297ef168410a81bf008206025f4cbe9092a52821c5c51f0715018e20b84510b22018a5f4c9bb092e26aa5f0c5a524d12f0e7f18cf51e32069c7f94bb98b3e15a48898188972748348a04b69a3723fca5acc80317c12d5e9d68ba509262ee2597c4931371211e0948329108d2c3e18d948095df263c034896895d70a444b94adf95be257a4fcc9f915dd2b7e4e58add832626e244bc169112d2b6e50c819314411d663ac894c95b31a8c8994ac386f62552494c92912812af630b8a96956311343e84a7783262b6a520c19317a528ce3098617178d28ae2b681b68dc31824370478d8d561b343c64a2380223a32502c6a3168d28060088e6693fb09346fc42419aee3b1c1208f3a916f399c45b8df893c735dc763825b1f75270e3098617178120660f38ea48d7315bc40c41d58d72075249bc6130c2e28d2499c8c92366144a495c6130c2e2e02494c96b00d22672493c3d11cd924961488f8692433dc41268ec68c5716dc0e3876d0c55247e35e8f7e88db18a4236490f9c1e07846fb43c1957241841e04807852e0c9c4038c1292031abc18e88ed900e1b0a189c37906250be61c482f891d316dc31648df8d8a4dca3cfc3b50f3d116e014845a8e87195481e451b84f24cca1cbc3e30a350ce61cb8338893b0eac3a1422b807e08aa197c49d065d11ce275847291b3164c5874183870e060a313c4850c4d03760d880dc919f013c49c45c188ca1702450c3ad20cd214616091e0836b06d464f451b8ae2160c28d4133826622842f1885091970f8c1f288a2912f0de40c844cb86fe225a1e1d0d70786134c2659184918f0c945b448c188f60162154c2a91e2122f602c936891770dec1c08a788a37146c1f292fb00b122de12d8d22913729c41f48a72810b03dc8268085031647dc0b9474d8636226a244c4890aad130e99084c28d6f13f43a643a38d6e1b6c1d187048877460472241a1876202549a88059087502561d8809501ce13c40d047d98fb23982459d10d075213c491848b19c1a38f40f78c9a915f43342a7448d8c92016487f43c7891a0f1a3a6c31b0e9a47a2456c1292905198e312866286730ce485044b3a97a12ca455c52f0a620d92454c33d184522968548af09147120402c446d891e11b2450c22927b6089a44ec6af0646526244dc37f0a064c2244cd03909e2492a44bd0e70636468a448c891112e3b5c12e8d3c912f096412d8d8c9123367c77782571fd90d6e059835a911f064c52b43c78a0e01a41e3488da37a32c2445c1e31e151fc667a8edf03f63fca252c64101ae129423e87f10a62456a43cc52306d121d643a8879049609346c94879a7463e1243acedd1d8609446a1441f883e21e411f887490f321e476a45778ade15da1a1c343250509fe13f8228910f0cf49c7488183d22202442c04b0b6a4d2a441ccd5047e3312440c299277d1b9e3738f8718ba35ca2cac0290b2902d628f8523016921fe7bd8d69048a3cb243ec41b00451b9e3738f5104a2358243cc41f04723aea43acf47046e3df2439c87310ea08fc1258e1890eb37d411c8df290e737e470f82371c6921c6a63887120d23e1a438d32b04723b12362c3e307ca11e402c44c7898e1b14438823904a63ac2438cebf048e3a9a362c4c70d8a0964a37486f84324fd2436c86d10de35941298d7e90df09741288f7690db3dc46bb82551f75218e160908a90bb0f8c1f28059094a498a428c5dd0b1121360549270907f00c42cc921a906b20d47638f3b046e3dc241ac8351e4e092c7544835847e08e475a40718bf201c2325c2990c95146e32080590a35105620a88351b2608ec7a7483584a208e46af482d9446391240dc0111cb110ee946843a88bf124c1f4845e902f0044714480b82d22b0c93a430f89ca138c1874805887e4c023edce871cf6105c74047cf8ad648aa35ac2ef1c910d9e0b883668c8f191c35a8c248e631f3c3988e0e8f9f1f3c72b81df1c011f3e0f181ed1bed1f3626f90d08f7f25d424a896e8f2323a492187910696386a3dec5370ab9198e92288050cc51ede36683290d561a8c8d58a068e4f43a488287268f670a444bb479f8eca278c19283191409) (ReplayFast.packedGroup 6 0x215465d80150afe15c442a861b0b0e04bc6d98714825f01641f2857f07c6006c42e93970a0a49c41ec40158afe15c442a861b001e006c00a8715017e32ec42e401d8d4624d200ac5710b06161c24688550036003c05f857f0ae2186c02c801d0b0e00542418de50b2e500432485d3190a04bc13a88cb187a06fc16587930a9a1f943ee911d0f0520f635e8fa28f0721a442287831079379642a857f0ae2186c00d800f017e379242ec571001e369c7fc88cb04a206fc14d8fa490ab217402c83e5233a215443493dd10ad33f602c84a119f9383e19882c89bcb37944654e0b82d6497a37dc6fb125d381e13e85969be73e947c38de784b23b126f2c29b037d123624686c4919722fc4658d329b6b184c1b545059b6a141479c82471f49378e16482e299fb19043624c5b8a1e023ca5248a58a02229421247e9873e43ea163c7e90a9d068601d81a083ab0e7c0ea82c68e571f943ee87e321961f8487492c48af71aac3e085d921d220442bd8317140d15ee62d91f282eb4d446cf917482c314dc0b5818722d2035405d805919ee304c256857a822b209c1594113900641740a0847502e9014636684fd06360be467e8e5502c2484402885b9022604540b3872b27891e561b787949bb743ec13b91169ba70ea404f4661851e198461d4db984a608f47a48f4f0d7a3cea6dac5050472094c7b44d47a2d6351c77b82471d65351e11f82591ed1196e32d8f931f3619447ce465b9a8e196c32a8fa09a8f351c7ca4c3b9876196432f901e8cc3195c33090149a23091c6da4d0b9a22342c12e8db89a23096412b8d109a33346412c82571a55346668c825d1c05073614d81cc8f3b0f443ce8dbd9b7a092c9124dbd9bea094c7014cc384ba3e9244ecd1f1a46092c68c4289917a0a223cec79d11392fa645e80fc96cf406412e8fea8fdf12343f74643898e34cc0548235234a190c4254a598b4241aa40eca5927122072465c26504c6232a597c6cd115d29166de8a44917b036445e4b2397d226bc59789c88ccf117c333912c90b3027442c410985d204241704b138d5e1f949758b22960b0cac18f898895bb44a41454a7595ba257a521cb67148629d252ace630cc2399203ac943128e01d44a2482390462c120f9cb1303e632541008e009033330c52a91bb1031025e27d809693c327845244cc394aa32e40ee8cc294ab33848dd8ec493f327e452a4dc9861a2b8a6dec30d146933fe35586cd0d4633fa64bc1e9192d07ce58981f503e632826dbc5030252428c9b14db380b203642e94da98d5e27d22e9c5710ba5048e0918157006e00d41744da18b8639ba6a1c3751a8536160d9918c8113055c6c28013286a4fac2b780889b0f52249564d8582b6143c04c800b006e50d26a3c64f1f2d21ee43d836a946328c424a8d86946328d42478a309803095c6a34b579b42361435e8da8924f41f47e0489d924e38d23c1c12b1139027e04f8783043d2c8e3f287dd0646464c2e192bc8fdf04bc5914153841e054a31cc3250fdd18d65ab86388b1b03bc93044278402109a0e8c58d1801050e0a181d080ff2b5c03f420d841a18d2451c20711450e5e2c38396918303cc07588c1017a02ec609488583de22126cfc0e700b24a326c9c6df257d362e262875b1a6507368ee81cd235e0a0a6c3c487147535c67278e5f05e238426b6c0111ce535a6248899c819748148cc408789560a9404380ca9057013c5b747278d46356a28cc8210e4e20a2043c4ab010d13360278bd286ab05a41c086cd10550ade28c8820825b0d54266812d056e356a6b3cde31f1e12f47d14d5f897a38e2405c3831015356e94f9366875f0ebc8e94d55809e257a591c3ad1645353e0088e90981702a460543bf86f20efa3c2d11f0f0910b61f484851cf10096012842c9593376c5648e9692231a8c503882326cd0d8e48883629a8747cc9408b10957b184c55e43578daa0d5a19dc1390676056a415c8971852060c410878b10551ea63d493d29a7b15241c249e193c2064c51c4d3182224f323f7c1470fde0c7c5884b998292326a56ccad912612b6e56d8b989627326c71e81fb1be915ee07a926a870b15ec4d3436386c64f3c589436386c60e123c1c27d26b90e161c28a5e8323184c14a8ad50f060642561c3811585233e467894c9a5b28fc6514d1d948a277c0c98a34912f04a444b4d1590424272689c6690d89343e64d8e39083638f267ec53d0d62491c9e944c389f61a8c2614cfb8fde1d9256dca8903262e124ebcadb13ad33e629b902d09be156267bc53723da1562676cced08fd33be0088ca299db11f426d851f0ab133ae4d9806912991d663ac893899a713ec3c64071809201c2666c495133d30764b6917d12e12f2e60e8870973731dc5cd4bad8ad62eb20cec19d13912eb62ba86208c7318e45d68bc1090a2f2a5cdcfe519da106c7ec4b5797362d5a65fc23b1b1505ce09d81728bd705ac2f548c187c60f944604ca59a2a362425e8d9282bb13940ae481d94b2348a245c5f5091616b214cc29911f1015602a881c87bb0f746e14c43a2be4dda605c26504c2302a2f2c5e518ad302ea628c0a8ba7160c1f2848d0ba518d6078803315d9090e79d8fbb04863b1a2ebc6350bae3c2a31acc4303c218d47634c439962077c67143ef88360fba611cc2318863ee40ef8ed698f33b6c1218f4c98ef)) (q (ReplayFast.packedGroup 6 0x3c82840cd801e162200fc00f003d001619f84d5277a522c112800502ca033451c8bc90b8e187c30986a302ce2efc2518be503a60a9c19e82fb245a405c7fb90091f4610641258d0527da3bd217dd00f2042161c7ba82dd0fad074e5e485ef15ce0cac1498fcd07a23e6a0b3c165019a2f241129267153614fc00285c7067e28e41fe80cf295e2ca2066c00502ca089406682fb07fa18a427c833f0c261b340b38a3724ca074a17dcbbd0c26059a066c165000a08943098167019a1ac40e9d4af164d0336007861302ce200c9338a991232128c8f384db088a03344189125248a2c9c31282a101b2074c62540cd801e184c0b3880324ce2a6448c84a323ce13e429b85d921960d445ae9153215e044408e8b2709820334862840d081e198c67641678d9a1aac351947913e905960028225249e0894002861502ce1e9c1f48493277a522c26a833f02ca292417d8bd10946187c80042fb87d213e42498615100a10841e3814915ee0cf472941658c2a059c3dc905907d213e4249861502c9059e3d785d90ccd059693393bd291614dc26a86cd0c3e3f74805900106e2128c2aa8b63153e0e5c0b892f1239a2cb441890de800b08949de833f000a28945d08ba30c262f9c1a1837514b62b4a002c22524ce4ef419f8615000a27645498a9517ce0d0c1ba8a5b14a100162a48193001e14fc112861509aa187c29b93bd067e28b44828bb7120e242436684fd02520e1c5a9863326ee044408e80b7237e2f6c02386a10e7e2c7435890df071243146378831106620dc5d485d90f024abc260843d07da1f540b381650e46001420087290b720ae417d43878c2a0e1c1b883511faa20841c990e925022c72112d267277a13542a4822515222ecc0c98b9e844b08949de948b0a6e135422b8bc5090a187c41e8617082243944024457844a499c26a8549067e13ec3518457090612148f38bc7146a2a5c35581290af6442c68a445789aa499c112833f0d46115c5e38a35152e1b3491994af06d5115e21f849907d2115a27ac0ef20ad089600784d5044a248c27a8a9d1c16417402c80bb16b113d626a822517761f1c5e7422589aa13d411285370a920cfc251916923ce34742bd8bd708222f145528371030a2dac08890af225a4c7c1b5457b86e215ec5e38a9716b61a8c36690af24660daa2bdc19312662a9a27ad3bd0a922e9c5d98b9f22d2064c5484225a77a522c26a822509461ce45dd42258e2a4ef4a4584d5067e479c26f861f107a13d45808059044a40fc51d44f589aa4ef4a45861f107a479c27a854910aa0a9c19e83d306ea215c5e3857b0d461e343d584be90af064c30b8be7154d21564478ae28e2b4ef426a81db0bde522c30f883d0b9a1c545198fec907b2f141f486171fb91c562e68cd286870cac67f433f867e04840ab834301e230f21a1c343187a320c41e8715108b4e3c3a9483d85d22e1c4f8884d098d1fd611c942c8f073e6c41e8f768e2b1c542b6884d275d1c561fd93f28df709747668ea303d632da362c2590d8a339c0ef8cc08d8b07dc0f08f108c37186c12c8c9103ee35fa30dcc871a5e07ac69a46198c323bbc11f8f608c3309641238eae8bd317a40fc888a8bd33a740f68ec689cf139c61045d3a01e3c740f68fca89cf139c12c825d1a75161e2c38ed70fea3dfa2c3c587049609647cd45879dde094c75e4583847232aa19cc3390e2915fe13c80fe8ae3096412e8d3489d70a9426340b1801e13ac272805b02f602c400f45519ed6377c25e8f588a2708149f941c7838e3b7c6a2825d1ded071e28981c71ff1144e12c82571b4d139e77582571b35126e020803b091b346445b445d9cc6097469344598c2e184c5ad419d833a510c22c848f13711166a2189b688230dc40b88b6a87ff3cc46ac82511e910f960088e8087c71b6c27343e19c1603b407a8cf6872f14dc8f380f526ed09c626c8558834306c40d684c4825f382c0d080598a6e4d3a00ec00f03624bf200ac36f1ab5003e13880150ae2003c2c186a500370dcc7fe4015802a016400d801d0942344a00ececb003704bc00e801b0bd1007600783b5025e1c5c00a85830ae21a9402c87cb072e0074481890b0c221a8c4538ff706de234200ec015025e003c1da8717072e229c00783e107c60dbc00e861107d23f7200ec5830ae21a941f0801d07fd0f8e46d924f11b90e5e2b8801500b21f2c00785830d4a116448e891511f6171c7f8836f114e234a007c00f04e3005420886a310d104be67e8014801f003c00a841110ad003e00a85830ae21a94007857f025e186400d839719763fdc20893fb1b4a232c12881bf05363e8a00dc5710afe186400a8059001e0f9400d8c4509364114362827104fa02fc2cb439791ea238c92788f0825f005402c8abf09421b14312812f072e1c4c47a88f711c648d485e8512872f016400a84a10b0615c435283e10afe403480e844f0c4240a2097d25b002b01641f28015025e0e5c47a88e70d4623f4471919d002a0e5c47a86a311ce160c2b886a50afe186438f911b11e10e5e24683970d4601641f1815f10d10e5e246839708ba2474027889288bb123409780590c821b14241855108ba1f8a246c0150e3e15c42bf861919763932097c6fb072e244c49786a3002a160c2b886a50afe24b430c871f2235005600a812f24ce1bea097c85f002b) (ReplayFast.packedGroup 6 0x9d41318045251214dc037822709960ad423082d503b607c4a2f8345046a007415d817111560b9c2ce83c688c314dc8f242d58c82036429b82270942039c13c80af03620b542ee85e30842118423b84792472188c27c88aa88c314dc29883b9a81611e216ac54912de25440c98976856b15042e787990e9614a42978679056a34ca113c06f09424a243208263008a039c13a80d9015e2afc34892f505aa1d6c38985f9044e0932037c4a125121904131804501ce09d406c80af157e01bc34892f50eb61c4c2fc82270fd609364b5893b12a225dc9aa897880df093429b804504c6036407280af0c82118432684cb0772133c125824f03ba04346788ff5009623e43b680270ed617cc39b823500de05c4205841917723f72267c3b9049a043432080e501b2098c02284cb08c2158c2678cdd0b5b096466a45639f0609647d044cf83c2009c32693c30b5a1d9c2b1875e8773190407280d904c60114265824d09424a24230864d077232b4760804b0b6e3b1438986791d7e17d431685ad0ffa076c0f587251d6a1bdc0e543b98c82039406c8263008a132c12680e704f2118432683b919623b6c0f385ad0bea3b6433c8ede899714dc2509289015e41ec6c58d3302e219e40c484cf245d0ee62508549021a1a4c75c871307720e12126c04504c609d4250824d099617b474e8e9904a63a8c33c87bc8bdb17b477f82591e0e19e478445ed8496093c78b86791e31132e7828ea104963c52126c4a10c82098c02280e704ea036405785490b861a443ad85f9044e1fac86785ed0996093420b8a7714a117e60b8907b24bd17b62e182270fd6433c265824d082e2b4a265c5c30fd6089c6358ca8849b09347808eff17c23002126c24b049a3c4c5f08d4a865f092c7724233849632ca117c24b1dc5086610c889d04a227f210cc89d1c6a095c6fa410d8c0202b62cd8620803b0474092801c808b12841318641015e08cc3ad8691045e09d413c80d901ca1ca42ba832f247217b410c89ff13e214dc057875b234a06c423b8045015a007408682e2846712843208263045e08cc310823309421904131822f04f206c4265851f22be101c27cc2c30199132e32082630942039406c89ff046608bc13c81b1099614bc45582d3008a218c00e40458082011427c44cb894205c41e3422f8b4e132a051c5f9014608ba3eacc7518e614d218ac4dd0629057626b815c8f8f0dcc46347bb85760cd416f47b98e3237723d5ce631a4e095c6ff409b8816026a3d3c99d07d2267a3c6cd6913451e0e3c189a3092a26923c1cb7f199a2e023c0c1d318491d267028dfd1b56325422d8dfe8e73098c130917487df334477e8f6307de3d62391d0810b4a1882332c6b11159043e087801e8cc3140459745798cc215e47c482391ea515e612985788cc33f547a1823d1ef1196e2d3908c8a3319943f3854c89fb196c330865d187513d638c86928997168434841418b22105c2d88b4481af164420d8884813f05044ef80d7148e0ec427a8a1f099605044ef80d7148e441c04f836b1422187c49b83771fa913d60a089df01ae291c1da91111489132e0a089df01ae291c1b883731422063c50f41418282287c1b9861f126e399a0a0c18d0996152468e40d78dda050406b89df09ea287c1868a350702066e3668519212105062a4849c81af035c50891c91295035e27e816b01ae066c0a0836b23321eec41b40d789fa05ac06b925510f5035e9c180d7146113f6376849c89eb1bb4112854909970ed452242f98c3e185c5b0405182521b3427e831b21a60be426580510e921c8a1aac36f06a9058605e8160893b08941868717093a1e0439c805d09ea2a9a3c0d3bd29162f1499e8bb28e731ce402e847109ea277a39cc6ab2686017439c84f5a1a21ef426f84f48e732a445428a97065227da27ac4f51c151c061538e0a893b26944e889cf08e21aac4a58329139e1c041ccd21900b108961868225061a273c43089bb0326258402c83991c15053e351814e861b2f0424e83b5061a2f4a1ccc399070d1ca68d682848e47079c0a844cd823a367c208449d893a2a842668b8e893b1c8c0b5849d13911c8e3918aa10e522d941d2925d13911ca63918aa106d62e3c1b689c916be2f548cc88312196270c374472394822f0211bcc030e4608e411b8c2a8e47312411f8c268e2b01641b146d782e205b470746a19a3e094c69546678cce358c11c8d508ccf09441228f248cc7198c12882391911198e64582451989189667589768b732dac5eb92cf154916d67dd86bd1fd915e61238f2a89f313e42bc825104a636646d284bd1a2d15e66b3825d0af116263c18589048e2e5c48f8f708b133cdc79386bd1e6115ee16e85ab27d6055a2aac30b20e60b443e1453f81e6483405f44f99bc2329412a8de91fba12f47fb44c182fe27a224ccfe71daa093c7be44739b7a399c6fc824f1c69003e0078c5a83ab003c0ea4113801e044a22bc00f130d021e0078086888b003c5ac4421801e16d2208c00f1825068e00781a28267003c0994085801e02120c5c00f0315103e00791f681bb003c06e440d801e11ca200c00f237d0fb60078ae0878f003c57f4397801e40ea1c3c00f221d0d0e00791ce85f7003c40a40ad801e02b20bdc00f02f5032600780c8854f003c8fc4119801e04620e9c00f21dd059e00786d682cb))) (q (q (ReplayFast.packedGroup 6 0x354c12b8f3a8d534ce4002469d909a09ec13c91768b7f02cc2df443f816610fc2dfc61f08e513e669f81df1a9910fe0598549087e1c44112861f0b7e13e445f82650c261732332c81f036d189e8ba8e0b00b200ec93045bf887e1c44059861f0a92089414d853709f24ddc45f818702de08d42b6857d23121a9444886bd0c9e16fa27cc537087e1c44002831709f20e4c054817102fa207c11a46199eca3fd411f8ef28b9b368c7fa82571de516fe77a8da504ae3fda27cc0b309ab187c3184461870e016221fc43f089702cc30f443f862e0f5c1308d4681671c4c034844a80eb18646194069a53a0cf431384d508c22cdc3898b3d0f7a120c2df866500ea183433d806921a2137418b8cff0ffe26d2034c4fb0b9a01a43518d0080d301a45fd8945016610fc1fe90c280eb1c4c94e833d0c4e13542df8461166e199459e869d0b9a1a8c27c806900e91a76389929d0c4e13542df8b37067a2cf4332869d062e1a8c67f8ff7136a0dc4592898e8d3b1a7430b89aa8d3b185c4a2806909f119962a4896f03262542313c53705b227c430d924d05b618cc0b782350546131a30dc6b9299d17de6a98d65047235da2f6c2391ad5116e6bf8d811a1a35e4646845b1af515c62b88d7f04ae3b322efc2471b4d173e6a9823f1a69163627585d6802f342c620400b802e002c05f4581806600ec0ab457b9f0e330c6b944eb8c361b1437d44d98e92380a269cc99047e3252266c6890cf634ca261c165030912161bf940288bf39b474882591c11111605d80bd085b035420843f1a25a47fc22f4393830a458c0c341418caa05021c7c31b0cc90d6e1cf8dda839b0e4c0e6435783b6361a06bc02901ad0d5616c857a864b12144024315807a16320d9c1b30d3a03320c8c373032109366c285f6845b0fc48ef92931a6503a62d385a10d1902ce4a283e91285014611686b101d20e040598051226a1d2c39d85490eb226241aa8999073e0dcc7eb422d81d20e04028913501661b348f8883102c3432c84889bc81d3014489a80b30e96258a059c0510a6e1e6489a874b0e761524355875906524d544ad89f712b1014602880e902c202cc1b9822d0a921fec3db8758845b1b34848882121d24f4c1b986ed076a15244b189890ff6264c3ac822d064a0932116c3810d9a435c26985de816702cc0c1c573035a06c42c086210c6102ce29b80e926ee02f405d84ad23ce135c0b881850d8e0ed43768541023a11149b0818301660d6c26c82a5117a0e3c36e85cf0f5a03fc1a280570629060e29b80e902e24ddc05d818526c212b48f3818309b20da49b882d109d5060e29b80e926ee02ec0b88185088a12b436383b50dbe0a943f4838f0bda4ed43a94161a3920372074c6ed02c203a411693bd03060e041bd88bb13aa226c35583290789060e07480510a92060c0c98357067627521abd3b31062432c36a909100a1060e11684ad23ce136c9de948b00a2060c53c8a9306de30440af8a9e8307014411684ad277a522c1ab836f02d21b5429e81831cc2398c22487d086af2d4c1a0c3e906e63982116c0e900a22b0c1a08999085a0144561853d0daa30a40c1816910421e2c1b788890dd20d5c147860d045a131c8ef8ab11cc110b602880e91586258c1a0c54903260ceca1489d486770ca439040e98dda0ed494486c70ce6128433f868b01ba03a48aa83b306821eb2074c50d0dda0ed48aa836307660484879852d02de03a473a8e5f0dc639ca074c5410f9e1e9403080e905150c06290887880a31bb41da805125121b1c33f868b01ba04848aa87fb0e2a0ecc71b8e7304a6397a0adc52d0bd604e419d815902b600cc04c830113810146376805102c3382c0b080dc878715cc0d685810c42131a028c0511532276c1cbc3730f6d014680283810a6e246c48b8a370d9a01445938475137a0d542568b5d23ce200c9bb8633057602ec088837307860c5c192839715c9037606e925b136603743a5870d0b7e1cdc92d805902221a8c91184fb0bb21f14408882715e243e40718b5521b62c7a071c6a909860edc99240dd8e96382c06e80a5015233dc33f868b0ea5037692d80591c1600ec1f9874b0e1a16fc39b80b70222037467b8cf906ea10b4071822710ca1aa4435442d899a26f421689c4899b1aa41ae8627138d03763a580591c1600ec33f868b099a131c0d880dd0821133602c8e0b007606b4266474b80b2382c01d85370e96156a2dfc5370e261f342df474b89be498482b47379c160164427838706ea269c92d899d016e04444cf86270d52268455f89a88e534bcc4ab47258666393a37bc11100b11b864418cac8d4f300c3538239048e3132353cc49047a318a31cc4c50d0222fa119c23319ad18b6032801e8bf31a043de45ed868a133c41a45e999ce091c6634243848617a475482591e7917a611f82471d99173e1af86e083e307c412645ad86e60dc44c644cf8eca1e7c67d84ce8ac714ac29487d50d4e318227cccf51a121b8c68344cf8c722882265c51f140511de0c9835c878f259416ac0c313a501162508641008a33b215accd7192612f466f406f80de3e52113c125023a007a0f8c8090bd207c436281ef04063a6a0f8c6c5101232bc0f68ca8815f02bc0f885ad195907c61278253196102be66e8cb7049633c2037c2591d75011632084a1036202bc07280d904f2) (ReplayFast.packedGroup 6 0x17b46c642b59ade08e46c84257924e2d5c12b8ecf1df61af4778427f84fe248412b82511d6909fe6b28d77049634d211bc451028106967a38cbf1ef9017e2938434802712c4009888717960694009823702fe05f41e6805f036202a41c980eb0c3e19a41458057044d08de0d2817f02fa00ec11b805f03620e4c30f867f01fe047445e405f8026221c02f42378026221c5e5405b8dc2092c02d41a5846e180400988870d7218842d1827f060e004c11b90790c0218842d1833d0b4a166c2c5861f175a18dc0d8888722be0f64334867f0612001c0d2828b05fa07620d2c0a90362457c18480bf04ea00843f58dd1034a1d743b487d90496383415a93c31c810c2605e80ff058222f2183c013046e41e419e861f175a18dc83d80eb22a64e148af866905160a2617e93e084ff061436b82e6846f004c19e938f10e5016e2c18cac8027187c11b8011149a016c19f94bf046e19fc33486790022186c009938f11720a24075827e851303fc211828680b7016c11bc23725ae41e211bc77f11524e3a02fc6310c36004e009805b8022029a009c011098a08dc3a88631018a02f426a870f0cd219fc33c83c300b60f34009811d0511016e35c8bad01760cfc1e982e902fe05f43918d85044e0b8402f830701fe10d4288805a860f01ec288805480bf0c2435d405b80b6017c27983070d75004e0088631079a187c3348bad0d720b9c36b818526ea0cf419882c9002613fa18fc6810c610ade2e78d7684d73b846cb82571fa907e62b8889103f2080c6438c4704ba32da0fbcfbb049235da0f5c5e919c506760178140818b1c4400240899ce60974692401185460a8404480c5002209941318071890606748238b2280230a8c150829b056e25d403883cf07a200440f5831f065a20740fb81a908860a320fbc5d709a6243c0fb826a856f184c15b432d85360aa218fc2a90e610ade1e882a305420a6c0388089018a0c7c30f81eb9cb2385427581eb03be4fb470140c5811201c414d82a105460f3c1e88711044a184c241832d12ee25e435184fb0d9a03143728655056d0cb619683570b921a8c67f86c110221764865922306a20444319899a86af14dc2ac850b0a1a17bc6758357013a3392196c32d0a6e15642869073160a2532196c5c909f61a8c190832b018a253c4c5855501bd0c7e3df897281cb1024072847a8553169c0e14089896202220e1c34b037d048e0908b8681130c7c0e182a901120a6c1e88355024606fc2d08071054213ac217832d07a212ea217ce6504ba34a2044c1c305360f4418f8355024606fc2b78071079e1554044842f21c1022614d83d106aa048c0df856f00e20f3c2aa82a1024244e4171907b26ea0222217c17d02e205b46f1431f83860aa403883cf07a20c7a112c5490e22089218fc29b05420a8c18f803d17fe13aca6d8010865b07b41968e10863f060424d82d1037e0c2c2d08519085e24dc18f8db48a3312ec72c44eb885e396225dce4f04ba34820f5ce591c2a07ac651442f9c2a07b4743434b808200f40c04089980a0222154c29b03860aa419cc2dd0fbe0602154c3d10536070c03882a105460f3c19c849b05a206fc18585a1085e35c41a582a90dc6396a1a5c34b065910be55a836b0c2627aa1a5c2f10d690ce683783391cf63a3c25e8dd88673184c30b8ae2865b3854008825d13fe346a187cdff1d020964731430589ca138425d862c80cb136c26f806484d337dc72c82591c9d070e3188269038509ae6f881eb192909a603882a107a21cc424694db007649ea0e1c1c305360a8c1da82691b922bca134c2a107a20f3c31881c3091a0a6c131917513f2536c01f802104ca01c414782690a02184c7018e151b623a3473d85190b22486a134cae5091a1854a6d907b1cb2160401d830513e5070e03882a3079e0f441da85490e22089413480df0c26380c70a8e591ce60bc40e1832c84d30a8c3888549044a01c414d83d104d209ac92c85ee84d7184c2e942698c6201c414d82a105460f442a98731085e46242eb84eb072605c40db40ab9b7e30bc12c862680e30a8415183d104be09ac13484b1061e0ce403888bf0b0202fc05594bd09660674106cc1b041a091c12c8eac841b3d7411f8eea80e309a418784b104d6097c15082a3079e01c414d833907a20d5409181bf0ad60c3c258825f05420a8c1064339861e12c4134826b04be0a8415183cf0cca228c038ca01144635b440b8cef032e00446d8834b00e200f41f280bf015612ca106c20d27c2143c3e182d106711996258825f0c61189e6888dbe861f0f441e784b10e22097c0cb854104be14dc31882a1000e06bc14d803d0a2605942b5818503b20b4439f830f0b7f2cc491e420d841a2bb401b88be89bb00d40b244b18546187a225c181087f169c59540df816610fc2df80df07a21c4430f80050ae2090ca6d85370076454c33240df8d8e16fc21f80b301be0f5c26e800521a2041c3de844b09b612c434e824289bb302c30f824281bf1b1c2df80b30796037c2ad853101ea020e2af855d09ba020a298c1070f621ef206fc33d0b7e0f2c0598005020e189c06f82650da9037e05986c7000a1ef408384b1067a434426d85bf0796189c29b80df017e00ec0c285310902098c36ac5ef0a921bf49c946c7889612322adc7090e0e1374290855a8ae315c44f146c59d52)) (q (ReplayFast.packedGroup 6 0xa7c9f98268873b0a7c343867d0ce21a241ca8263073a4fcc5a5439d8ae241bc9f5845b1fa209747e0439584864fcc0fb41d79ec607ec66840a38e861dc4051404d8c9a0994131825f1f7a370c785804d0b82075c2fa8fb90cfa3eea1c3cc790c310d5e6a58d9111d2363a044c0891cbd09ae135835704ba096469c4357986e3b42196c03b29b618c218ac6db06be1c646a34311853e4fcc318424185460a7c26782410b4e048a120c4e904821a0414f844b27190906151829f271e048c267402b80560902177c92919d10b56355882483df3bc475281ef197106a60d4828c849322340fd81e3197907de16a81f70492097479d41f79aa6091c0fb42d59e7a35fc1228fba81bf02a41308c0e8107178499c83cb0ab6020c33b80df01ea14c206fc5e1185a037a15bc4591b6a0e0c55e40838bc24ce41e580828557001c29b84c281bf004c2f080df055634cc15b8033015e0cf4354873b020e1892155c0130bc20f2c2ad82ab04ca22fa15bc0131a66131c35494da8557004c6058630849b00f4545423784ca351a10acaef127d084e03481290256254a0cdc3731251046e034811b161e0c6c0cd88c512c5066e705805902220e1c99a8864823701a408d898910860d344a9818f88c2382a08dc0692262046c4b186d306de0ca40c7905312c2066c34f88070e4a25420cdc6a315b23efc2e4833312a1063e1b783b512ca0dec02887171fad046e1da8069031e046c02882d5137d063e03490530237440c836878f06f20d3450689ce80d301a44a0894d0236253c4679107076224f4816831d0d5e13c4351926d0f36044449f8059216d01a608d894f00d224e48888095073a25244a3809f09ee23540c7893e80d3046c4a7839b033625243888b2522921ef48688107067a253449f80690856250c1b8938b013d066e08d894f0736066c1b881a5127e0c5c96892dd127a253404f86af0d464e544a2419b8236253c1cd819b25ba027c4a681a50c260c5c20286a31276208c375419b927e253428086d312621a8c410882907aa44143e4854d227e11244a2411b823625040cd8371127e0e344a281a50c2e0c5c67f894c8337066c30b894483371ba4410819b127e43a48cc893d0236250461483951271066e374819b128e253422087750eb1066e08d89410dd220a4882882121d22534920809f016610944a4411b81422524028809f042624f40cd8939052a046c4a64213a7a620e43cb837f014225240288ad5013d06961eb801107a5066e05091311291014e029801e83130c7439040a18312069405082130702066c87689808427254c1bf91fb12c5075602a816482c70dbc4aa40a183aa47ec09c896310ca4b3c85c8121066a26640b187bb01420bd20eacac307020bd434f83730cc2258a0d2c8cf031306240d2893d06fe47ec4a641a5a3a60dd48fd84f726ae26220c4c3b50a921bb438c8189034a072e4cc836f1cd906960c491fb250e0dd48e9893e831345bc1d092770dda0ed42a4871921f6264c1318373124a24ea0aec1690a720f5436987e10fa2153c3aa8b20814f04a40c840418a3a010429681848083010421f82d1049a0a6c30f8681055616b4633404180820b4411b40a18b560752020c04118aa14740ae852d18c60854601818904be30e418a8c5905ba0694177826504c631f45fc85b7009a072c3b38777211209841a48c6c80830574020825f042a300a020c0a707a2138c27283150622147402083f702ba14b41968357079e0b7417782b704ba317c5ef8455162a106c0508562814f0f4418a804107ee057410982dd27da029c37181a487a3057425c43cf97de097462b435798a609745f6432d986a09745f5415d849a0d5c601815d05ba0cb41238c0c865b0d5c6018c5518c631fc1a78373140a0044640415d86ae300c5ff831500820fdc1e7815d07a231c462c8bfd18aa31cc5f1841b02920cb41a78a0a87a3091c19643cf896a0b8a1abc03d035a097c05481b704c615b45348304865b2ffc18a804107ee138c2728c570ff2317c6298c610b561f7c25a85131ca22f7c2f28311186a106c17789fa862b14742969404849b14b42958bdc842b0cb4631824917e106965fa825d18fd01068ef8040814f317c6328c5718c22fc461a84550d7a07b457240a18b420932020c0410a5a14740c34041846e01040d684e109ae028405386a713fe02a40d280ef01e60c1421b820927e9029e11b804109c2135c5ff84370862084c090853e814308dc27084d7087e029c10a80a1086d029e27084d7062a10dc21880f313fe029a18ac237087e06b427084d727da12dc2f3820908664be418a8286865b091c1228bf2856f2fc43718bf4846f14b428e81848357133c15641a589c2135c21993ed086100ae15b82450d89004e30f82a3002608649ea84b10026131401582dd030100ae30f84b1002613141e7843f03b6477c0d583310dce00ac33f86790cd20cb41ab8251034a3d2411b8f4c86af00ac7978f31046e3cd2196c02b048a08ec0d28f83046e3dfa15ac3ff048a08ec7bf41ab8962004c26283cf087e19340ed811d05ae010416884150b4e0cb42fb81ab0d2e0d5c1ed867f0cf219a43108307056a17cc2c785b1242a219c0d08be8879f004c0c043578d7a1b9c33c8306866321fc11d82511e890cb63338d74861321fc11c8d56856b0ad46ae43079ab2) (q (ReplayFast.packedGroup 6 0x5144d04099838e0226340848c80eb1234340885280c70e2c23e40618812121c56f401785920b9a003c017054a037400340558d16071a00bc2a30e32005c3018006802f005c02a800700c60a7c2728547000615ac26f84f100c204fc2b982a5054619340e38d47238602a4131840f007e00ec1d0859d068a0ba2031c4ef09be018c00b8003054a0a8c14f86830c1e02741a284cf06e60bba031c01700aa001c2a380030b1615cc2b582a505460a7c1f78c670112018c26f84f1027604fc0308f19013219b403a8345024a2e1a04ccedf038e351c8e1826504c633d47fd8dcb004e17ea044c0030ada02240e381b71a8d0226001856f05460a7c2d18345225d018e001857305460e94918826301b603841b083671a8e089c03185a51bd901d60bb83a51b3e104c0d140638b460c5202ac2a3054a000c00385a70ae606f40ba8261074a16b450040178ba2001e15182a5000615b403a80070b4e005c044818106c60b446214017802e00ae015915313fe4dd2015c17105a205fc1c98360802f0d8c0db8d6c800f001c00b82a3053e30f41a281aa800f00ac34180030b4a19f414f82a500ea19b42b5800703b2013421a8681002e15cc151864d00aa098c0528119044e27e40da8141092225b202ac0030056169415285a3053e01d4336856b000e07643408573051a02a41138ac8809b41ec0d4402b802e000c15282a30c9a00ac2ce85a90e3201346a3402b8c62000c12f826304ca00ac15282a3053e0f542d786870d1208441a2402b854a00ac19682e8805700ac3458d470d16000c2d4859d054a1934026c26304be0f42015c0030b3a005c1518719046e1a3200bc0030ad60a94151829f00aa026403180172512001c5c981d9099e17e412194db00760ba42ce81f0802f018c04c8017117e0904015401780c6026402a80750006162c15282a3053e1934132826304be011400b86810cfa168c1208257009a028e1b989a6809b097c7db8c230099005e2b884e704d6005c05180ab018e352c69b81df06ad031e12d845324263b6a055c5cd1e2e3b6423281df0df1028e1db80a304ba4f9c2e640a3876e028c12c85cd09f2119437c40a39a5e350417882ec80c7026402a807500060a8c14f906f0b4e16ac2d080ab0cea028c063826304be035c07480631b061b8c6bf406384ba3f147e68dc500c63f2a074cfb71aee3ef47dd83dd1e15035e14f82a300aa059a063c16703ed028e00185a70ae615ac15282a3053e4a2400589ff007a498426788df014502ae14f80030b4e026402a82a301d2099494484cf16a1026602a82a3053e4a241a2405585460a7c34580550e760d1202ac68b0d121a0c00182a505460a7c02a85ab03a6097c0e3907b0e7607c202ac4a1094e1a2c34486770d0601d4001856f0ad60a94151829f0c9a1aec0ce85410ad6028c12f80ab0ae241bc02080d7006e026404e850d00a902ae1ea89ff0b5d028e0fb80072782225203ac2a3053e0984133826d04de0ecc03a80c70156028c345819d1035074e2d58243033b1cec26740a380060a8c14f81d3014616ac0ce41d38b4206760b3824281470a8c14f80a302cf4a2426740a3868e0a9414f824303ee028c83787fb02ce2e4c7dc8f0b1f6a069c0f540a39e7a3f3c7e68dc501463f2a0b3c2470dc63cfa055c2a304c201d405580c780061a042d3824115e901d6151829f068a000c0638075072a169c3408261054604841e74119a72609240f7823f03ad031e15183b304c21fec055c7191a9d01d615183b304c201d41658301215901d6130800d8c724e32001c39d033a000c130831080070f5c33a82690d164a241ff8003054a001c00685d1053e15d436c81d90e0a13b491c93c1051a02a483d806d82324a52001c3d70cea0a94134868b25120ffc0068415000e17443768687053e4fcc0ce8147054619340db81d3041a01d4382852f02ce101c9e080ab051a1e1c2d6838708ca15943fe88010e661cf41fc8c5d083a0124063800300d90fe601980990a1e0fe42184415874e05c46c9878088132714027895c880b1d1c63b896c87ff0f5c1f7c2a30e310f5e0ce829f27e6351c132825f04c609a415283d70d120f54108cd47028e41ec0f0c3ef04223bdc68390271b9e3c8c8059019083211940f08c1c842309647738eed1b76084465c43ef9ff23fac7f18dcb042233d21ebc19d053e4fcc6a3825f04c60a9432683d507a341ec1d0c3a107a209646838dcf1e46408c60a900a87ab00fca6d43d197863fe21d0cef11dce3a9465c81a71ded067613482a5053e1a04336839d27e6067421c83a0833b09a41ce8395053e4fcc151868107a105069c9819d1bde0f547f58ffb1fc61fc40a0419d8f723be47738eed03de06721eac23f07dd0f4609086210c020f3e293861b0aa20f3c11f8dec879f1ee49008ee6836b3bb4809901b1fd6164c11f8def1ebe098c12f907b1b9a3c7c0da921a8743002c09086b90592186c173439d987a09a21cac6830d024942134c2a3053e133c1a282690d023f0414f82a3099e0d141ca93f304d213a43408f41047e3b3a1cac2690d061a041ce82a505460a7c7e084e9005641bc9f58435033632341228cc684d30e7414f864d072a097c134857120de4fac06bc0d707423c2c7dc928519c613247da40d79e223f3467380d71f890e8612e8c8d1a9235f40d38d7884d3) (ReplayFast.packedGroup 6 0x228411082bf0c3e1fbc0dd8642801744d400540d781ae15ea0adc803019105161b888cc828306c41e1413f93ce293c5688acb206e2aaa09dc21727d5048e70a82531c190466389822481b722ac31140c581b60312070c58901b636e43fa85b4818b2e5c0628fa281b72e5c12982391ecd03161238f36816b0ad4183404b8022031402583d305ae02d2025c0c50022012c6038c0901c2046405492710c12182c26040c58232038400880db018a05141e940c58022038408c80db024600f402580a9079a49c42b685f30c0e4fcc72081db018a193413c82731b5a383409d85c10d0a38ea09dc691045203cca6d40c581c2036c08c80a924e2181c0088123018a4fb40ca82251671031608c80e10022012c1e68e3301b6048c71f8dd5173244e449b404b8276038408c8011027e004c23989ff028a0f4c2bf80e10022046409f801308e602a40a283d324e215b49f989ff067e031409d81b1090603bc153804b02b60734139839b04521a140a0416784a61f620adc01101c2046409f801308e6051405483d324e215f41ac8bcc828b0f34126856d036e454c165915e80970a4c23980a907a649c42b6860727e606542148209028a3a3473d8ca308c638549e180290095051612986531cd105063c9809f061a0dac2dc8b13232904fe070817d02fe04ec08c80a903620044113813f0c461d6c11a91a508e605042b682d70a6a4fcc1e98279043904fe008838d027e0f4a0a0cc1904a6303209fc2d700261e7209dc011016a0464070801102760f3412682cb05ae15b491b81b68277048c9f680a9076a0f4c938856d0c0e4fcc0ca82070276094c7438e1504f222046d8413b81520f4c938856d27e6081c9f681230c0e06541da8e651c2209e44408dae824718dc44383d282330044009875281d303a408c8251048a386208cc8ef1c6903a64618d1e81c3004400980df81be399c71f82511a55037e06f825d0d41037e71a82551a45036e00880b5802611ca041d05d02d610440b98401016a061a035c7110105012e025806a81af035c6d382531b29035e12a82511ff1032e001871e818f23ac368409d9cc239a464e8e651c6a109c6d740758e764a2423880750cfe02c404e81210a1a14dc2a08181030a516c94881570b020752058c1ad0362131a04ec09d251211c425687a10a1a002429b8541024243840ad8c3c813b027400481210ff6455438a409d88e21e84944873b0ce601d428685370a8204848708c3d013a14b4058815902a62b72058c53721c214cc61e873b251219fc03a840d06963ae204ec53721c2413c61e4099840e4f82037c49900de094c1258eea80db269c006806d134610943f287dd12fa4b64903877b00d20f9c3d38fb112d5022604e89a3205e1f8487484f7135202644be92e912ae02246a191d28157089c4284099811202744d184f70be202644c6409d8a9202c4238808980d2269c04480ab013a1ca2044c069134e26a4044806300b234c44d240899352268c895897d0112267a058c9a30e6e0e12055c06912ae26a43559173131a018c05589a326fe0aec4be40ab92ae01a44d4817100c6268c7f0837522be01b40c2409d934a26a40068703279902664d489a3259e032c4ab91d112f900ae01581052071022635883230d4633fc1e2844f05a900ae36d83a9207202c48ba400d934a00ac006899e80db16cc4d1402b8e3e1a8c4d289a30a0200ac088806d0f061532036c7e30fca1cac2ec87dd135212fc8ab83e712fa1abc81a8ab91b521b0c35f806912d6267418b8da08057268c6668bd8801b2634326800d08e2268c28083710ef10036308898d0da601a4284800d13464e043f190cb0d461b92006c611131a15241c286d30dee30fa003c3310611000e001800d053e0aa2001c00d0006001c15289fe800730f4003825f04c2003414f80030056022418582d100d9022616b806d838628ac0c0402b8576445c8af82d722a5000e151829f000615b40158345099e1462015c00704c20034152802b036d01369f9803d0b7d001e50082a3054a16b43f48007002f0e9c4ee400d801a1a040268630801b0264036800d066a048a006c099024201b4336800d054a000c003856f0b4610e400b406d809a351a00bc00b002d013604c8147001a0a9414f826504c6097c02680ab00da1a1c34481e10b3e4092036c0ab009a003412f8263054a193403683d5074101b6044800d01520274026800d0152097c13182650362026400180070ada06dc61284ed28b201b2055c00d0132099412f868101be001c2a29078809b0034152826104be0994026409d85461c6437883a32349026604c845f013a0a9400680ab04c241e40b89305072502ae14f82a5001a026404e867d0d0639b45c984d300be0a94151829f12520db43f48214813b026415182a51cda003414f8003000e18fc06f86310cfa1a0c2d28b9309a610d40cd4099863e003404c803f054a536a04cc6810c62098c12f829f054a19d434586810d0e0264033864d086a0c3c26c8405013a09643ed40998d020034152829f1726026204ec2591b62385446c8e868133325464e82591945022615282a300ea0224031c0dd0a92018a044c00d00ea0a8c14f863f20a61c341a284cf01be090c34185f880eb4a24345873a80c701a41c28051078e0d72006c00d00ea0994131808901321a0c03182a50546))))) (q (q (q (ReplayFast.packedGroup 6 0x38c8fd4173921a28bc96c8b1f022626d2071c5010cc20edc89b4015a3a613ec1ba80e324ee05cc35191fb002a2d520b9cbb1284e2d3a071d1d306ea038c58c815b83122ec2071d1d306ea038c357831d23a60dd43518721104a121c3a740e3a3f62c7a04bc02b012e474c1d791b109f60dd4071815b06de034c57d415b82b61c9c57d415b863a43c2071cb4f105e2c6204bc02b012e441c0714115800a1c7c73640e3963227ec194811515f60ea445a80e2822b140445a82c706ea038e0ad897e812f034c4178b4f075223fc0ad89ae8057054c0b983290056025c54a80e30e1a414c53086af0f361e8c53840e382e600ac0a98329012e2a540718a6122da29c41b786d315b2416c0ba895881c70ca429b86af266a1e6c088915314e1025e02880970c522a42015c32900b20444015933500b204440719223163e1f1486d882700770acc5aa402b80b20444705803b0a6e441c0c188b5244600ac3e2811515f5060e02c811106524cd20b9c00500ea13ec4ec86a300b204440719223145e1764883881115e227ea0a9c00516e605cc5d28075144e2ea419481831756054c54680590222441c99a8b16830700145d48173174a01d45138b7303064d545464183800a2dcc0b98ba51752016408880e282ef185c3d4417382e62d340a98a8d239226b20b9c00516e60dbc2358ba882a700145b9804f17510466002805c821f140c18d9402820f390c6af8dd481f319e433d8082819f3df466a84191ef5032e00286db0e320102064c67f0c3d016e20f939f083a016c5cd40b982e24572041cfe319ea10647f5407182ca043a007c005010601c4007806b000a0a441b98e35019639b2007c083001e4ef4a4580c901720dac0678a6314c2493c53540cf89a200142678b1d25322c9a064c00500e301c452f40b993de0144536804f1675021e05d82268107020c2b985850d4a3612041c00520ba003c03580b9019e23049ce80351c16032406a83b102e6020c043873906d61c6c30f82930af5033e035844501aa45d407c80f7019e041c30f82670b19041e266868303f1033e06a844501ee0d2c39c8082817311140c0400f90b604840c1800500ea041c0c080b9017a003c1f980ce820f00145338b0d009e2cca067c0cf14c24f7453540cf800a01c42688341163902e60028a631612013c593407180ba2c42035c00500e20dac0358ab300ea227c55a8345099e259c02e93bd14962ab42f78aaf0e02124c7e44071800a01ac5598aab00a22adc4f7896680d70014555806b1496013c55a406b913e01ac55483a502b6259a035c00515560dbc3698b1b1569018e9a481d08097000c30f4013800a2852008c7191cd90016009800500220e3402540138542004a026c63504190016009806b0009012e02583d880830084026401380960104009845e809b37cc02685bb1dbd01360318c7a8083033c020804d0552065a026c041185a069413080b8808327fc08c8153034a01c408c8153034a041c067820b008200f40d682ab02fe0e340264153807a06b41e582d705960d8415580108233033c422410780d60e4400840cf80960a6c8314071871a00460098107019e041c008807104c206dc95d856d27e6117a083c04b07b6012c282833d009601c49fb845e80e3041c00882a1030e09941318623000601c42598b671b39041e02580d6819f00446a740b980960f6a031c2531bcd00c600184c6804302b4018802110e2004c067913501721a54031827b0c8220b421d93ba8173033c0568031274221c433580b3017203bc40c81bd020e3e447628dc11e1220fc7d340cfa74221c4a6d803f0076033c2d18ac8819f13a443840ad821a21c2031c0631fd500c64388601015a21c413a827727421a5405980b9006206d205ccbe109560f52018d3a110e209dc34a80b304ea193430681071f223e7c7628fa7023233842cc8031017216c4067411990e209dc9d08c510c9a18347c88f9f189e3b147d385990062054c2d88ce103f6033e20d876280434e8443890790c0206c405481db019e09d413b81cf0c42162c2d185a50b36089c17382e90582083c00f802102322da46e58cf51fe63fec1818f8682330bcc083c24b1dce32e47788ef9084e36ea067d0790c0206c40548107019e01e40c58621044e0b042d182e6820f180483d80cf8ec21882059c0f320f5018e8038f988037193400d81190166041c59b88a9291626f44d9862510b1006e03a801b0e1a018a00dc1cd019e01d40e981d501ba05dc351801a83ab533c34d869921f9074e06e8d3c819f03742a48385039a0dcc06741cd81ba15240448051039a0222067c0dd0012074c06781778e1a01a44b185c50f4626245878998819f074c3868c690a6e431c00480dd157e01a40ea895d12b20ff40bb85c50b86033c4a941d5801201a438685490326235c3d1899083a701ac7338617133d07364e9847712c9071e025871681330eec04c40018b22000204cc1e505e2192a01bc0370132081c2b581be837b19fc335867b01e606d67f18f871b963fcc7fd842719e906ce5a18469167d06ae0be8270835337545cc8e32815702ec82e80ab08ad068e7358e8f04a6390a0cec59d084206cc1b2419b800611ca0cac687038d061e73681871ed209746b04187848a177a0bbc0030d1d0296207932c80a700cc052805282eb0a744c98333075a) (ReplayFast.packedGroup 6 0x11415a8069046e0c6c4e58503139e054c44c89d2821f0e944cc404586ea01a411b89891396043c4e74031939e272c1568069008a1f84874906d00620abc4c482bf06ea0b1c4b190a727de274c1d38998858f02541d289d32332266215fc069046e272c28182b5012a054c4e942b5846e258c1be8e76855f01a44e789cb008a1f848368237055e1bbc4b18e7707020de44e9915713310abe034837523b60e7c4b193ef13310ab624a89bc808b140c9c089bc806301a44e58031008a025e3f091ee808b08dc034831b131201141ba906d075601a411b831b1312258c04b872c8063272c4e784950061025e9f780971331011673b83b71cd900c61518329137900567a28f470832105c6648f4927da19e426380f1117d001e0228015000e00c20d9ce070d21001600281b2827f001409f40a3800a028a03ac00500e90226002808880db0014036400d800a0032155c005099d0a9e002878c854b001427a42a3800a1e0a150c00505590a7e00283628537001456d4297800a275a146c00527750a1e00285ea84e300145024127800a049a135c005125509a60028a0e84cf00142a14019800a0062131c0050de1030e00280c284bb001485b425b800a2b2a12cc005109d095e00288f284ab00141574251800a2e12126c005158d09260028b7c848f001453f4245800a2e0a121c005161109060028b7e847f00144724237800a269a112c00512f9088e002898c844300144d1421d800a267a10dc00512ad0856002896a842300144d2420f800a2e2a106c0051719082e0028a1a840f00145a041f9800a2a020fbc005134107c60028b0a83df001438f41eb800a2b320f2c005149d07860028ace83bf001450c41d9800a28720ebc005168d07560028af883a7001459f41d1800a28220e6c0050e3106f6002871c836b001454341a5800a2a0a0cbc0051509062e0028a6e82ef00145444173800a0d1202dc0051729014e0028b90804300145a44015800600542508007166900562d08007000601142cb803d002a179c0df4015808a190400181ad00420a1c10480148043001c00180450b2e00f406c9260800f128400386790b36188491c84db0abd002e10d822305d2088c10d906505bd001e003800325e9001e340802103160084250800b219e1a049da80090c02131405a83f71736198c20d8006804319a4340800b219e12845f0804500b64ed42ff85370771002e010800b0cd21284029803302e649848be405381d633b2005c02102ee12842b9800b00a612245f28172804312840cb855f0aba136c28f923908f218842d38020832f1a040cb85a70315065e25086212472136c8f3418b808a1312010c66d004105de250817701d6157c265855c82ef12843e58173a51248820afc23b199105160028373028902b633c80ac82bb023c004405b80b6056e21a8008823f00141b183b30af1044e9fb938f00061d4a071c0050e3e1b9c06b92f92741024e4a988c512a90176952800880772da433f8b9a802b517c2bb85bd0b420332009c5970ee61312004c0150012004c5af89b280270054004815b02d600ec0494009801200ec4ec801314e2065c00a815b06de038c55f81130a06356c3518a92801300540048113007601745498501002629c40ad836f0e4d01769478014807700ec0bb815b009e2eca01dc15b009e26cc0028013007601745a9403b800a047c02e815b06f200ec08982e51459047e002811f0076044c0ad805d0026057c1f984f7174239840ae844d16ed00ee00a802b93de006a00ac00502e600540898075145e2e8c01580c3176d00ae00a811302e605dc5da802b176d00560b984f70a9e1f8c8658bb702e6056c01d801382b6062c009818b0226065c0ad8373002a1b6c4d985cb15262e8430b81a50a9e2db43f0851720da204c8198b1c834b062c27b8112832f05dc5cf82f902b5062e0cb8005031605dc0b98bb51ba62a4402e8bb2832f062c0bb89b0831700140b987b5174601d45178bb7018600ae0b9815b152a0374252802a83130df494b410f852a043a0c1c37d014d05de0ad81698c9a05da096c31306f205a41b786d30f2a0a5c172910920da1e2409690c8826304c41be819082eb123c37990eb23dd05ce002815b0dda05cc38b885282e71bb40ad80510025057e0ad836f16a5056e002815f16f6056c0898b71205e1f8c86588c916f1057e002815f220e2c1c0ad811302e6285c96c8b7882e74a3c0afc005133a001453e805d16f1056e0028b7102b629f403a8a1701862de20adc005133a001402c8e0b11c24174043411f823e02f40c04153852a121200ac013002a013c0ad4015800a013c00a90b709da057c4ac4011800a0042089c175000a044c5a78153031a2ebc5ba815b82e2024e049801482a700140c68baf16ea054c58c91db0029054e0028bb116ea0dfc0028bb102a62ebc0b98b7482a700145d78113169e2dd40a98a8f24ee474c58c91b106ea056a0bbc3730c264ae2089c11302eb054c547411382262ec45af89ae822700145ba88ff135e054c5478b9d02262c641b7817682a700144d78b7509a22eba071c0151525025e0028993055d00560158015000a1a8c547862f152a109445287e314c2432c159909714e100560158153012e00540718bb102e60dec1bf8b4f163244044d74173867628a2071c09702a600ac00a86a302e6)) (q (ReplayFast.packedGroup 6 0x1c8445289cc80b30dcc01890d500fa00c443589cd031e01641ba81110d6d01f601892d9002101ae9478068806300448958061130a10943f190cb0062089473681cd0566374c4bd4061831a028a018d12b06e60892017c4030011006e317896480330064034916d1ba601f496c8d55009e028a00cc17100ea46c4870916d0a3e29d403e86af063a29941e2895b0d460fa49ca882500c200243f98960802f013c0b1400d8d46006c00b800d00ea4a3c134400d806200bc00d800d012a003403480310036142400c8900802f00c4006802f00d6006c00b8173012a201c4b08a6506fa0c3424e80931f65005e018802f0036003400b8095900e0daa00bc0750062006c0068095002e0c344af837d07bd005e018801b001a1404233896112ca17241e0837506ee005c4aa40958dda0dfc1ef849d14ca2582018c02f001a259c0188979012a2544532838f12e601d40344095806225e40178967001a01ac04a8075213625cc4b48501261902560178967001a00c44bc837f00d601a40b9930f1f660e944b44031801a006c4ba802f12ce2104018895101824a3c04a897300d225c42479035215247ba018c96700d629941be897300ea024c0b98fb2805f00340178075226201a4018895111ae211c4b4916d12f100c60178549003600340188375075a0f7c24e4031801a00bc2a4801b0062201c24e4031805e01d400d800d023645b404b8996805f045400dc02f00060034053801b066a47447b88291009e254200dc00d003600bc05380a1000601a428480e71ee23e147c382d9059e07340cd8f6d15ae0eb483c8f791e520d4c01840e780d21424017801b001a0a4457586611ab600c44bc40a1805e000c00d800d014e039c050818081cf000c436827f1f8219a421f81cd28ae212a053c327065201a402791d112a1028616d82d710e901ae193831d12cd00be00d800d00d6029c7fe8fbf039a05cc0a38121014237ac35784fb15e2204486580e705963eb40818911078a24c401786cf2396421415c40a7801a01ac001801b014e05cc16c8041039a0284073c01b251e066c30686eb104e1f74578850114e902860a389850142013c4c5928f12a501ae193831d00d5029e00d8fc100063dc4006833903363b1c33c8fb903ea01ac45289728063006c56b8813132a1b2c457400d8112003400d82210a0201b456b8d5b0445003610a8259011208442e480a7044a1abc19080e7001a05cc01880c11f66005c10d83830445039e03a8221272a0872053c00d0a9244c410d81930439005e0b88647002e09546c9801904623dfc0ce8f848147004435180a300b2044491185d90f8a204441380a701820f8c12c82b310910306049818e814f01d40348537003615240088089093a071c19486c12622171c00440a380ea01a4008821b01460e5c4b240a380ea01a4008821b0652006c4b086a30a12024c051916d12a61abc14a837311d9028e10d811b12a9025e008807500d20ca4351872e812700c400883b1075a025c1ba83a700ea01a410983290322024a04bc07500d2006c4b0834d074e265a022c50b001100c600883b1075a0e9c10d8225044601d403486a30ead004601889d3008a0eb404b8999002201d408d8236812f00c44e9916d008b2624008807500d208dc18d803113a6006c4e78865052a01144cc836d077e04bc4b14045802200c44e9801b139e08dc6e9813112c500c6008807500d2006c4e78865046e0a54022803113120c6c51e8963031e0cdc0874031802244c4008801b139e011401889c50c5208dc14a896301461bd2022c01110ca08dc1ba8381031e258a018c0110036273c11b807500d200c492980448063004400d89cf046e01d4034803100b2011605389628063004400d86ed0a6e049401881c70aad00c60048111137a004403a80690036273c30a8493225a498498087c11c16145483691a712c500464e58237014600444c4804513a600c44cc880d00d24a3c01889990da600444c480a3139608dc4b1927510160c4c3aa823d223100c611b89cb014600444c4804513a600c403491b112c640bc1be90f50fc6145c0b04031846e272c0518011131201144e986db02e200c44e78503063604ac83a936312c61f943f683a9043e44743cb863f02a21f1c1e492a71166019c4bb828f0d6609d46c98132808b1d340504011814600c44e7804513322b5c0084045808a08dc4e593630fc241b4881912b12c5011601889cf139608dc03480a10272274c1d7896315ae26643ca8313062e2aec3d940318c9a025c01881ef008900c611b8295012e01a4018899906da225c0608962806319348b680308183272c04b80690a06193401881ef008a455c0a940978c9a00c44e589cf046e07bc04b8963018226640c4812c818300c40f7809712c6273c11b91570262262204bc2372362072a018c9d3139608dc05089d3037a272c4e78237028e011401889c5091e05d404b91ef133203043f0916f2166258a018c1bd028e01144e98237006209b41c080e712c509b60a381bd006209b44e58503139e2e2411b426d837a08dc1568e7704da1cb2156c237076e09a2073c0c11396273c156915713a6039c04bc48f08da025a156c2371396140c4e7899902a6274c0ba80e781ce27120a9c999046e423c365836f0c262db2022c237131201140a9899906ee0db47eb41539312) (ReplayFast.packedGroup 6 0x32016cbf7001d00a6007825f1402003c102844a804f00340078003004e00fc0218180804f0fcc9de8114802b0a74013400f801e00b4293800f0c3e0034007802d0052002425585db00c24b7c00d85610081003e006800f008e01241fb801b006239b2007c047001e39b49de8015080650240de4015808e00b40268472801f011c016801500d61a4c34885e7001d01ae03584c7008e09f407f406b802a011c01691df00c3006c96f93f4802b011c004804907ee00540414049801200b4057806f009210742b48586808f011c2558061008208b400a4061808e12ac1fb80151cd9011e016806b1cda0184606875308e6009402381bd02fe0b44063406b80d612a4004807108e501ae7368061805a1a141158473006212a40f74049815e399c03680ce806300b400780150062327407780b110de00f410482bd01760fec182809f1c9e399c0168e35047a05240308e1f05a205f40bf80c7038d00c664e8e670012033c127803100d601ba018ce67002a00c452c80488063005452c802d001e005410480091cce076c018830d00e63f647ef848b1e2500c601680ff0dfe00c2026c03101fd00563268009005a003c0ed8e67009a1a1433780cf049e08f400a8c9d00e63f647ef8ed30bea21bc1048fb51e2602642e08fd304f2371a039c4191cc50136016801b01de19cc04e402d81be00b4262808907ee0224004802d010e02d40268073083601f2044c081001a12ac30f4087810219ec30f40818202003203ec15f191d01ce6c4823b1e8900b630f810d001a00b403984ab001201041fb802880e703ec13e8694805b0434006867f005a006a038c3f700d33274732841b1cc1013666a80691efd00b607d81b30b4a13a200ec181003a00d40d0811d024200b445e89e4805b00340c0802d01fa013433f80de809b0134071401d830200742cb843f098900760c08063003a4dbc006406381ee0032026d25f02e205bc0c08d8b069610fc0df914b0b2d00b69d0843f01ad003e0138063001e017c0d8807108e61494013800f00be018c0d8807108e637e471a806501e62954731801701d6019c730803b00124ef4047804d005a07aa038c0f3017602f40df906f0b5600ec004807b044e1f6202fc84510e5003e013800f10e64e3c500400f804e018c0d8805f1cce11cc83793f7003602ac0778e35193a39940128e611b5e027432e820105ae19cc13d835b14ae07ac2ca909f001d017e064801b00be2f82031d3f510e611cc33c86c88093012432f86511f0501267be86531fd1009e07a8e6301da36bc0788c9d0006009c5ff8df90c3e399c500826504be39a470885f50ca2307a013c0f1193a03b46d7804901ea398c00d8e6520de187c20e86311bf2399c13281fb004e018c734406d80de093c035c4191da501a620d8f7a80cb37e40fa8e64809b023c9c78e6d01d603cc0338017277a0a447318df90a4e398430f802d8b3236bc20586690cf2508c7348e65279611943fb89ed14a62ba40168db68077398c73084171cc900a607c803a804b06041a580a9017e477c012806100ca39ec01484bd034500a665191df1cf600a4733806105b20b4c0ab804d1cb2392c8e583bd03fa1d140ef873507d201ca032c02500c2477c1298e61193a00a403282d905a616ac0ab804d1c9e391c0e189372396040c96f87410012072420d8e1104123992032d1df02cd01866ec82531bad009671a8e3f004a0b6437181a2804b38fc64d8dd51c6a477c0ab81a91c6624dc08382d30b5638c40e1802502064b7c3a080090392343c104812280b3094c696404d88c6094c7278dd702923272023c16f069605c411a856d038602c40b281cf03b617cc0b691af008e013411482d70302003445e902500ca0a2c040828700121bb402c8d0f04a63a1c51f8d031982195c31540599cce0164030862b0ca6193c7bf406199e63f7c20d8fee80b332f4789841b1e2901361999492806300c413c8752806306b48ef80bd117a05b407580ef002e02ec01884df09de13c417d81050216479c219818522be1484026805904fa146c14f82a50c6a06f47ff4059850a15e408f863f0c6a0adc8f1404d850209d4385811e806300c413a8752806306b406880bd117a05b407580bb00b201c40c28537016e0b0416581570f5a1d4c018827d27ee118c0d481db009901660d680d1010d013613582530c9a39a47088299193900c610581df03b2185c60b401b886a2e6c0044017817602f421681b1035a005c43940198956002200bc16b036206b405e8eab01e203d407683e109be13bc0cf944d000609bc30e847f009900462ee80cc801b00c4008800d0146005c4af4011809e004200bc0310022013c006801b0032255436980171635006e018804f001a006a018c00d043600c411b821d0112064c2a4848705460a9c0fb806d080606e43f9863d044614a4297846f01160dd4172806880630874006821b0022064c00885010a9a1f8c2a4806d001a086c044916d2492088a006c00d00620bac0448259018201b2006c0610062016403e800d132a01ac18d88c500210036006805907520f8c0c7807d05f226e2006c059002200c435791b1075201a4095831b0a760ac436d816b0586281c86e880f00ce1df417b81c10006364c1b98133001901f6049807d00d1024e947805980620164034807523a60dd4008831d0d46))) (q (q (ReplayFast.packedGroup 6 0x41bc3ed4001803a00049fa906f04a600ea000c01d000200b2019c537008a1562016d3f504a63992000c02b003a4e3c2e1865d00d6017c837827704a639847318e11089e0002011c2cb003a4e3c019806b005a0b5c618802300864fda011ce4b1cce38a4011834f000900b612982d905ae41bc3ec402b83b6017c016802b03b600ce9fa801c805f0aec002402d805611cc30080ad038900ae0178473005600bc01985d503b600b402f403383d20774700402d805e07cc02b8601036200ac032806d03b608641488293049609d413b81b700660274054805b1bfe36ac70280a502f609cc00f84651bf600b45d68288805b0d9406d86db241600b40f8811d00e500be03681db005e00d49c785a700be09d409d8062806b00bc03681db05ae017c13b80df00d60274012402f805601b4017803504a6048c0f48e86806b00d40278201192d013e70981e7194100be70881e91cc900ae0368e3d005622c470681e31bea00bc01ac5a7027500be036802b1c7a38340f18df505b2390c71a86e31c7d00ae015802f00da076c83782d9020d00be01581af1c6a01b40f98057006a0bf417f8e31009e00bc1a4800504620864019817b00e6007a01ac1db27c22eb4239402b80da076c16b81f302aa05cc0ed806d05ae07cc02b803502aa026c0d78e3d1c6a0bf417f8e31009e00bc1a48277000a3904015817b06ca457c01f80310caa032c02d406d83b6159c036938f003901b60368e3d1c66080c64d81ed1c1a076c06f805f04ee0274035406d80da094c72c81ff1d0d01ae27e806a80db393c0ff8e6480d71a4402d404f8f220d84002402f9ce237ec0fa8e3680570d8412f80b30431008629b8030800b0014010804f00d90086002802100d600bc01580b0805f00bc03e406b805e01ac03ec01314b901ae035800480db00140178b0300d600140178b03016200ac010406b80fa027a017c06d16ba0014010809f00d602ac9b187e3219600bc72e8812805f00bc02d406d800a013c04f8005002601ac05580210a1229cc2a787e321963974131406b804200bc028d05300b500be0368020800b074c010805103ae01b402d80c9015610943f187af0bb21ab40c080b70c2e001431e80bb005d001610380052321014603580ab03ae075402880c080d7027c0eb92d903a9014604f83230d5e0e62010c013018e0144055802100d6027c36693630fc6432c8488b5c80d718bc0554051818e026402d809f028e023c028806a818f026402d81d7018e03262a4808f018303040c540c78132016c0e680ab03ae027c00193631cda1f8c72285d90d5a0604049825304723a443ad8e2e813319340e3864d0c2620ea036c06d0132031c0278b5c818f260c04c406d81321934036409983ae004c0c580990183064c0e94099813e075c284864d0a9207bc2a787e30bb21ab404c81850a4248ea04cc533247500e601c808c80630114018402f813200ba010c02114f5027e04f80c103a2013c509402f805e002423f40c18026275205fc097044d006600c815a817b006402d40a78c82016a04fc075015630f40498095017a01dc053809f0282007c23a80bb01622c0c9ee8afc817b30f404a8093024201d4055800f028a0d0c01480830177074c13888fc81630dcc05840298052029c0ac40b181620c6418e831b062e284c0908ac100de055a05ac06f022d02c6055801309ee4c2c0698a7880ff01fc02d40af8006016a055c01314850216017847e806300c42ac407d80b6060c036c01305f229ca02dc013010a016c036807c801b03fc00640098012003200cc0190019021e043800c80f701ec00640a782ba0032051c4a300190286256800c813f03c4006409d81e6003204cc0d9001901e603c800c812f03440064095817a0032049c0bb001901de03b800c8027004c0064011835a0042026c04d1cc900fe01f8e62812305fc0d5405f80be03a2047c01301b9023620583f28117102c2f74009893e0022044c5e70011021e048800880f701ec004402190560082042c07d00da0be45e2407d80fa065a041c373001d01f617c8a9680e704f416240718c9a07ba037c08d001901b608c800c80d7152413389e114f6030c5b740698332105c20e8cca80c33d6c7ab8419199d006e21a800900c201a400d8cd880d3105c20e8cd680c310d40308008809310d4004800f00d20124035841919b6092c65a406b865e3e32034c4350012003c034806b083a08bc00d406b8466003a034c4170836327a030cf9319b610647c640118b4200449fa4055849637f2026ce01049638f2024cee904963e4a023c4171c71010e13d907e807f37fc1258e3a805b07e41c4820c802f152414b805113c1004e5af80170716035492e860509de00b401f8013090100b606a816b002e497c1c58003005a068404281cd00824f5406b401384f619143b78012807f497406a816b002e497c0de803f04c2187c0c3403f82d6005c92f84af005b005c00e40298a1e0022013c21702e5008e0b8836880373e2c20d8f92802b03d4006400f801a006c00a800e8037008c00d861e8047008c246401b8046003c0148055004600a40078027032a006a014c027005a003a011c027001e008c014802d8d0619f400d40298c3e008e64e8029004e00b47338069007e362478980231fb500fe01f8e6510fa384201fcd8d034e352a018c0090952) (ReplayFast.packedGroup 6 0x44412286af002e1a8c1f540078006090c96c82448007000c0ef802700022b14044802f02420cd4037835505bd000e00180050222001c0368251003a0912003c0270001001629b8185004e000401a40038006141c0098247025209049b187e5223a00240028067013a21dc0a54005800609140078017194e001401d85230666001c150825102920072004c241000600440124003804209049b187e121d20054291800300120924003825100460912003c24126c61f8c865802b00d1000e12080250006003400381cc802b00840024007800e0922002c013048e0904002825126c61f8c865802b00d9001637692cf039a00140018015004e025c22f403d8036003c0138e9080030b34000403b8076000201cc3f1000100de04f80008067493c000402d8a960002015c3510001009e551800080474904000401da79a000200dc611000100662498000802f171c0004011892e0002007c071000100362478000801705a400040078c921f4c297805c800302bc00080bf010602741b9802c8003004400080af23be005c00d8007017a013c00780591a1d001e02880010016004400b91df002600740578081001a001c2e193f50032014c29c80a70486077c3c28244803702bc04b4017a3be02bc9ea8065012d004605780410002004402680450102149c0244011815e11ca005c001001e02bc05085370f7a00cc01e800d012a0dc40468035030a002c23980450091002e168809900c601849da8011000f008c00d400180a202bc0a08013003a000405087bd006600f402a8093002e002c23993ed00d6009c01b800705a2022c01580aa806f02bc00e80510002002c05080130a6e1ef402a803d012611cc9f6806b006e005ca55803302820b740c2802b050e0a0a003c0af003a0144000800b0142004c00387bd00aa00f4049847327da01ac00b8033028200ac17180c501c2044409380c3048900ae00384470a920a6c29b85410c0e02940238035030a023c08881bb0161002e05085370ab2135c057803d012a024c3de8055000e15040a08bad0d72011430d9371001600e4066802b030a14d403e803f02120b8400f805700f20aac41a403f807e05ca015c17d005500e629b85410bfa4204048802b81720b9a005c5370ab2135c01e80950a824f5415493b5016605b48404001815e000404e80ba80030144009801d015e00ac05d80250002024ca55800b027e093412d828d0922012c042400b815e0504043800b0072010a028c0af028230f4049809500a2017c0378077003e016c039405f815e30f4293805f008202a4026804880bf045c1544051815e030461e8095012602bc0a0805100de01dc00f8473015a01ca028c121187a01d40579295039a045c23980ad00f500760288075015e007402f8040803b02bc05a8355003a02b40444051815e0304028805f839a026c03f805e8183010404bce6d1c8a08e41298e2f27aa3a42028c0af0282004c050853700a2156426d8017007a02540608185006a059404b805a818302842a4805100260a6c019800702220304058c0c70196091c05881b4819714f409480c3048a1aac195814e8187030c10780c98c2e0c92063c24d03c2030c0f240c1814214dc2ac84db0182025e04b80790285030605080af007a024c0a08226807b050400e818124be020401e84dc817f02bc05dc0df01d24f5410c40b38282024c293801f00f2006a058d4df02ed014e02981a4814f12440124065809a011400d400b807e002a029c2410326014a02fc0af003a016e02f8065014e11ca01dc64d00750046008805a8143028402d4017802e016a056c3470226016a020c04100b502ae1a3811e815302b402d40a7868e4fda052c347235d027e326826a800b4ddc002409b800a2b5c02d4099a1620012047c3ed0009022e319800481130bd4002407d868e2cc203dc25d000901ce0bc800480db45b40024069a5920012032c34720f1018e36f800480c31b74002405786be001202ac70d00b5013e342805a809b19fc02d404b8c7a016a023c63b00b5011633c805a806b05c4002401b801e006c11c80348087011c71e403f80f2089a01ec079010100ee0f7808b1d1500d60ad806900c1001e003805a805b000471a4003805a012c001805b026a09946a7402d80023912012c02d004a0f940a6861e805b00b401a805b00060092016c02d0f5500d6326802d08ba4be4740402d804a0994741804b1d020c3c5ff8e7f0c9e02ba012c0011c75008e13e806a8033022402d4001805a00040a080350032037c3a980a9010e003405f8024803300040168035007e4f5401180e90112021c2938018806b21cc23986010c3e188404485a5010e0122016c001007e00d443984730c02187c31085e3005900d601f80010076037c01a803d03760fd201dc03f27aa169c074803d07ea010c11c803a8087388c20b84191c4e4fb464c403f9cc600fc12982391d024f547124035806a094c01dc03b27da003a01ac7db1cf64fb420c8ca28047169c02d90770cb6196473482391c550006000887308e618043108001007e11cc011859b005b1694026803b082e0152011c001003a024c04a814110e611cc30f90790c0202b431085a30b4a056c03d801f044e0b041734001805600749c780230002399c7408e59077a00b4019825b27ea0934146806b092a029a016d38f27ea)) (q (ReplayFast.packedGroup 2 0xcc010400980061524009800f00120032007c0030012083a006c001032607e2004c001000a008408880c88007003c0014007807a0002001c027006e3a42000c00b047e000c12180270002001c0ef8075187a04840398241012a024c00f8137048a00a435786a30059001e0018243000e090429b8031000a) (q (ReplayFast.packedGroup 1 0x15240014001800200140c9800c800b001c12b8021000a000400c801b001204449808039087a02dc09280a324be03940b2400d800200f40098001036a) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30226 : (runProg 6 (evenMask 217) (s30226,get4 s30226 0) p30226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s30226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,Z7819,(R u1 Z3 1)⟩,⟨Z1008,Z4997,Z1008,Z1008⟩,⟨Z1807,(R (R Z6240 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z177,Z4108,Z177,Z177⟩,⟨(R u87 Z1193 87),Z5270,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R Z6698 u64 64),Z2048,Z2048⟩,⟨Z2881,(R (R Z7384 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z405 u80 80),Z4604,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1393,Z5659,Z1393,Z1393⟩,⟨(R u43 Z2248 43),Z6876,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3246,Z7505,Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z4841 u8 8) u102 102),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1582,(R Z5764 u102 102),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z6998,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7656 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7844,Z35⟩,⟨Z1034,(R Z5018 u124 124),Z1034,Z1034⟩,⟨Z1859,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1859,Z1859⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z7324 u16 16) u80 80),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4272,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1235 87),Z5303,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2083,(R (R Z6774 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 (R u42 Z2952 42) 62),Z7406,(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4656,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1422,(R Z5680 u102 102),Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R (R Z6922 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z7557,Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),(R Z4861 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,(R (R Z5793 u102 102) u124 124),Z1610,Z1610⟩,⟨(R u113 Z2552 113),(R Z7030 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7682,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1101 22),(R Z5048 u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1904 45),(R Z6416 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u87 Z2823 87),(R (R Z7340 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨(R u90 Z1286 90),(R Z5370 u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),Z6802,(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R Z3074 u64 64),Z7431,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4741 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1453 90),Z5710,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6943,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3412,(R Z7596 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z936,(R Z4884 u8 8),Z936,Z936⟩,⟨(R Z1647 u64 64),(R Z5828 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2617 113),(R Z7117 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,(R (R Z7740 u64 64) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4034 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1176 87),Z5249,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R Z6582 u94 94),Z1996,Z1996⟩,⟨Z2859,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z343 87),Z4554,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5392 u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6828 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3153 u126 126),Z7464,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4780 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1513 u94 94),Z5734,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2490 49),(R Z6970 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,Z7623,Z3493,Z3493⟩⟩,⟨⟨Z992,Z4936,Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2666,(R Z7229 u94 94),Z2666,Z2666⟩,⟨Z3758,(R Z7780 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7828,(R u65 Z20 65)⟩,⟨Z1019,Z5002,Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R (R Z6248 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z181,Z4208,Z181,Z181⟩,⟨(R u87 Z1198 87),Z5276,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,Z6718,Z2052,Z2052⟩,⟨Z2885,(R (R Z7389 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),(R Z4611 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,(R Z5664 u102 102),Z1399,Z1399⟩,⟨(R u43 Z2252 43),(R Z6883 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3262,(R Z7511 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4846 u8 8) u124 124),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1591,Z5770,Z1591,Z1591⟩,⟨(R u113 Z2521 113),(R Z7002 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7663,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7851 u64 64),(R u1 Z39 1)⟩,⟨Z1040,Z5024,Z1040,Z1040⟩,⟨Z1875,Z6304,Z1875,Z1875⟩,⟨Z2795,(R (R Z7328 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z226 65),Z4296,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,Z5352,Z1245,Z1245⟩,⟨Z2093,Z6779,Z2093,Z2093⟩,⟨(R u43 Z3002 43),Z7413,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4672,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1432,(R Z5686 u102 102),Z1432,Z1432⟩,⟨(R u109 Z2322 109),(R (R Z6927 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z7569 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4867 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,(R Z5799 u124 124),Z1614,Z1614⟩,⟨(R u113 Z2556 113),(R Z7036 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,(R Z7687 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4006 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1105 22),(R Z5055 u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1944,(R Z6458 u94 94),Z1944,Z1944⟩,⟨(R u87 Z2833 87),(R (R Z7345 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z328,Z4509,Z328,Z328⟩,⟨Z1306,Z5375,Z1306,Z1306⟩,⟨(R u43 Z2212 43),(R Z6809 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3078 u64 64),Z7447,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z579,(R Z4746 u8 8),Z579,Z579⟩,⟨Z1467,Z5716,Z1467,Z1467⟩,⟨Z2435,Z6949,Z2435,Z2435⟩,⟨Z3432,(R Z7600 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z960,(R Z4894 u8 8),Z960,Z960⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5836 u102 102) u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2646,(R Z7141 u94 94),Z2646,Z2646⟩,⟨Z3713,Z7754,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4040 u8 8) u124 124),Z161,Z161⟩,⟨(R u87 Z1180 87),Z5254,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R (R Z6599 u64 64) u94 94),Z2017,Z2017⟩,⟨Z2868,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z348,Z4564,Z348,Z348⟩,⟨(R (R u90 Z1359 90) u94 94),Z5398,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z6847 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 (R Z3182 u46 46) 62) u64 64),Z7474,(R (R u62 (R Z3182 u46 46) 62) u64 64),(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4788 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z5746,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),Z6975,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R Z7629 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z996,Z4943,Z996,Z996⟩,⟨(R u42 Z1742 42),(R (R Z6040 u16 16) u80 80),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R Z2675 u124 124),(R Z7261 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3762,(R Z7784 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z7834,(R u65 Z24 65)⟩,⟨Z1026,Z5008,Z1026,Z1026⟩,⟨Z1841,(R (R Z6264 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u62 Z2748 62),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z186,Z4220,Z186,Z186⟩,⟨(R u22 Z1212 22),Z5281,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2060,Z6727,Z2060,Z2060⟩,⟨Z2889,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z459,(R Z4630 u102 102),Z459,Z459⟩,⟨Z1410,(R Z5669 u124 124),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),Z6897,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3300,Z7527,Z3300,Z3300⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4851 u8 8) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1602,(R Z5780 u124 124),Z1602,Z1602⟩,⟨(R u49 Z2525 49),(R Z7006 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R Z7672 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R Z5029 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,Z6340,Z1884,Z1884⟩,⟨(R Z2812 u23 23),(R (R Z7332 u16 16) u80 80),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4474,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5356,Z1254,Z1254⟩,⟨(R Z2098 u102 102),(R Z6784 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u43 Z3018 43),Z7419,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4706,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1440 90),Z5698,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2326 109),Z6933,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7573,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),Z5810,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2576 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3674,(R Z7732 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1109 22),Z5199,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1956,(R Z6492 u64 64),Z1956,Z1956⟩,⟨Z2843,(R (R Z7354 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z332 87),Z4520,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1341 90),Z5381,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2222 43),(R Z6817 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7453 u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4768 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1472,Z5721,Z1472,Z1472⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6960,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3439,(R (R Z7604 u64 64) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z970,(R Z4900 u8 8),Z970,Z970⟩,⟨Z1669,(R Z5851 u124 124),Z1669,Z1669⟩,⟨Z2650,(R (R Z7173 u16 16) u80 80),Z2650,Z2650⟩,⟨Z3719,(R Z7765 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,Z4080,Z165,Z165⟩,⟨(R u87 Z1184 87),Z5259,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,Z6638,Z2025,Z2025⟩,⟨Z2873,(R (R Z7372 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z391,Z4576,Z391,Z391⟩,⟨Z1365,Z5411,Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R Z6852 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3234 u64 64),(R Z7482 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4792 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z5753 u102 102),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u113 Z2509 113),Z6980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R Z7643 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z1000,Z4948,Z1000,Z1000⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z6066 u94 94),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R Z2680 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3767,(R Z7789 u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7839 u64 64),(R u65 Z29 65)⟩,⟨Z1030,(R Z5013 u102 102),Z1030,Z1030⟩,⟨Z1850,(R (R Z6278 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7320 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z190,Z4240,Z190,Z190⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5289 u102 102) u124 124),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z2072 u8 8),(R (R Z6766 u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u113 Z2921 113),Z7399,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4638 u102 102) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1418,Z5675,Z1418,Z1418⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R Z6917 u16 16) u80 80),(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R u45 (R Z2312 u41 41) 45) u46 46)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7538 u64 64) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z764,(R (R Z4856 u8 8) u124 124),Z764,Z764⟩,⟨(R u87 Z1606 87),(R Z5787 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2532 49),Z7018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,(R Z7677 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1097 22),(R Z5035 u102 102),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,Z6386,Z1888,Z1888⟩,⟨Z2819,(R (R Z7336 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4481 u102 102),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1279 u26 26),Z5363,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7426,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4734 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1445,Z5704,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6938,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,(R Z7577 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4878 u8 8) u102 102),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1627,(R Z5818 u102 102),Z1627,Z1627⟩,⟨(R u49 Z2591 49),Z7078,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3682,(R Z7736 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1113 22),(R Z5205 u124 124),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1965 u46 46),Z6554,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2850,(R (R Z7358 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z336 87),Z4536,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1348 90),Z5386,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),Z6823,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7457 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4775 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1503,(R Z5727 u102 102),Z1503,Z1503⟩,⟨(R Z2483 u80 80),Z6966,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3465,(R Z7617 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z986,Z4928,Z986,Z986⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5968 u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2654,(R (R Z7184 u16 16) u80 80),Z2654,Z2654⟩,⟨Z3735,(R Z7776 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z173,(R Z4092 u102 102),Z173,Z173⟩,⟨(R u87 Z1188 87),(R Z5265 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,Z6682,Z2043,Z2043⟩,⟨Z2877,(R (R Z7377 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z401 u80 80),(R Z4590 u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,Z5653,Z1385,Z1385⟩,⟨(R u43 (R u42 Z2244 42) 43),Z6867,(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨Z3239,(R Z7487 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u109 Z663 109),(R Z4798 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R Z5758 u124 124),Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z6994,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3559,(R Z7652 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1004,Z4992,Z1004,Z1004⟩,⟨(R (R Z1782 u102 102) u106 106),Z6154,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u49 Z2694 49),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3799,(R (R Z7793 u64 64) u94 94),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,Z7821,(R u1 Z4 1)⟩,⟨Z1009,Z4998,Z1009,Z1009⟩,⟨(R u107 Z1815 107),(R (R Z6242 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z178,(R Z4112 u124 124),Z178,Z178⟩,⟨(R u87 Z1195 87),Z5272,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R Z6708 u64 64),Z2049,Z2049⟩,⟨Z2882,(R (R Z7385 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z4608,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5660 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2249 43),Z6878,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,Z7506,Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4842 u8 8),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1584,(R (R Z5765 u102 102) u124 124),Z1584,Z1584⟩,⟨(R u113 Z2518 113),Z6999,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7657 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R Z7845 u64 64),(R u1 Z36 1)⟩,⟨Z1035,Z5020,Z1035,Z1035⟩,⟨Z1861,Z6296,Z1861,Z1861⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R Z7325 u16 16) u80 80),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4276,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1236 87),Z5306,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2084,(R (R Z6775 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u62 (R u42 Z2958 42) 62),Z7407,(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨(R u90 Z499 90),Z4658,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R Z5682 u102 102),Z1423,Z1423⟩,⟨(R u109 Z2317 109),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z7563 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z4863 u8 8),Z776,Z776⟩,⟨Z1611,(R Z5795 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2553 113),Z7031,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,Z7683,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),Z5050,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1930 109),Z6428,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2828 87),(R (R Z7341 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z315,Z4498,Z315,Z315⟩,⟨(R u90 Z1287 90),Z5372,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),(R Z6805 u64 64),(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R Z3075 u64 64),Z7432,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4742 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1456,Z5712,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6944,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3413,(R Z7597 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z957 u23 23),(R Z4885 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5831 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2628,(R Z7128 u94 94),Z2628,Z2628⟩,⟨Z3708,Z7744,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1177 87),(R Z5250 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2003,(R Z6586 u94 94),Z2003,Z2003⟩,⟨(R Z2861 u64 64),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z344,Z4556,Z344,Z344⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5393 u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6839 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3176 62),Z7468,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z618,(R (R Z4781 u8 8) u124 124),Z618,Z618⟩,⟨(R Z1514 u94 94),(R Z5735 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2491 49),Z6971,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3496,(R Z7626 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z993,Z4940,Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6014,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2667,Z7234,Z2667,Z2667⟩,⟨Z3759,(R (R Z7781 u64 64) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7829 u64 64),(R u65 Z21 65)⟩,⟨Z1020,Z5003,Z1020,Z1020⟩,⟨Z1837,(R (R Z6256 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z182,Z4212,Z182,Z182⟩,⟨(R u87 Z1199 87),(R Z5277 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,Z6719,Z2054,Z2054⟩,⟨Z2886,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),(R Z4612 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5665,Z1407,Z1407⟩,⟨(R u107 Z2273 107),Z6886,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,(R Z7522 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4848 u8 8),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1599,(R Z5771 u124 124),Z1599,Z1599⟩,⟨Z2522,(R Z7003 u94 94),Z2522,Z2522⟩,⟨Z3591,Z7667,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,Z5025,Z1041,Z1041⟩,⟨Z1880,(R Z6314 u94 94),Z1880,Z1880⟩,⟨(R Z2809 u23 23),(R (R Z7329 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z4300,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1246,Z5353,Z1246,Z1246⟩,⟨Z2094,Z6780,Z2094,Z2094⟩,⟨(R u43 Z3005 43),(R Z7414 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4694,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1433,Z5688,Z1433,Z1433⟩,⟨(R u109 Z2323 109),(R (R Z6928 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z7570,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4868 u8 8) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1615 87),Z5801,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2557 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,Z7693,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4007 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1106 22),Z5196,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1946,(R Z6460 u94 94),Z1946,Z1946⟩,⟨Z2834,(R (R Z7349 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z329 87),Z4512,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1335 90),Z5377,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2213 43),Z6811,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,Z7448,Z3105,Z3105⟩⟩,⟨⟨(R Z587 u16 16),(R Z4747 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,(R Z5717 u102 102),Z1468,Z1468⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6950 u94 94),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3433,(R Z7601 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4895 u8 8) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1656,Z5843,Z1656,Z1656⟩,⟨Z2647,(R (R Z7144 u64 64) u94 94),Z2647,Z2647⟩,⟨Z3715,Z7755,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4046 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1181 87),(R Z5255 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R (R Z6600 u64 64) u94 94),Z2018,Z2018⟩,⟨Z2869,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z380,Z4570,Z380,Z380⟩,⟨Z1360,Z5402,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z6849 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),Z7475,(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4789 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1518,(R Z5747 u124 124),Z1518,Z1518⟩,⟨(R u113 Z2506 113),Z6977,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7632 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z997,(R Z4944 u102 102),Z997,Z997⟩,⟨(R u42 Z1748 42),Z6046,(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨(R Z2676 u124 124),(R Z7263 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3763,(R (R Z7786 u64 64) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7836 u64 64),(R u65 Z25 65)⟩,⟨Z1027,(R Z5009 u124 124),Z1027,Z1027⟩,⟨Z1843,(R (R Z6266 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R Z7315 u16 16) u80 80),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z187,(R Z4224 u102 102),Z187,Z187⟩,⟨(R u22 Z1214 22),(R Z5282 u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,Z6752,Z2061,Z2061⟩,⟨Z2890,(R (R Z7395 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u42 Z463 42),(R Z4632 u102 102),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨(R u45 Z2309 45),Z6905,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3310,(R Z7532 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z748 u16 16),(R Z4852 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1603 87),Z5782,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2526 49),(R Z7007 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,Z7673,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),(R Z5031 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(R Z6348 u64 64),Z1885,Z1885⟩,⟨Z2815,(R (R Z7333 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1275 u26 26),Z5358,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2099 u102 102),Z6786,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u107 Z3037 107),(R Z7422 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1441 90),(R Z5699 u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2327 109),Z6934,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,Z7574,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4873 u8 8) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R Z5811 u124 124),Z1621,Z1621⟩,⟨(R u49 Z2578 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3675,(R Z7733 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4014 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1110 22),Z5201,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1959,(R Z6498 u94 94),Z1959,Z1959⟩,⟨Z2844,(R (R Z7355 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z333,(R Z4524 u102 102),Z333,Z333⟩,⟨(R u90 Z1342 90),(R Z5382 u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2224 43),Z6819,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7454 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z599,(R Z4772 u8 8),Z599,Z599⟩,⟨Z1477,(R Z5722 u124 124),Z1477,Z1477⟩,⟨Z2475,Z6961,Z2475,Z2475⟩,⟨Z3460,Z7608,Z3460,Z3460⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4902 u8 8) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5863 u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2651,(R (R Z7175 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3721,(R Z7769 u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4084,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1185 87),(R Z5260 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2026,Z6674,Z2026,Z2026⟩,⟨Z2874,(R (R Z7373 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z392,(R Z4578 u124 124),Z392,Z392⟩,⟨Z1371,(R Z5412 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z6853 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3235 u64 64),Z7483,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4794 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5754,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u113 Z2510 113),(R Z6981 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,Z7646,Z3545,Z3545⟩⟩,⟨⟨Z1001,(R Z4949 u124 124),Z1001,Z1001⟩,⟨(R (R Z1779 u102 102) u106 106),Z6086,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2681,(R (R Z7294 u16 16) u80 80),Z2681,Z2681⟩,⟨Z3773,(R (R Z7790 u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7841 u64 64),(R u65 Z30 65)⟩,⟨Z1031,Z5014,Z1031,Z1031⟩,⟨Z1853,(R (R Z6280 u16 16) u80 80),Z1853,Z1853⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7321 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z191,(R Z4244 u124 124),Z191,Z191⟩,⟨(R u87 Z1232 87),(R Z5291 u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,(R (R Z6767 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z7401,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4639 u102 102) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,Z5676,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3314 u126 126),Z7552,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4858 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1607 87),(R Z5789 u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2549 113),Z7023,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,Z7678,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1098 22),Z5038,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,Z6392,Z1889,Z1889⟩,⟨(R u87 Z2820 87),(R (R Z7337 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4483 u102 102),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u90 Z1281 90),Z5364,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6794,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u124 124),Z7428,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4735 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1447,(R Z5706 u124 124),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6940,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,(R Z7588 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4879 u8 8) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1630,(R Z5819 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R Z7081 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3683,(R Z7737 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4029 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1114 22),Z5207,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1967 u46 46),Z6560,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2852,(R (R Z7360 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z340 87),Z4540,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1349 90),(R Z5387 u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),Z6824,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R Z7458 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4776 u8 8) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,(R Z5728 u102 102),Z1506,Z1506⟩,⟨(R Z2484 u80 80),Z6967,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3467,Z7618,Z3467,Z3467⟩⟩,⟨⟨Z989,(R Z4929 u102 102),Z989,Z989⟩,⟨(R (R Z1677 u80 80) u94 94),Z5972,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2660,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2660,Z2660⟩,⟨Z3737,(R Z7777 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z174,Z4096,Z174,Z174⟩,⟨(R u87 Z1189 87),Z5267,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R Z6688 u64 64),Z2044,Z2044⟩,⟨Z2878,(R (R Z7379 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z402,(R Z4592 u102 102),Z402,Z402⟩,⟨Z1386,Z5654,Z1386,Z1386⟩,⟨(R u43 (R u42 Z2245 42) 43),(R Z6868 u64 64),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z3241,(R Z7488 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u109 Z664 109),(R Z4838 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,Z5760,Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z6995,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3560,(R Z7653 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z1005,Z4993,Z1005,Z1005⟩,⟨Z1784,(R Z6198 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,(R (R Z7795 u64 64) u94 94),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z7822 u64 64),(R u1 Z18 1)⟩,⟨Z1016,(R Z4999 u124 124),Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R (R Z6244 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2719 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z179,Z4120,Z179,Z179⟩,⟨(R u87 Z1196 87),Z5273,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R Z6712 u64 64),Z2050,Z2050⟩,⟨Z2883,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),(R Z4609 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,Z5662,Z1397,Z1397⟩,⟨(R u43 Z2250 43),Z6879,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3260,Z7507,Z3260,Z3260⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4844 u8 8),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1585,(R Z5767 u102 102),Z1585,Z1585⟩,⟨(R u113 Z2519 113),(R Z7000 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3581,(R Z7658 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7848 u64 64),(R u1 Z37 1)⟩,⟨Z1037,(R Z5021 u102 102),Z1037,Z1037⟩,⟨Z1862,Z6300,Z1862,Z1862⟩,⟨Z2787,(R (R Z7326 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4280,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1237 87),(R Z5307 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2085,(R (R Z6777 u16 16) u80 80),Z2085,Z2085⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7410 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4660,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1430,(R Z5683 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,Z7567,Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4864 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1612 87),Z5797,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2554 113),Z7032,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R Z7684 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1103 22),(R Z5051 u124 124),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1931 109),Z6440,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2829 87),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z318,Z4500,Z318,Z318⟩,⟨Z1292,Z5373,Z1292,Z1292⟩,⟨(R u42 (R Z2179 u41 41) 42),Z6806,(R u42 (R Z2179 u41 41) 42),(R u42 (R Z2179 u41 41) 42)⟩,⟨Z3076,(R Z7433 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z559,(R (R Z4743 u8 8) u102 102),Z559,Z559⟩,⟨(R Z1464 u124 124),Z5713,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6945 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3417,(R Z7598 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4886 u8 8) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5832 u102 102) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2642,Z7133,Z2642,Z2642⟩,⟨Z3710,Z7750,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4038 u8 8) u124 124),Z139,Z139⟩,⟨(R u87 Z1178 87),Z5251,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,(R Z6594 u94 94),Z2006,Z2006⟩,⟨(R Z2866 u64 64),(R (R (R Z7365 u16 16) u80 80) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4558 u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1357 90),(R (R Z5394 u102 102) u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2234 107),Z6843,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),Z7469,(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4783 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z5743,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2495 49),Z6972,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z7627,Z3498,Z3498⟩⟩,⟨⟨Z994,Z4941,Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6020,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2670,(R Z7237 u64 64),Z2670,Z2670⟩,⟨Z3760,(R Z7782 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7832 u64 64),(R u65 Z22 65)⟩,⟨Z1021,(R Z5004 u102 102),Z1021,Z1021⟩,⟨Z1838,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1838,Z1838⟩,⟨Z2734,(R (R Z7308 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z184,Z4214,Z184,Z184⟩,⟨(R u87 Z1200 87),Z5278,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,Z6721,Z2055,Z2055⟩,⟨Z2887,(R (R Z7392 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z449 65),Z4618,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z5667,Z1408,Z1408⟩,⟨(R u107 Z2275 107),Z6891,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3298,Z7525,Z3298,Z3298⟩⟩,⟨⟨Z724,(R Z4849 u8 8),Z724,Z724⟩,⟨(R u87 Z1600 87),Z5773,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2523 49),(R Z7004 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7668,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z5026 u124 124),Z1042,Z1042⟩,⟨Z1881,(R Z6316 u94 94),Z1881,Z1881⟩,⟨(R Z2810 u23 23),(R (R Z7330 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4304 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1247,Z5354,Z1247,Z1247⟩,⟨Z2095,Z6781,Z2095,Z2095⟩,⟨(R u43 Z3007 43),Z7417,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4696,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1435 u26 26),(R Z5690 u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2324 109),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,Z7571,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1616 87),Z5807,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2558 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3658,(R Z7703 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1107 22),Z5197,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1949,Z6478,Z1949,Z1949⟩,⟨Z2840,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z330,Z4514,Z330,Z330⟩,⟨(R u90 Z1336 90),Z5378,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2214 43),Z6812,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7449,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4748 u8 8) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1469,Z5718,Z1469,Z1469⟩,⟨(R (R Z2457 u16 16) u46 46),Z6955,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3434,(R Z7602 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u87 Z967 87),(R Z4897 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1658,Z5846,Z1658,Z1658⟩,⟨Z2648,(R Z7162 u64 64),Z2648,Z2648⟩,⟨Z3716,Z7759,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4048 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1182 87),Z5257,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,Z6614,Z2020,Z2020⟩,⟨Z2870,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z382,Z4572,Z382,Z382⟩,⟨Z1361,Z5408,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z6850 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4790 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1521 22),Z5749,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2507 113),Z6978,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7634 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z998,Z4945,Z998,Z998⟩,⟨(R u42 Z1749 42),Z6058,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R Z2678 u124 124),(R (R Z7264 u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3764,(R Z7787 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7837,(R u65 Z27 65)⟩,⟨Z1028,Z5011,Z1028,Z1028⟩,⟨Z1847,(R (R Z6272 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u22 Z2750 22),(R (R Z7316 u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z188,Z4228,Z188,Z188⟩,⟨(R u22 Z1216 22),Z5284,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,(R (R Z6764 u16 16) u80 80),Z2063,Z2063⟩,⟨Z2891,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u42 Z474 42),(R Z4636 u102 102),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1412,(R Z5672 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R Z6908 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7534 u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4854 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R Z5783 u124 124),Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,Z7674,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),(R Z5032 u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1886,(R Z6366 u94 94),Z1886,Z1886⟩,⟨Z2816,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z244,Z4478,Z244,Z244⟩,⟨(R Z1276 u26 26),(R Z5360 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2101 u102 102),Z6788,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u107 Z3042 107),Z7424,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4712 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1442 90),Z5701,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2328 109),Z6936,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,Z7575,Z3355,Z3355⟩⟩,⟨⟨Z883,(R Z4875 u8 8),Z883,Z883⟩,⟨Z1625,Z5813,Z1625,Z1625⟩,⟨(R u49 Z2579 49),Z7069,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3677,(R Z7734 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4016 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1111 22),Z5203,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1962,Z6518,Z1962,Z1962⟩,⟨Z2846,(R (R Z7356 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z334 87),Z4528,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1343 90),Z5383,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 (R Z2225 u41 41) 43),(R Z6820 u94 94),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨(R u45 Z3121 45),(R Z7455 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z605,(R Z4773 u8 8),Z605,Z605⟩,⟨Z1489,Z5724,Z1489,Z1489⟩,⟨Z2478,(R Z6962 u94 94),Z2478,Z2478⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩,⟨⟨(R u87 Z980 87),Z4926,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1673 u94 94),Z5865,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2652,(R (R Z7176 u16 16) u80 80),Z2652,Z2652⟩,⟨Z3722,(R Z7772 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4088,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1186 87),Z5263,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,Z6676,Z2032,Z2032⟩,⟨Z2875,(R (R Z7375 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z395,(R Z4580 u124 124),Z395,Z395⟩,⟨Z1383,Z5414,Z1383,Z1383⟩,⟨Z2242,(R (R Z6855 u64 64) u94 94),Z2242,Z2242⟩,⟨(R Z3236 u64 64),Z7484,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4795 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5756,Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R Z6983 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,Z7647,Z3553,Z3553⟩⟩,⟨⟨Z1002,Z4951,Z1002,Z1002⟩,⟨(R Z1780 u102 102),Z6094,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2682 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3793,(R Z7791 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7842 u64 64),(R u65 Z32 65)⟩,⟨Z1032,Z5016,Z1032,Z1032⟩,⟨Z1856,(R (R Z6284 u16 16) u80 80),Z1856,Z1856⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7322 u16 16) u80 80),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z192,Z4252,Z192,Z192⟩,⟨(R u87 Z1233 87),Z5294,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2081,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2081,Z2081⟩,⟨(R u113 Z2928 113),(R Z7402 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4640 u102 102) u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1420,(R Z5677 u124 124),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3315 u124 124),Z7553,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4859 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R Z5791 u102 102),Z1608,Z1608⟩,⟨(R u113 Z2550 113),(R Z7026 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,Z7679,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1099 22),Z5041,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,(R Z6400 u64 64),Z1890,Z1890⟩,⟨Z2821,(R (R Z7338 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z284 78),(R Z4484 u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u90 Z1283 90),Z5368,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u42 Z2175 42),(R Z6797 u94 94),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z3067,Z7429,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z554 107),(R Z4739 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1450 90),Z5708,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6941,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3388,Z7593,Z3388,Z3388⟩⟩,⟨⟨(R u90 Z929 90),(R (R (R Z4880 u8 8) u102 102) u124 124),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1636,(R (R Z5820 u102 102) u124 124),Z1636,Z1636⟩,⟨(R u113 Z2605 113),(R Z7098 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,(R Z7738 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1115 22),Z5247,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z1968 u46 46),(R Z6568 u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2853,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z341,(R Z4544 u124 124),Z341,Z341⟩,⟨(R u90 Z1353 90),Z5389,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),Z6825,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7459 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,(R Z4777 u8 8),Z615,Z615⟩,⟨Z1507,(R (R Z5729 u102 102) u124 124),Z1507,Z1507⟩,⟨(R Z2485 u80 80),Z6968,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3488,Z7619,Z3488,Z3488⟩⟩,⟨⟨Z990,Z4932,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5976,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2661,(R Z7201 u64 64),Z2661,Z2661⟩,⟨Z3739,(R Z7778 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,⟨(R u87 Z1190 87),Z5268,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,Z6690,Z2046,Z2046⟩,⟨Z2879,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z403 u80 80),Z4596,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,(R Z5655 u102 102),Z1388,Z1388⟩,⟨(R u43 (R u42 Z2246 42) 43),Z6869,(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨Z3242,(R Z7500 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z702 78),(R Z4839 u8 8),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1578,(R Z5761 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z6996,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7654 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1006,(R Z4994 u102 102),Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z6218,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3821,(R (R Z7796 u64 64) u94 94),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7823,(R u65 Z19 65)⟩,⟨Z1018,Z5001,Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R Z6246 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z180,Z4206,Z180,Z180⟩,⟨(R u87 Z1197 87),(R Z5274 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,Z6716,Z2051,Z2051⟩,⟨Z2884,(R (R Z7388 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),(R Z4610 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,Z5663,Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z6880 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,Z7508,Z3261,Z3261⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4845 u8 8),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1588,Z5769,Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R Z7001 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3585,(R (R Z7659 u64 64) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R Z7850 u64 64),(R u1 Z38 1)⟩,⟨Z1038,Z5022,Z1038,Z1038⟩,⟨Z1870,Z6302,Z1870,Z1870⟩,⟨Z2790,(R (R Z7327 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z4288,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1244,Z5309,Z1244,Z1244⟩,⟨Z2092,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2092,Z2092⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4664 u124 124),Z512,Z512⟩,⟨Z1431,(R (R Z5684 u102 102) u124 124),Z1431,Z1431⟩,⟨(R u109 Z2321 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,Z7568,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4865 u8 8) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1613 87),Z5798,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2555 113),(R Z7033 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3653,(R Z7686 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R Z4005 u8 8),Z88,Z88⟩,⟨(R u22 Z1104 22),Z5053,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1939 u102 102),(R Z6448 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u87 Z2831 87),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4504 u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1293,(R Z5374 u102 102),Z1293,Z1293⟩,⟨(R u43 Z2211 43),Z6808,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3077 u64 64),(R Z7444 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z565,(R Z4744 u8 8),Z565,Z565⟩,⟨Z1466,(R Z5714 u124 124),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6947,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3418,(R Z7599 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z959 u23 23),(R Z4888 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5834 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2645,(R Z7138 u94 94),Z2645,Z2645⟩,⟨Z3712,Z7752,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4039 u8 8) u124 124),Z141,Z141⟩,⟨(R u87 Z1179 87),Z5253,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2015,(R (R Z6598 u64 64) u94 94),Z2015,Z2015⟩,⟨Z2867,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z346 87),(R Z4560 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5396 u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2235 107),Z6844,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u62 (R Z3181 u46 46) 62) u64 64),(R Z7473 u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4787 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),(R Z5744 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2496 49),(R Z6973 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,Z7628,Z3500,Z3500⟩⟩,⟨⟨Z995,Z4942,Z995,Z995⟩,⟨Z1731,(R Z6028 u64 64),Z1731,Z1731⟩,⟨Z2673,Z7253,Z2673,Z2673⟩,⟨Z3761,(R Z7783 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7833,(R u65 Z23 65)⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨Z1840,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1840,Z1840⟩,⟨(R u62 Z2742 62),(R (R Z7310 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z185,Z4216,Z185,Z185⟩,⟨Z1201,Z5280,Z1201,Z1201⟩,⟨Z2057,(R Z6722 u94 94),Z2057,Z2057⟩,⟨Z2888,(R (R Z7393 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z455,(R Z4624 u102 102),Z455,Z455⟩,⟨Z1409,Z5668,Z1409,Z1409⟩,⟨(R u107 Z2277 107),(R Z6892 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3299,Z7526,Z3299,Z3299⟩⟩,⟨⟨(R Z746 u16 16),(R Z4850 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,Z5779,Z1601,Z1601⟩,⟨(R u49 Z2524 49),(R Z7005 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7669,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),Z5028,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,Z6332,Z1882,Z1882⟩,⟨(R Z2811 u23 23),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4472,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1253 u86 86),(R Z5355 u102 102),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2096 u102 102),Z6783,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u43 Z3009 43),Z7418,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4700 u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1437 u26 26),Z5692,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2325 109),Z6932,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R Z5808 u124 124),Z1617,Z1617⟩,⟨Z2574,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2574,Z2574⟩,⟨Z3672,Z7723,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1108 22),Z5198,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1955,(R Z6490 u64 64),Z1955,Z1955⟩,⟨Z2841,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z331,Z4516,Z331,Z331⟩,⟨(R u90 Z1337 90),(R Z5379 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2221 43),Z6813,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7452 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z589,(R Z4750 u8 8),Z589,Z589⟩,⟨Z1471,Z5720,Z1471,Z1471⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6959,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3437,(R Z7603 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4898 u8 8) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1660,(R Z5847 u124 124),Z1660,Z1660⟩,⟨Z2649,(R Z7169 u64 64),Z2649,Z2649⟩,⟨Z3718,Z7763,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4056,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1183 87),Z5258,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R Z6628 u64 64),Z2021,Z2021⟩,⟨Z2871,(R (R Z7370 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z383,Z4574,Z383,Z383⟩,⟨Z1362,(R Z5409 u124 124),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z6851 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3232 u64 64),Z7479,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4791 u8 8) u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1523 62),(R Z5751 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2508 113),Z6979,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨Z999,Z4947,Z999,Z999⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨(R Z2679 u124 124),(R Z7277 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3765,(R Z7788 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,Z7838,(R u65 Z28 65)⟩,⟨Z1029,Z5012,Z1029,Z1029⟩,⟨Z1849,(R (R Z6276 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z189,Z4236,Z189,Z189⟩,⟨Z1219,(R Z5288 u102 102),Z1219,Z1219⟩,⟨Z2066,(R (R Z6765 u16 16) u80 80),Z2066,Z2066⟩,⟨(R u49 Z2902 49),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4637 u102 102) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,Z5673,Z1413,Z1413⟩,⟨(R u45 Z2311 45),Z6913,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7535 u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z750,(R Z4855 u8 8),Z750,Z750⟩,⟨Z1605,Z5785,Z1605,Z1605⟩,⟨(R u49 Z2528 49),Z7012,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,Z7675,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),(R (R Z5033 u102 102) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,Z6384,Z1887,Z1887⟩,⟨(R u87 Z2817 87),(R (R Z7335 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨(R Z1278 u26 26),Z5362,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7425 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4728 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1444,(R Z5702 u124 124),Z1444,Z1444⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6937 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3357,Z7576,Z3357,Z3357⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4876 u8 8) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(R Z5815 u124 124),Z1626,Z1626⟩,⟨(R u49 Z2588 49),(R Z7073 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R Z7735 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4020 u8 8) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1112 22),Z5204,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z1964 u46 46),(R Z6534 u94 94),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2847,(R (R Z7357 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z335,Z4534,Z335,Z335⟩,⟨(R u90 Z1347 90),Z5385,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),Z6822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7456 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4774 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1490,(R Z5725 u102 102),Z1490,Z1490⟩,⟨Z2482,Z6964,Z2482,Z2482⟩,⟨Z3463,Z7613,Z3463,Z3463⟩⟩,⟨⟨(R u87 Z981 87),Z4927,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5870 u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2653,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2653,Z2653⟩,⟨Z3733,(R (R Z7775 u64 64) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,(R Z4090 u102 102),Z172,Z172⟩,⟨(R u87 Z1187 87),Z5264,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2035,Z6680,Z2035,Z2035⟩,⟨Z2876,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z400 u80 80),Z4588,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1384,(R Z5416 u124 124),Z1384,Z1384⟩,⟨(R u43 (R u42 Z2243 42) 43),Z6864,(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨Z3238,(R Z7485 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4796 u8 8) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,Z5757,Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R Z6992 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,Z7648,Z3555,Z3555⟩⟩,⟨⟨Z1003,Z4991,Z1003,Z1003⟩,⟨(R Z1781 u106 106),Z6120,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2688 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3794,(R Z7792 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3868,Z7843,(R u65 Z34 65)⟩,⟨Z1033,Z5017,Z1033,Z1033⟩,⟨Z1858,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1858,Z1858⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z193,Z4266,Z193,Z193⟩,⟨(R u87 Z1234 87),(R Z5295 u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2082,(R (R Z6773 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2946,Z7405,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),(R Z4648 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,Z5679,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7556 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4860 u8 8) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1609 87),(R Z5792 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2551 113),Z7027,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R Z7681 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1100 22),Z5047,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 Z1892 45),Z6404,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u87 Z2822 87),(R (R Z7339 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4488,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1284 90),Z5369,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z6801,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R Z3073 u64 64),Z7430,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4740 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1451 90),(R Z5709 u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6942,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3390,Z7595,Z3390,Z3390⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4882 u8 8) u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1646 u16 16),(R Z5822 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2616 113),Z7103,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R Z7739 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1175 87),Z5248,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1969 u46 46),(R Z6574 u94 94),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2856,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z342 87),Z4552,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5390 u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2230 107),Z6827,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R (R Z7460 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4779 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1510,(R Z5731 u102 102),Z1510,Z1510⟩,⟨(R Z2486 u80 80),Z6969,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3489,(R Z7622 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z991,Z4933,Z991,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5994 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2664,(R Z7226 u64 64),Z2664,Z2664⟩,⟨Z3756,(R Z7779 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z176,Z4106,Z176,Z176⟩,⟨(R u87 Z1191 87),(R Z5269 u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,Z6694,Z2047,Z2047⟩,⟨Z2880,(R (R Z7383 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z404 u80 80),Z4602,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3244,(R Z7503 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z715 78),(R Z4840 u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1579,(R Z5763 u102 102),Z1579,Z1579⟩,⟨(R u113 Z2516 113),Z6997,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7655 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1007,Z4995,Z1007,Z1007⟩,⟨(R u43 Z1802 43),(R (R Z6236 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2713 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3823,(R Z7807 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30226 ok30226)
