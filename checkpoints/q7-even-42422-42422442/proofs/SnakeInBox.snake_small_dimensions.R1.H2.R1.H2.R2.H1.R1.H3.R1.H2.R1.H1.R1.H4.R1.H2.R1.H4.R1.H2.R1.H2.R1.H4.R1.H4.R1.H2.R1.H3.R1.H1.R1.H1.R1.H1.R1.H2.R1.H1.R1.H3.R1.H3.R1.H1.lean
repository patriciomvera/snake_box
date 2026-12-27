import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s19244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123157785346106) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 846774597486788644) (lf 59926403964941) (lf 59926403964941)) (lf 778329) (lf 16712114409)) (node (node (lf 10403029131) (lf 138552693194836) (lf 10403029131) (lf 10403029131)) (node (lf 169332575600660) (lf 129755123646526) (lf 169332575600660) (lf 169332575600660)) (lf 794719) (lf 3162383)) (node (node (lf 12013723795) (lf 6125057697579801018376) (lf 12013723795) (lf 12013723795)) (lf 69823216672799) (lf 66528037642281) (lf 3457359)) (node (node (lf 95119098552453) (lf 1098966279941685268) (lf 95119098552453) (lf 95119098552453)) (lf 1663051) (lf 62129856946225) (lf 113259361976336))) (node (node (node (lf 2483200005) (lf 131954818023496) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 104464745218086) (lf 97318390243469) (lf 97318390243469)) (lf 1728663) (lf 17114816747)) (node (node (lf 95117487743115) (lf 14161117196) (lf 95117487743115) (lf 95117487743115)) (lf 16711688375) (lf 876645) (lf 3522847)) (node (node (lf 10671546515) (lf 107761266884616) (lf 10671546515) (lf 10671546515)) (lf 1144019321196298398) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 126456052375686) (lf 107762072190996) (lf 126456052375686) (lf 126456052375686)) (lf 15906611341) (lf 16577896691) (lf 1294366))) (node (node (node (lf 2617368583) (lf 136354475212896) (lf 2617368583) (lf 2617368583)) (node (lf 35737416605737) (lf 97868346441776) (lf 35737416605737) (lf 35737416605737)) (lf 15101272265) (lf 1139548161054572732)) (node (node (lf 927828394321764486) (lf 1004399484933111844) (lf 927828394321764486) (lf 927828394321764486)) (lf 103916399648923) (lf 7315693637) (lf 3178801)) (node (node (lf 10671579275) (lf 846766899294666764) (lf 10671579275) (lf 10671579275)) (lf 1613893) (lf 13429734148749317144620) (lf 3482023)) (node (node (lf 11879653543) (lf 801734202898137130) (lf 11879653543) (lf 11879653543)) (lf 1695889) (lf 139104933028053) (lf 109962437656616))) (node (node (node (lf 79791760605864921497911300) (lf 9150539910550412492830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751733905) (lf 104465550524466) (lf 106114751733905) (lf 106114751733905)) (lf 2056403) (lf 3195139)) (node (node (lf 10805715087) (lf 1540191) (lf 10805715087) (lf 10805715087)) (lf 139101174472877) (lf 7047274535) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 107761535320076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 57729259986953) (lf 1957999) (lf 3506557)) (node (node (lf 1400875) (lf 13154648132) (lf 1400875) (lf 1400875)) (lf 1745107) (lf 17114800375) (lf 2031736)))) (node (node (node (node (lf 1138821) (lf 139650460008506) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 12617809956) (lf 59926403915789) (lf 59926403915789)) (lf 778263) (lf 2056315)) (node (node (lf 11476787339) (lf 9298276008120105762874) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 134153572876356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843423) (lf 3457297)) (node (node (lf 172051) (lf 90169080578056) (lf 172051) (lf 172051)) (lf 140200686117051) (lf 108807456308923179341512744) (lf 3539285)) (node (node (lf 1026915284316102788) (lf 8560036929110215540756) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1663117) (lf 1657386792662138928) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 116562057658446) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 8707655929791062081578) (lf 130304007577741) (lf 130304007577741)) (lf 5973385289) (lf 2072701)) (node (node (lf 11611021453) (lf 14161182740) (lf 11611021453) (lf 11611021453)) (lf 136352328237224) (lf 1892581) (lf 3309861)) (node (node (lf 12282159239) (lf 720654015100207116) (lf 12282159239) (lf 12282159239)) (lf 21475369022) (lf 8255283307) (lf 3211625)) (node (node (lf 57727112241189) (lf 134150351650836) (lf 57727112241189) (lf 57727112241189)) (lf 12322848423038629232654) (lf 16846315699) (lf 109961766567966))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446953) (lf 104465416306736) (lf 62126769446953) (lf 62126769446953)) (lf 761931) (lf 14093884496544902398014)) (node (node (lf 26939175854093) (lf 1004399485067329574) (lf 26939175854093) (lf 26939175854093)) (lf 105015911276715) (lf 6778560549) (lf 3391797)) (node (node (lf 837756402512576650) (lf 91268860657676) (lf 837756402512576650) (lf 837756402512576650)) (lf 14295834821) (lf 139104396091627) (lf 3375481)) (node (node (lf 128104447402121) (lf 1098971778305130538) (lf 128104447402121) (lf 128104447402121)) (lf 16174932113) (lf 1135043461982863572) (lf 138549740404776))) (node (node (node (lf 900799099506311300) (lf 100066832859176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8855301943827363070096) (lf 134152364916786) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 2056347) (lf 3482023)) (node (node (lf 9731940489) (lf 16376291444) (lf 9731940489) (lf 9731940489)) (lf 138551150198956) (lf 16040927463) (lf 3547567)) (node (node (lf 106113677910161) (lf 134149814779916) (lf 106113677910161) (lf 106113677910161)) (lf 12101460469257547055112) (lf 140203907735787) (lf 3441023)) (node (node (lf 129205167038635) (lf 16375873652) (lf 129205167038635) (lf 129205167038635)) (lf 64327135043605) (lf 16577880247) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 123158187999296) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 130852890460196) (lf 130304007577771) (lf 130304007577771)) (lf 103367511432038938879508502) (lf 8389615675)) (node (node (lf 7453250302387237781643) (lf 14966390792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577388723) (lf 130857722298476) (lf 16577388723) (lf 16577388723)) (lf 1843297) (lf 3473689)) (node (node (lf 10000416900) (lf 91268592222216) (lf 10000416900) (lf 10000416900)) (lf 105015911309471) (lf 136904835915945) (lf 3539287)) (node (node (lf 1324114369164148775) (lf 96766955749396) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 1941701) (lf 16175194345) (lf 8855193839290336739344))) (node (node (node (lf 11074117765) (lf 138552290541646) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 12617859114) (lf 130304812884109) (lf 130304812884109)) (lf 8120967257) (lf 1711436585663037532)) (node (node (lf 9961376916589078724614) (lf 122607358967856) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 1531963) (lf 1990887) (lf 3227943)) (node (node (lf 153937533648916) (lf 765699906978791436) (lf 153937533648916) (lf 153937533648916)) (lf 12953575613) (lf 15906726059) (lf 3178861)) (node (node (lf 26940786647049) (lf 103365100175396) (lf 26940786647049) (lf 26940786647049)) (lf 16040714439) (lf 8389599349) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (node (lf 11216124835161333661736) (lf 127555160834096) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1007691) (lf 140204578889967)) (node (node (lf 79724190736521) (lf 14966669354) (lf 79724190736521) (lf 79724190736521)) (lf 9224227824150620029098) (lf 15638241445) (lf 3408183)) (node (node (lf 10551960982613777399822) (lf 93467883945996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13893181639) (lf 132507057823917) (lf 3473785)) (node (node (lf 11342749833) (lf 1044931881311469616) (lf 11342749833) (lf 11342749833)) (lf 1974497) (lf 2023543) (lf 1490998))) (node (node (node (lf 900812294115631236) (lf 131953610063926) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 133053390700723) (lf 1098982775300456510) (lf 133053390700723) (lf 133053390700723)) (lf 8389402717) (lf 3211529)) (node (node (lf 97317584773257) (lf 76974940848136) (lf 97317584773257) (lf 97317584773257)) (lf 35738356244511) (lf 16577847527) (lf 3293509)) (node (node (lf 105563922088080) (lf 10738581518) (lf 105563922088080) (lf 105563922088080)) (lf 128106595147913) (lf 140203773452495) (lf 86871082516496)) (node (node (lf 1053944578930204810) (lf 6494019616045590200356) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 134704738771093) (lf 2039929) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 96768163708966) (lf 103915460059277) (lf 103915460059277)) (lf 2023641) (lf 16980599027)) (node (node (lf 9887652990688889487364) (lf 950367282910494732) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12282290327) (lf 193520556818520) (lf 3408159)) (node (node (lf 14228299908) (lf 8560090965708674318344) (lf 14228299908) (lf 14228299908)) (lf 864796144299327646) (lf 136905372803273) (lf 3408225)) (node (node (lf 100066833784966) (lf 1098981673104474132) (lf 100066833784966) (lf 100066833784966)) (lf 1941645) (lf 132507057856689) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 127554758180906) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 991321) (lf 139104664395965)) (node (node (lf 113810124972175) (lf 129757338665068) (lf 113810124972175) (lf 113810124972175)) (lf 105016045559987) (lf 7315726437) (lf 3195179)) (node (node (lf 1269787) (lf 1062937482385784844) (lf 1269787) (lf 1269787)) (lf 12953559201) (lf 16846250155) (lf 3342701)) (node (node (lf 97318121824421) (lf 765703206855852070) (lf 97318121824421) (lf 97318121824421)) (lf 131405532684431) (lf 139104933028083) (lf 1376296))) (node (node (node (lf 2751602697) (lf 139648580960286) (lf 2751602697) (lf 2751602697)) (node (lf 132503030833321) (lf 855787295239290930) (lf 132503030833321) (lf 132503030833321)) (lf 2056413) (lf 1148555360443547838)) (node (node (lf 88520417992841) (lf 14161428530) (lf 88520417992841) (lf 88520417992841)) (lf 9224227823600260169882) (lf 16443547845) (lf 3244351)) (node (node (lf 105014166282391) (lf 97865930522636) (lf 105014166282391) (lf 105014166282391)) (lf 1035941177416278150) (lf 139104127590573) (lf 3219847)) (node (node (lf 15637815465) (lf 11946688562) (lf 15637815465) (lf 15637815465)) (lf 16174882961) (lf 8121147447) (lf 1687630))) (node (node (node (lf 1812062219) (lf 113262583201856) (lf 1812062219) (lf 1812062219)) (node (lf 7852154917) (lf 15839232108) (lf 7852154917) (lf 7852154917)) (lf 16980386013) (lf 3195149)) (node (node (lf 1204243) (lf 738678308946083848) (lf 1204243) (lf 1204243)) (lf 69823350956063) (lf 15503777959) (lf 3457353)) (node (node (lf 123158188531856) (lf 765699907515662356) (lf 123158188531856) (lf 123158188531856)) (lf 128106595131529) (lf 1144046262788374734) (lf 100065222246416)) (node (node (lf 26941055131661) (lf 846773497975144484) (lf 26941055131661) (lf 26941055131661)) (lf 9003002018649834406084) (lf 13872496543863466164312) (lf 105565599039546))))) (node (node (node (node (node (lf 90119) (lf 131953878499386) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 97867541135396) (lf 26941055082509) (lf 26941055082509)) (lf 729159) (lf 16712114393)) (node (node (lf 11476770955) (lf 139654083887216) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 134153170223166) (lf 1499191) (lf 1499191)) (lf 778319) (lf 3293455)) (node (node (lf 12013756563) (lf 6493992579054663139336) (lf 12013756563) (lf 12013756563)) (lf 11732696719070832541726) (lf 62129453998121) (lf 3375445)) (node (node (lf 125905692598437) (lf 10738630676) (lf 125905692598437) (lf 125905692598437)) (lf 1925323) (lf 62129856913457) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 129753513033766) (lf 130304007577765) (lf 130304007577765)) (lf 2023575) (lf 17114816699)) (node (node (lf 9731940491) (lf 14966423564) (lf 9731940491) (lf 9731940491)) (lf 16711606441) (lf 876647) (lf 3178789)) (node (node (lf 12282159251) (lf 129751499767816) (lf 12282159251) (lf 12282159251)) (lf 1581121) (lf 9150666052579047833768) (lf 3539297)) (node (node (lf 1384489) (lf 127553281785876) (lf 1384489) (lf 1384489)) (lf 1062970471896088716) (lf 16846332147) (lf 100066161770526))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605713) (lf 855787295105073200) (lf 35737416605713) (lf 35737416605713)) (lf 16711950553) (lf 1139548160517701820)) (node (node (lf 927828394254614662) (lf 1044957720103157796) (lf 927828394254614662) (lf 927828394254614662)) (lf 138001394393267) (lf 7315693605) (lf 3211569)) (node (node (lf 12550660251) (lf 7231862344203410636812) (lf 12550660251) (lf 12550660251)) (lf 1459221259681832964) (lf 13429788193594314407980) (lf 3506545)) (node (node (lf 97318121824393) (lf 882798996190953514) (lf 97318121824393) (lf 97318121824393)) (lf 15101190345) (lf 136905641205973) (lf 116559507521576))) (node (node (node (lf 92918464454791) (lf 9298113863140357341214) (lf 92918464454791) (lf 92918464454791)) (node (lf 864788446778294416) (lf 127555295051826) (lf 864788446778294416) (lf 864788446778294416)) (lf 1728667) (lf 3227907)) (node (node (lf 11879456911) (lf 1827004) (lf 11879456911) (lf 11879456911)) (lf 105565801365676) (lf 7449927719) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 127552744914956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 57730333745221) (lf 69826572574799) (lf 3359103)) (node (node (lf 1342104577746755594) (lf 15570567272) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 1990867) (lf 16712130791) (lf 2064508)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 104464611000356) (lf 97318390292645) (lf 97318390292645)) (lf 974919) (lf 8523849851)) (node (node (lf 13624270987) (lf 1004392885984198664) (lf 13624270987) (lf 13624270987)) (node (lf 12819292339) (lf 129757942218856) (lf 12819292339) (lf 12819292339)) (lf 1827023) (lf 3375385)) (node (node (lf 5704425491) (lf 6494001586253917896712) (lf 5704425491) (lf 5704425491)) (lf 106115691372703) (lf 136905372803303) (lf 3359063)) (node (node (lf 125355601207428) (lf 91269397528596) (lf 125355601207428) (lf 125355601207428)) (lf 15906463941) (lf 132507192107241) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 123159127523406) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 96768432144426) (lf 103915460010125) (lf 103915460010125)) (lf 8120901717) (lf 1711436586065756268)) (node (node (lf 774698310208405636) (lf 14966489108) (lf 774698310208405636) (lf 774698310208405636)) (lf 16644571318) (lf 1925349) (lf 3326245)) (node (node (lf 819742003734659206) (lf 81373255860236) (lf 819742003734659206) (lf 819742003734659206)) (lf 175926223028272) (lf 7315742763) (lf 3228009)) (node (node (lf 26940786663433) (lf 747687708834709540) (lf 26940786663433) (lf 26940786663433)) (lf 12322920488879339945998) (lf 9224480056519836713138) (lf 113260301500446))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (node (lf 62125695639569) (lf 8707746005082144538672) (lf 62125695639569) (lf 62125695639569)) (lf 1007709) (lf 14093884496544365527102)) (node (node (lf 26939175854089) (lf 1044957720237375526) (lf 26939175854089) (lf 26939175854089)) (lf 105015911211163) (lf 15906709733) (lf 3424565)) (node (node (lf 1302559) (lf 6494019602851450667020) (lf 1302559) (lf 1302559)) (lf 15369674949) (lf 139104127639725) (lf 3408249)) (node (node (lf 11879653541) (lf 11409817642) (lf 11879653541) (lf 11879653541)) (lf 1843401) (lf 1117027414004498644) (lf 139649252048936))) (node (node (node (lf 7379454313395251101828) (lf 109962437656616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3959873587) (lf 882809993186279486) (lf 3959873587) (lf 3959873587)) (lf 9224371956932425629850) (lf 3514795)) (node (node (lf 97317584773261) (lf 16376389748) (lf 97317584773261) (lf 97317584773261)) (lf 138551351550124) (lf 16577798375) (lf 3178821)) (node (node (lf 123705863954577) (lf 81373390077966) (lf 123705863954577) (lf 123705863954577)) (lf 12101532535098123534344) (lf 140203907735783) (lf 3473791)) (node (node (lf 102266125508746) (lf 6494001601647080685604) (lf 102266125508746) (lf 102266125508746)) (lf 102762974726248130400632852) (lf 17114783975) (lf 109963377180726)))) (node (node (node (node (lf 80273610948740) (lf 131954281152576) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915460059301) (lf 134151425392676) (lf 103915460059301) (lf 103915460059301)) (lf 1777875) (lf 8523833459)) (node (node (lf 1155085) (lf 122606285062156) (lf 1155085) (lf 1155085)) (node (lf 12819292327) (lf 134156257230956) (lf 12819292327) (lf 12819292327)) (lf 1585320401457348696) (lf 3490073)) (node (node (lf 14228299922) (lf 8560081958509419560968) (lf 14228299922) (lf 14228299922)) (lf 140200551866551) (lf 136905372803301) (lf 3359067)) (node (node (lf 1324114368224616454) (lf 846774596413046804) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 1613965) (lf 132507192074417) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 139651802185806) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 104465013653546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 794713) (lf 139105067245757)) (node (node (lf 9961593089371192508422) (lf 116010423418930) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 34638576115755) (lf 1990891) (lf 3309863)) (node (node (lf 1261056275651919880) (lf 792721504743063564) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 12953575601) (lf 16846282987) (lf 3195245)) (node (node (lf 57727649128485) (lf 882795697656070180) (lf 57727649128485) (lf 57727649128485)) (lf 13893165199) (lf 8121131093) (lf 136350046027806))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (node (lf 11216124826914660876304) (lf 129754184122416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 614427) (lf 140204578824383)) (node (node (lf 88520417992845) (lf 1044957720908464176) (lf 88520417992845) (lf 88520417992845)) (lf 9224227824150620029082) (lf 16443613413) (lf 3506487)) (node (node (lf 10551960982613777367054) (lf 846773496364531724) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 15503794375) (lf 16980517101) (lf 3506553)) (node (node (lf 15637749925) (lf 1062946279820984368) (lf 15637749925) (lf 15637749925)) (lf 1843345) (lf 8121147507) (lf 1523770))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (node (lf 133053122240658) (lf 12752224318) (lf 133053122240658) (lf 133053122240658)) (lf 8389369941) (lf 3293449)) (node (node (lf 10805715081) (lf 720654014831771656) (lf 10805715081) (lf 10805715081)) (lf 69823350956091) (lf 16040911047) (lf 3342661)) (node (node (lf 123156108132496) (lf 93468018163726) (lf 123156108132496) (lf 123156108132496)) (lf 15638012101) (lf 9372026984762366017742) (lf 92368640737296)) (node (node (lf 128655344099466) (lf 846770199440212004) (lf 128655344099466) (lf 128655344099466)) (lf 121510330671253) (lf 13872496543863466164312) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 113263120072776) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 8560090982201348735014) (lf 130304812884139) (lf 130304812884139)) (lf 1777815) (lf 16980599019)) (node (node (lf 1206988890464952330) (lf 1004410478438940684) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 16577388711) (lf 15101272225) (lf 3440927)) (node (node (lf 253975) (lf 855787292420718600) (lf 253975) (lf 253975)) (lf 1144019871287689398) (lf 9150666052579048063176) (lf 3440993)) (node (node (lf 126456052383911) (lf 12617678868) (lf 126456052383911) (lf 126456052383911)) (lf 15906611397) (lf 16175177905) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 129753781469226) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101272277) (lf 139104127525053)) (node (node (lf 711647915559436422) (lf 134155385176180) (lf 711647915559436422) (lf 711647915559436422)) (lf 105016045559979) (lf 7047258181) (lf 3244331)) (node (node (lf 2080595987) (lf 10738565132) (lf 2080595987) (lf 2080595987)) (lf 106115557105825) (lf 15772246187) (lf 3162479)) (node (node (lf 11342766245) (lf 792724804620124198) (lf 11342766245) (lf 11342766245)) (lf 1695945) (lf 136905641320661) (lf 100066832859176))) (node (node (node (lf 4899086345) (lf 8264961087021922041886) (lf 4899086345) (lf 4899086345)) (node (lf 106114751766673) (lf 1098981675117740082) (lf 106114751766673) (lf 106114751766673)) (lf 1810587) (lf 1148555359906676926)) (node (node (lf 97316511015049) (lf 14966734898) (lf 97316511015049) (lf 97316511015049)) (lf 106115557187757) (lf 16443547813) (lf 3350935)) (node (node (lf 105014166282383) (lf 1062952875548573708) (lf 105014166282383) (lf 105014166282383)) (lf 1646665) (lf 15906676909) (lf 3391869)) (node (node (lf 128104984289417) (lf 107764757299268) (lf 128104984289417) (lf 128104984289417)) (lf 16175079569) (lf 7986896951) (lf 1736788))) (node (node (node (lf 2885804043) (lf 131954281152576) (lf 2885804043) (lf 2885804043)) (node (lf 7852154901) (lf 15973449838) (lf 7852154901) (lf 7852154901)) (lf 1810645) (lf 3244301)) (node (node (lf 10134659219) (lf 765699906710355976) (lf 10134659219) (lf 10134659219)) (lf 34638576148511) (lf 9076870068535266164902) (lf 3539273)) (node (node (lf 1351717) (lf 792721505279934484) (lf 1351717) (lf 1351717)) (lf 15638143177) (lf 1144046262788341966) (lf 102264245534736)) (node (node (lf 59926672416811) (lf 8560081973902582349860) (lf 59926672416811) (lf 59926672416811)) (lf 8117540287063797563540) (lf 1693419988264484952) (lf 109963645616186))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136351925076026) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926672416805) (lf 855787294299766820) (lf 59926672416805) (lf 59926672416805)) (lf 974937) (lf 16712016089)) (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 129755526299716) (lf 30239992635415) (lf 30239992635415)) (lf 1040479) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 7231862342004387381256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691405495) (lf 66527500509225) (lf 3391829)) (node (node (lf 94569275629700) (lf 846766899831537684) (lf 94569275629700) (lf 94569275629700)) (lf 1663115) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 846773498377797674) (lf 103915728511117) (lf 103915728511117)) (lf 9076798002143725928598) (lf 16846315707)) (node (node (lf 95117487743109) (lf 116009215361044) (lf 95117487743109) (lf 95117487743109)) (lf 16711688361) (lf 942187) (lf 3195173)) (node (node (lf 10671546503) (lf 130851011411976) (lf 10671546503) (lf 10671546503)) (lf 175926223028272) (lf 9150666052578913616040) (lf 3162467)) (node (node (lf 26940786663461) (lf 129752305074196) (lf 26940786663461) (lf 26940786663461)) (lf 1695823) (lf 16443662515) (lf 102265185058846))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 1062952877964492848) (lf 62126769446957) (lf 62126769446957)) (lf 16711885001) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 14161313828) (lf 1187857) (lf 1187857)) (lf 103916399583387) (lf 7852564549) (lf 3309873)) (node (node (lf 12550627475) (lf 8707601870102859120652) (lf 12550627475) (lf 12550627475)) (lf 11953940565910847266820) (lf 13429788191944845590572) (lf 3228021)) (node (node (lf 128104984289447) (lf 1044928582776586282) (lf 128104984289447) (lf 128104984289447)) (lf 16175079631) (lf 139104664461525) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 9298275992726942973982) (lf 92918464454789) (lf 92918464454789)) (node (lf 1080961228892078224) (lf 129754318340146) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2056395) (lf 3252619)) (node (node (lf 88520417976457) (lf 14966882372) (lf 88520417976457) (lf 88520417976457)) (lf 138551351550138) (lf 7986798631) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 129751768203276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 57729259970569) (lf 13503584177088541573222) (lf 3383707)) (node (node (lf 1342130966025822218) (lf 15839002732) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 1728659) (lf 16712130743) (lf 2080894)))) (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (node (lf 103915728511147) (lf 127554355527716) (lf 103915728511147) (lf 103915728511147)) (lf 581655) (lf 8389615731)) (node (node (lf 11476885643) (lf 1004399483054063624) (lf 11476885643) (lf 11476885643)) (node (lf 12282388647) (lf 130857453863016) (lf 12282388647) (lf 12282388647)) (lf 2089183) (lf 3408153)) (node (node (lf 172037) (lf 6567788562548890320904) (lf 172037) (lf 172037)) (lf 140200686117047) (lf 132506789404841) (lf 3424599)) (node (node (lf 125355869642884) (lf 93468420816916) (lf 125355869642884) (lf 125355869642884)) (lf 13624713357) (lf 16175194349) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 131955220676686) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 97867943788586) (lf 130304812884133) (lf 130304812884133)) (lf 729173) (lf 1711436586065756252)) (node (node (lf 1171471) (lf 116009483894820) (lf 1171471) (lf 1171471)) (lf 16644489384) (lf 1990885) (lf 3162407)) (node (node (lf 153933104447496) (lf 738678309214519308) (lf 153933104447496) (lf 153933104447496)) (lf 175926223028272) (lf 7449960491) (lf 3309929)) (node (node (lf 57727649128487) (lf 765702107344224292) (lf 57727649128487) (lf 57727649128487)) (lf 12322920488879339913230) (lf 2007157) (lf 116558836432926))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446929) (lf 107763951239216) (lf 62126769446929) (lf 62126769446929)) (lf 761883) (lf 14093884494345342271550)) (node (node (lf 26939175837705) (lf 14966636582) (lf 26939175837705) (lf 26939175837705)) (lf 138001528610987) (lf 16443580645) (lf 3506485)) (node (node (lf 10551960965571011592206) (lf 846770197829599244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1026937276696404100) (lf 15906726061) (lf 3424633)) (node (node (lf 97318121808009) (lf 103365905481776) (lf 97318121808009) (lf 97318121808009)) (lf 1974473) (lf 1135041812513980628) (lf 1409068))) (node (node (node (lf 900812293645844612) (lf 8855337967672552390696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133603213631667) (lf 1044939579771912254) (lf 133603213631667) (lf 133603213631667)) (lf 1810525) (lf 3547567)) (node (node (lf 10805715085) (lf 720652915320127496) (lf 10805715085) (lf 10805715085)) (lf 1564735) (lf 15638257863) (lf 3195205)) (node (node (lf 123708011454623) (lf 738678309348737038) (lf 123708011454623) (lf 123708011454623)) (lf 128106595147973) (lf 140203907735759) (lf 3506559)) (node (node (lf 128655344107691) (lf 8560036937906308562980) (lf 128655344107691) (lf 128655344107691)) (lf 102762974708232082422267924) (lf 17114783927) (lf 113261912113206)))) (node (node (node (node (lf 872488965) (lf 136352327729216) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8560081975002093977638) (lf 95119232770189) (lf 95119232770189)) (lf 1827033) (lf 8523833403)) (node (node (lf 9887652990688889487364) (lf 950350790235832332) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819292311) (lf 134156391448686) (lf 12819292311) (lf 12819292311)) (lf 1585320401457348696) (lf 3522841)) (node (node (lf 116558232961156) (lf 8707655911099364409352) (lf 116558232961156) (lf 116558232961156)) (lf 140200551866527) (lf 136904835899593) (lf 3318163)) (node (node (lf 10847144912192706764806) (lf 97866467393556) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1941725) (lf 16175194289) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 8707746001783609655338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8120901705) (lf 139105067180221)) (node (node (lf 87420906365067) (lf 122607493185586) (lf 87420906365067) (lf 87420906365067)) (lf 11585104751532957909018) (lf 133056612319460) (lf 3326247)) (node (node (lf 153937533648904) (lf 882793497290637324) (lf 153937533648904) (lf 153937533648904)) (lf 12953575585) (lf 16040943819) (lf 3244397)) (node (node (lf 57727112224777) (lf 1062939682751217700) (lf 57727112224777) (lf 57727112224777)) (lf 16040714383) (lf 8389566549) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 102265185058846) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 130853695766576) (lf 106114751766697) (lf 106114751766697)) (lf 1007643) (lf 140204310388927)) (node (node (lf 97316511015053) (lf 14161412144) (lf 97316511015053) (lf 97316511015053)) (lf 9224227824150619963546) (lf 15906676933) (lf 3522871)) (node (node (lf 88521357615247) (lf 8707655913298387664908) (lf 88521357615247) (lf 88521357615247)) (lf 13490512007) (lf 139104396091565) (lf 3539321)) (node (node (lf 128104447385737) (lf 11812470832) (lf 128104447385737) (lf 128104447385737)) (lf 1974417) (lf 8523817079) (lf 1572928))) (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (node (lf 133053390676114) (lf 13154877508) (lf 133053390676114) (lf 133053390676114)) (lf 15101305045) (lf 3326217)) (node (node (lf 11879456905) (lf 6124985639985762959368) (lf 11879456905) (lf 11879456905)) (lf 35738356211743) (lf 16040911015) (lf 3375433)) (node (node (lf 123158188531870) (lf 12617629710) (lf 123158188531870) (lf 123158188531870)) (lf 13490495625) (lf 1144046262788374758) (lf 94567664025616)) (node (node (lf 1417261) (lf 8707628904894762926116) (lf 1417261) (lf 1417261)) (lf 134705007206549) (lf 1693419988264583272) (lf 138550679928886)))) (node (node (node (node (lf 2483134469) (lf 116561655005256) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 855787294433984550) (lf 130303739125901) (lf 130303739125901)) (lf 1728711) (lf 16980598971)) (node (node (lf 1206988890263601156) (lf 1044951121422778380) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 9076653868811560468630) (lf 1013431976714764448) (lf 3473695)) (node (node (lf 450583) (lf 12617580552) (lf 450583) (lf 450583)) (lf 1144019871287689374) (lf 9150666052579048063144) (lf 3473761)) (node (node (lf 126455112851590) (lf 9002866873271107174420) (lf 126455112851590) (lf 126455112851590)) (lf 14832672909) (lf 16175145137) (lf 139647641436176))) (node (node (node (lf 1006706695) (lf 139652204838996) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 130853293113386) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564368585) (lf 1139548161054703836)) (node (node (lf 927820697673220230) (lf 1826976) (lf 927820697673220230) (lf 927820697673220230)) (lf 138001528627387) (lf 7047258149) (lf 3309867)) (node (node (lf 3959676955) (lf 6272631652368769122316) (lf 3959676955) (lf 3959676955)) (lf 12953460897) (lf 1941613) (lf 3375473)) (node (node (lf 92919941079177) (lf 11141382182) (lf 92919941079177) (lf 92919941079177)) (lf 1843407) (lf 139104664576213) (lf 102265856147496))) (node (node (node (lf 40134926016521) (lf 9150404802561591132190) (lf 40134926016521) (lf 40134926016521)) (node (lf 132504104607917) (lf 12617924658) (lf 132504104607917) (lf 132504104607917)) (lf 2056415) (lf 1148553160883421374)) (node (node (lf 9731956873) (lf 1540179) (lf 9731956873) (lf 9731956873)) (lf 139101174472891) (lf 15369543845) (lf 3375425)) (node (node (lf 87421577519247) (lf 12617613324) (lf 87421577519247) (lf 87421577519247)) (lf 57729259987013) (lf 16980484269) (lf 3416479)) (node (node (lf 15637749897) (lf 1540256) (lf 15637749897) (lf 15637749897)) (lf 1080987069697294480) (lf 8523800631) (lf 1835104))) (node (node (node (lf 5033287691) (lf 139650862661696) (lf 5033287691) (lf 5033287691)) (node (lf 7852040213) (lf 16376103028) (lf 7852040213) (lf 7852040213)) (lf 16980353237) (lf 3293453)) (node (node (lf 10403094675) (lf 792721504474628104) (lf 10403094675) (lf 10403094675)) (lf 69823216705591) (lf 1908841) (lf 3359055)) (node (node (lf 3020234789) (lf 801728704534691860) (lf 3020234789) (lf 3020234789)) (lf 15638012041) (lf 1974385) (lf 105562780467216)) (node (node (lf 24741897609229) (lf 8707655926492527198244) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406036) (lf 1693419988130267224) (lf 113262180548666))))) (node (node (node (node (node (lf 1106053) (lf 138550948364346) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1098981674178215972) (lf 59926672416781) (lf 59926672416781)) (lf 729111) (lf 1121531563521933528)) (node (node (lf 10403045515) (lf 9150539925943575281722) (lf 10403045515) (lf 10403045515)) (node (lf 34638307581975) (lf 130855037943876) (lf 34638307581975) (lf 34638307581975)) (lf 778271) (lf 3440913)) (node (node (lf 1220629) (lf 8560027915313891016712) (lf 1220629) (lf 1220629)) (lf 106115691405471) (lf 108807751488355205487820840) (lf 3490133)) (node (node (lf 125355869667493) (lf 90169885884436) (lf 125355869667493) (lf 125355869667493)) (lf 1941707) (lf 1657386792662171696) (lf 136349106503696))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 7231916403891613597738) (lf 130304812916909) (lf 130304812916909)) (lf 6510288981) (lf 16846250171)) (node (node (lf 9731940485) (lf 122606285127700) (lf 9731940485) (lf 9731940485)) (lf 12886393000) (lf 1594336947366314084) (lf 3227941)) (node (node (lf 12282224791) (lf 134149546344456) (lf 12282224791) (lf 12282224791)) (lf 175926223028272) (lf 7449976939) (lf 3228003)) (node (node (lf 22542605918217) (lf 130851816718356) (lf 22542605918217) (lf 22542605918217)) (lf 12322920488879339946054) (lf 16577880243) (lf 105563719991326))) (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (node (lf 35737416572945) (lf 12617908272) (lf 35737416572945) (lf 35737416572945)) (lf 778333) (lf 14093884496544902529118)) (node (node (lf 9346855575561) (lf 14966620196) (lf 9346855575561) (lf 9346855575561)) (lf 138001394393259) (lf 7852564517) (lf 3326257)) (node (node (lf 12550627467) (lf 90169349013516) (lf 12550627467) (lf 12550627467)) (lf 1459221260487139332) (lf 13429788193594314358828) (lf 3252619)) (node (node (lf 11342766217) (lf 1062942981286101034) (lf 11342766217) (lf 11342766217)) (lf 15101190289) (lf 1135043461982863588) (lf 136350717116456))) (node (node (node (lf 756683911430455428) (lf 94569274638376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1080969475564830864) (lf 130853829984306) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 1663131) (lf 3350935)) (node (node (lf 97316510998665) (lf 15839518828) (lf 97316510998665) (lf 97316510998665)) (lf 1135012671898730668) (lf 6912794663) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 130851279847436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12101532535098123534404) (lf 13503521126143666995278) (lf 3408255)) (node (node (lf 10994736881380184383498) (lf 15973220462) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1744981) (lf 17114783987) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 129753378816036) (lf 97318390292621) (lf 97318390292621)) (lf 974871) (lf 8389615723)) (node (node (lf 13624500363) (lf 1044957718224109576) (lf 13624500363) (lf 13624500363)) (node (lf 12282388631) (lf 134155988795496) (lf 12282388631) (lf 12282388631)) (lf 1826975) (lf 3424537)) (node (node (lf 696341) (lf 8560036922513145774088) (lf 696341) (lf 696341)) (lf 140200686117023) (lf 136904835915977) (lf 3490135)) (node (node (lf 1324087979945549830) (lf 7010555462912068419604) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 15906463885) (lf 132507192107185) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 136353267253326) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1062952877561839658) (lf 130303739076749) (lf 130303739076749)) (lf 6510288969) (lf 1711436586065690716)) (node (node (lf 43432789811215) (lf 122606553661476) (lf 43432789811215) (lf 43432789811215)) (lf 16644571304) (lf 1925351) (lf 3211559)) (node (node (lf 1261056275651919880) (lf 747685508469276684) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 21475369008) (lf 16040960235) (lf 3342697)) (node (node (lf 57727112241161) (lf 792723705108496420) (lf 57727112241161) (lf 57727112241161)) (lf 100949364644899552838074382) (lf 68727597867093) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (node (lf 11215908654132547092496) (lf 8707908134668730171440) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 680011) (lf 115457101795695841518534718)) (node (node (lf 1225005488064806920) (lf 14161362986) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 7010609527555859234970) (lf 15638241477) (lf 3359031)) (node (node (lf 10551960982613777399830) (lf 8707628891700623392780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5302198343) (lf 139104396091621) (lf 3449251)) (node (node (lf 128104984289445) (lf 882802294725836848) (lf 128104984289445) (lf 128104984289445)) (lf 1646737) (lf 1135043461982748884) (lf 100067101294636))) (node (node (node (lf 900812294115631238) (lf 102266124582956) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102266796662930) (lf 1071961177536184382) (lf 102266796662930) (lf 102266796662930)) (lf 6510321749) (lf 3178761)) (node (node (lf 11879456909) (lf 7231754255613330292744) (lf 11879456909) (lf 11879456909)) (lf 35738356244535) (lf 15638257831) (lf 3227973)) (node (node (lf 123708011454609) (lf 792721504877281294) (lf 123708011454609) (lf 123708011454609)) (lf 13490512009) (lf 140203773485263) (lf 3539327)) (node (node (lf 128654404575370) (lf 91270471270436) (lf 128654404575370) (lf 128654404575370)) (lf 134704738771141) (lf 16577781943) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 8707655927592038826022) (lf 130303739125925) (lf 130303739125925)) (lf 1777863) (lf 17114833147)) (node (node (lf 1206973497100812292) (lf 1004393985764278284) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 16577454263) (lf 1585320401457348696) (lf 3359007)) (node (node (lf 116558232961156) (lf 96766150443016) (lf 116558232961156) (lf 116558232961156)) (lf 140200551833759) (lf 136904835899561) (lf 3375457)) (node (node (lf 127005875314855) (lf 855787293226024980) (lf 127005875314855) (lf 127005875314855)) (lf 1810573) (lf 16175177961) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 107763548586026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 729161) (lf 139104664527037)) (node (node (lf 87420906365063) (lf 122608298491966) (lf 87420906365063) (lf 87420906365063)) (lf 11585104751532957843482) (lf 1876069) (lf 3162411)) (node (node (lf 153937533632520) (lf 1044923083876270092) (lf 153937533632520) (lf 153937533632520)) (lf 12953559217) (lf 16040943787) (lf 3309933)) (node (node (lf 57727649128457) (lf 11007164452) (lf 57727649128457) (lf 57727649128457)) (lf 113813078204559) (lf 112434676557187077582389332) (lf 139648580960286))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (node (lf 97318390276241) (lf 134152230699056) (lf 97318390276241) (lf 97318390276241)) (lf 104576584825608356753915930) (lf 1148555360443678942)) (node (node (lf 9731956877) (lf 14966718512) (lf 9731956877) (lf 9731956877)) (lf 9224218816401005428890) (lf 15906676901) (lf 3391803)) (node (node (lf 105014166282395) (lf 96766418878476) (lf 105014166282395) (lf 105014166282395)) (lf 15503843527) (lf 16175177901) (lf 3187075)) (node (node (lf 11879653513) (lf 855781796473192498) (lf 11879653513) (lf 11879653513)) (lf 16175079625) (lf 8121147495) (lf 1638472))) (node (node (node (lf 2885787659) (lf 139650460008506) (lf 2885787659) (lf 2885787659)) (node (lf 3422855189) (lf 15570796648) (lf 3422855189) (lf 3422855189)) (lf 1843421) (lf 3178765)) (node (node (lf 6493974569610265067656) (lf 81372987424776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 69823350956087) (lf 16577781927) (lf 3424585)) (node (node (lf 1008911880453079184) (lf 134149948997646) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 128107668906181) (lf 1080995317913796814) (lf 1179664)) (node (node (lf 26941055131685) (lf 93469494558756) (lf 26941055131685) (lf 26941055131685)) (lf 134704470204565) (lf 1693419988264583256) (lf 139650191573046)))) (node (node (node (node (lf 4630618117) (lf 123158724870216) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 12617826342) (lf 103915728511141) (lf 103915728511141)) (lf 2023635) (lf 17114816755)) (node (node (lf 1206988890464952324) (lf 1044957718492545036) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12953510057) (lf 843877) (lf 3490079)) (node (node (lf 3691241495) (lf 104462731952136) (lf 3691241495) (lf 3691241495)) (lf 1144019871287656606) (lf 8855486620552901755048) (lf 3490145)) (node (node (lf 1035927981128999046) (lf 104463537258516) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15906414733) (lf 1085498367919587504) (lf 92369580261406))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 134151828045866) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 1139548161054703804)) (node (node (lf 927828394321764490) (lf 1004393987374891044) (lf 927828394321764490) (lf 927828394321764490)) (lf 103916399648939) (lf 7852630117) (lf 3326251)) (node (node (lf 10671579283) (lf 6493992581253686394892) (lf 10671579283) (lf 10671579283)) (lf 869299194305052832) (lf 110016824881924623630630956) (lf 3457393)) (node (node (lf 128104447402149) (lf 792727003643379754) (lf 128104447402149) (lf 128104447402149)) (lf 1974479) (lf 139104933028069) (lf 105564391079976))) (node (node (node (lf 4899282953) (lf 8264979101420431556638) (lf 4899282953) (lf 4899282953)) (node (lf 132503030833297) (lf 9002866889763781591090) (lf 132503030833297) (lf 132503030833297)) (lf 1728715) (lf 3162371)) (node (node (lf 97317584773263) (lf 1728700) (lf 97317584773263) (lf 97317584773263)) (lf 139100906021037) (lf 7449944167) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 104463000387596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 40136939708425) (lf 9298240007368016167084) (lf 3441021)) (node (node (lf 8560081976655523119240) (lf 12751994942) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 696403) (lf 16712130803) (lf 1966192))) (node (node (node (lf 9597722763) (lf 136353669906516) (lf 9597722763) (lf 9597722763)) (node (lf 169332575715348) (lf 127556100358206) (lf 169332575715348) (lf 169332575715348)) (lf 2072797) (lf 3326221)) (node (node (lf 12013707411) (lf 10738532360) (lf 12013707411) (lf 12013707411)) (lf 69823216705567) (lf 66528037642313) (lf 3440975)) (node (node (lf 10773348923201055662084) (lf 855771900063236116) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 128107668906121) (lf 62129856946281) (lf 109960827043856)) (node (node (lf 59926403964965) (lf 96768029491236) (lf 59926403964965) (lf 59926403964965)) (lf 9003002017000365523092) (lf 16712130805) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p19244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a59ec2f102360ca459e8b5c97a30bfc557c485155d2cde21c8b36977b2ef42fb4b67890a2d9a5e6c60b17992f3e24781270286059a5e6c5b1169d2f2e27f836a968710c454e85b31685125e24084710c16125a59bc131165e17da182c30509122cda5e4c75d0e952f1e3088bc58b6218b25d2cba50be52abe557814e978717b45d9c48d17652dae2478b6a86270c4c59b4bc18baa0bcc5b3469f8d3e053a5dfc3b5017d2cee59d832a977b2aec3a546d1827a1b425a7c481086211c45a746d185120ad615a86d10daf1d7436b46cf8eca1b3a5ddc74b0bed2bf657e86ce97732dc43a4470b8eca1c2c2084bb78bce17ac25a46e988aa2db2373c6e90dcd2ed63b587018e821c025d9c6170cb12ec602d8134975f16c42fb4b738bb22a8a24bc64916e6125a5d6c48f062a2a925d5c43509fe17ea5d4c3e308d52e9e277851e974b102c1b54b9585ba2e525d1c4d1030d1a5e2478696892b10bc24a4697860e2a921fec47d07f916fe36e86e50eca1c8434b871f0b7e053a58ec3e116392e86042811b0e46053c350c6e90d412e7e38d8b9d8e9e1a3a5cdc5b516b12e662f185df09692cfe59f814e972f182c5c84b958c3a19025c9c6dd0dca1d9439086970e3e053c226849697230bdc5b28b6e96772cec3b143278dba0c9a3a2c7470e892e3e246830f02c211a432c4b8d8866120409e8071029d2e2e310861f09692e261f1861f0b552dd624084948d3f1a7c5ba832a970f0f8423d83fc87f30f841fe434986920fe25c2c4cb0abd0e061c083a297070f841fc4b818e421c7a558c0ff04dd01c6558813080df01bc003807096ff188c30b82e68a17144c285458b89d2132c2c545bf880e125a2b5c5e1091a16e42df86170ad52df6308862c96f709ac52c456b8cae15a62b4856b09692d5e24284970e2e1d9434b876316ad2da62448b6896b310b41ef8b588dab1ba436a4b79953a0ca45bbc71f16eb1c843724abd88de2af25b9c71716e31d943b14b6f890a177417b8648957b043c55e4b6d890a1774180864896d70c440938aa496d310fc23a849c96cf19245b2c7630eca2d8e36e83288d3304f43088487023e09ac17d82b50dae1d7434c814e96a712245a94b61939e18b25afc75d0eb52d7624382f1027a053a5adc7070e421d843164abd87be109c1f58abd15392d661f581310e0b1c143ae868c96af053c207864896ab188c2f0848d061219625a9c44316892d462748656969f18b424b89cf939e1d6a285c5e1091a142c25a86210ad2195a5a6c0af019d2d2e29984b4969316e42df84b4968f1c8434f4b4588f212725a1c5f716831c7c3908752967f0ca459ec69716771d9436e4b39804a05fa356c47b06920fea337c08315a513e603086ad0eae19ba27bc4f909ee109259bc623166b17b432c4b0196020a6c58dc42509f22c6a580c19b0552178c5804b33895e2cc6025819c965f1d4c349c7210d252cb606a80aa965711142124b298a6207b2593c599099613bc0e2851c964b13642e34b238a5a2c7a590c4ef038a013a58fc07b03c92c7623a83fc963701540ce4b19811207ba1c6c38d08d52c5e2d282728de31c543784b1595ee1a8a1d0c38f074211aa589c337044e2c4631b82ea961f03fc586c02f02212c2e04181ea961314ac2a24b0780ee02721a2c3e906892c1603a80c901292c0e21e84248b17162c28f4b0189f21092395c7470e552bfe0a38145002519e63ac867895fb1d943a44afb8d761994567465f8cbe001234ac14505a5198633080048cdb14e423544c58e8e1cd21cdc4c507d20d1a1c5c39b071611aa322c66d0d2918fe31f84590c892be602a84248e7300c41158184809f013c0ce46678cce1ce257bc7570d592bd603b8ad195a2079a358c03909ba062a332c6650d610ee602883b915e713cc1ac46c18d5a1d5c3604af18d5e1ae63ac86b895cb06e45778189095212ac5724aef800e00240ce84af03dd2bb629881ee95d71adc33b4ae980722b9e26e834c8d6f1d5c35b4ae5833a00340f74ae38e6e19f638a867c95c319ec56fc7470ddd2b762d2827495b700e426e818895b31cd4353c7470d4d2b5e29d808f03e12b5607f85a5057e09d2393c6650e4e129a569c53703dd2b462a086b70eae1cc2567c04103252b363428acb8eca1a5a060c4d50c7902fe05f800d01812a3e2d285ca8cd719ac5474ac9807e1be627081928cd72a4c2bf8a948cd31d443a986690cd61be4349836b081a04ca563c7510a4b1d0437c45238a4a12a42914ac589120f8421d8424920f06b40d2890686ef020c10780aa86db0ddc1b68424958714dc2bb4ac18a6615ca55fc6270c4a12d229ac141002514ce29a853308d52af638c8abb8eba1c124e7c75d0e3126ce4d981cb139d2ae649681cb1265102620784090c912ade311865a956b188c2d482748af714dc0f945798af612bc2bc4ab3826a2ac634b87650d152abe324869f0e421db2556c53b08d50b46162808d03e10b3e1688469059d2aae090813f02cd2aa6266851a954f152c2ac84b4954b050c0b04aa384d60a22550c11d021e04ca54fc26b04fd111e21c85f688030f7c200844707d52a76240842708de125a54dc161027e044254cc11f029d124e240843309310216219849281030204042846a952f12ac4a1c0350319241607f827291df241400e801911dd24164a180151209) (ReplayFast.packedGroup 6 0x2d765ae8bc68d731ae43614929925223cc066896e996f0bd408f8481065132d63338540996715842cf4cb18ec61c5a08cc0590259044e08c800b022532be0968cad973a1c6c5ba4cab8b5e17da5cdc11d1735324e30b82dd0612324c5ca4ca9801201a2653c24b148d329601880aa9947132c31f4ca1876a0f72547c4d3151d327e0878130993b020c0f74c47988e1c5a61fc05b09fe30fa611c2fb027a1c5c5658c22993714ec04781ee9933046c087813116b21a2c2268acb15311ba63b486e896af04f417f861516ad325e018818c992b17542fb4c938c86134c5d98be70cb5324626985ca991f18842bb4c8d8a0217f2636c0af18da0eaa0a6c0af029931a609e8c68982f016460b45718de61aaa2b7c5710ade12d21acc359084930a608f8c28991717cc644c6630ea51c363868768990f12c42e34c858d421d52641c75319032e045ba4c7f8b46171a63ec8bd084931ee03f80aa8a9f1c442fb45498a9e152263cc61718ef178432b4c7584da16aa639c51709692e9637b8711174931c6380871c98df0bec09e8c2298db114c0a64341868216b45c14c6b862e05825decbbd07d531a617f8bea98cf121408e85dd0cc61db43234c65874e2ed43234747973a1d1a631c42302c131861a780af0e8e1bdc1b54c5f88e6043c2da83ea88cb11941d14c29827a30a262ec04700d1313e2ea8c4e98b70c5462a4c5980d2315e007811098ab188c32c4c538262314620785f6989f158c3234c4d805e02aa382c7050259312e2288646989311543244c4795962dc4374c6e9153131162d9810f166d1c4e29384b90a1215043898728988717543234c4186ba17ca5b6cb6d1772111a61fcc33165e2fb261ec14302cd30ee00881109873022456947478d361bfc3a34369965e111a097c43f07fa17040838b83025e0d042068368986f185461ac5d50c912ff62d68bfc9867047409a4c31869e0ea25d2c5af0e9b13fc5d24383870611aa094c1290e992f2e1a78bca985f04840094c2d82be050c18d4c2b8db6141a2e7c34f075917262e784ad0b912eee1f58b591576103c5dd4c298c2a0bec5574c2788a60ea2612c4bd02fd04160908104983713d40d04be98a6615da550c5ed0cb1241e388890715420d042d683fe97272a6c09a4b3980722bd626e818c95372e7454d4ac996821262550c4ff0bf92a6e38d8498920f1bdc38884ff06ce102c2fd47658c2e195a3aecbe90cad1d661c3846a805b00a401683fa8eaf0134212474f86962e0a3a6c12300251d1e2418c1a8e83130457a448189022e4a2dfc4810b7d19a621b86688e77123c54d4733885a2a82397c4c916711c9626083468e4306ac4834715835e2b220a8c48702a11266240849887db0f7c1f643a989060ea21f5c3df07d519262428648829b121c0a64153890e054a325c4850c95191e24286468c9f121432743af89060eba1d6c48307590e9e24183a68757120c1d546638e42198a002c747000919863ac86608ddb1d6437646a58eb21a92389c7590e651a263a086888e1b1d3c38647118e9e1d32365c74f0d951b263ae86c888af1d9422b46db8db61cba379c6db0de51a0e38a86828ce71c5433944a78eae129a32fc7570cbd1c3e3ab873a8d031d5c34044a78e4a129a22bc71308ad104638884108e1b1c3420846638e1e1042002c66300092f4630a813d17a1125624084949847047c0a7c487029d30862198b74851f1694080828f04e50d2621e847b06911936242864c888f17642234b51891a2d425a2c48d16890e6e011839a983f13d45614ab7891a2ada2d5c3e30b5504161f28104893b122424e43ff87c20ffa1fdc3e107f5195e24686568cb7123432d4165891e05920afc48f02bd2a962478aa482c3123c0b04163891e058a32cc48d0cb11976246865c979f0c445e74c1d8c2e2f225e1c30d17852b961058ae49557123c5554167891e059a1a9c3530849306e0a68453075130660078114982f047460ac433010b120409a8b9f01092e3608d8b8c8a3314643034c13977217da608c0f300dd2d462f58b5097d317142de85688ddf185c59a45498a922eda262c541098a1bba38fc4d10a3d1a3e24080850e3e1c6c390874f0ea61a3c5f44c0f816a02dc0094be98872017c2828be8981b17642fb4c0b8c222d3a3adc75b0c59302621c805f0a0a301e09a8b2f0bf530162d88b5d0c59300e3a585f298030f4c0b84beb890e2faa5ffcb9d02692ff608383f897f7186c30c84b48def1d3c37b4bf98d1e1d3c370832897d32fa409a4bf7880a2d9a5e0c4850c2a2f025fac5fb0e921d8e3b284850ec619225f9c48916892fc65a085fa97df185424282fd0bba19225abcb57080e10145574bed8bb217ea59ac48f062e2cd25f5c11b029d0f6e244849d07b605c234fc4870d3d2fa620785fa97cf14bc5db43fd887e0ff25d0c48717412f9608d813097c7016409a4a99890e0c0454c4313891a0c4a5eac5250d212e262fd856317aa1d42383c7210e0d1bf60968b9d0d0d15ce3b286fc826f14cc2748572825b04dc203812c8a17181c5c4850a97c30c445e78b6b17bf03840bc4bdd82622f6e5ce86e087fb0f841fe434987c20d22356c3e10d590176282843500ba2f661a7836a97af1b9c1974bd58b121cfe3a0873e97a711fc31e4bc9891a178432c43fd8b820ff259fc487167d2d762fb875b9792)) (q (ReplayFast.packedGroup 6 0x110432180c117cd1f3e19c87ce818311f42e280c117052a0613c89a890df27fc4a38207141d1f3e4378337188a1f3c6078bb305ba0b8420f86170cb62f0c246811f08fa28cc60c8a810fcd306656b853705a211aa540c95f056628ac4fb8279040a28fc31b8a3a946711f420c8b47031a12ac60c495f946629240fb81fb03f2282c540873312bd3116607826b05ba1f4a60cc47d0c2e2edc2e28c190c7921be60e8bc305591f3e16e82e10f9e21ba4f5c1af13d51f3e1708bc3181e09ac3e74c3f886214045f8cbf116e930be0e68184983310645c184d5176d303e16e8bc30b4e27625fec4d7030d2eee4fc817e9773041c2134b958cb619742f58b8a96e710cc02d8499173e30ca564cac90bf52d7601a83fe96b30cc44ee4b47806a00e41fd4afd997e311c5ba41638c86058c32048858e222e744424a99889e0e9a547c47116e9297e21d84750939265e21c8c3e910b10e44428446930311441d3497d8e222eaa442cbfd0261216e21d847510761694482885a90bf134c2e3475d97061d741fc45a9867212722d3c2710b52169c32c485d828605ca42dc5c709b20fea41dc3f9170603fc3aec03702211ab62fb8bb90c8d15265fd8c7e8a6b13dc0d04427887a1ab2019c02f00660fea092c4270249058e30b85490eb90496607842702ca058c092853480cb2edc32e406380ca018c009473380623322369c07f01790da60a18162823f0da408f84390fb616cc237810f1775125e25985ca890f2fbc36a8cba86d30a941b488388803177424b4369823e0a942008368884f04fc090816086d30a9414f87f308de109c08e8cac823f047c1528369108112162b88342820b04fc08242b5827a184415a4369823e044c152829f06d2121c41a85b3021e1b4c30e82dd0fe21ebc08e830702862d64169846d090a2e52369c8430da62172243c835021e10e424386d302621a2c36787f1108a32ec40046d3823a1fc2243c5b30da6043c24382ed061e216c42f811d19722dca369c10f0b92260419c8998890f043c5d987f11002179c08e826b04e22d644be846d067211021b4c11f053e0da441a4485951e190a1b4c7f1021e046c2d9843906d204c2208c47f06bf157432142898872314a09cc5550c85047e14f82a502260a2419c8335082205b4369835f027218a42d885c9132e047c242885d107912161808a8286bf1eb43d187b7087233742d9810f0bb212141af83cb0f5104e624381390fde1fdc21585b3021e33742ea835f07961faa09cc99d027216b42d9883b16ba1ffa09cc439023e1764243873308f2221409c810f19320d7c2a7c3cb104d04e623c8439133a176441e87ff0c3a190c26985cb0b4a0b4c09c8a990a9e1a6a4ceccd3168e31ba442cb950c8218641388885107a1ffc180826b14bd22160878c99133a0bec404473390a2326441d46d3853e0a94089828906720cd4208816d0da61ccc3da883b0fea121c21c8cdd0b66043c2ec835f07962092399c5b1132e1ccc44287ac932f1fbc442ccdd10bb043c6454733823e176462287da8da711e42204663828a09ca208c16d0802104423c84410fe6213c3d98301132d11065d986170bce190464886428823100441c885d10991006087883887d716d444243a9824a30ba144c29f054a2bf441c87f307be10b408e83a90b5a16d4426847917e62e542208419100a208c60c826b109e12142ee82fd05121b4c34986630e660d3c02d882f078e1e1a1d4c3a907a61e1a1d4c11d1072043c21683df19ae208c02d81330d161a343228573157610041f58449077a20bc1a78411075217740578c9299af20e40878cda9927213c5c787b2856b09ac17d82b519a52d7623c8b9495fb0a7c21c83d119be1fbc41b811d16ba16b42d8883b08f22fcc5ca844108321ffc40e84ff15fa20f460cc61719ad2bf62ec8cbb15fa17ea5aec29f19be1fbc08e85d907a220dc152843919c212742208419103a13fc2fc87490d9e2d74649883d183227a2649cbb319260bb45b987fe983320dc40e84ff19761ffc16e8c1914ed338623c8b5c99bf044c087898299bb047408d87a299b711042368b5898c717642ea87f6971f318c24e841908362e3a644cc890bf5318e22d8459061e318c66cc30f0cb1335e3208cd586622eca669c11f19a533060878cc0968f2d1c3694c0b8b62302a669c2fb16e5334623889f2991711cc5ac4b5d8b9227a25adcb5b07d527e6353867a8d9b1b3454f49f38b622d724a0c94113f227cc51249f983ee080c4a649f383fa254a4a0c9f913e607e44a04c4181f604aa60ccca30a3612c42e54c15800e3062384c0350e07136c0c643618012004408a435f87be0d7c381870915761c2c322874b02660d842fc43cd879a01a2038c11b00e22faa1f6c05b18290d7e1ef840107da0d7c099868b0c8a1c2c3aa8c4086bf0d7c1b28c8a999f112c5ba44ed89da13ac2124ca3899a328a666c1f70e5d332e53e8a5d04f22822658c5dd19622dd2664c4d7045e0632663c48f091a0c82662c11d026132b6656813096db182c2d88b6c982716c43058c130c91320e64185f6998710e43888b9d0bf6103c0984b9b801207ba42ec4730b6a2e6c5ac811b10b933062398b9a843b08745764cbf889a112c5574cbd84aa08f2383c1e909691b5636a876e8d9b1c1c3664cbb85fa2dca65cc6d30d2604c2220c4410939) (q (ReplayFast.packedGroup 6 0x1ca2636c0af17511d3602d874c975331b420683ac819f016c0674767896a2afc5d4430d8bda0c3432e42b7856e1d9a1abc3570849314e2b1880c8dd322143744b5b96b6196236bc46f021e16cc62942b78dae0ada554c9b7034a26f228dcb510a362aa431e4d798412274a5cfc07117ca11345cf4d7785f20ca2640cc810dc935d601a81849ae723fc4db81a7137935c65bb8a9c8e3b1c742c44b45968a10645d94d6f835633b2606c10f10792f6608787da89ab13542698b8297ab16c4606413382662f545ec4c89887217646444ba185f62e82661c7690e2217ca168c53105a127b623989ec974311c45d0434b86960ffa655c107198510ae2158caa865709341954d6d97b60cba6b2c245065d2abe38b8d65155d35ae2188a8e9ab314142fa4d259a4a35ac6928d590fc935ae5b188509ad310d427f834f07be32226b3c1d10e712bfe57f846a9acb11345ba4d259a4a358e1918d6097cf0d3c5f34c4788e2311a692c3230be20c4c1554bd797ae1d52628c5b106521b843888c511a4a113459f4c51880e314258ecd5d049a2c72592c3b108490fee1fd8b2507f1358617289dc9abf275447f81b1136d357627f84350e220d042058baa9ab709241974d598baa0be43058b6694c329844cf82771415355e332867a9aab09341974bed89fe2fb258ec6e1065d19c621d8b1c8bfb1a1406743678cf219c21a0c7110dee17f41a083669aa71b841964d518ad2195a4f6c10f13d9146e265851a89f31c5401f84f89a472b2c5b88d229a9f185c09c4d4d806234ca643c4a9190d2ef62158bbc817701fc02380ba9a97231c455827711b535262c6865697eb175430a82ff17e9301e02c8c069a8f0df42914d45806a34d26a1c0ff04e935060cc819b00a613da581c08f03e50d561aa8b02990b14c40f84c6f888e32146374d3f89ae062a604c5d50236302269ec4ab0966171a69dc04700cd2a861868aa0829b046c0a64d398bda197269bc41508d534d626b818c9a67136c0c54c138baa304a374c69b0dd134c62ea8d2686a3122c1a88b029a5f0ce44f44d2d939e2df2695c1f7136d34a617f8c3698a710c45ba871b0e222e74629486d89b6171a3c8c79100b621b224bc4ab092d2e7e5cf8c209a4f046c5e84d2586522cfc36f845516be2f125b1c2f916c62b2c5b88d248ec7090c197469f8baa0be4196869f0dba11543b14d2585f2348e61a845517d5301e21c8c06949707c4255818c946b25a413c8958944f289c10381f91469289e5258201144d34865fe818709b618f268fc047004e01aa5c4c5d5171117d62fa84050bf934762f685e704e5346e17982ef0fed324e1048c928d8306b43604d1988722f8a646c439191909a607a82689a2f07e46454d158052019a5f6c43917d9344e21c8c3296df182c5b74c2f805630ba635c12718d5317e2168c5e9a2308445944725803e1c92639c43b18e52e3e0b68b8e9a1f18541798c3487672b141d983b909e60f5c2bb4d0d8ac626043254b5b8bd6179c5c585690cb52c0e1f08b02874f0d3c1d34a158286123c30e847f08d5100e30a840293db16d45ad49138886243e23b849c920307340c4472188d2190a324c90112261c844f681b1121d053e324840f029d0b2e165846a93f7286c11a49139202244c4fd81a71429342e0e78d049a1310fc1fd4b438baa2d0a639c47507f518c62888c728c5718ac22586309a0f112c22a8ba09117340c445488d83d607b40048d06843b020c10e488b91162232622c0311889341e25581889a0b13440188188917322bc45c82051161234646881fd1145340e277819a9a0308244734cff91ae228c0fc88d099fb04f45f548d389a207540158188833f07240cf48c38d0202ca35cc1f90d7109a60ed859d04d1223e2cc82689117222c44781b11185222e0d9888a91830df4035488d918222340da88d2833f13bc025819e99eb14ac0f24cf199ea33c2603c11b180d222e0db888a99f713d40cd4cf98ac61f6243cc879015e1e5267bc5270a8133d6246848f19ea21dc17c885499eb123424782f105e62162465c04b0331232602584ef033922fe4648cf5117e06cc4654cf5835a069446148c99182234c0d488c8985317746144cf393f20252678c48d091e21cc677c85705fe21f2676c03f19ad33ae0e18ce98096339e27a819c99cb1a8c57b819099c714b40f24ce18b06337e26f850899b7010466bc4e30325334e2a684b48df3010437c4cc9811215ea65fc6db0d6932ee27a804e997311140364cad803e0d0c5708096994700640bf4c998a62084458c4c938986324456c85408d7301dc35c4c91803a05fa35cc52d04a61ae40f246c18082138412986c10325127e24f84a30a81322e03b81e498e310fc23e85c1170510be21784988c8f049c185816902c9100e2b184030c8e10142058b7517cf31c41d344038ed61db43808b81074e100c5ba4a1b83da07cc041823c9217085c5fe46ad8baa1ab239fc3bd0aed1c7639f871c9207135426c863e9203240c0d981ad036e2402481c903036a06a448549eb9436291a481c9eb1205286e504820312b903065f3847d018124661ad8342921b24640da81a91219246650d81a71231320e014806c988f10c46414c4589ae062260cc4db030d303e651851c97cf30745e184408f9f00c40c24441823e0ab2060c7cf1766106430b865b183a) (ReplayFast.packedGroup 6 0x75c47c48f3839609ce0fd89af0383074447e407f802e07ec6e2807f09c223cc0e58dc500fe13840e089aa80ff005c0fd8dc504e601fc47981cb068b37144db4273834609cc00b81fb1b8a2b3c1a288f3935e06ec4dd4345839626da139c4c11b0501fe0118017040207ec6e281f500fe09cc0e6892d12da009c0738c7a84e707d44d7893312de00ac6e6407f83ea23e447e88ed11e600c403f402386ca006c6c240179372270c26080171b8a26b429e81f51b86008c0e881cb03a623ec4df8cd11389008e4e484c106b606140c3800b006a00ac25684d112f223ec4e280230dd62bdc139402380460d124dccdc5135a24c601c81f515e9005e6e289ad002e072c00b8dc5135a07d44988c49138924c66e289ad03ea35d46e788fb1b8a26b40fa8adb138625e43e789311a3e1bac57b8185001630640c389c9095a09ce13d89c104e60a0c14689b9032b00fc27081af03292d7623d8b5c802f37144d6853d03ea271c4428031030a07d46e289ad0a7a271c4428031137e1c0c4e484bf1b9e23ec00b894309a213744e289c319a33744573c01b19a1005e0fa8dc5135a14f44e388850062373c47d8979002e270c573839d0695005e0fa8dc5135a14f44e38885006226fc38189c9097e005c6e8c6f10e5a37426e9c4d1192d37460d181bb03a626e44e284e106ca16142844017802e07d46e289ad0a7a271c44280310e06272425f834506ca074c4e24dcf9b8a26b46e5c1d11b9537360688c7a9b9707d401581849b93075c1314dc78092019a5d3c1c5174d2cb60ec8601055d01fe03f8b2c9b8b07fc4e54dc383ea306426d8c971b86072c4e34dc3839622125dec4e1177937060eb82ae920300ac480488f866e076444749d383962b6a2e6c93b13aa07e44e543ef92861c0c2e6845307de2d1a4e3c9c7040e08044df49c7938e07e44e94885926624e40fd8930865b016c27f832d0dc21bdc5ce8407880e2ec234ec11d1109054e350876f0d3a1c04057856302a515c62b8872e96bb00e45ae413985c204e26dfc3a90849142e2f0850a9ae311fc6b84dbd88fa0f842e08c71071618f26ddc0e102cd36e65ed812c9b6f05b45f94db58bc2316a6d9c47d08d535c62ae86428b7f35c42df4071821e01c234fc11b0d3d354e5ce8d529567046c5594db1876a15e2668c4bb19a136be0a18623062a0b526d1c4e30a5a368a65fcaf70d6e2b3c2518b1e977b064c65f8506958f24945468365150d22262d98bbc910f221c44448658a5601dc04e886395d6079202ecac700b9022e04580bc90c3218c43285b510c1218e2d885b310c536b649980c711f9301e570809c96570d9465649f1840227c2440c5b10b662202275c501180d0d3627584ed06da0d3421f85228a3b147c28e85e5165536ae05c8646956701642168ab319f9330e2ea8cc31a5131260e78ba2985b087c6174b778052075c06d8d3a9327264c6a04b018986082464845f38baa17ca08bc029022d16fe179832888131b7420485bf16e210146244afb88662ddc19446438c3a0b7c3214a5b95f62c7a503c5e10cb92806277804e933314ac58f499385322c020f3c0770a56079a18fcc2d063d223e113888e930b264c4c28a0704f628024c9ca5b132609e44cc4a5b84fa09dc52d4da9801a00240334da78b0233da6d2c98b034a26421bdc60506f6148a35fc6b50d7e368e0c9800303c936862348166976310dc5d84d9f861e03026cec0470da504fe09f815e8e0b043c3828c5e9b3707fc5844d99834e06c450c4d97930609dc4ec479b9412266c13b8a5c8f2b24741b28a74848f1e54123824b10f51e563cd82490f2936560078011017903f607e81489b27158c22a4d9185c218fa69fc5d90a292fc62188bf0988f16c42ec8c469117222c6a04c55862a050c62a8ab7084630e40b34a7f9a7e08e40c245f3886213fc24a8b410be528865248a21035a06ac0d28a7f123e282c6c7c02b1b1b13440c54d8b87ca0f8408b4d898b4a09c26c3c03d002a031c0304d858976360c38a440d811207ca203c407081a0daa6bfc53903e1312e6bf88d8976b10c424c44558ae62dc40a944538b9a34242e3440b836632421acc4f706b10f8e29c81ec875f11f430b863c875b03f408843ab87c20f8c2e64153875a0eac2058c4a82a3054c0a8840d081e114c22a83af176a193a6c1c6af0dda0d0a6c0c00b00120afc10981f1096609d268fc015097233461b2834285930b242bd4c75842e34d25b7c2f716762dba636c531163114562188cd08a1f14542878b8a984f15cc5658c6c890302bc5658573184e0bb4240865c8e9f170c21f874e8883110415545e98bd231d2581c0d11a3d14ee29d8b02825f11f40974ba588522e92696c4711a5a2a3a667c5a50b992ea62e0863e910f16d444344818ac22ea2204c2f90dba1b942408b711702333c2044233847234fc119435f8c3a0d7a1a5c703069606326bfc3e507c609ca326c64d0816343265bc433196d2fae3458b9d15961c6c610844d17d52bf6219811b0602177457e4b87887e2e1a613c573159602bc0a98151081a309a691c11b02a5341e2198a8e96ef2ddc24c4aaf9a0e046c21885d51a462aba6bec43117c92f1e2388bc681230e140484cab93ee283c1008946939f0f8c2e5462f8c2211c454789cf0c5d2e4e02d8b92920f10c427f84990e3632ac4834d7b8dda)))) (q (q (ReplayFast.packedGroup 6 0x297419486df16be0bc40b583b30c5a16b413d8319133610fc08943b388e21f7218cc60703a6332a178c62306310566311832314860a54178815906310bc630b862306460b940808a72852b08cc30b862306460b940808a4302460bc414a8a7285e30a8c2f082f1062e3002178c461091a0a746b18a6c8467185c311832305ca040430f8271051629ca091c7e10c2e188c19182e5143a040430483290dbe2d7c5e284730b6218ac37087111bae314430f82ab055e068c09183170f41048e2d885f5097229c453785c710da15fc29384df09b2281453583470dd61bc4253872d0ba6142421a8bae82030c8c08086170c463582080c6d102020a8c09183230c2e188c17282ed0da20ecc0b5812708d2059c0808d3904660bc455a83b51b290ece093846917be059a1d8c43b07f50bc669c85ed0c42185c14e81bb07662612119cd39024e11a40b385ed0c420ecc08941238da2040419181750546287430b862305ca048c21d85c90465048e191817102ea116417686d11a72040415185ed143a185c31182e508c212341ed83c705e2321c279842502461d7411942f185da323c69c423394fa16c443082f1110d040630b862306460b9408083e70226043c4cd41018da20bb430b862306460b9430f86211baa2ad46a18011001604043388aab076205e40f980df01a629fc11989410f990ec66ea8ab505da1b44311861f1a8604043388aab06460ec2338c5ed05da0c8c30f86210c4605d43ff867118e62b1426c84b509e634e26eac6d105da358c6ea47ff8ffe0bc43d64d6388d2049c6b18166876305ac2f68d63156a3654157844315b20ec469c4d638bda358a6edc5c914f91b4630b862306460b9430f82711bb20bb436887d08343376c00781a09bb7044400381a09bb3188c3e94dd78ca629ca6eac323180330040ba4a6d94da05d26b1c29d197634e2536c99308860aba521c6230c2e358a50ec6170fc5246e50e8a43034a06b40d58a0514da2bd448d4dd1819a027a37cc1ad0df1197e020865e9b9f06b46ab86f89b17362c351419189c606426c5c6b719e934de575809895e31bc439b872d093e1422522c1d31b19289607a80e9046d27d626585970a3d23260e188c8805f00bc6c549538c6e2bc24a7c3e107ca045a209c4131a6d251652289530402289249ec93d0406081c0fc89f4927b24f44a281f7129d24f60fd820512792bc626983aa8aeb12a42558574930b17244c243b7891610741db846a859b14b46768af103c90b2e16682ca9b371b9c6aa440985f210225c9c4371725121601284849a4b130c6cd440b8406102a1afc47f06bd1d061008740868f13241a3499983f62662551cd811545270e0b689c280ff0a2c03f40bb81a202ea685c6291a49274e01589d2988b088468542d184360b42117c22f18891d3e23d874e868310d41a0474d886a1d32097c437025d04ce21b8132869711ec1a5435f85ba0d7a63dc439175d2e7e2198b9e8e8314ac3a04347804a0d1a57cccc70342014c57c4625804e31ea2f4c6250bd13736013808301d202aa242c4c9090a1cba18dc9c506353726261817e95bb0b040818adc925b0814103892c9b8b09dc13d8a12921f243c1ee4dc3891e11ac210816095032a044c34b7d96fa2022651c4c319451d9620c87649b43108c62d46ff8dfe1da44c04d858bb236126c7cd6d1989343617b8d0c9b0b04743854d0988f634226a9c0e1179d347e0b78a5e9a2f140453b4d158c2a313a668c9c5067d300e2d78c02991316b41a44c61823a322262cca0f12ca07f451d4c279462291c0fd8a78980718b45af8c0297df0c5c59a81271b4126e62ee82fd1371053609e814c97c711a431e4b7b95d633d25acc2f30c2a158c3254b3b862e307258ac42d13d92bd60ea8d8e95b3118422e84248a7f149c261853f15b2328a390c45b0e412ae610f8c18955b11f45c14979823625e2551c213057e292a4edc20b1201274e0e88d3293a314ac68b48ed819223b24e6cd330c0d272602c886b80b621aa4e2c33516b1100621984008dab0bf42ee86d517dd270e6db841b0d2d0c9e12682f70c9a0c9a28dc6170a3526061a785631302310a4e0c05b09fe2eac3a887530a4a1a4c20349bf8c2a26ca4ddc00903191b5636a89b9823a2a8a374c11b0dd119365b885730ac619320a9c0ad179d054617c856302a602bc0a849b39676192a4d8cb15194526b618b8d388e8f02bc1a7811b0e8e2ec24d5cb470e0525e621b805b18c10d6657c835892df2ab416c496d83922322482c5a5120924de0148c588d9b16d408786cd18bd24d608e8d53176124be1dc8166868b177408e834491f710cc08e8be291f334540148c5691e70cd406045fd815e309c2fe46d185de2dea1a2c61504d61b42139c5c30ad1058e23e861702c5070608f833514bd01fe15c8270802f01fc00b820103f637140fa81c11362276c4e989cc838326dc0e0893515722b6a0e0cc970e7213744d9407f802e08040fd8dc503ea277403f89b7038224cc6e989d08383072c6248739126d01fe4ee8017040207ec6e281f500fe0d9413981c10e72061401588ec8383072c0e04273935e24b447c833701de372203fc9dd002e08040fd8dc500fe09cc4d78739126509ce03f89dd002e0d1410081f50e7206146168187000e23b4254819d004624ba03fc0171b8a01fc00d827311e6) (ReplayFast.packedGroup 6 0x138c2b3450b8972142a2b4c3370ad121b60ff886c94e3188c53844d980321362312c0d10c49102e25e840a969f038c5df4b47802a360a1a6c4a9069901c621680709443068c5104929887236121f7c4db07dd0cb6126832c9113043c44444f989be13e2476c9291b5a032c4764385828e0e143b34883966a0aaa43ac8751782220a37fcd5d0dfd17be36e8d5486af122c2f78356956300cc5a382368a27040459a44d596d60aaa1d7c5e10a2616ec2f081011aa10db655f896f09690a061b6828082630ff42e0847d087e178460e8c790c2e0ebc09886070c8214bc5a88ab109aa12d2558c2b915612d060d185708a2710fc2e185130c0d1b2e5a3818a8cc70b3c33182d484ff09fc36586e0958315cc61840518286123c2f280508707178c5cc8abf0705174e2e98ac109e6109257cc5e5087e0f8457c4b3796ce0ca4207840517b92be614e82a313252b6624781430c3a36f2342c2df04c501460288bce8c9b193436e44558ac6115434246fd8dfa033a562c4cf0a3d1a0e34180b0956b182c58a4aa98ab6334a550c0ed04792a6606f842294ff0c5455b442398b60c542118c3c94e30c540a182d894df08d46a6823894d72d8454744b1896229aa536cbdb1aa929ae2598576948715745e94a2f97f23312514c2f7126911e60a1847909120c545d98ab7083e17ac1de8be8943b1b842078bfe8e2715843894a1b8906176427f8bab069e1d246308573153127f637f86f7125d01460288424935b052c0b88d0a925f10e402d8bca893727f418b81270bda0f2c24d8b35135a11a44978ad8941f15e45484a0785b62772032c06516b52816611849893fb31ac2348b3493e30974170833e93db040463b49c783fe294a227c39304790ede17b843306520edc5c8441d8896313a1dbc44b19010a6e6d08bac85330a6c14c8358811731942278c6680a3014420e846b076e022a2b8c571068d26ee0188d8c936b247450481b514ed26be2198cae935727a413e8982930b34d4381863e85af187416b443586ca10d24a6c94d14610f8e30e83e292fb2e6c0c4495b82d2255618d833e8b7b11f430c85bd0c8125360fc895c928b25144a6895503f2256a4aaca2f129b081c0fd894c92970f846d949439552275249ec739030a00ac07b49399456081451d493393ee221c4ff492d926624b44da8203127124ce4d78d791265194e49e8652928311f41ff41ed83da07ac25589ba927f26ac5c1488783ee07ec507488583ee080c4a8486990d227fa329c653110a08244f84885927e07fc4a5486d80ee362c58040ab8022002c0554869945607f44ab486194a608244ab4853928e27fc0fc89f6901f00a408847ff89b6325a3b2c1bf174507c6138826f096600440f8475b847e21bc102820312c91d5623a843b005a0f2c034430986120cfa3a6cb4117691c4e3b28bf28dd7011c6d480bc8dbf040455046d38bc2040432c46d1866e277235ac47b087e2e0a18cc85310d21ef418c87c48d23112c35645198ad61462346c2f7196119c62ea89c08cbb17544be86fe8ca724f44fe8a2903fa2552328c4730c1617542d7875b085518b60f78c9b03da051c2354621938e221228cc4450bc2146230fc5a500fd174e20f8533173115a619c89d48a1f011c1da80dd0111142e2bf8cf68a13130400f834289f315fc3894089811202f226cc4bd036a05fa21ac1af08690b3603b81a703fa0b3226ac5b90b5510d600a84f887f3035436943ab8756181a1edc43f08490ec626881cf0a3d0c3626b822d12850ace3ae8112852b0cf44ee40658c3e18842b4806484e7001c62b4233801230ea098c43f02b6170c30341238fe6302c3f841018202048c0988dd9143a1f745c782b282470a8409141318c461f4c09182a10246287414a861f056608cc366830f0fb610fc3ef811d140e10cc238845918421c6c5ce8131020e09cc1fc423382460c3c50386230c3e09c450e82330b6a2af2159c7a10d321f42119c7ef10e210fc11942958c12287421989ed0afa048c69685ad0fb617842308459091a10fc1fc8b830c0e1d7415280370a1e056c07d8281869a147a091c2950202048c5c787dc8247048c14a87dc8247185c09185c90202287414085b11a5e29f2140ca1d0246182458a883882471f84080828102460f443d841238c461e9430f84590c2e0ec46a18a5f0876056413587a3061a048c0ad829f0672345c3cf4281887228742d8810108b2185c30f83b1020e347c3118be50d161a443228acb0a4a1d541408d2319fa1dec15980af0e9a1ff41e187fa85671dec40180af078a1ff2140c6230fa6040417684590c2e187c1d88107143a16c421c8be50d1a1b24140827f0566116430b861f0762041c52f843b02362cdc2e8865d024613540bd86210c460cf419c8a1b1461040608087d4878f043c4074319827a2e82178c107166d0a5650e87e10b6218245a742338ad2170c285416b8d3a1c6a0adc4cf099a2e0a0acc33914b9048e22c86170ca2187c2e38b8b0eba13cc07d8ad88203185c311832305ca040453981590c2e188c19182e5143a04045218123052a0a9c11985e108c21234329816b02e205e40ad844305e2068c2f8832914f625d418c8a1f0dbe16b430084e319b62d7c3158a770d6a12e42bf8c2a85e313dc57c416b8c2e188c19182e5143a04045218123052a0a9c11985e10c12)) (q (ReplayFast.packedGroup 6 0x12e0e48a00808b1ac453a404394f2075453b84b9148e1614022804f00862574103804b14f61c7c50f81ad09c201e4518850f12ea0324360404b94f2013c02281d5008625740c88a47040e29dc2c2852709be142c39887370cce2bdc35b870f0cfa1b1c0258a1f035a1be46d18b5104a6064c4ba8a31074a031401d8088809700ac02581bd037e01ac4ba80c500ea026a0c8c04f148e2b841ba404394f229dc1c98043032207d43378c26832312e452385850e3e287c0d684e100f228c410a866e808729d453c8a77148e23744708a7b050a287c11a81ad09be149c25c858509f2142c1b1835d0e621cd43338af70e1e129c39586c70322064c2b285db0c26141c12882f700861c3461a428581d200ac02581bd00cd08d60fa8dcd184d07560228af5009d06fe023852081630df40ea40798a5632d435f404594f2291c5048205008a257411e801d00f2287c0588a770b0a06cc2058c930d52149c295867d14f628c404e807315a501e600e8a47040a130c02781a51b921a8c35486ab0d6e19f433389d100f102c64b6804e80f32c146d38c3b1461011653c8a4714120814261804f072629d4012804514ee16140d98dc90ae21aac1f386670db6127c2a385070c5217c42d78dda808b28240128a79148e081426184fd00f2287c0d28dc9090a15c435186ab08522bdc3338da714f6011411a81dd10cd011602b88dd11c2020c287897500822b3c022818f09ca0dac37a870b050e0a1453982c914b901e602581c91181013e523891d00f2013c0df80b0849f005403a8d8706ce025a0dfc1f507220e6453a895d129a006c0668531037e29ec2c68c3912ea00f403a80970cf619dc56f868115ce29dc27480b3074a15da0dfc53107322574066839114ea006c1ca86b914ee165c5c28765143e00fc0d58d6f0d5e1acc33c8673012e0184039835b190a187432081d30c02148a058c04f00f224740588a4682770eec2bb40b187220e6453a895d0036033404f867b0cee19f43328adf0d6e1b145738a770276287c01f81ab1ade29ec0588a311916128c0c9413b873225741c88a7509de06fc4fa835b06861284645890b1461013e03c891d148e29e4027895d002a081c066809f0cf619dc33f867d0cca1adc33386c513a228c4103839714f603340588a770b0a06dc12940b18d02033400a859109d2308c4ba803d00ea0f7450f81ab031e197c12780b1023a04ec17a8b3e87bb13a42688c1f037e0eec28f43979b4e35bc28584c1097e287c53b8a7514fa06fc01c8d32809f29e403c8a47009e07d4613866f14f62ce453a84c1123a374c53b81b702ab1e545738d7b18ad013e53c8079123a291c1c98a750982013c6e98a770b0a06dc3ca8af115cd013e1c98a75098201e448e8a47042a28c4295804f14ee16142628ae6809f01e40548a47123a013c53d83970eee13a42c8891d148e237c47180cb13ba25d41da83dd079605540b943dd80f213a42c884d103a6147a027c39314ea13046d387310e6a2bdc35b8adf1ade2b9c50f8a7709de06fc6828215146226640274079923a01e41cc872900fb0e4453a4079923a291c50481b1003229e41028dc90d5219f403c8dd112b901e653c891d00f2282452382050f9901e65238a791412130c10280190362372435586671b4e29ec35486f1072629d45738a7709d231b41a1835b068e08d40548537184625d4065803d00f21cfc3c140798d56199c63688dd11c212442378a9d07ba1c5c38c83a51576230c03e807908ae14a462f85449187230c3514c6d8afa16442a0852714f531ae0e8818898cf006467984d898cb31b44a646b98b061ae20eac59103a9230601380e91181315e2bf8cde95c30d6c2608509040e1cb43788bbb01921cdc03b897515c228c2480c4d704462402603c20b18712eee00f8c0706852b861be850f14ee142c53d404f809e25d2396c01f040e1424570809e8a430374035419f94121cbc20581a3034a29dc50f84cb033e13bc290828d0c02332a38fc1bd19d1075627481d50e3d1ca64ae8015148e033450489eb036213245dd809e8d7306dc06686b9146214c41b284bb19c21ca439686a50ce6102c6c38a0912ea085c58c4c53897632b2595c4b9165530ae03b8075185628c2628c5d51301313e48e8a09136a069c2658ba7143d21ae435877286eb0dd453a4c3b94f6143c4ba4c31876a25d23c8c075018e0252273c28d1995091e123806f123a1e44126878e848f0c8c123404589ce01140c94c2b993225d2611c3b51585300e62988189803300468d880905ee1f9a600c7f910320bf43f44bff8faa1f4c17787d097f31f545f2c7d305e61f925efc7d117bb0bbc49a4bd78faa09343bb4bcb94f61e5e67c87e48a7314e4206478f8f2e017c3c740af8eee02bc3ec4bbf908e158c4174bbd99d6287a240c4810db92ed60e28a1e8cdb14ec3364aeb95d6338a5d6c58509722ef25d0c4ad0966157a5c5c5d50c16300a5b0c1ab13dd2a662d98a7c90f7044c4d44295852a291a393c6b119951b66629887a8c57170408945dd82da297a045c4370bba158c1a7808a80bb01746ac460f82da0cfa306caf5123917d62c18a108baf290413b89fe8607183c30683030bae17d431586d909721c9a14dca990535162627f858896b72a9c321415582aa2fa24c0cbd70bed16262b185890e7a15cc5b8898096a3) (q (ReplayFast.packedGroup 6 0x2c6058891c81130054044867b01650356105853712f902ce03b8201013902261ad8adf0a120dcc53a4055800600640138a1f00a62574274859314f2082400e8b010d5219f40cf809d146201d46188ac280a713a42c98a79188a28240218a310a5607fc02981a3034e24740c88975008201ec58f86bb00fa015453a407d804a03e2029cc451412010c51881ff09d2164c0298975197e1a8c651872f123a29d40ed805586f22b12029c59301aa0764133804f867a1b42021c53700f1009e00c84e90006164c46f88e3038a33ec0ce805500a614742ba85ed06f62c6a00cc003009e0064480891d004e29dc0218a1f004601f2021c02714ee000c02780191202088c0dc822f15b6257453a8795185612ec65680c50b360992013c003009e00641118c488033013c0018a090032009c4ba8c990111009e504802714ee042c50f81a9009e29ec001804119b61abc376839912ba30ac00e80b3072229d41a380430cc1042e5048019009e02240138a0902aa013c0018c9912ea08744ae80b30386166c07a8264816729dc48e89b5018e093c1c88794804f0064504804f0112000c0278a0902aa00640138a1f0b3229ec64c89750082042c4ae8c2b003a044404b867b0cee19943408cdb0166068c0d383a5123a03d41be826906f60cf44874111818e24744ee833d04d1042e10e804e804f009c044ca3103fa0e644ae4027964e13bc0e284cb0b3214c46888b85096a340c5a485e88033282400c8a31009e29ec29680030732022200cca09003229dc25e8155009e29ec0018c9912ea009c50f81a919b61abc352872f192229d41cf895c804f282453b84bd043a2bb44ae800d00120044039801d013a19ec353817f0346066414681110f3500665048155009e29ec0018599003228c429680270346042c50f81a7123a045c044c95d1856022208bc0e704c9042e02784cb0006166453d8b21174e25d41ad8b230d761af456f867d033e25741cf8a75004a13241a14027946229ec43381db038a247450f82cd19da2574357839f0d4a1cbc53a40198006013c5048c9912ea00644648a1f0082009c4ae8c2b003a027433d807d01f32b7c1a3800500870f9c07c810b022e266a00cc04f1412055400185990a622e1423f8c9912ea132c53d88e3123a0064021895d0f2219ec3328193034e287c68884ef070a2bb20c9c86719b62ed20aac04f14f6000c0fa8229042225745188c2b0a5a0226431819e809f000c53c804f03ea02240aa8a3103fe30bc504415583ea30bc53c8a090412009c4ae4089809e07d453d8a79000602240c98a31040225740188c4514ee12e41c981550367068c0c24193923a29e40018ae5143e064c53b84b9035e055456d81cb0005064e6248002811324740278a7b14f22824261820912ba022450f81a70366064c53b41b3834e000c0ec87b8811329e40278a09041225742618a7b011229dc4da81938726055648e815514e9022602781f514f207fc518820912ba020c00181ef095e12ac46f88e3038a340c577819d025201542ce851c809f29ec53c85270006013c53b84df0afe142c39887350d6e1c3c56f8089032624740d98a311646338c2b3897500ee0e9402383f912b906ce0e689db0416136c26e8a7d14ea0e6c6ba899a8327022453d850b0e6e19f439a8adf0e622bdc5738a7503261c5450f4193800606e45728adb146208844ae8077002a0272044ca7b0a161cdc33e87350d4e1cc435b8af70006282426c891d011228c45918975033e25740c98a1f0352368a0cfc01d160d064e0e18191808e0fe41dd8b028113142c39a86a71412136448e87370cfa1cc457b80030112287c0d48b0119b625744ba820f0c49022650484d9123a000c0e18b33119601e44ae801d013a01d44ba828d16ee1e6a03cc20f1939013e53c804f0c1a000c622895d002a01e40e7820b174501e64328a3080d72dec04e404f800629e4027891d03b603d41be806e804f039c0138376809f28242618a7b009e287c00188df11c60714277819d1a060154029859d0a3a1334273404f807e069c27189b10325010e001820f0f99000e021804f148e0e441cc8a7512ba007c001802b09ae01ac0fa894d11a6062453b81bd143e01e453d8c3912ea01d406480890df101e602780030086135c015806b03ea06240de8a1f03460e644ae839114ea007c523807912ea01d40648cdb0113355c04b4079808601ac0fa839918ca291a035c0430006013c015839912ba0e4453a801f148e01ac53d80b114ee12ec03c8a3100ee02745dd867b06b6199438f8a1f0df225d406e8c5c80f3013c001806b14f602c453b804309ae00ac1cc895d072229d400f8a47042e143c0c48975037a2c146e78a1e80d7010c00184d7009e00ac1cc895d072229d400f804b1462085c635404b80ee2bac04e400380860e644ae839114ea007c0278a47141227ac26480030cf61a9c56f8919033d000e0018a7b00860e644f5895d072229d400f804f148e2c1404e897500ee143c518400380860e644f58a0912ba0e4453a801f009e291c0258a770366160c20584df090a1a8c35486a506b62bdc33e86c3160a027c04e8975018a000c03b8a310a62064c1288a1f1632071c2ab82468097010c1cc89eb141225741c88a75003e013c523837d033e1a8c3548af70cfa2c1404e89750006012c50f81a519ad) (ReplayFast.packedGroup 6 0x364a0ccc3d1079606643c287870efe1e043cc84ff09060d3c1ef8c610ef2126c0d9c65d0f1506661e88051079606640d981b9108e20141268221109e1bbc5ee87f2836701441e88199079635c43f087cd048611e421b819d036616cc628819283330f2c4108823103a35543708711173a0662110c615044106e60dc86ef17fe015c1968325105a20dc43886dd09060d3c1ef8928837321d40ce89fd032506ce41b89fd10790676416867110650646405877d102a203440982290f4d0146172819106260f4402883cb10161df440a8813132e1fa2028c3bd05ca0f440c883cb0626014441188470f0e1fcc12681b880a3064418983d1079601444d6819d0f0a1dc43bf87810ef229fc2b08a1a833b0f2c1898051036606743d841b386260f2c2118a7f18b602b42b085d10bd6308c53881b310b6094a0d9c4390b5e10ac4c08749049a15cc41685cf1041014641287891092016c0284191877a064440c83d1032220541e5880b0efa20344fe881283230ef41e883cb04a2064c3058191044206cc43a4221908e20143c38bbf05e6091a0c9c827109e1e2c419884b125e366c37d419187960f4412881910fc2182c52f8b910baa05c421d8477079610e40c982210efe1bfc3c04221887209342d8898083271754416882110e22ebc0c98bcf0e9211240568ac083230f2c1e882510322088441c41918baa06443288253906e270440e42519092213442888250f1227f4418424f8a022fd20a6c14d159a2d32123c24d136508ee0878db880d310e42ea88890b661a42026cbf7009901463c487f51aaa2f6c689404d865228745b3402d8c160142006c475088600b41f0814309121d3c1e58383001a013403442358f6e1eac2c487a884430884426422f89fe2e2a114c4ff12f1088655a884e842b213c40282ff0f65084636c887c841f185415b420b85fe215a0f7c2ff06021f9a0ecc669175507562418d68833b0c8c4d68771049a0c8c4d6832f07961b843d486f7173a06720e7c057065d073608e8bb10a9d07265e780ad065e1b8c34483cb019e209a028c3230c520b941888127162a1f6c1f08af9058601420e2c245049a1dd20e1c32300ae2dbc3e841bf9aaa1de20dec4371b1d06e608e8d6d176106ce2ea81b31a1e1da43888bab0fad06ce40487fb0cba1ff20d3c82717821fea0cfc84b16c61ec20ccc5b30331067627f805b080d066608782888327182c2ea8c0483231e2c3c486510f31062602f8822830f01dc633415f81a236720aacbfb0b562a9a09fc43f0b76181a09dc121027d00360068ca8821700ac0854019803213ea00dc0290035045e015818a82230df460840ed81da057a085ccb9139903e6063877681cf07d40f740db8a8612842a340d58106085465240b388d60b2c046857a8163185c20840af997e1a8a04fc0490ead02760158d32809b013402a409b81fe203a04bc187030a12ac5cd4089887e1114574407d88b2119203ac44500dd01ce4e4878e80d70f841ed406180b6209a02bcbd70fbd01562478dbe80a70ea40b34047815e1e82022c7470f6100e618c87c8806300c401c83a28003026c000809e8087181c2f282a680772adc32d8b95030635fa013c41f08c2195a00dcc1500cd006620b86068007000c00c80270086240411184d7123a312453b801b034606bc0c48a1f000e339a00dc0270722000c00c80270086088c480891d189229dc00d803b143d010e00c8003004e282402181a3008a24746758a1f035229dc1be858a808b14bc2c78057136a313c274813a8087282401380190006237c471839107320e5453a895d008628c40fe819f13f21cba021c52f0b1e0844594862d0c3a188c2ba855e8083150457180b2804f00640018045123a010c02a81a314f2009c53b804112ba03d42ca804700a625d45188075040233d435e867d0166007c1ba806e80ab010c001801914f2009c53b804112ba011448e8ceb143e13846758a1f039a03d42ca804712ea014c518852b0402296a029c20b04c9011e07a83b50dd501160138a77008a287c001801914f201044ae801500a625d403a80c7008e025a029c003003229e40138a770082257400a8043180e28c405980478cf6199438a40458006006453c802714ee01044ae8043037232ec5728975146201ec0638b2b0089010e0138a770032000c5048043136a06a45de40438006006453c802714ee01044ae801d04122c04354867d033e0274518807300ea15ec4ba8595169e308c6d884f118b501060208a09006208840d9804114120884023891d01ce0734021404780822824110801b143e0e4c01dc02314e9006e02b84f50372067456d803b14ea1e54573801b0de619d403080c5008716541324041808628c40ff8041123a33ac50f81a919d6287c2708043146207fc2958a5b12ea011c1da83f88083136435486f115ce0e4c53a402794f200640018027143e014c4ae8055008202c400180190346134406a8a31040201dc00a806a808301540d180030032009c50f805312ba164c53c8a090412069c48e8041146208ec295819f0cee1adc58f897501b60992020c027143e015450481a7123a000c00c805312ba007453c8209034613a42c98ac3184625d41dd804100ea147c04e84cf0cf601f453a4055800600640138a1f00a62574274859314f2015450484d1039e0ec406a8a310112))))) (q (q (q (ReplayFast.packedGroup 6 0x21604287de828b099412a8d9916c10216125877680cb0d7c032808502da0b6c18386d1067d0196042806502de244c16d808500ca096c0b783091a3e1f6c3f187e50ca21f82032c0650f7205141508085060a090e3bb87a10fc6046c3f282430fc1051603287b900ca02142448a07028a110c0cd833d05b60f2c23b806f04a61f6c126877684a71d3c365864904a618045c1419b8336340c6a084a90bc60eaa134c92712420fa447b426584aa24240d2891084ab245c6cc89fe84a70e442274251849a1f2466087ba849b1f8c02c870484873464597824c847b08f432488bf03d3371c3ab8066810b1f740f480850fc6013c03287b9060e0a8416d87d108662a3c38d8b9d11f61ddc0b4833e83d307a412187e2849b175463d41e983d21f92042c7dd03d2021415082478f421f9457e87d0810b01943dc81e90fc602141218471109e30842d8868f0e36209c3888c8d07b2212a121cbcd0fc108ee3e5879f15fa1eea042c085108221343c3823b0f6502163ee80850f6e2f343da40858fc610c42388d6b0e361c4404285b119290216042878a847b232c44541e9862607a211dc471010b0164042421793c60cf452841e996aa0516156806585b6047c14f825507c2085c244843b08ea347c0e080650c3a270c0a24065842e070408f829f054a0b6c42d82cf03d201942ee87e108ea10ec3f287d10dd21e8210bcd71042d08d611a884f0f661fcc57e8840846b08d411787ae846b08d411d87f5179a1fda11dcafd188e214211ac8450fe22db4421422f8f46311c3da4217842e0a943f04217853e1f743e88c470fc5019621d847505b62e3c3118065045e196c643873e828b08bc2de864316b6198c10b823505a61e6c0a28273101e310429a84ed03bd08d621d848907c22c5c147800f09ee13b43aa81de80cb0b6c1e8825500ca0cfc2a88183154205ca117c83b0d2a1d72042c433023602120a8c43302a108a659d813084431254281871c841715a414a42098bc60d4a0ecc4190bce0fea0eac5390a7610344a58496839f2aac13a41cd8a562b420e4c4ff17e107162678280837302a40dc41c3861e1b4a025c1f9009504fe2ef813e837f0a8457c41bd8c4e25ba0dccaa9047906ce21e869c829f0be40a741a7873a0e320cfc75b10c221ba0cec869110a214a0ccc1f505cd064e24a83cf104d0646179820a82e3254410489f6829f1b742048acb16e21134225814e82a736ac3ec415188e229aa099c3e1087e2c6a097c43f0c0d04b600687dc819f14e40b34017802e2792045c1f914750186080888280b7365c4db4051820e0ff4606404d820e0ff41e3404585e618540878b36801b0f4c006402d92ee032452b400d88ee011422185a90faa11dc0228443093a05c4006849b1b6a0f44016877b0ef20bbc172861702620b8c02b879914860c94135810f0b5a09fa016c045001a11dc221849d02e2126c6da83d10796015c3eb8bdf0fa500363ea800d08ee0114221849d02e20ef41e58133005a013460080510ef61de436a878a80a309340a8404d9ae22b640e2804d104e1fdc60681bc809b01343bf87790f3210dc0878d8e809b014402d8a29037e08ec3f7402d808a00340998477088612740b883bd079612242f28127005a0b8c02688270f160184126808b0dc21a1c19280cf05da02b40b3846308d20d645218add0539022e37b8b9d025e3034096404d809a1e043bd8b5905e62d92026c08b10361ff402d82f30c2a0132045c24d0ac61f4c17989be805b0ef41e58d7115b22f3c3e681c5015a00b4413878b00c2303437e402d805a1e046c986dd1ac900b6016881b10521d8c02d823a805b364c2f7400d88ee0114221849d02e20b940a183bd07a20f2c2448133005a20646018817101a202c3be860b00b62ad404587db0fd20f843a7800d024e174c492402d877a00b40a9878b0fee29b40e6415387a2070c3c48831064e1fd2016c77705ca2f3c056847708860ef41e58489049a0724126802d104a20c422a80ce82a3054441389350fed05460288a29065619343f6413387a21f7a034c79714a90146405881b064e1faa022c3bd0fc201441e583d1008a0ce45f98a5f08321f6c0a88cd5021e01a43c0882d1066016c27f85d503b101a6099878500d21e2a099c10f0b6610e402d87df09fe04cc334840f0bf1054619c8a5f0fb62fcc20c8821103601a466a882680d3158c034404587a201440a880450eee1f645c787470f6224bc292875117da1b7c3d1404580a20f440a8847707960944022878503661e02022c153033a011427f89fd12f21eda0a9c43902da297c24e87db083611cc34b8153105a08bc41941538b5e11cc02d8153174a27f43af8b7c82a71944425415187961f5a028c3bd07a201441e58151101a202c3be881510260644497805b13fa1bec40c86450dde344c3f4415182a605c452f83d100a211dc1e581510f0a1dc43c3877f0f021e6408d84ff03aa278c2ea851b0f1505460b881931046211c41787b300b609340a885fd0e26213a0c9cbf30832064c5a282ed03320cb4022882c833320843d4881b090235520c9c19f049a064c34f823482a7066421d83d108ee0f2c0a987850f0e1dfc3c084ff069e0d0437081ce82a706641e887e10796054c21d8477163a1f7a0a9c43b08ee2084411881b1aaa1b74370869d0fd6126c41381a702a6) (ReplayFast.packedGroup 6 0x9ac1328a5880bb11d41f0800d09122e3c08086590cb6076411980fd08d614cc1c38bb70712060c65e4047900e20142d884390bb20474023880904ca304a023c80508ea040432c82f103b100e601c804700ba1f1414f87f080bb00e402e825d00ca10cc04282a5023e0a7c3f987e718161fd4170855508fa058c31f81390fee16b42e280ce810b10cc01c805d008e01943dd87bd05421b7c3e387cb18161f2417085550c7e16b43a68c9480731f7402e825d00ca10cc01c82a5023e02fc170855508fa18fc6a781390b8a02142d686d5109e1d3422340858c1216b44028085101102fe01c82a500ca02fa01cc05d008e01943b987bd00720b842aa863f0b5a04745c987c10246367c36a87ca82470a0c3cf823b18de14643e3403980ca1ef414187c90072048c3e582fd0801048e18786d30559033e30480858a921ab42868cb280bb01cc14f87d100e60a9402e8065010a200442080cf1b3e044636a8844819f26743d7408580e60a94028805d023e11f414f8065010a033c08886d5140a213c6cf87b28223267423e86d516e6048c6cf8111104d048e5b987a90223124c21e816a819f1e1c067899d0f16367c3b84085900a200c24c89070e3606cc3fd4073808e1ee202ec065008e0174152829f00e6021409187f4810b0194023805d054a0a7c0398051023e0474042884d10821e1c23883ed1a5a3224411408580ca011c08e805d054a0a7c0398051023e176424380850222210c42285b117aa27cc0808cd90e9611b436481d9020e2a7a088c11d090e09ac69f8851061e169c0ac89d8810b09544ce822e80e7091c400405d8f7a1f243e28611181610cc24987c71a5a2c5438d82a10b5a1f6c5ce87bb069221ac6194051886610e44204047808e0b84032819b00ba0a8404281110fb6044c0398b53066a0cf40b6817300a20ad4087814d131d01463fb82850f6e014417d898e82e720243bd88030f4a092c08781ef131d01ce0398085808e017417081a300ca09742aa863f0c02180c2ff8a6f0b3e14dc2bd89fb00122732039c04700ba0464150819b00ca01cc199833d0109046617081d4822317042ae863e810b013c1f38113021e25fa039c04703360174150823d00ca01cc17081a3010a05cc247811107ce044c08780cf02321a2c3678243137221c2121c24b132108f617088450f161fdc60b846f03ab15745d487da829b0adc6148288810b011c170805d067e01940cd82a10642331c042805d0542011c17081a302231f6c1f0843f08fa170463883fd0b7a190431f875d12061ac401b8aa70c3604845cc834d047902161f381130109033e36a877880e720043bd87e708662a6c47d405d80ba08fc02382e1052901760cd81a300ca0ab4039824300ba213c10a88050f0e1ecc30a811b18d2016434d86a1173a1dbc09a8bb1080a208c32783d707862efa02ec1a3055a011c039824303360b8403280cf0aaa0f5c31f85ad022205340ea85d5087217dc3a48b71078a34a43d5805d0f5107563db8827023609346ac414d8f161dc43bf84390a0a330a088c8090f4a30243fd40cf83460ab41218287019e044402c84391a620a243d889170a0201bc5c483c30f5504460d182850f6e01640a6891710660f0c03740cf8f0a1e2c3b88439049d01ce0d182ad008e0b8403280730616033c3c38127091e068c6538111108d033e02382e103460ab4039830b024e123c03280cf0223155431f872114de07540b340cf808e066c03981a3055a049c17080cf0f0620fc4228059087214041258a5111aa245c5c48c0f0a460dfc1ab882a819f011c170830b067e066c3bb81110baa033a088c1a310960a1402c8501122e044452840cf8fbe10c42808ac880e71f840cd817303460ab402382e1019e0cfc14980730aaa18fc10bc1a313aa26f44a181ab013a23fa039c173034601cc2ea82751a4e0a243d8805911fa1404037837d042d09d6698877080e7068c3c5884b050a01ca067c1a3055a066c02382e100ca202440288010ef601645a187db08fa09d4185812704fe155409c863f0e42033c537427f900a068c13f880284eb2004402880902e61e941438aaf05da27c2128c99d0f6d066e0238bc3018223cc199819b0262044c3ed8275010b021412842758aaa15ac6c84251821e25ea121c00d0501066e36f8274808f011c03282430542066c19e8b690fb61f8c0d1825105910b3e3db86990fed0b2e3db86d50f45066e16580470486110c150800d0912068c032819b059e0cd4027891a859f00344aa42c985921dea165c04704860a840328b8f0da60bb419a8b690fb61f4c3f182c915661b343d142c98d9a1de2121c04704860cf43f08a5f0fb600342e48a98856f1de41258870856b0bfc17e87a28487090c02342898ee2092c3d84287900a1dec40488030f4a175427542858f16092c4254243801a09d436f824305030c2c307404f84ca1f42023c04f008d09fe1258501122e351c10b425390a21b543fa4247900a201c62387e6808f019402387dd054202fe3e987e318161f82039c50100b2085c6a388fc808f1f74032825304ea01cc19a831b13da0c3c2b680bf008e25c2039c27500ca068c3698247091e1f441328a211196066c48f844500e509d60d182ac84cb1f4c17e87e484a7094c042856884ab1ebc42187f110020ad44204253810a0a52126cb2f1a31)) (q (ReplayFast.packedGroup 6 0x54403e81c90d6102263ee83d502ba05a440c80890896114430486150ff20a141e0893101da096412d800b028225041e782fe8283050c31b82d705aa0c4458b40ed8fbe0f0440c847f0c7a0f3c2d6880b05fe17cc56c881481470b2c3998bd2811305740b483d5011224c40a080a3014e0ea407682d282831f7c1e0821103da2054638804d022624ac4c68201079e07e417e858681130f540b4815d01120b7c14283c10152070c23f81ed102a17041e7814115d20e02044c3c10152070c30c861b00fa137435881c903da054c40a86330c6202245cc860683db10c440c8211101a310c3b5876d0e022e045ba8449079e0e9c405415d87aa05741e082130fbe15e45e5415d88fe098c17881ed142a108446f8263057630f4070815c82d30f541e0857902d21f7c3cb89e685ff1f6c408880d101608445f38a9c85fb1cf42b98b7105fa2044422882b103e2d641a78d931a1a20040568bcf0fe10bf63a18b810e7a15cc54e883d105220742b1849508920e9a0a0c7df0fb61fe44088819101a11bc20140ed83aa050c06b80ec80d72e6403540918146050404842fb8fca0edc3e842f9908621145cb87f085eb2564495827b12d107d64c88a4104f6295a088c1f502210bc60fa83e285df1c1c3e6408583ea021204bc1f5012d05560aa87cc816302c43e642eb83ea2e82174c1f518990b9e55887cc85c72aa43e642e183ea2bb216fca430f990b6e20887cc85a707d44c242cf83ea24f2165c1f50ffd07b60fa81ec859307d431640ab83ea02aa0f8c1f503e10ade0fa8b0a856b28943e642ad83ea35d214ac1f517450a260fa83ee850f07d458842859ae21f32140c1f5189109fe0fa8c1884eb07d45bf426b83ea3152132c1f51afd098e0fa8c9a84bf07d41a5425d83ea1c0a12dc1f51a6909660fa8d4484af07d4525425583ea28ca129c1f5187109460fa8ad2849f07d45fe424d83ea1c22123c1f515ad090e2a687cc847b152c3e6423b83ea2a5a116c22d0f99088e11187cc830306043e6418d83ea0632113c2270f99087e10f87cc846308c43e6422b84561f3211cc2df0f99089611287cc8437086c3e6421384261f32106c20d0f9906160fa8184846f07d413141eb83ea07aa11ac25f0f9908be12c87cc8433155c3e64215846e1f32107c55b0f9907fe2ac87cc83df07d417441d983ea0baa0eac1f505c5072612b87cc814302843e640a5814a1f320e1c55d0f9902a605487cc8367200413587f082232b6c5fe87cf036500e619b833905ba070c01c81110f99070e01c87cd17fa1f3c4468620824b029c092413d96f20ca43e186e5170210bc21387c0826b04f409a41c184e6320a0b8cc59195607fc0b841b986620b62077c0ef074506ce03e8d2083370f841c5419389a6333a0c4c8cf11aa07e44504183942607f44b44173867600e40b587cc82df11ec684885f07fd05761b48dc302ba2a920b6c8f1040e245a0b5c9cb136e07f449d4163936e276413c89e882b33714540402d805a25a20a9c94502a308e43e6414f90aa21dc17c8872829b10cc54787230dce0ca438d87110e322d7c2388c7b0b622f146238302823b047464f4139829e35da09ac2ff041e30da091c2191939046e46888c68233231c68088a2822326dc0be87b8819f11ec1ff40c187c211ec0538afe817f08045154085967224fa039c0390f9901c6305815080cb118422e805d89da2fea027c04f0f39014633681f2809f1e341808792808f043c4d7403980720f5402382e10005011e01c8047023e347c14f82a504b601940278339066a05a411a847b07c2123408086590cb617ac2f381d9037208cc07e81831695013e01c8047079e019412d83c1023e347c152829f00ba01440388253009e1f8460987e480e3047c68f82a5053e01740808cd10662196432d85d10ac201c44268849104a1fd450d883080e301c468f805113e61f82038cd1f0765017640088050fce1fec40188070bb211c40e440478072011c0b7800d04b63342023c7b90fba00e41ea805d00e60a8402387e50fbe1f8432380ad0862175428085fb0e92364c0a9404780ca00e402383d500ba01cc150808505c202fc03887b11a62211a038c06500720f54042805101821ecc10a813d02362fac5cf8071026a041c3ed8427031103062ea85010bf62fd43a48b711a2a0f043d540bf90961edc42786d70fb611f44838827087a02fc3a98c8d0b5a20ec3938aac817f1a4c5dc8d7c810b2024401880500a2175428085fb0e922dc41e087fd083a30fa039c7d100ba00e402382e104b601944ad82650fa61f941a287a080bb1f7402380c105da2f0c6cf80650fa60ab408c87a1021e2e32023c0470072096c032805d00e60a840e182530c22123c58a87db07c210fc3f286d50f76013c6a089c5144101ce02e82a1008e01cc129808502221fc2042c2cb08e22d5c167407380ba2714369405d808e00e415686df0fc21f743f18471178e14543b085d51702064a023c0650fa500e601c806500e60a9408f829f038210ec02387f30fce01740608db70fee318c3d18cdd17a1017614f82a50fe610e4032811f03821fd402e87f7009e304a023c03900e6047c21d81c1054a019402380c11b6e021405f87b3042a0d1442740bf8daa0942042c4750876201440486e90f49011e01c8073023e070414f82a5001a019442d804700ba) (q (ReplayFast.packedGroup 6 0x4ac212836f02a22bca009c005022608cc1398ad501fe0fd41738012829f003403187af157a1eb20a2ccf1116d04ce00682f8821b00340bc410982aa038603987d481b3044c05b407d838e264a030c07305c9001610c800480af016c016c00d00e605d2012c14f19de06440318858800b0014030802d043608b4113807301720b9453887df024a015c116802d016a03141138125043608c4012860100fa038406c89a30b06269a070c5f5141903660108277145a2564531807719e6102a05cc6370169001603980050572070c1724005801a01cc099817900c200141478add1b750016006807302f20314030802d043608b41188227009602e406c87df0faa09240028987125626a4263801d00ee33cc0bf4005801a01cc3ee843302f20314118810f021a04240a2896900ee025433d80e101e600144bb803d124d051600680730fba08b4118853d04fa251c03b80950cf619dc3a286b703c60794158862f094212945ff81690b6d03664fb80d9131904ce030802d045a026405b40d984fa28fa04cc28f0b4a2b7403f816080c300b4116800d00e605d445e805b130626dc13e89e90c6e064c2d28add05ca0b0c0cd816e809727fc4c8827d14ad00b60398157009601842f281270546044c2478133045a089c039809900ae00b417280d916d500b621f83e10c6e18ec41d802c81b30a8c06c8bce8133144c151800d01322dac5e7817901b303640a287b880c3012c039806102ad02661728bf90c6e2924145809880c3052c00680730fba1f543f08169056208e43f18bcd00c105a63ea82e50fa618d45e08b350fc9055e3ea815580c61e820a9c79f00c61efa09fc153189502664ff8a5704f22902016c23d03fe2e6401686068097070c0898073055610fc0258113120a11ec41d404b80e60b9415381a302260f9c155821b045a08c4113800d027e02640ba81791b6a1f7c0aa83f700fa012c1e085710f2e28420aac07305ca36d411683c10fbe15e40aa4099845a02640b141558f2e284453382791529026603982ab043608b411882270c02026209fc11300e60aac21f83e1054e08cc139800d00520774009813f01f605540bc8937117a0824171415581e608b40b1811307ee01cc15381a307ce08b40ab4153918a09e44744099939623fc49d89b713aa278c0668186805b13b40aa40258722070c10d822d0462089c006807302a617240b48159151228fc50989690e5e01dc01284850d461aa41ad86b70cfa338c04c8a95018a3284016415991020fac43f415383860e541c8822d044e0f9c0ac841511ae231c0a98b83036206940d18c8711222cc4466415980e605640b4c1a3055d05660398159055d05760ba805a82b30f841f38387072a0e44121820f038601cc172815908d61d9c15e82c318fe2e0c15584190836065c14e4159838601cc1728391045a050c09b8157936e15c44f0404b91de293451b8a87009625820a9c8c70ae223920a8c48b1649053646d88c704f223aa0a0c3950eb1040e160810304dd04e62d28452826f00340ba41258bae2642082c293054d03b62f6829c816b056450180b514d102e65418a0b04fa267a05bc9ab136d02d613e8994816322b445282771165028e45788a704ee22d204ec2bf03e1018e59e8062811322bc45882031125018e096808900c60c4c3e9406380c61f42048c2391085022609c87e480c732dc0964061801a1f8c3ee814d0fc1015602a806900c6135c2978bb718b60182031c05500d20f54031808903b209d4369847f078218f432c84b109b609542e5408980aa01a4044826b1b5d0226031806901462fbc5ff8a7280c70154034831500c30754001405580aa087c001405580d20154030831505ca000a030c06902022cd45e482aa80ab01a402a8c1d00c101561ea83c109620a14034809d0202060432a831705be09c403180b7016a004c1e783e5020a0ee402a83f10225018e034810105be16b4058821307aa0bb405480890122018c0ab847f091e0f3c57d881310162af43ed8dbd120e205204ec069013a0c5c153409d813a0f541e081c300d2185c23f80a9091e1ac41d1845f08ce2fa42f58658813b1f543f183d50f721f7c04484710ac2092411083cf0fad018e09d80f700c60272056c1bd0591028e66480a301a6037c0a940a3824a038c0a9406987aa1f7c03483c10f2d01a63f281690faa01a430583d507a605a405680a3024e1f7423887d108661a32056c3d30fba182c0a18bf90c961db45c08d06814702243ef80a30e2e341a051c60b16e2192c1768167015a02e46c987d881130f4c3ee406980d21f8a03ec3c10af101a61e983d50fbe057423f86290112070c1e0807d043e01a435880a280d302240ae807d043e0f0405481c307aa1f7c07681370af201a209bc0c5026e259400080770cee1adc6718a0e826f03142c0852b0af2259c000807710c503b65158a3b0b0a074c51c40a38152123c1d1845f08ce03b40518a2b147616142c08a39026e28f2051c0c5000219dc35b8077014633d454240ed88ce117c4ab89650b0a16044b1813712cd028e0628001003e19fc33380a314a6012c50740a389822c22044c08907aa1f7c0ae8169048a000c0ea861d01460f040768a2b12ae23541008a15070e294a076c9310fbe031461682810af21e5c4b38a3d150e2a34563807718a501f60e180a905b6) (ReplayFast.packedGroup 6 0x7944f08c7103b215c201ac00d02ea0c342f881cb006a06ec0e880ca81b300340ba805f03b2001403088bd02a610fc1f080d9054e264c00e821681b300340ba8163054e09b400e812e80bf10fc2e0847d18e220ec358816280b31f6c43d85b5102e044c4cd80d9130e066c0e986b113762bd4002821f0f7e2684134892b134a264402f80590e59036645488ab02f602d406c82a30a22145c0818bfb02822f4a06cc7bf054e0a3400e8da4806b00d452240d38396025a02ec1cb046d00de3158060803b034c19b80d9006e2dac00e81d90c3a0cdc0ec815302fa26dc55c811d17a5007615880c5000a0894106821f136e27944e5893b003a070a01bc0d9066e07540308005043e00dc02e83fd016e260c2d6814f078d00de19b81d5043e034c11a806101b2179424781270a2600dc5fc805b0516277a06cc33701a6179400680df01e205d424781270a262f3c0ea8061000a08d410f86290faa2f9409c80d90252041401b813d016a2cb40bf403782260f8421f8c710b82181c01b81c48253061453040d9824e0a2c0b781670b7206f2069c0d9028e0754002806103c606a409380d3051602640de816081a703640a381e300c20754002821f00b601762f2811304660f8421f8c710b8211f401b86071076034c31e815b025201720d4c0d9028e075410f806103c606a4089843f0b8211f40e740d983c60ac40ef8b6b066e07640028225041a087c06c89e5139624ec0d481e702261aec1f38adf0e4a27840f2c3f707e6073e41d816283530cdc0f181cf00b626dc0a98b2d051a278c0d489bc81b310fc30180d883c7003419d817883bf00e4342417f82fe24340ef82770352268a0efc90d04ee26240da88f4839f00340bb80b6839b007c0e1c0771a6e079a0dfc9e10e8227920dec45b17c506e60ec80248367044c1a481c08267076410940d3836622ba052c13301430bec3ea405381a602840528052830b06fc0894139801a2004422861505e62f040228b37020e04e2031c0630f4a1edc5e087b281b7061406d410f821e0f1a0d9c8bb04f222d20d8c2c103a906be0eb8236821f018c08787ac835b06a443641a5861e01520a3c03900c1023e07580168103051c040846b011e05c20c6c3e1139d03fe07f82b91a3a19620c2cae3000104d640c88150ff204d43d340ed862e03b2090c121056504be0978d4282df2f3c0e740ed824e03b2097c2bf161e022a095c23301cd045601a8a45025e0452011c23f0eb60594095895d000e24c40d681a512c2063426889631b9606ec01188f082cb08fc10381f914f228ec0038a9302ca00d46c0816e82cb081c4988a85031a06142688a8b1b9606ec49181651445069601a81a4835b061415681a59b020bd2059c639183a18cc11c853b0165068633587de8337074c14a4197867207620c9c46b02ae09f4454419195be1c920c3c8e711ae081446340cb93aa27944f189bd019623fa04fc2b705e20aec15f809e8307060c51f406183de01820c0c963128e06a44a4404788de011a0bfca0d13de06bc484416f94ca09ec4d2416d945a263413d8a3e82d3284451e81fd12cd04761278222819700fc08e403d9332032c01e86830d790596066843482af2314463846a82ab0afc0b1415189a631fc1d0414385c2002463a4139908220d41fe8842823b06b45d640198bc6006205ec42d0239022e3298214809f1e5c3ef4007817a076402782cb04ba0024015827f000e06ec0e986330c7204e40458a530596013c12e8009005609fc00381bb03a618cc31c81390116255c1008a2b05960974004802b04fe001c02781bb03a618cc31c81390116235c46a826308d5022e0458aa3028605b449141439262022c15d814312ca03345118a8b086a2a120a1c14302a202b2011c02312910546103889d1132008c44a4143840e225c44d8023113d04e612e800903d6013c165808b12ae02fc02789310596255c513827f03a606ec12e802b122a285c527836509762d1c38a408b8256081c045412b92a207ec4b240bd86720b2c02780b19276279410389d4809f09fc027863708f6172415281d8809f18dc003824d03b2097414481ef0b46136c498813900120b840dc400784ba00ac0048007059609fc22d8469016218dc16882890b420bac6a483d5077e04ac0ec8331053e047c04280bd083623b40b2804f12bd04ae006885d03dd02c6095825d001202c416583390c4104ae165812b001a07540ba82c50c4104ae0a181d481630b140f5409f858a02b2038c261007100b61638264804b055403987a7004a204c00688110c0200b42d6800513c6279455e85850afe1f6c4ea89e70b7617042e181c9169e015c2b7887912e1015e0068811103201c440b404d801a018c3d787b700e21ed2012c2a3001a01cc0168057047216e42e0856b004a0c74138811312fe275c02680630f4a06cc3d685bf0f6d015e02b802d0c0208ac109857d00e60b94158800513c6279449d89cb097201dc0e64057845e180401680050546180c2ff859f00ae003c008800b013e08bc002859f1836077c058857b01870afc02d40b1856a0f3204fc3e500160044007807301fe044c1d680fb0b760ebc2e085c302a20b94061831f013e13cc63e409f957e0bbc16c4057845e1804002859f0bfe180c151802d162e027c0ef84f503420a8c58b8056813f203c05180b1013e)))) (q (q (ReplayFast.packedGroup 6 0x7a2000c0090126000400f804300e6001410a81d7006604346e088bd003500ce02680090126010c0028001042a075c02080730066007c00681771396278c4f289b700b6169403f803505520a340d689bc809b00240498043000a000410a81d7003e23e4020800d008601cc00f81790132000402d404987ee044a020c0090126010c0028001042a01cc019801f03ae010415740438002024c004819d02e6010a023c0090305010e04980010012067400f81ae8067007c0008093001200cc0ce888f02e100ce0048093000a000410a81db00e6007c2ce8266803f007c0008093001200cc0ce81fd01e226da019c0010012001415a402b800a085200fc01f0002024c0048a3b000a0674078816a803f000404980090a7a03d40454001812630b40158af5007600140e8818b0d6212dc000803301e6007a019c1d1005634cc0498c2d007601cc57a8033008301d4021401f93aa27944f189e10a56161400f8040800300ac0e886b11a66024c616803b000a2bd40048a39147628ac51f8a370b0a0004004802b03a230b451580c5019234ec4b940018002036c33d85b5032100ee12d802280670744157403183a2045a013c0091266221c4e340238012008c52980bf12ad00760b682f503f207d2008c63712a60542004c009006601cc01380310c2e144c0088c77055500460048033047214ec01380310a26004430b848f042615ec04682331296007405a80b3088100c60048073006608e40068bf900622bec3ee403180120382013c009006608e4039800d02ea00c4119811301fa0f8423e8027063a05140284027806611f40048239004d00c600480730062004401d828b006900ee0188011001201cc019823903c20a2c1488bb300c604d2008c009006608e410980731b1200441554031801201cc0068175006100ce004821300e6003403082bf00660574030800900e60aec01a82ab001a2f82019c00900e6018402382bb006a172400683f7006600ec0bc8d53055500ee004807300c2011c15d80350b920fdc26a8033801201cc0308047057600d42e483e7042600340ba89b713c22d0415740318426016a013c48d00a215ec013402d91d6055c13e88aa8013002401881d5050e011a004c02d0092002419b8046801300c402482c7058a0aec016826300662ae412e84db00120944073803b096600642e385cb0c72104c042403384c600c402482c7058a0aec15f802d009a18e401a841300b201e425584af0966125c0c6836d00660ddc07780eb07ee028a02cc049057600c402680350c72098c16382c5057e04644a5849701ce0d846a5801d0101013601881d880930754018c337005b012401882870092001c016819e809300c4024402d806200b4024c04703a900b6016803103aa0aec01a8497024500b601680310092066415f8197000e016a024c3e1000e18dc31c8187013d00b61f08007010600b401881d915aa0fd431b81d505760b140c380ac806300c410e8049022600c4024825906720224018847b07c2016429882c88093012414f811f009a00c40038b5d18e90166163863500c101260a382bf0062093c024404d813a012619c805a8063017c02680310092016202fc03100b20124003803100b2020c016833900be0ba4089827304c622e4060405f8062030c02cc2a5028d013619c8007125900c60268147023e0ce415b806108fa24b4123893100620e8c0418256809b0134003819f009a0b7469e812280af0774036404d86720554024804700e6066c19b804d00b2094c02b405985ba01cc2cf81a102b22d7412f4057808e0ce419b807300b20b3c02b4059809a011c0398931019e047a026c047009a01ca02bc07301aa02c2024c047009201cc15280968093011c15f82a100e60b1c1628337016a053409f819f0226069c35a4047857600d402382130092013611d812a8093011c109814300920afc0b280d303e9012602382c7057e01245e9873305e901260998047857e00341558be1008b00340ba8162806b1b4c00c401180e600643698101057631dc0308537026207cc089801104de02d2012c959128e09dc495401b805201cc033806f003601241aa85e10031007646c88c504ee22a200cc7d5003a009400c81d900c2001401a806901520f541e08045179e028409640458fbe0314027857914222a444b3800101c6037433d8a55124a1a9c1248ca2806b00343ea8025003a0064030817916d6029200cc74f08f610fc1f0848f15b20ff42e081d502420b7c30d8bfb00ca01ac27b84f3003100760068bd9006a00741518045107a20d41db87ee808b00342168045108a1fc417b8a2e808b10b454e871b173a33143e8401d806a044c5ec87db054e00744c8800d008e21143e28045156a09040488800808f0a9c00e8991001a260c0bc80250f72011c54e87230dce22a42478d5b035606dc3ef898b13460f641e48605053100d65ec8113001a1f6c4088a9d157a1c6c2d68b9d017a1fa401a87bf003a26440238059036e268a01ac00d10222a7438d8b9d017a0a8c3f44025801a05d40128113021e260a012c02502a600340ba805f03b201841588035136e03644c1827d009a015a01ac00513ca1ac439c8213043e278449d89cb13aa06fc12581cc804b032c01a83fd03b200945c340cb801a05d406583fd037202da065c00d02ea26dc0d1843f07ce) (ReplayFast.packedGroup 5 0x47c55683ff075a104a008c3390012009a007c00f00220cdc3998020802300240cb8016801f0024008800f004500460048337033a00ec0038011049d00360068339021a0032008cb5d023d00360068001001224ec4e588ff00220ac43bb80c7019a25c44ea801302d626dc00289e503ce1aec3538b0109b235cc59089e28027003449d800111fe1ddc06689d5043e0034009800900ba1732009c00900e60cdc2e640118012272c006893b002201cc0fc820a80230184006893b000223fc0ea801101f225c2008c629000223fc006893b0022087c4ea80cd0eed004600289e5000223fc00489cb001a24ec00f89b70022279c69287350d4e2c040d18cbb1ae5004616689bd1642278c0da857f0a7d0036006801106720032008c0730012005c399833700250036004800d02f20094008822b004f1ccc00b4011800223fc45e8009136e02dc02d85a515ba01fc01a82ab055e0a0c14681a3137a00fc0c786af0d4a009c0088016804f000447f800519462792012c00d02f200041198113161e0ba41f382250456357c4db81630ae20fdc4f0400f8676005a000c0011ace003c039833700430ce4009401b801224cc0138938802700244e58025136d003e00080e9002600046b3800f0012043400d85a500fe272c4c189b7004200d415782ab0346075c0e381dd050627544de89e303ee00a2012c1f713a9006e000810d1ace003c02d40138026043400780011ace02da009c0011ace003c07280b68003003c000801b0026009401889d3095a0bd403f8035055d0096000800f125600244a3827d12d2007c0128b1302e10096000800f004a24ac4a3827d12d20084009801b003e251c1538b2d05060a344b18949030200a62708ce51849007e004802a8027002400f400f8012003c009801b055e007e03983371b960672009c00f161e004c15782ab03a200cc014801f008900a658680fb022600a409d873b01a2057c14b8351126d00ce072810c803f01240078013055e071c0e881a31b82002405d8137139627544db89bd12e227840fb80af1999004e00480730672372c4e58d2b0415003e009800f054a06ca007c013129e00a400f800f161a09cc089801901f610fc2f08607084a0dc402b400f8002004c00d82a70bca026c51a894715ea042c0078114803700240eb81d10055004e4e98013054a006a015c19d0055006e0898019006a00dc18a80ca8027274c004801300e60cdc0ce8b0d03820f3c05540138c0617fc4e9894f00520024153801f00fa006c0f480f1026e03940ce801301da006200dc94f0c0600042ff89d30052006c49d80d1161a044c09d80d8803f123400c401b917a)) (q (ReplayFast.packedGroup 4 0x4083800b000e01cc00682ab055e0a0c0e48013024a012c1458add00a60262002c00d000e08fc00d40018016052c003800500e600340008009001e00d400c85e11b6a0404289865700c208a408989a5131a23dc15381c9132200444b581a501ae007a007c015047e001c006800f003702a400f400f8016003c00bc51300d2003200ac00f0506001c039800d055e02a4009c001001a001c0e48917001228ac00280c50116255c0dd81d300ee005450c8a51012a355c0ca401180f600f2007c00700e60aaa005c109000f002c0ec81d50c3a11fc003800f0e660e3c31b8011017206c401683a1032623a2008c007001e002c0ec86370e66003405381d50c3a00bc58783ad029a0e82007c00d000e002c0ec81d50c3a00245e982cb011e006a003c00d0016076400783c10012001c0b885530016076400481710c6e007c0ea861d001a004414d80ff008900460048579009e05a2007c0070016076400481710c6e011c08d847f03aa187405c82c1070e064a003c0070016076423f81cb0221001e00581d903aa18740048023031233fc0038259001e0b040a0400f80120072005c00d00020024007833900e20b740088023031233fc07b819d0c6a050412d8087001605246cf80688023003c006847f007201c4053801100360e3c31b839f0c6a) (q (ReplayFast.packedGroup 1 0x1cc0068005055600642f0810100aa195a002c001002e002a000c00b000e01cc00480190a2600d40028001020e003415381c9024a187c0254009800a) (ReplayFast.packedGroup 0 0xc00380010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19244 : (runProg 6 (evenMask 217) (s19244,get4 s19244 0) p19244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h30 h64 h76 h78 h87 h90 h92 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have good : Claims4 f s19244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5143 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R Z7435 u30 30),Z1105,Z1105⟩,(R u43 Z2211 43),(R u92 Z3093 92)⟩,⟨⟨(R u65 Z225 65),(R (R Z5575 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R Z7814 u64 64) u128 128),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3382⟩,⟨⟨(R u65 Z446 65),Z6779,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1591,Z2646,Z3684⟩,⟨⟨Z921,(R Z7186 u16 16),Z921,Z921⟩,Z1890,Z2844,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5161 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,(R (R Z7545 u64 64) u128 128),Z1133,Z1133⟩,(R u107 Z2234 107),(R u109 Z3145 109)⟩,⟨⟨Z276,(R (R Z6098 u64 64) u128 128),Z276,Z276⟩,(R u92 Z1446 92),(R u49 Z2491 49),Z3467⟩,⟨⟨(R u107 Z551 107),(R (R Z6868 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1624 u87 87),Z2678,Z3763⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7277 u64 64) u128 128),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u102 Z1989 102),(R u113 Z2921 113),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5184 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1212,(R (R Z7642 u64 64) u128 128),Z1212,Z1212⟩,(R u107 Z2273 107),(R Z3207 u128 128)⟩,⟨⟨(R Z351 u87 87),Z6304,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1498,(R u49 Z2528 49),Z3545⟩,⟨⟨(R u109 Z659 109),(R Z6937 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1731,(R Z2757 u38 38),Z3830⟩,⟨⟨(R u92 Z1020 92),(R Z7321 u16 16),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u104 (R u102 Z2079 102) 104),Z2984,(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z5300,Z164,Z164⟩,⟨Z1244,(R (R Z7711 u64 64) u128 128),Z1244,Z1244⟩,(R u109 Z2323 109),Z3319⟩,⟨⟨(R u104 Z388 104),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u104 Z388 104),(R u104 Z388 104)⟩,Z1560,(R u49 Z2579 49),Z3616⟩,⟨⟨Z773,(R (R Z7021 u64 64) u128 128),Z773,Z773⟩,Z1847,Z2787,Z3878⟩,⟨⟨Z1042,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1042,Z1042⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3031 107),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5147 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1114,Z1114⟩,(R u43 Z2221 43),Z3105⟩,⟨⟨(R u65 Z232 65),Z5750,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1383 u28 28),(R (R Z7832 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 (R u107 Z2409 107) 109),Z3395⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z6792 u64 64) u128 128),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,Z1602,Z2651,Z3715⟩,⟨⟨(R Z932 u81 81),Z7210,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u104 (R u102 Z1973 102) 104),(R (R Z2865 u40 40) u64 64),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5172 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,Z7574,Z1137,Z1137⟩,(R u43 Z2244 43),Z3158⟩,⟨⟨(R u102 Z289 102),(R (R Z6230 u64 64) u128 128),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u92 (R Z1461 u90 90) 92),(R u113 Z2506 113),Z3495⟩,⟨⟨(R u107 Z558 107),(R Z6885 u16 16),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R u49 Z2686 49),Z3794⟩,⟨⟨Z993,(R (R Z7292 u64 64) u128 128),Z993,Z993⟩,(R Z2018 u40 40),(R u113 Z2937 113),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5188 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1219,(R (R Z7666 u64 64) u128 128),Z1219,Z1219⟩,(R u45 Z2299 45),(R Z3234 u64 64)⟩,⟨⟨Z356,Z6356,Z356,Z356⟩,Z1503,(R u49 Z2532 49),Z3564⟩,⟨⟨(R Z665 u78 78),(R (R Z6958 u64 64) u128 128),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u102 Z1768 102),Z2762,Z3858⟩,⟨⟨Z1025,(R Z7330 u16 16),Z1025,Z1025⟩,(R u104 Z2085 104),(R Z2995 u90 90),(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5328 u23 23) u87 87),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1253,(R (R Z7732 u64 64) u128 128),Z1253,Z1253⟩,(R u109 Z2327 109),Z3335⟩,⟨⟨(R u104 Z392 104),(R (R Z6710 u64 64) u128 128),(R u104 Z392 104),(R u104 Z392 104)⟩,(R (R Z1570 u78 78) u90 90),(R u113 Z2602 113),Z3620⟩,⟨⟨Z811,(R (R Z7036 u64 64) u128 128),Z811,Z811⟩,(R Z1859 u40 40),Z2815,Z3883⟩,⟨⟨Z1077,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1077,Z1077⟩,Z2175,(R u107 Z3041 107),(R (R Z5128 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5152 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R Z7487 u64 64) u128 128),Z1125,Z1125⟩,(R u43 Z2225 43),(R u45 Z3115 45)⟩,⟨⟨Z244,(R (R Z6028 u64 64) u128 128),Z244,Z244⟩,⟨(R u92 Z1390 92),(R (R Z7850 u64 64) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,Z2435,Z3436⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z6805 u64 64) u128 128),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1610,Z2663,Z3724⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z7237 u64 64) u128 128),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,(R u104 (R u102 Z1981 102) 104),(R u104 Z2872 104),Z4795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5176 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1141,Z1141⟩,(R u43 Z2248 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z321 u23 23),(R Z6248 u16 16),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1466,(R u113 Z2512 113),Z3501⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z6919 u16 16),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R u92 Z1652 92),(R u113 Z2714 113),Z3810⟩,⟨⟨Z1001,(R (R Z7298 u16 16) u30 30),Z1001,Z1001⟩,(R u104 Z2028 104),(R u26 Z2959 26),(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5192 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1223 u23 23),(R (R Z7681 u64 64) u128 128),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u45 Z2309 45),Z3248⟩,⟨⟨Z380,(R (R Z6448 u64 64) u128 128),Z380,Z380⟩,Z1514,(R u113 Z2552 113),Z3574⟩,⟨⟨(R Z748 u16 16),(R (R Z6970 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z1815 107),Z2773,Z3862⟩,⟨⟨(R u92 Z1029 92),(R Z7338 u16 16),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u104 (R u102 Z2089 102) 104),Z2999,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5528 u23 23) u87 87),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z7774 u30 30),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,(R u45 Z2332 45),Z3352⟩,⟨⟨Z396,(R (R Z6730 u64 64) u128 128),Z396,Z396⟩,Z1575,(R u113 Z2612 113),Z3639⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,Z1873,Z2830,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R Z1093 u81 81),Z7411,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2197,Z3052,(R (R Z5133 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5156 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z7511 u64 64) u128 128),Z1129,Z1129⟩,(R u107 Z2229 107),(R u109 Z3137 109)⟩,⟨⟨(R Z270 u38 38),Z6074,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u92 Z1394 92),(R (R (R Z2460 u16 16) u40 40) u64 64),Z3462⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z6834,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,(R Z1619 u87 87),Z2671,Z3759⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z7263 u30 30),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u104 (R u102 Z1985 102) 104),Z2879,(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5180 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z7626 u64 64) u128 128),Z1145,Z1145⟩,(R u43 (R u12 Z2252 12) 43),Z3203⟩,⟨⟨Z335,(R Z6280 u16 16),Z335,Z335⟩,Z1493,(R u49 Z2523 49),Z3519⟩,⟨⟨Z618,(R Z6928 u16 16),Z618,Z618⟩,(R u92 Z1663 92),(R u113 Z2725 113),Z3817⟩,⟨⟨Z1016,(R Z7307 u16 16),Z1016,Z1016⟩,Z2041,Z2973,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5234 u23 23) u87 87),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1240,(R Z7697 u30 30),Z1240,Z1240⟩,(R u109 Z2316 109),(R Z3260 u128 128)⟩,⟨⟨Z384,(R (R Z6530 u64 64) u128 128),Z384,Z384⟩,Z1518,(R u113 Z2556 113),Z3609⟩,⟨⟨Z756,(R (R Z6991 u64 64) u128 128),Z756,Z756⟩,(R Z1833 u97 97),Z2778,Z3868⟩,⟨⟨(R u92 Z1033 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u104 Z2094 104),(R u43 Z3009 43),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z5544 u23 23) u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u26 Z1316 26),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 Z2358 109),Z3373⟩,⟨⟨Z406,(R Z6764 u16 16),Z406,Z406⟩,Z1582,(R u113 Z2617 113),Z3656⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z7175 u16 16),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,Z1879,(R Z2837 u87 87),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z1098,(R Z7425 u30 30),Z1098,Z1098⟩,Z2202,(R Z3076 u28 28),(R (R Z5138 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5144 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R (R Z7443 u64 64) u128 128),Z1107,Z1107⟩,(R u43 Z2212 43),(R u92 Z3094 92)⟩,⟨⟨(R u65 Z226 65),(R (R Z5583 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R Z7817 u64 64) u128 128),Z1360,Z1360⟩,(R u45 (R u43 Z2393 43) 45),Z3388⟩,⟨⟨(R u65 Z449 65),Z6781,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1598 u23 23),Z2647,Z3707⟩,⟨⟨Z922,(R (R (R Z7187 u16 16) u64 64) u128 128),Z922,Z922⟩,(R u109 (R u102 Z1924 102) 109),Z2847,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5162 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,(R (R Z7563 u64 64) u128 128),Z1134,Z1134⟩,(R u107 Z2240 107),(R u109 Z3147 109)⟩,⟨⟨(R u102 Z277 102),(R (R Z6100 u64 64) u128 128),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u92 Z1448 92),(R u49 Z2495 49),Z3488⟩,⟨⟨(R u107 Z554 107),(R (R Z6880 u64 64) u128 128),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1625,Z2679,Z3764⟩,⟨⟨Z989,(R (R Z7286 u64 64) u128 128),Z989,Z989⟩,(R u102 Z1994 102),(R u113 Z2924 113),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5185 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1215,(R Z7652 u30 30),Z1215,Z1215⟩,(R u107 Z2274 107),(R Z3208 u128 128)⟩,⟨⟨(R Z352 u87 87),Z6332,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1499,(R u49 Z2529 49),Z3546⟩,⟨⟨(R u109 Z660 109),Z6939,(R u109 Z660 109),(R u109 Z660 109)⟩,(R (R Z1754 u33 33) u38 38),(R Z2758 u38 38),Z3831⟩,⟨⟨Z1021,(R Z7325 u16 16),Z1021,Z1021⟩,(R u104 Z2080 104),Z2986,(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,Z5301,Z173,Z173⟩,⟨(R Z1248 u87 87),(R (R Z7726 u64 64) u128 128),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u109 Z2324 109),Z3321⟩,⟨⟨(R u104 Z389 104),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u104 Z389 104),(R u104 Z389 104)⟩,(R (R Z1566 u78 78) u90 90),(R u49 Z2588 49),Z3617⟩,⟨⟨Z774,(R (R Z7030 u64 64) u128 128),Z774,Z774⟩,Z1851,Z2795,Z3880⟩,⟨⟨(R (R Z1063 u17 17) u23 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3033 107),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5148 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R (R Z7467 u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2222 43),(R u45 Z3108 45)⟩,⟨⟨(R u65 Z233 65),Z5972,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1387 92),(R (R Z7845 u64 64) u128 128),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3432⟩,⟨⟨(R u26 Z469 26),Z6794,(R u26 Z469 26),(R u26 Z469 26)⟩,Z1604,Z2659,Z3716⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z7214 u64 64) u128 128),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R u102 Z1975 102),Z2867,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5173 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z7577 u64 64) u128 128),Z1138,Z1138⟩,(R u43 Z2245 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R Z6232 u64 64) u128 128),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u113 Z2507 113),Z3496⟩,⟨⟨(R Z559 u76 76),(R (R Z6916 u64 64) u128 128),(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2688 49),Z3795⟩,⟨⟨Z995,(R Z7293 u16 16),Z995,Z995⟩,(R Z2020 u40 40),Z2942,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5189 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1220,Z7669,Z1220,Z1220⟩,(R u45 Z2300 45),(R Z3235 u64 64)⟩,⟨⟨Z359,Z6384,Z359,Z359⟩,Z1506,(R u113 Z2549 113),Z3566⟩,⟨⟨Z724,Z6959,Z724,Z724⟩,(R u102 Z1774 102),Z2769,Z3859⟩,⟨⟨(R u92 Z1026 92),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u104 (R u102 Z2086 102) 104),(R Z2996 u90 90),(R (R Z5087 u14 14) u78 78)⟩⟩,⟨⟨⟨Z190,(R (R Z5331 u23 23) u87 87),Z190,Z190⟩,⟨(R u26 Z1255 26),(R Z7769 u30 30),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u109 Z2328 109),Z3337⟩,⟨⟨Z393,(R (R Z6712 u64 64) u128 128),Z393,Z393⟩,(R (R Z1571 u78 78) u90 90),(R u113 Z2603 113),Z3632⟩,⟨⟨Z812,(R (R Z7052 u64 64) u128 128),Z812,Z812⟩,(R Z1862 u40 40),Z2818,Z3884⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z7399,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z2178,(R u107 Z3042 107),(R (R Z5129 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5153 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1126,(R (R Z7488 u64 64) u128 128),Z1126,Z1126⟩,(R u107 Z2226 107),(R u45 Z3117 45)⟩,⟨⟨Z247,(R Z6040 u16 16),Z247,Z247⟩,⟨(R u92 Z1391 92),(R (R Z7851 u64 64) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R (R Z2456 u40 40) u64 64),Z3437⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z6824,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1611,Z2665,Z3733⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7239 u30 30),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u104 (R u102 Z1982 102) 104),Z2873,(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5177 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R (R Z7611 u64 64) u128 128),Z1142,Z1142⟩,(R u43 (R u12 Z2249 12) 43),Z3191⟩,⟨⟨(R Z323 u23 23),(R Z6250 u16 16),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1477,(R u113 Z2515 113),Z3505⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z6920 u16 16),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,(R u92 Z1656 92),(R u113 Z2718 113),Z3811⟩,⟨⟨Z1002,(R Z7300 u16 16),Z1002,Z1002⟩,(R u104 Z2029 104),(R u26 Z2962 26),(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5194 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1224 u23 23),(R (R Z7684 u64 64) u128 128),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u45 Z2310 45),Z3252⟩,⟨⟨Z381,Z6476,Z381,Z381⟩,Z1515,(R u113 Z2553 113),Z3578⟩,⟨⟨(R Z749 u16 16),(R Z6973 u30 30),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z1818 107),(R u102 Z2774 102),Z3863⟩,⟨⟨(R u92 Z1030 92),(R Z7339 u16 16),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u104 (R u102 Z2090 102) 104),(R u43 Z3002 43),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z194,(R (R Z5532 u23 23) u87 87),Z194,Z194⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R u45 Z2335 45),Z3357⟩,⟨⟨(R u104 Z397 104),(R Z6732 u16 16),(R u104 Z397 104),(R u104 Z397 104)⟩,Z1576,(R u113 Z2613 113),Z3641⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z7106 u64 64) u128 128),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R u104 Z1875 104),Z2834,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R Z7414 u30 30),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z2199,(R Z3073 u64 64),(R (R Z5135 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5158 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,Z7517,Z1130,Z1130⟩,(R u107 Z2230 107),(R u109 Z3139 109)⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z6076,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,(R u92 Z1395 92),(R u104 Z2479 104),Z3463⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z6848 u30 30),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,(R Z1620 u87 87),Z2675,Z3760⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u102 Z1986 102),(R u104 Z2882 104),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5181 u14 14) u78 78),Z88,Z88⟩,⟨Z1146,(R (R Z7629 u64 64) u128 128),Z1146,Z1146⟩,(R u107 Z2269 107),Z3204⟩,⟨⟨(R Z347 u87 87),(R Z6288 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1494,(R u49 Z2525 49),Z3521⟩,⟨⟨(R u45 Z631 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1665,(R u113 Z2726 113),Z3818⟩,⟨⟨(R u92 Z1017 92),(R Z7308 u16 16),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u104 (R u102 Z2076 102) 104),Z2975,(R (R Z5076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5253,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1241,(R Z7703 u30 30),Z1241,Z1241⟩,(R u109 Z2317 109),(R Z3261 u128 128)⟩,⟨⟨Z385,(R (R Z6532 u64 64) u128 128),Z385,Z385⟩,Z1547,(R u113 Z2557 113),Z3613⟩,⟨⟨Z758,(R Z7005 u30 30),Z758,Z758⟩,Z1837,(R u102 Z2779 102),Z3874⟩,⟨⟨Z1034,(R (R Z7363 u16 16) u30 30),Z1034,Z1034⟩,(R u104 Z2095 104),(R u43 Z3015 43),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5547 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1317 26),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 (R u102 Z2360 102) 109),Z3375⟩,⟨⟨(R u65 Z434 65),(R Z6766 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1584,Z2626,Z3660⟩,⟨⟨Z883,(R Z7176 u16 16),Z883,Z883⟩,(R u104 Z1880 104),(R Z2838 u87 87),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z1099,Z7429,Z1099,Z1099⟩,Z2203,(R (R Z3077 u28 28) u64 64),(R (R Z5139 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5145 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1108,(R Z7453 u30 30),Z1108,Z1108⟩,(R u43 Z2213 43),(R u92 Z3098 92)⟩,⟨⟨(R u65 Z227 65),(R (R Z5584 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,(R (R Z7829 u64 64) u128 128),Z1374,Z1374⟩,(R u45 (R u43 Z2394 43) 45),Z3392⟩,⟨⟨Z455,Z6786,Z455,Z455⟩,Z1599,Z2648,Z3708⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z7193 u30 30),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R u109 (R u102 Z1925 102) 109),Z2853,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5163 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,(R Z7569 u30 30),Z1135,Z1135⟩,(R u107 Z2241 107),(R u109 Z3150 109)⟩,⟨⟨Z285,(R Z6170 u16 16),Z285,Z285⟩,(R u92 Z1457 92),(R u49 Z2499 49),Z3489⟩,⟨⟨(R u107 Z556 107),(R (R Z6882 u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R (R Z1646 u16 16) u28 28) u30 30),Z2680,Z3765⟩,⟨⟨Z990,(R (R Z7289 u64 64) u128 128),Z990,Z990⟩,Z1996,(R u113 Z2928 113),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5186 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,(R Z7656 u30 30),Z1216,Z1216⟩,(R u107 Z2276 107),(R Z3210 u128 128)⟩,⟨⟨Z353,(R (R Z6346 u64 64) u128 128),Z353,Z353⟩,Z1500,(R u49 Z2530 49),Z3550⟩,⟨⟨(R u109 Z663 109),Z6942,(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1755 u33 33),(R Z2759 u38 38),Z3845⟩,⟨⟨Z1022,(R Z7327 u16 16),Z1022,Z1022⟩,(R u104 Z2083 104),Z2989,(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,Z5310,Z179,Z179⟩,⟨(R Z1250 u87 87),(R (R Z7729 u64 64) u128 128),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u109 Z2325 109),Z3322⟩,⟨⟨Z390,(R (R Z6652 u64 64) u128 128),Z390,Z390⟩,(R (R Z1568 u78 78) u90 90),(R u49 Z2590 49),Z3618⟩,⟨⟨Z775,(R (R Z7033 u64 64) u128 128),Z775,Z775⟩,Z1853,(R Z2809 u23 23),Z3881⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3035 107),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5150 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1123,(R (R Z7482 u64 64) u128 128),Z1123,Z1123⟩,(R u43 Z2223 43),(R u45 Z3111 45)⟩,⟨⟨(R u65 Z237 65),Z5984,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1388 92),(R (R Z7847 u64 64) u128 128),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3433⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z6795,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,Z1605,Z2661,Z3719⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z7226 u64 64) u128 128),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,(R u102 Z1976 102),(R u104 Z2869 104),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5174 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R (R Z7587 u64 64) u128 128),Z1139,Z1139⟩,(R u43 (R u12 Z2246 12) 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z300,(R Z6234 u16 16),Z300,Z300⟩,(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u113 Z2508 113),Z3498⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z6917 u16 16),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R u49 Z2694 49),Z3799⟩,⟨⟨Z996,(R Z7294 u16 16),Z996,Z996⟩,(R Z2021 u40 40),Z2946,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5190 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1221,(R (R Z7672 u64 64) u128 128),Z1221,Z1221⟩,(R u45 Z2301 45),(R Z3236 u64 64)⟩,⟨⟨Z365,(R (R Z6400 u64 64) u128 128),Z365,Z365⟩,Z1507,(R u113 Z2550 113),Z3569⟩,⟨⟨(R Z746 u16 16),(R Z6962 u30 30),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1781 u97 97),(R u102 Z2770 102),Z3860⟩,⟨⟨Z1027,(R (R Z7334 u16 16) u30 30),Z1027,Z1027⟩,(R u104 (R u102 Z2087 102) 104),(R Z2997 u90 90),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5386,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1293,(R Z7771 u30 30),Z1293,Z1293⟩,Z2329,Z3339⟩,⟨⟨(R u104 Z394 104),(R Z6715 u16 16),(R u104 Z394 104),(R u104 Z394 104)⟩,Z1572,(R u113 Z2604 113),Z3633⟩,⟨⟨Z813,(R Z7053 u16 16),Z813,Z813⟩,Z1866,Z2821,Z3885⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z7406,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2179,(R u107 Z3044 107),(R (R Z5131 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5154 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z7507,Z1127,Z1127⟩,(R u107 Z2227 107),(R u45 Z3121 45)⟩,⟨⟨(R Z268 u14 14),Z6046,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 Z1392 92),(R (R Z7852 u64 64) u128 128),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R (R Z2457 u16 16) u40 40),Z3439⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6825,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1614,Z2668,Z3756⟩,⟨⟨(R Z960 u17 17),(R (R Z7247 u64 64) u128 128),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u104 (R u102 Z1983 102) 104),(R u104 Z2876 104),(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5178 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,Z7614,Z1143,Z1143⟩,(R u43 Z2250 43),Z3193⟩,⟨⟨Z328,(R Z6252 u16 16),Z328,Z328⟩,(R Z1489 u30 30),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3506⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z6925 u16 16),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R u92 Z1657 92),(R u113 Z2719 113),Z3813⟩,⟨⟨Z1005,(R Z7303 u16 16),Z1005,Z1005⟩,(R u104 Z2032 104),(R u26 Z2965 26),(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5224 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z7686 u64 64) u128 128),Z1238,Z1238⟩,(R u45 Z2311 45),Z3255⟩,⟨⟨Z382,(R (R Z6490 u64 64) u128 128),Z382,Z382⟩,Z1516,(R u113 Z2554 113),Z3579⟩,⟨⟨Z752,Z6978,Z752,Z752⟩,(R u107 Z1819 107),Z2775,Z3864⟩,⟨⟨Z1031,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1031,Z1031⟩,(R u104 (R u102 Z2091 102) 104),(R u43 Z3005 43),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5538 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R u109 Z2356 109),Z3359⟩,⟨⟨(R u104 Z398 104),Z6750,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1578,(R u113 Z2614 113),Z3652⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,(R u104 Z1876 104),(R Z2835 u87 87),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨Z1095,Z7419,Z1095,Z1095⟩,Z2200,(R (R Z3074 u28 28) u64 64),(R (R Z5136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5159 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R Z7531 u30 30),Z1131,Z1131⟩,(R u107 Z2232 107),(R u109 Z3141 109)⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z6082,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1412,(R Z2484 u128 128),Z3464⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,(R Z1622 u87 87),Z2676,Z3761⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7270,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u102 Z1987 102),(R u104 Z2885 104),(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5182 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,(R (R Z7631 u64 64) u128 128),Z1147,Z1147⟩,(R u107 Z2270 107),(R Z3205 u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1496,(R u49 Z2526 49),Z3524⟩,⟨⟨(R u45 Z634 45),Z6933,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u92 Z1668 92),Z2734,Z3826⟩,⟨⟨Z1018,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1018,Z1018⟩,(R u104 (R u102 Z2077 102) 104),Z2978,(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z5255,Z160,Z160⟩,⟨Z1242,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1242,Z1242⟩,(R u109 Z2320 109),(R Z3262 u128 128)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u104 Z386 104),(R u104 Z386 104)⟩,Z1549,(R u113 Z2558 113),Z3614⟩,⟨⟨Z761,(R (R (R Z7008 u30 30) u64 64) u128 128),Z761,Z761⟩,Z1840,(R u102 Z2780 102),Z3875⟩,⟨⟨(R u92 Z1035 92),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u104 Z2100 104),(R u43 Z3018 43),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5550 u23 23) u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1327 26),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 Z2361 109),Z3378⟩,⟨⟨(R u65 Z437 65),(R Z6767 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1585,Z2628,Z3680⟩,⟨⟨(R u26 Z894 26),(R Z7177 u16 16),(R u26 Z894 26),(R u26 Z894 26)⟩,(R u104 Z1882 104),Z2840,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1101,Z7430,Z1101,Z1101⟩,Z2204,(R (R Z3078 u28 28) u64 64),(R (R Z5141 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5146 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z7459 u30 30),Z1111,Z1111⟩,(R u43 Z2214 43),(R Z3099 u128 128)⟩,⟨⟨(R u65 Z231 65),Z5740,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1377,(R (R Z7831 u64 64) u128 128),Z1377,Z1377⟩,(R u45 (R u43 Z2395 43) 45),Z3394⟩,⟨⟨Z459,Z6788,Z459,Z459⟩,Z1601,Z2650,Z3713⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7201 u64 64) u128 128),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,(R u104 (R u102 Z1972 102) 104),(R (R Z2864 u40 40) u64 64),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5164 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,Z7571,Z1136,Z1136⟩,(R u43 Z2243 43),(R u109 Z3151 109)⟩,⟨⟨(R u102 Z286 102),(R Z6172 u16 16),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3491⟩,⟨⟨(R u107 Z557 107),(R (R Z6883 u64 64) u128 128),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R (R Z1647 u28 28) u30 30) u64 64),(R u49 Z2682 49),Z3769⟩,⟨⟨Z992,(R (R Z7291 u64 64) u128 128),Z992,Z992⟩,(R Z2017 u40 40),(R u113 Z2934 113),(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5187 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1218,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1218,Z1218⟩,(R u45 Z2297 45),(R Z3232 u64 64)⟩,⟨⟨Z354,(R (R Z6348 u64 64) u128 128),Z354,Z354⟩,Z1501,(R u49 Z2531 49),Z3551⟩,⟨⟨(R u109 Z664 109),(R (R Z6945 u64 64) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,(R (R Z1756 u33 33) u38 38),(R Z2760 u38 38),Z3854⟩,⟨⟨(R u92 Z1023 92),(R Z7328 u16 16),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u104 Z2084 104),(R Z2994 u90 90),(R (R Z5085 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5313 u23 23) u87 87),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1252 u87 87),(R (R Z7731 u64 64) u128 128),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u109 Z2326 109),Z3328⟩,⟨⟨Z391,(R (R Z6700 u64 64) u128 128),Z391,Z391⟩,(R Z1569 u78 78),(R u49 Z2591 49),Z3619⟩,⟨⟨Z776,(R (R Z7035 u64 64) u128 128),Z776,Z776⟩,(R Z1858 u40 40),(R Z2810 u23 23),Z3882⟩,⟨⟨(R Z1067 u17 17),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z2155,(R u107 Z3037 107),(R (R Z5127 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5151 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,(R (R Z7485 u64 64) u128 128),Z1124,Z1124⟩,(R u43 Z2224 43),(R u45 Z3113 45)⟩,⟨⟨(R u65 Z239 65),Z6012,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1389 92),(R (R Z7848 u64 64) u128 128),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3434⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6801,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,Z1608,Z2662,Z3722⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z7230,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,(R u102 Z1979 102),Z2870,(R (R Z4785 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5175 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z7601 u30 30),Z1140,Z1140⟩,(R u43 Z2247 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z309,(R Z6236 u16 16),Z309,Z309⟩,(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u113 Z2511 113),Z3500⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6918 u16 16),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R u113 Z2708 113),Z3800⟩,⟨⟨Z999,(R Z7295 u16 16),Z999,Z999⟩,Z2022,Z2958,(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5191 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1222 u23 23),Z7678,(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u45 Z2306 45),Z3237⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z6446 u64 64) u128 128),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1513,(R u113 Z2551 113),Z3572⟩,⟨⟨(R Z747 u16 16),Z6967,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u43 Z1789 43),Z2771,Z3861⟩,⟨⟨Z1028,(R Z7336 u16 16),Z1028,Z1028⟩,(R u104 (R u102 Z2088 102) 104),(R Z2998 u90 90),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5420 u23 23) u87 87),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z7773 u30 30),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,(R u45 Z2330 45),Z3351⟩,⟨⟨(R u104 Z395 104),Z6724,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1573,(R u113 Z2605 113),Z3635⟩,⟨⟨Z823,(R Z7056 u16 16),Z823,Z823⟩,(R u104 Z1870 104),Z2827,Z3886⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z7410 u64 64) u128 128),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2195,(R u107 Z3045 107),(R (R Z5132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5155 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z7508,Z1128,Z1128⟩,(R u107 Z2228 107),(R u109 Z3134 109)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z6048,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,(R u92 Z1393 92),(R (R Z2458 u16 16) u64 64),Z3460⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6828 u64 64) u128 128),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1617,Z2669,Z3758⟩,⟨⟨Z971,(R Z7257 u30 30),Z971,Z971⟩,(R u104 (R u102 Z1984 102) 104),(R u104 Z2878 104),(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5179 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R (R Z7617 u64 64) u128 128),Z1144,Z1144⟩,(R u43 (R u12 Z2251 12) 43),Z3202⟩,⟨⟨Z331,(R Z6264 u16 16),Z331,Z331⟩,(R Z1490 u30 30),Z2522,Z3517⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z6927 u16 16),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R u92 Z1662 92),(R u113 Z2720 113),Z3816⟩,⟨⟨Z1008,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1008,Z1008⟩,Z2035,Z2967,(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5225 u23 23) u87 87),Z141,Z141⟩,⟨Z1239,(R (R Z7687 u64 64) u128 128),Z1239,Z1239⟩,(R u45 Z2312 45),(R Z3258 u128 128)⟩,⟨⟨(R u104 Z383 104),(R (R Z6492 u64 64) u128 128),(R u104 Z383 104),(R u104 Z383 104)⟩,Z1517,(R u113 Z2555 113),Z3591⟩,⟨⟨Z753,(R (R Z6981 u64 64) u128 128),Z753,Z753⟩,(R u107 Z1827 107),(R u102 Z2776 102),Z3866⟩,⟨⟨(R u92 Z1032 92),(R Z7345 u16 16),(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u104 Z2092 104),(R u43 Z3007 43),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5541 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1315 26),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 (R u102 Z2357 102) 109),Z3372⟩,⟨⟨Z400,(R (R Z6763 u64 64) u128 128),Z400,Z400⟩,Z1579,(R u113 Z2616 113),Z3654⟩,⟨⟨(R Z827 u78 78),(R (R Z7172 u64 64) u128 128),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1877,(R Z2836 u87 87),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1096,(R (R Z7422 u64 64) u128 128),Z1096,Z1096⟩,Z2201,(R (R Z3075 u28 28) u64 64),(R (R Z5137 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5160 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1132,Z1132⟩,(R u107 Z2233 107),(R u109 Z3143 109)⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z6084,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,(R u92 Z1444 92),(R u49 Z2490 49),Z3465⟩,⟨⟨(R u43 Z531 43),(R (R Z6862 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1623 u87 87),Z2677,Z3762⟩,⟨⟨(R Z986 u81 81),(R (R Z7271 u64 64) u128 128),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u102 Z1988 102),(R Z2888 u128 128),(R (R Z5057 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5183 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R Z7632 u64 64) u128 128),Z1201,Z1201⟩,(R u107 Z2271 107),(R Z3206 u128 128)⟩,⟨⟨(R Z350 u87 87),Z6296,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1497,(R u49 Z2527 49),Z3525⟩,⟨⟨(R u109 Z657 109),Z6934,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1675 u128 128),Z2756,Z3829⟩,⟨⟨Z1019,(R Z7320 u16 16),Z1019,Z1019⟩,(R u104 (R u102 Z2078 102) 104),Z2983,(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5263,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1243,Z7710,Z1243,Z1243⟩,(R u109 Z2322 109),Z3317⟩,⟨⟨Z387,(R (R (R Z6598 u30 30) u64 64) u128 128),Z387,Z387⟩,Z1554,(R u49 Z2576 49),Z3615⟩,⟨⟨Z772,(R (R Z7015 u64 64) u128 128),Z772,Z772⟩,Z1841,Z2782,Z3876⟩,⟨⟨Z1038,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1038,Z1038⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3028 107),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5574 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z7811 u64 64) u128 128),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,(R u109 (R u102 Z2363 102) 109),Z3380⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1588,Z2645,Z3683⟩,⟨⟨(R Z906 u17 17),(R Z7180 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1883,Z2841,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1102,(R (R Z7433 u64 64) u128 128),Z1102,Z1102⟩,Z2206,(R u92 Z3082 92),(R (R Z5142 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19244 ok19244)
