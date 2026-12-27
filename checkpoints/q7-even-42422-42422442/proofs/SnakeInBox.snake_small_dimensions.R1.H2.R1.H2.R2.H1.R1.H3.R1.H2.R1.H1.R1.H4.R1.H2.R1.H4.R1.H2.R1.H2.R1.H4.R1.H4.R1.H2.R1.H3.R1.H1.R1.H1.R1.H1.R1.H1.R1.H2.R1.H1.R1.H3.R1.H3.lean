import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 93469494558756) (lf 57349)) (node (lf 57727112224777) (lf 918839888039215168) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 105565196386356) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 1728672) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004101) (lf 3359055) (lf 936852088397889584) (lf 13490004101)) (node (lf 100617462112403) (lf 1008893184392282140) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434569) (lf 7527091336166825705524) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598604) (lf 14966833214) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013723795) (lf 3219847) (lf 129755123646526) (lf 12013723795)) (node (lf 66524279136297) (lf 1008918473160097820) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 900825484228100160) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980596) (lf 7674611223571009454092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 9150449838557864919070) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1135043453861691476) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703836) (lf 103364025581588) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1071960076413943844) (lf 1335443)) (node (lf 128104984289417) (lf 1144021520621748288) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344237589254090412032012) (lf 12214730806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 950356289538883622) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3391835) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573325) (lf 8265060178308352278580) (lf 123709085573325) (lf 123709085573325)) (node (lf 139654017630414) (lf 1099008065611399276) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 3691175943) (lf 107212987154460) (lf 134154378182736) (lf 3691175943)) (node (lf 11585104751532353863706) (lf 1144037459110920220) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1007691) (lf 9298086860234290741312) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 6912811079) (lf 1008893185466564638) (lf 6912811079) (lf 6912811079)) (node (lf 1892581) (lf 950363984107126792) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 936838893184614436) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 96768163708966) (lf 13221568645)) (node (lf 15906201765) (lf 1008919579315667022) (lf 15906201765) (lf 15906201765)) (node (lf 121509793800333) (lf 13422690376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 14161412144) (lf 1925227) (lf 1925227))) (node (node (lf 5301723143) (lf 3309923) (lf 114361826410552) (lf 5301723143)) (node (lf 1098977826827436180) (lf 927840484519739420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 9298276004821570879540) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 90169080578056) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87970997764232) (lf 10939662364) (lf 87970997764232) (lf 87970997764232)) (node (lf 69823216672799) (lf 109961766567966) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 7600977402648716738632) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 7674638246268285353998) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15369412773) (lf 819754099167117364) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 139649252048936) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 9396019212) (lf 7852597349) (lf 7852597349)) (node (lf 3424519) (lf 936846589766008882) (lf 3424519) (lf 3424519)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1044938479052324906) (lf 11208302727)) (node (lf 1062952877965000844) (lf 138551552344176) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967751) (lf 15033172052) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 130856044576824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 3375473) (lf 16375513144) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 918839882200645660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 9150503894947532996662) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 134149546344456) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1279072873654468628) (lf 918823944785068062) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 9297969747952281223198) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 1117004865827668044) (lf 16980353229) (lf 16980353229)) (node (lf 17114816755) (lf 10738630676) (lf 17114816755) (lf 17114816755))) (node (node (lf 1384489) (lf 864791188510081078) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9371810772940340330536) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 950356288330924052) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 13154648132) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8560081973902582349860) (lf 1106053)) (node (lf 57728185999369) (lf 107215269298240) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 12080283700) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 950357388916310052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3490127) (lf 12617908272) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1144001175226662940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965263) (lf 9297978767246163886132) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574823) (lf 1098994320709419076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190509587) (lf 3441021) (lf 114362363281476) (lf 46731190509587)) (node (lf 66524816023593) (lf 113255335444508) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 9298059838636526469184) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 846774595876175884) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104910) (lf 1008913530189774888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 42336097181701) (lf 900806792530427934) (lf 42336097181701) (lf 42336097181701)) (node (lf 1013431976714764448) (lf 1135030259722092640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9335178535360133824700) (lf 1098981673104474132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 107763145932836) (lf 1409359877)) (node (lf 1044931881915957384) (lf 109962102440008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 950363986120392742) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3539291) (lf 103366038847538) (lf 1155085)) (node (lf 103915996995733) (lf 13690830876) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322191048) (lf 927840486801653812) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 16376291444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1499287) (lf 1597468) (lf 134155988795496) (lf 1499287)) (node (lf 16980091061) (lf 1135043453861691420) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 1116998268757901376) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363702) (lf 134149814779916) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 1597524) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1134993975838375966) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 950340894631034892) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 103365234393126) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 1044926379994841126) (lf 11074183301)) (node (lf 11879620749) (lf 13087146068) (lf 11879620749) (lf 11879620749)) (node (lf 8707800064226900869260) (lf 113263388508236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 950373882530496562) (lf 7315742763) (lf 7315742763))) (node (node (lf 86871016292486) (lf 3211625) (lf 1540152) (lf 86871016292486)) (node (lf 31339772796967) (lf 1135006070465789980) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 7600923349557583544374) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 96766150443016) (lf 16846332147) (lf 16846332147))) (node (node (lf 118757994446984) (lf 138549404860444) (lf 118757994446984) (lf 118757994446984)) (node (lf 140200551833759) (lf 123155906297886) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 927851481917931592) (lf 6510321749) (lf 6510321749)) (node (lf 136905574121688) (lf 936852086116188174) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10847144912192706764834) (lf 927840490224205876) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135164195684672269221896) (lf 7527091329569755938856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 950350790370050062) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 114359947362360) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 127554758180906) (lf 13355835527)) (node (lf 4362477609) (lf 1135043458626453624) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 17046683732) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 116011631607876) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023080049508360) (lf 3506545) (lf 1044949475376562256) (lf 1225023080049508360)) (node (lf 105015642742935) (lf 105560632983580) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 1008906378532257846) (lf 2023635) (lf 2023635)) (node (lf 112434528969722038816768052) (lf 7674485122781442850828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 819741999237611550) (lf 106115691421857) (lf 106115691421857)) (node (lf 1040479) (lf 1144027563506171982) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 846766899831537684) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241189) (lf 100066497560630) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 92366493614120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 950367283447365652) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 1062977066146562152) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 9002812838871671652388) (lf 1597573)) (node (lf 92919941079177) (lf 105564055928896) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 138550545711156) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755017) (lf 950373881590972452) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033287691) (lf 3424597) (lf 8560226095687728234544) (lf 5033287691)) (node (lf 31339638579237) (lf 900812289282998300) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 7600923348458071916596) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573222) (lf 1071979320820219984) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 134153572876356) (lf 10182981059645083369476)) (node (lf 11511308769138242404392) (lf 123151745450012) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777865) (lf 8265060184905422045248) (lf 1777865) (lf 1777865)) (node (lf 7986896951) (lf 936852085981970444) (lf 7986896951) (lf 7986896951))) (node (node (lf 15100813471) (lf 12080930868) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 918821192918990878) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1135043453861691504) (lf 876645) (lf 876645)) (node (lf 14093884496544902398014) (lf 114359142055956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 129753378816036) (lf 2483134469)) (node (lf 15771984011) (lf 1144024269602144328) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 14161330214) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797112474035109892) (lf 3440993) (lf 1044938479589195826) (lf 9887797112474035109892)) (node (lf 134702322573461) (lf 917532) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1144013269855010868) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 6493884492663606050824) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282224791) (lf 105564055535644) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 6641584558137745408030) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 9150593972437638709312) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 10738581518) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414891845003001860) (lf 1335408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 100066832859176) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 116007872430092) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 11409817642) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3408193) (lf 12617826342) (lf 1105927)) (node (lf 15906250893) (lf 138551552344148) (lf 15906250893) (lf 15906250893)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1098994319501459506) (lf 16040960235) (lf 16040960235))) (node (node (lf 113260302033030) (lf 3195245) (lf 13153894456) (lf 113260302033030)) (node (lf 65425170178103) (lf 918834384642424860) (lf 65425170178103) (lf 65425170178103)) (node (lf 679959) (lf 9298023804341949300790) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 9127264264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 13087522846) (lf 237595) (lf 237595)) (node (lf 139650863194270) (lf 139648580960286) (lf 139650863194270) (lf 139650863194270)) (node (lf 6241820749) (lf 1144024264971288648) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 104463134605326) (lf 1024123) (lf 1024123))) (node (node (lf 127005875314855) (lf 98966986162228) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9150404808059149271080) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 116011094360078) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 127555966599272) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3490121) (lf 97868346441776) (lf 1122313)) (node (lf 1369155863667154984) (lf 10603446300) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092566125265038) (lf 139653010145376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314358860) (lf 1540179) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1225023082331209736) (lf 3375481) (lf 1062977068025610344) (lf 1225023082331209736)) (node (lf 1107986125593821334) (lf 918844280247222300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 1144014369366638646) (lf 1826967) (lf 1826967)) (node (lf 139104933028069) (lf 103364831576076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777367054) (lf 1134996726899245086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304816) (lf 9297978755151535980574) (lf 106115624304816) (lf 106115624304816)) (node (lf 2089183) (lf 9298276019115222040654) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 93468420816916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174537) (lf 1008906378532118582) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1008898683024703528) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1098994317488193556) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 15839002732) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1098968476816965668) (lf 1597575)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 112162400469046) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 1071972720797663268) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403029131) (lf 3359063) (lf 8707908134668730171440) (lf 10403029131)) (node (lf 64324987412517) (lf 92366493253660) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 9150449850652492824628) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983758) (lf 1071984268823871592) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 3473791) (lf 127557308317776) (lf 1237015)) (node (lf 1414197357364789290) (lf 139646433132572) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 761883) (lf 9371864829330008408128) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 8707745985290935238668) (lf 17114800375) (lf 17114800375))) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 86868935475230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 950356287525617672) (lf 942183) (lf 942183)) (node (lf 140204578889967) (lf 747687708834709540) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 792724797640802342) (lf 4630814725)) (node (lf 11879669901) (lf 112163273179212) (lf 11879669901) (lf 11879669901)) (node (lf 130306960662733) (lf 139650862661696) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129425576) (lf 116011094638640) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 3539297) (lf 8707746006181656166450) (lf 1171471)) (node (lf 134702322458773) (lf 819754091852234780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 9371954894725486215220) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 78074452492296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805764233) (lf 10939432988) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956063) (lf 9297915704756752678942) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1144019866925006912) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 6494001589552452780046) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15369314469) (lf 16913031292) (lf 15369314469) (lf 15369314469)) (node (lf 40136939708425) (lf 123156577386536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1062965519932293132) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1062946279820984368) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 129753513033766) (lf 2617434119)) (node (lf 15906349197) (lf 1117015865977405536) (lf 15906349197) (lf 15906349197)) (node (lf 100949364644900102929465358) (lf 123159127523406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 116011630624824) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457225) (lf 3162479) (lf 13959299128) (lf 3288457225)) (node (lf 65424633258023) (lf 1116992771199516700) (lf 65424633258023) (lf 65424633258023)) (node (lf 974871) (lf 9298059833138968330294) (lf 974871) (lf 974871)) (node (lf 68727329415253) (lf 104462731952136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579275) (lf 878301993499017246) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 810734799982854174) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241755165) (lf 9298276015816687157320) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 127552879132686) (lf 1007723) (lf 1007723))) (node (node (lf 1035927981128999074) (lf 1144013272338382900) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614601) (lf 864783493069537320) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1098994317085540366) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1062953976402378814) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342520455) (lf 3375437) (lf 1044931877552980016) (lf 11342520455)) (node (lf 3691421747) (lf 900806791724777500) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 138555109113976) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 1062965523287736382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3473785) (lf 15839232108) (lf 10134659219)) (node (lf 31339772813353) (lf 1135017065582231580) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002143725928598) (lf 9298276005921082507318) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982863588) (lf 846766899294666764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 105014166282395) (lf 13087604776) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 7600923336363444011038) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1144037459110920276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 801722101290909716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26940786647049) (lf 1135014320695902262) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181279307) (lf 1116985074618597416) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 14161281080) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 747687701855387684) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 6567833613938326896676) (lf 90119)) (node (lf 31339370061833) (lf 918841539252813888) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 109963242962996) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1826976) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490266249) (lf 3408207) (lf 1044938479454978096) (lf 13490266249)) (node (lf 133602945179827) (lf 86868935032860) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465225) (lf 7600878312461798129716) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 950373883738456132) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3375485) (lf 130854635290686) (lf 12013756563)) (node (lf 35737953542185) (lf 112157702848540) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 8265042170506912530496) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982748852) (lf 93467883945996) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 105014031999119) (lf 107213658685480) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 9298023791147809767454) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 1144050653250650196) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703804) (lf 1062930883168108564) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1098981674178215972) (lf 1597587)) (node (lf 792726454291169416) (lf 918844288233209928) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827885064449117683724) (lf 136351656640566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 950357389050527782) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3440987) (lf 129754184122416) (lf 11476885643)) (node (lf 64324987297813) (lf 12214255644) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 918833287546896436) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712696983758) (lf 15839420524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237139) (lf 92369915805724) (lf 8781713156148537688168) (lf 1237139)) (node (lf 12953559221) (lf 136347495825436) (lf 12953559221) (lf 12953559221)) (node (lf 614427) (lf 9371873836529263165504) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 127552744914956) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 13691805772) (lf 1368227) (lf 1368227)) (node (lf 4899528711) (lf 9150593953745941037086) (lf 4899528711) (lf 4899528711)) (node (lf 1925349) (lf 950373879711924232) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 1044925284241702948) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 801731996895559718) (lf 10000375941)) (node (lf 15906349227) (lf 123156241842260) (lf 15906349227) (lf 15906349227)) (node (lf 130305886822541) (lf 136352864600136) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 116010422566962) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 3342691) (lf 127555966140472) (lf 5301854223)) (node (lf 1098981675319459988) (lf 1008905279020367900) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632852) (lf 9372062981116543303732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 91268592222216) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972865490509791368) (lf 13087146012) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691372703) (lf 112160789856286) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 8265060189303468556360) (lf 2056347) (lf 2056347)) (node (lf 136905708437720) (lf 8707655914397899292686) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8412526037914533249156) (lf 864790088797028387) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 7084360464600666636328) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 950340894765252622) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 11946688562) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 12617859114) (lf 13355786375)) (node (lf 1062952877562298508) (lf 139646433361955) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912858267791) (lf 917588) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 134154579509304) (lf 1941613) (lf 1941613))) (node (node (lf 5436219405) (lf 3441009) (lf 1044939579771912254) (lf 5436219405)) (node (lf 105015642841255) (lf 927847081589604380) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 9371864823832450269238) (lf 2023641) (lf 2023641)) (node (lf 66528305913909) (lf 720654015100207116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072873654468620) (lf 918841536971112478) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 9371756724247253647390) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 138553499295948) (lf 1008918474234003532) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114816747) (lf 6493992585651732906004) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663461) (lf 878307492667850806) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 918826688598081576) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 950357387842568212) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 1062963872007028816) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 96768029491236) (lf 1138821)) (node (lf 89464347790445215167578120) (lf 1008911880586788928) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15772246155) (lf 123157382692916) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 116009483042852) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3539279) (lf 8781505959779352690736) (lf 2885787659)) (node (lf 1089970077883973778) (lf 11274616860) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750395977) (lf 9371765743541136310324) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897103) (lf 14161576004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190509573) (lf 3473789) (lf 127556503011396) (lf 46731190509573)) (node (lf 11511056563710617616424) (lf 113257214492700) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16711950553) (lf 9371846814931498893376) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 7674647252368028483596) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140627843072142) (lf 92366493474856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042054213) (lf 9150485867354883948574) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 1144037459111051360) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139544861982818492) (lf 12617678868) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 8781587017975575740452) (lf 2483101701)) (node (lf 1044931881915941000) (lf 109964249923656) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323595) (lf 112163071557696) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 1062965521677123622) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1946263563) (lf 3318163) (lf 1098976173398360114) (lf 1946263563)) (node (lf 134702859460787) (lf 13825064988) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912791199944) (lf 9150512901047276126260) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856913489) (lf 16376389748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 98966985670684) (lf 130857722298476) (lf 10671546515)) (node (lf 138551351550132) (lf 1144050653250650140) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810643) (lf 1135012667535818816) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 792721504877281294) (lf 2039929) (lf 2039929))) (node (node (lf 10773132748219717271556) (lf 15033172003) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 1144001175227334686) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 87970326142988) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1044926383753330726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 11140530214) (lf 13221666949)) (node (lf 15906250917) (lf 136350381572180) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898132620) (lf 13690896460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 1044951123972915250) (lf 7449960523) (lf 7449960523))) (node (node (lf 927828394254614662) (lf 3228009) (lf 1044939574134423608) (lf 927828394254614662)) (node (lf 65424767508531) (lf 1144013269854748700) (lf 65424767508531) (lf 65424767508531)) (node (lf 729111) (lf 864791189650931766) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 801715504221143048) (lf 16443662515) (lf 16443662515))) (node (node (lf 118757994430600) (lf 138551552344092) (lf 118757994430600) (lf 118757994430600)) (node (lf 105565935550622) (lf 10604118046) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 1008916274136907848) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 1044938477173276686) (lf 2056315) (lf 2056315))) (node (node (lf 10847144904496058220550) (lf 107214463991860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754491495030974873608) (lf 819747496795750440) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693605) (lf 950356287928270862) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 127554087092280) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 134151828045866) (lf 11208417415)) (node (lf 62126769446953) (lf 1144050657881211000) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 15033303136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 127557510332520) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389090457404407816) (lf 3539313) (lf 1062963873886077008) (lf 10035389090457404407816)) (node (lf 855784546461073558) (lf 1116998268757737500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 100063075008566) (lf 1728663) (lf 1728663)) (node (lf 139104933028083) (lf 78074720927756) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960965571011592206) (lf 107212987826206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691323553) (lf 8264961087021922041886) (lf 106115691323553) (lf 106115691323553)) (node (lf 778271) (lf 1008919573745631310) (lf 778271) (lf 778271)) (node (lf 1711436586065756268) (lf 8707601874500905631764) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 31339370061863) (lf 107214598209590) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 1116985074618368040) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1044951121959649300) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 1071984265401319528) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 97867541135396) (lf 1138823)) (node (lf 128104447402149) (lf 105560633008192) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 139650057355316) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 1004417077119418404) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885902347) (lf 3473749) (lf 8707800048277673082928) (lf 2885902347)) (node (lf 31339638579221) (lf 918826688060915740) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 864790090139303988) (lf 6510223437) (lf 6510223437)) (node (lf 13503521126143666995278) (lf 1098994321514725456) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12147925139) (lf 3383707) (lf 8707908152260916215888) (lf 12147925139)) (node (lf 11511308769138242388008) (lf 7516880924) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2040025) (lf 918839884616663104) (lf 2040025) (lf 2040025)) (node (lf 8523800679) (lf 12617613324) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878649893058) (lf 9150503881753393463326) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942181) (lf 1144052852273938544) (lf 942181) (lf 942181)) (node (lf 14093884496544365527102) (lf 127553281785876) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 130852890460196) (lf 4630618117)) (node (lf 128654337392778) (lf 112163272949836) (lf 128654337392778) (lf 128654337392778)) (node (lf 121510062301381) (lf 12885819456) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474212521) (lf 14161362986) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472331) (lf 3473761) (lf 1071960077353467954) (lf 13758472331)) (node (lf 103915996881045) (lf 16643981340) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 1008905280094470196) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 76974940848136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159239) (lf 107215269134364) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 7084306415907579953182) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 9298167925027583557696) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466033208) (lf 6493992582353198022670) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773348927598900822020) (lf 1597552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 105564391079976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 950367282910494732) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 103365905481776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 107763280150566) (lf 2617319431)) (node (lf 12684927117) (lf 139648916504660) (lf 12684927117) (lf 12684927117)) (node (lf 61028331806735) (lf 138552156323916) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 14161428530) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739465) (lf 3244397) (lf 1062963868517138488) (lf 1006739465)) (node (lf 31339772698647) (lf 927841584031383580) (lf 31339772698647) (lf 31339772698647)) (node (lf 778263) (lf 9371810780636921724982) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 936852085713534984) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 810737553727979550) (lf 253979) (lf 253979)) (node (lf 1144019871287656606) (lf 6715425577628246376478) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369941) (lf 1008916275210747976) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 7674728318260832927758) (lf 8523833459) (lf 8523833459))) (node (node (lf 127004935774343) (lf 1116991674574110772) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 7379562412976084877352) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 950363984509779982) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 134153036365940) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899020807) (lf 3244363) (lf 103365904629808) (lf 4899020807)) (node (lf 12953460905) (lf 810734797835190300) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092016033906830) (lf 16643981424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 1728700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 3408249) (lf 1071984267280367720) (lf 1204243)) (node (lf 1107989974220062870) (lf 109956800512028) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 9150593966940080570422) (lf 2023623) (lf 2023623)) (node (lf 139104933028021) (lf 855771899526365196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572064459407374) (lf 1135014319085289502) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304800) (lf 9371765731446508404766) (lf 106115624304800) (lf 106115624304800)) (node (lf 1826975) (lf 123152819290196) (lf 1826975) (lf 1826975)) (node (lf 1711436585663037532) (lf 846773496901402644) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 9150593959243499175976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 14161182740) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 15973220462) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 11006312484) (lf 1204363)) (node (lf 97318121808009) (lf 1144019866924613667) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 113261912113206) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 1098994318561935396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 3424599) (lf 8781695110963702595632) (lf 11476770955)) (node (lf 64324987412501) (lf 1116985074618007580) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 9298023803242437673012) (lf 7583965257) (lf 7583965257)) (node (lf 139654017663206) (lf 1099005866588143720) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080563219) (lf 3506559) (lf 8781713142954398154832) (lf 2080563219)) (node (lf 1414197357364789274) (lf 123152819290140) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 680011) (lf 927847081992372288) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 107761535320076) (lf 16712130791) (lf 16712130791))) (node (node (lf 319523) (lf 12886237248) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 1116979577060229150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942187) (lf 950357387037261832) (lf 942187) (lf 942187)) (node (lf 140204578889919) (lf 90170691354660) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 846773498109362214) (lf 9463472261)) (node (lf 15906250923) (lf 1117004868713644108) (lf 15906250923) (lf 15906250923)) (node (lf 121510062301325) (lf 112163608428616) (lf 121510062301325) (lf 121510062301325)) (node (lf 1049465172316979368) (lf 950373882396278832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080497675) (lf 3162467) (lf 129754318340146) (lf 2080497675)) (node (lf 846776247694688404) (lf 864790088797028380) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 1116991671688364084) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 792721504474628104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805747849) (lf 13086916636) (lf 10805747849) (lf 10805747849)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 9298276011418640646208) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 846767998940528654) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517145063557) (lf 17046683683) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 11275206696) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1098994316951322636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 1071953479075741744) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 97867943788586) (lf 4765048839)) (node (lf 846773498378748044) (lf 1135030264486920288) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100949364644900102929432590) (lf 13825343566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 116012436029496) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940873) (lf 3244399) (lf 15570108472) (lf 5435940873)) (node (lf 93694038668630720082395158) (lf 1135007169977434140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038938879508502) (lf 7600977392753112088630) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867109) (lf 114358336749576) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86871821664394) (lf 864780749256523806) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187619047669808) (lf 8264952079822667284510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 8265069198701746569292) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 129751902421006) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035920284480454790) (lf 1144021519816441908) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 8265006128515753967656) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 14161133582) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 1071961175657136190) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13490004103) (lf 3391821) (lf 1062946276330897456) (lf 13490004103)) (node (lf 3691405331) (lf 918821190502694940) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 139654620758136) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 1071972722542493758) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 3506553) (lf 15973449838) (lf 10403094675)) (node (lf 66524279136309) (lf 1144024264971190300) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9372080996614564446262) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513076) (lf 7674584201973245181964) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88521357582479) (lf 810740302842593320) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 864777995511398430) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 136347495825492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 8707664924895688933396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727649128485) (lf 1144021519950659638) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996939) (lf 1134999473396514856) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 12617777235) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 792723698129174564) (lf 155655)) (node (lf 57728186064937) (lf 927847087293972544) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 950350791846445092) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 3440975) (lf 1071960077219250224) (lf 900812293645844612)) (node (lf 819754100241744018) (lf 1116979577059786780) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62128917192783) (lf 8264961099116549947444) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 1044951125180874820) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 134153170223166) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 1117004865827602460) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967257) (lf 900825486107148352) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 1008898681950502947) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1144052852273938516) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054572732) (lf 1098959680723943444) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 12617809956) (lf 7158066364012550996100)) (node (lf 1044931881915957412) (lf 109964249694280) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 138550679928886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487591464) (lf 116009617260582) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624500363) (lf 3473755) (lf 130853695766576) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 12885426204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085556937) (lf 9150503893848021368884) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 1099009165123027054) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302679) (lf 107213658325020) (lf 129757942218856) (lf 1302679)) (node (lf 139101174472885) (lf 138546787516444) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007643) (lf 1008911876090396736) (lf 1007643) (lf 1007643)) (node (lf 17114783927) (lf 129751768203276) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 9371954882630858309662) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 1062965519663857672) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 11007164452) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 846774597621006374) (lf 11074117765)) (node (lf 15906201741) (lf 123158389325908) (lf 15906201741) (lf 15906201741)) (node (lf 8707854109071898132676) (lf 138551887888456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255283307) (lf 116011094655026) (lf 8255283307) (lf 8255283307))) (node (node (lf 113810124955787) (lf 3506535) (lf 130854501072952) (lf 113810124955787)) (node (lf 1499191) (lf 98963563118620) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 7379562420672666271798) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 846773496096096264) (lf 7852679219) (lf 7852679219))) (node (node (lf 118757994446996) (lf 136350381572124) (lf 118757994446996) (lf 118757994446996)) (node (lf 140200686117047) (lf 113260301500446) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 918844282663174216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 8781442890692871716878) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8264952085320225423400) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 122606285078542) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 12617777208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 104465013653546) (lf 10134610055)) (node (lf 1062952877964951692) (lf 139646433361987) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405666967695) (lf 16643981396) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 1728568) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5436219401) (lf 3457393) (lf 12752224318) (lf 5436219401)) (node (lf 105015642841239) (lf 105558753935388) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 927841584434233398) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 6493893502061884063756) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164980977407000588) (lf 89620801552414) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 7084369466302363254814) (lf 175926222979120) (lf 175926222979120)) (node (lf 794719) (lf 9298276018015710412876) (lf 794719) (lf 794719)) (node (lf 1144052860663513322) (lf 6567779561946705330196) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 918826690477129768) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 116008409301012) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 1071971071261786192) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 801730897383931940) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 1008913531800387648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634004080183119200394) (lf 12080513076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 116011094540324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3375445) (lf 104465416306736) (lf 5033271307)) (node (lf 1089971177395601554) (lf 819747494782369820) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 7379562419573154644020) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1044951125986181200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 3506557) (lf 129755526299716) (lf 46732801187861)) (node (lf 11511308769138242404404) (lf 1135020364117164060) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1843417) (lf 7600977398250670227520) (lf 1843417) (lf 1843417)) (node (lf 8121147447) (lf 103363488710668) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 9372063005305799114848) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089087) (lf 104463537258516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 114360215797796) (lf 4630585349)) (node (lf 1400875) (lf 1117002671837872200) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 113262583201856) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 1071972720931880998) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1946263557) (lf 3375457) (lf 11945836594) (lf 1946263557)) (node (lf 99517816152213) (lf 688156) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329751244) (lf 1008905279020630068) (lf 123159329751244) (lf 123159329751244)) (node (lf 62129856913457) (lf 5239505895649074839560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159251) (lf 100066497314844) (lf 134156257230956) (lf 12282159251)) (node (lf 1564735) (lf 1144052852273938460) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1144019866924777536) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 103364831592462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348927599102173218) (lf 15033172035) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512007) (lf 9298275992726942973982) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 950349690724188172) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 11141382182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 855787294433984550) (lf 13221798021)) (node (lf 12685025421) (lf 136352529055828) (lf 12685025421) (lf 12685025421)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 1062965522482430002) (lf 7449960491) (lf 7449960491))) (node (node (lf 113259295359110) (lf 3342697) (lf 12751192120) (lf 113259295359110)) (node (lf 34638441930791) (lf 864791188308672540) (lf 34638441930791) (lf 34638441930791)) (node (lf 680007) (lf 8265006136212335362102) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 103363220275208) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 139648916504604) (lf 1269787) (lf 1269787)) (node (lf 139650863194294) (lf 136350046027806) (lf 139650863194294) (lf 139650863194294)) (node (lf 8389402717) (lf 109958679658568) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 12617629710) (lf 8523849851) (lf 8523849851))) (node (node (lf 88859811120682653817520134) (lf 1008905283517022260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 8264961092519480180776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 116008006647822) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 1310776) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 846774598292095024) (lf 13356032135)) (node (lf 7583703081) (lf 1144052856904466556) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 136354475212896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 130856045215854) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1225023082331226124) (lf 3228021) (lf 1071971073140834384) (lf 1225023082331226124)) (node (lf 1107989974220161190) (lf 1135012667535654940) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827015) (lf 1116992771199762486) (lf 1827015) (lf 1827015)) (node (lf 136905641320629) (lf 81373255860236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 1116982328389730334) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557105825) (lf 819742001116659742) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756252) (lf 9002749779680795328532) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 26940786663433) (lf 1008906378532012067) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 1134999473396285480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 1062965520469164052) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 15570567272) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 103365099323428) (lf 1204359)) (node (lf 97318121824393) (lf 107215269527616) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 105565330604086) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 1044951123033391140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033517067) (lf 3490133) (lf 8781587024572645507120) (lf 5033517067)) (node (lf 64325255864371) (lf 92364614205468) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 8265006135112823734324) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 14161674320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12147925125) (lf 3408255) (lf 8781695128555888640080) (lf 12147925125)) (node (lf 4228276267) (lf 136347495596060) (lf 4228276267) (lf 4228276267)) (node (lf 761931) (lf 9150503900445091135552) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 7674701295563557027852) (lf 8523800631) (lf 8523800631))) (node (node (lf 15101075617) (lf 12215148598) (lf 15101075617) (lf 15101075617)) (node (lf 918844288368394372) (lf 9298077834343338311710) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827459) (lf 9372081032898448162936) (lf 827459) (lf 827459)) (node (lf 14093884494345342271550) (lf 129752305074196) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 134151425392676) (lf 2483200005)) (node (lf 11879669925) (lf 1008918479804039244) (lf 11879669925) (lf 11879669925)) (node (lf 130306155323589) (lf 136352327729216) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 950357389721616432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13758472325) (lf 3490145) (lf 12617924658) (lf 13758472325)) (node (lf 134702859460773) (lf 16912449564) (lf 134702859460773) (lf 134702859460773)) (node (lf 680003) (lf 9150593965840568942644) (lf 680003) (lf 680003)) (node (lf 62129722499121) (lf 720654014831771656) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805764245) (lf 112161125400604) (lf 10805764245) (lf 10805764245)) (node (lf 35738356211743) (lf 8264898036627138740254) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 1116998268758130752) (lf 2056415) (lf 2056415)) (node (lf 113643491687329514818043960) (lf 846766899428884494) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12148088997) (lf 16644595832) (lf 12148088997) (lf 12148088997)) (node (lf 1646665) (lf 112161460944936) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 950373879980359692) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 855780696961564720) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 114360350015526) (lf 2617368583)) (node (lf 15906349221) (lf 139651063988308) (lf 15906349221) (lf 15906349221)) (node (lf 100949364644900102929465414) (lf 139651667968076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 14161510456) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457229) (lf 3309933) (lf 1071971067906097208) (lf 3288457229)) (node (lf 65424767508519) (lf 100061195714588) (lf 65424767508519) (lf 65424767508519)) (node (lf 974919) (lf 7527172402059630149686) (lf 974919) (lf 974919)) (node (lf 68727597867123) (lf 1044938476770623496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 221195) (lf 878300893987373086) (lf 221195) (lf 221195)) (node (lf 139650796011678) (lf 7084360459103108497438) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241820701) (lf 9150593976835685220424) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 114358739402766) (lf 1040507) (lf 1040507))) (node (node (lf 127005875298439) (lf 1116999922052169780) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 7527136365566029725736) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1004417075643023374) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 1540256) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899282953) (lf 3293515) (lf 855780690384846896) (lf 4899282953)) (node (lf 12886352040) (lf 819741997224149020) (lf 12886352040) (lf 12886352040)) (node (lf 1712209) (lf 16912449648) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 1540191) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3424633) (lf 15570796648) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 109958679560220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 9298167919530025418806) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 936836692819181580) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88521357615255) (lf 1144021518340046878) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115624206496) (lf 7379562407478526738462) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 7010555462912068419604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727112241161) (lf 1116999922186387510) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9298167911833444024360) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 116009618112550) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473695) (lf 16375873652) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 936852087592583204) (lf 1335435)) (node (lf 128104984289445) (lf 1144019869408149568) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162573) (lf 12214501430) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820872) (lf 14161313828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624254603) (lf 3473751) (lf 9003056039848619868208) (lf 13624254603)) (node (lf 31339638464533) (lf 1134999473395925020) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 900818889037381684) (lf 7584096337) (lf 7584096337)) (node (lf 131407344877774) (lf 15570985064) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080563207) (lf 3539327) (lf 129756331606096) (lf 2080563207)) (node (lf 1414197357364723738) (lf 1117015860944044060) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1007699) (lf 927847083871420480) (lf 1007699) (lf 1007699)) (node (lf 16712130743) (lf 8707800028486463782924) (lf 16712130743) (lf 16712130743))) (node (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1134993975838146590) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 116007603994632) (lf 876611) (lf 876611)) (node (lf 140204578824383) (lf 103365100175396) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 7674638259462424887334) (lf 10000343173)) (node (lf 12684976293) (lf 1117004870861127756) (lf 12684976293) (lf 12684976293)) (node (lf 130306155323533) (lf 13422461000) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129196200) (lf 1062965522348212272) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5301723147) (lf 3228003) (lf 134152364916786) (lf 5301723147)) (node (lf 1098981675319574692) (lf 900818886352863260) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 1135006070466281524) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 103364831543304) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563942549) (lf 123156241842204) (lf 14563942549) (lf 14563942549)) (node (lf 8523341879) (lf 100066161770526) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 9372062987713613070400) (lf 1728667) (lf 1728667)) (node (lf 136905641238745) (lf 792711603501269006) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229469349) (lf 17046986878) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 136350717116456) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 9395920908) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 11812470832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79187223900077411688054791) (lf 3178821) (lf 103365501976618) (lf 79187223900077411688054791)) (node (lf 1062952877965000868) (lf 1144037463741677664) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100949364644899552838074382) (lf 138552290541646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 127557509644344) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219407) (lf 3285391) (lf 1071986461069115448) (lf 5436219407)) (node (lf 93696104730989123407855654) (lf 1144014369366392860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777875) (lf 918834385179476022) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 127552476479496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279038238836817932) (lf 878307491057238046) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 810734801861902366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 927853680941187148) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 130851414065166) (lf 16980599027) (lf 16980599027))) (node (node (lf 8486322021408760414342) (lf 864791188308672547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013061) (lf 864783494948585512) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 950349691261059092) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 12751994942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 1071953475719856176) (lf 110512261111943)) (node (lf 7717969971) (lf 927828389891653660) (lf 7717969971) (lf 7717969971)) (node (lf 5436465229) (lf 139654889193596) (lf 5436465229) (lf 5436465229)) (node (lf 15906676941) (lf 1098994320306765886) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 3539321) (lf 16376103028) (lf 12013707411)) (node (lf 35737953558569) (lf 927853678659469340) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 7527172407557188288576) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863540) (lf 90169349013516) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 105014166282391) (lf 819747502097350696) (lf 105014166282391) (lf 105014166282391)) (node (lf 614467) (lf 8265006123018195828766) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 138546787516500) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664395965) (lf 9002812830075578630164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833158153) (lf 900825483422728227) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214667) (lf 1144006672785473576) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 130856044986478) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 846773497975144484) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 105564055699520) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 113261777895476) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 950356289404665892) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3457359) (lf 1098981674983522352) (lf 1138699)) (node (lf 1089971177462849698) (lf 1134993975837704220) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 6510223439) (lf 9150404814656219037748) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929871) (lf 1062965523690389572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220629) (lf 3416479) (lf 8560226106682844512324) (lf 1220629)) (node (lf 66524279119913) (lf 1135019264605519900) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 9150485886046581620800) (lf 8120901705) (lf 8120901705)) (node (lf 8121147507) (lf 96766418878476) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104918) (lf 1008898681950724136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7527172388865490616350) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 1117015860944175200) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548160517701820) (lf 9932570644) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3326257) (lf 104464611000356) (lf 872488965)) (node (lf 1044928033423917192) (lf 1008916280780783688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 139650191573046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 116011094556710) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 134152230699056) (lf 7453250302387237781643)) (node (lf 103915996995749) (lf 13422362652) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322191048) (lf 9298077846437966217268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946257) (lf 15973638254) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237127) (lf 1335324) (lf 130857453863016) (lf 1237127)) (node (lf 16980123837) (lf 139646433361948) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 105560633147456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 688195) (lf 1466531) (lf 1466531)) (node (lf 6912794631) (lf 1116979577060458526) (lf 6912794631) (lf 6912794631)) (node (lf 1876163) (lf 14161084424) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 91270202982438) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 855775192826708006) (lf 13221601413)) (node (lf 12685025445) (lf 10939662420) (lf 12685025445) (lf 12685025445)) (node (lf 8117504253868195217548) (lf 139651399532616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 950367285460631602) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955783) (lf 3178857) (lf 134153036005432) (lf 113810124955783)) (node (lf 34638441930803) (lf 1116991671687872540) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 7527136373262611120182) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 7674638242969750470664) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757323341960) (lf 136352529055772) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200686117023) (lf 10603888670) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 8265069196502723313736) (lf 1810525) (lf 1810525)) (node (lf 136905708339416) (lf 96766553096206) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10846928731713944436742) (lf 918841538447507508) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485877828) (lf 7084369471799921393704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 950349690858405902) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 104464342564920) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 114360618450986) (lf 11208351879)) (node (lf 1450033) (lf 139651063988336) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 16912449620) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722712141) (lf 1826872) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1225005487863463944) (lf 3482023) (lf 13154877508) (lf 1225005487863463944)) (node (lf 135802505322675) (lf 1008911876090232860) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 9150512902146787754038) (lf 1728711) (lf 1728711)) (node (lf 68727329169461) (lf 846754804666581004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873654419468) (lf 107212987596830) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691421873) (lf 7527091324072197799966) (lf 106115691421873) (lf 106115691421873)) (node (lf 778319) (lf 113257214541902) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 738671706507608084) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 918841538581725238) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1008898681950863400) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 116011094409236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440925) (lf 13959954512) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 846774597486788644) (lf 1335429)) (node (lf 97318121824421) (lf 105560632983587) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 136351522422836) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 950363985986175012) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885804043) (lf 3391829) (lf 107763951239216) (lf 2885804043)) (node (lf 1482805) (lf 864783491727163420) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 7527136372163099492404) (lf 5436448841) (lf 5436448841)) (node (lf 69826438291535) (lf 1062965524495695952) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 130855037943876) (lf 10182836931262867980292)) (node (lf 11511308765289750364200) (lf 1144027563506122780) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711885001) (lf 918839882737614912) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 9395699724) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953329823) (lf 1135014319756378152) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 7600977379558972555294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 9372081019704308629600) (lf 843877) (lf 843877)) (node (lf 14093884496544902529118) (lf 107762072190996) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 127554355527716) (lf 1409392645)) (node (lf 1342130965958639626) (lf 1135017070347386952) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871749) (lf 12885590080) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 1098994318696153126) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167620109) (lf 3408225) (lf 855787295239290930) (lf 5167620109)) (node (lf 134702322573477) (lf 15033171996) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329751240) (lf 98963563380788) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 720652915320127496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546503) (lf 107214597963804) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 92369580261406) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 1008911877164236864) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 855771899660582926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348921001831055364) (lf 15033983072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 98967321215016) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 950357387305697292) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 103365502828586) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 882808892198256678) (lf 7231862348606289805445)) (node (lf 15906349233) (lf 138549404860500) (lf 15906349233) (lf 15906349233)) (node (lf 8707854109071898083468) (lf 13691125836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7181262891) (lf 1071972721737187378) (lf 7181262891) (lf 7181262891))) (node (node (lf 113260302033034) (lf 3178861) (lf 936856480001851448) (lf 113260302033034)) (node (lf 34638441930775) (lf 900819985864507420) (lf 34638441930775) (lf 34638441930775)) (node (lf 974931) (lf 9150449851752004452406) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 855758700152291336) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 139651063988252) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287656606) (lf 138549069316126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321693) (lf 1117002666804412488) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 8781505941087655018510) (lf 8389615723) (lf 8389615723))) (node (node (lf 100616656707719) (lf 1008913530995081268) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 819747498674798632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 122605076414478) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 104466222415934) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7010564485504485965872) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 756691601501437980) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125297806) (lf 138553498501216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 134154580099188) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1225023082331226120) (lf 3252619) (lf 13960183888) (lf 1225023082331226120)) (node (lf 1107989974220161174) (lf 1144019866924613660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023647) (lf 1135007169977679926) (lf 2023647) (lf 2023647)) (node (lf 139104664576181) (lf 792721504743063564) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 1116999920575774750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305052832) (lf 9150404802561591132190) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1827023) (lf 1144027563506401358) (lf 1827023) (lf 1827023)) (node (lf 1711436586065690716) (lf 90169885884436) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 57727649128487) (lf 1008906383028650038) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 1144006672785244200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 1071972719723921428) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1071986464424575084) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1044925280483213348) (lf 1335431)) (node (lf 128104984289447) (lf 1135012670153392192) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 109963377180726) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 1062965521542905892) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3539285) (lf 114361021104176) (lf 9597722763)) (node (lf 29140480991253) (lf 1008898681950502940) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 864790092018352180) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 1062977069569114216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 98966046916740) (lf 3441023) (lf 9003056057440805912656) (lf 98966046916740)) (node (lf 1414164371210584090) (lf 138546787287068) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1007709) (lf 9298077853035035983936) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 104463000387596) (lf 16712130803) (lf 16712130803))) (node (node (lf 123158188531870) (lf 12214362166) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412634141899923931268) (lf 9150512888952648220702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 950340894362599432) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 134150351650836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 846770199574429734) (lf 4630683653)) (node (lf 12685025451) (lf 112161125695564) (lf 12685025451) (lf 12685025451)) (node (lf 114912724033677) (lf 138551351017536) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 116010288349232) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112159649513604) (lf 3514795) (lf 104465550524466) (lf 112159649513604)) (node (lf 134702859460757) (lf 17046683676) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 6493893499862860808200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659209) (lf 112163272884252) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956087) (lf 756691606333358110) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 1135012667536048192) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 7674584203072756809742) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11342749829) (lf 16912769148) (lf 11342749829) (lf 11342749829)) (node (lf 57729259987013) (lf 11274977320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1062926485121818636) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1044931881311469616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 127554489745446) (lf 4764852231)) (node (lf 15906152589) (lf 123158389456992) (lf 15906152589) (lf 15906152589)) (node (lf 100948774286038799349235726) (lf 13825114190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 116011227922488) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435940877) (lf 3342701) (lf 1098992666072973368) (lf 5435940877)) (node (lf 34638307680295) (lf 1008906378532012060) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 900819988549009462) (lf 581655) (lf 581655)) (node (lf 66528306159701) (lf 12617580552) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671579283) (lf 819744752982736926) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 7527082316872943042590) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1144024264971518024) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 9003056021156922195982) (lf 1007731) (lf 1007731))) (node (node (lf 819747502366670982) (lf 1135014320561684532) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035271) (lf 7600923341861002149928) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1071972719321268238) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 882809991307231294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152082650513412) (lf 3342667) (lf 936845484885475376) (lf 9740205152082650513412)) (node (lf 1466419) (lf 864777994168942620) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 17046683760) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 1827004) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422724115) (lf 3449251) (lf 1071986466303623276) (lf 3422724115)) (node (lf 35737953558581) (lf 1117002666804314140) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023575) (lf 9371954895824997842998) (lf 2023575) (lf 2023575)) (node (lf 139104664461493) (lf 10738565132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88521357615247) (lf 11275624488) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115489988768) (lf 7527136360068471586846) (lf 106115489988768) (lf 106115489988768)) (node (lf 12986944728738600517712) (lf 1135030259721961556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067180221) (lf 96766955749396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31339370061861) (lf 1135007172595253302) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 9371954888128416448552) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 116010289201200) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 6494001601647080685604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 1062952877159186468) (lf 1597579)) (node (lf 128104447385737) (lf 1144019866924638272) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 123157516910646) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820840) (lf 14966620196) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403045515) (lf 3359067) (lf 127555160834096) (lf 10403045515)) (node (lf 64325255864357) (lf 1144006672784883740) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 9298059832039456702516) (lf 114912858317001) (lf 114912858317001)) (node (lf 139654017663182) (lf 1071986467847127148) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3691241495) (lf 136352529055779) (lf 130855843250256) (lf 3691241495)) (node (lf 1414197356559417370) (lf 1135030259721961500) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 679963) (lf 9150512907644345892928) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 114358605185036) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 13423370312) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 1144001175227105310) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 116011094310920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 855774099891798052) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 11476967565) (lf 1135019269370642508) (lf 11476967565) (lf 11476967565)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020815994978472) (lf 1098994319367241776) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080497671) (lf 3260771) (lf 104466221613112) (lf 2080497671)) (node (lf 1098981675319574676) (lf 918833285130780700) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762974726248130400632900) (lf 1144013269855240244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 10738532360) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942537) (lf 123158389325852) (lf 14563942537) (lf 14563942537)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 9372081002112122585152) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 846773496498749454) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12148056197) (lf 17047249022) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 138549740404776) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 14161117196) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 103366039699506) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 11408965674) (lf 9597689991)) (node (lf 1062946280492531852) (lf 136352529055856) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405666967755) (lf 139651802185806) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 129756532932664) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288440841) (lf 3342703) (lf 15838576696) (lf 3288440841)) (node (lf 93696104730989123407855638) (lf 900825483422728220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 918834387058524214) (lf 1827033) (lf 1827033)) (node (lf 68727597867061) (lf 130851011411976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 9150395795362336374814) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980386013) (lf 112157702914124) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 103364831641620) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035927981061849222) (lf 864791194952532022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 9150449844055423057960) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 950350790772703252) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 936856485370658884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11342520453) (lf 3490125) (lf 11811618864) (lf 11342520453)) (node (lf 92487031301390908245950482) (lf 86867055984668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 7084369478396991160372) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 14161526846) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 3187075) (lf 127556100358206) (lf 10403111059)) (node (lf 66524816023607) (lf 112155823800348) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 7600959383852160712768) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498612) (lf 91268860657676) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 105014166282383) (lf 878301994170105896) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 864777997390446622) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 139646433362004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104127525053) (lf 97866467393556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 100067638165556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 1310803) (lf 16577847527) (lf 16577847527)) (node (lf 3227941) (lf 846770199440212004) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fba95bc4650d394a263b187610b751fde3fb928906c14ad608f926ea56715342b2884f115a240c1b0857d0d6a1dba958c0a902c54abe45b88b4a55b03f414252ab82a20582954c55f0f094a9e2fb85d30c754a96265857aa54709e485a52a18dda1bd42dd52538966494a94fc5d50e014a763a8876ca537144c0a252938ad24a4a94cc9131159495e2b49256a52f15cc1a192958262061a949c57b115a244c92bc7ef1222495a948c513249149662ad9258a51f44dc946c35f251722d4944c8b710ad223e92d888ea50f22b4942c91312214a0e069815ea50315a438a83370f21498e0869262a4ff15a438a83410f21496619c9258a4fb1e4493dc9111226213c1af527982a61d442b5811f04f20cec18d8847120e1fc40b652778e2a0cdc92f52558ada495293ac3a907e149ce8b5876ca4e3241c482526f8ad60cc40a9816ca4db242444884c2a4d722bc89b5269879e499e447886b920e21aa932c279063549462899250912323dc44852638aaa498625984fd098645dc89b525f8ad21d34917879124bb241492dc907122949662b4874d245e241448387f1122a495e0b684d90f214956285923ca4a7130c44888f70fce0582928c18f249f04940a2524d8bee1e82925c76d0af645ae8b58904a49304a40a25247818603ba922c6eb0de216ea921c8b70fed4906196816ca47f45b40b047e5920e1f9291ec55f0b1148ee39988fb916a22dc47d5239866a450491bc35f246b1fbc919c913109d48c6094872505dd48be3a6876ca45b053c8a0922b82c248a63f7922792261f8a912c159030d06be01c81ae8c0f10248af46058c0e181427c52238cb61a6a910c7250f45487e2d985b702060a2a90ec5b70b5601840ed521b8ba618e290cc5d50c71485e207866ca42b2ebc1918bb2a3f70b342f891faa3cb17f48f252138bee089a908c50f09f1483e27b8146a40f069c903520d8ca2098a905c64d2405205e2fe82172355201e02a8199100e072c2c78597035a47e490148078332201c40488ff12021fec40b81ad0b22480a904c5f70d35481e07e82b1234948163fe8901107d480e047822ea40305fc1a551ff8fbe237440051fd8e3a143c31a8744a3f706640f281c8a3f320543fd4865915621928fbd1cb0ff511062208544a3eb192433751f38bf216ea8f4c6a523d10eb61d68024a3e3022c05851ef834e16ac2d981df002a0a328f6c331065e2d4a46bc7fd11ae09c28f5c1a70026006c0ef85ad051947a6321866aa3cf175431d517f8096045a3a4c04b22fd1d063a084e30e91232e47788caa3cb019c0ef47c992021f228f1c8190f66467a8f0c5b30d351eae3d580068f5f1ebc00351df830603228eec6ad0c3d476e32e854491db23b48ecc8ef11a50e6e1bf8443073510fe1bd85cd097a0e42217c43f085e1512414c8ff1051475e29f844a8f1720b447788188f071e0c297878aa3ab01a427c51d386fe0e6a8e8c06d09f1473e2fb863aa39b17dc31c48638cd609c446b88d08f6b03dc43187b50fbe04423d6c649033a1eb28d5c06703b5235e48088228f5b022c20f866d119e1eb48d547bd8f7a235a8e5c8ff100d47260d0804d0bca070a405c8cf0cd91ece3d9880a9187167c3de88c2a38f0e0403484690c020eca8e2c2712387201c47f882083ab16ec01281d50b76009439391c182660bca8dfc809237b240440b482f8f6a20ba8ddc82911fe20f28dcc8150f8d46de1bf804d0bca0e5a3f0c37f009a17941cc47b982221ee43f0481591fe2052415c9011055113e0cf800500a209fc16281dc8893113c2968448a36b19bc8d9c0b1236323543e6c8ab0f9946be3e591ad91de21828d5c815045d46a646987ff91de1ffa8d3c5cb006a06ca8d2c6cb0515468e3e3885d016204341c848bd8f6622f42cf51a1902a23fc467519f833a01540e5519d8fa2034648987ee819f033c00980d0a3371b2c15786fea33346648cd8d4508fa35228cdc495091235028ccc49b091e120c6ae518da31a0f0c888519780a617bc0e5519597f62fe436e8be8a32708a411185d90c6d46460528544a31f1b2c2ea86f8a31b3b443968ee0a3170d8c437c8f511ee214a31fc8e710dd18f631f85a10c7946262b6850b0b1145862b79160a30f196c34e51858f3e1a7a8c1d17d0d3146068a5818d07e7056401243ed87e613841f6517f86fe17841cd517d8cb2195c2a2517b8a22051a8bcc511029145de4578627920e223a312c6270b1e1892053c159014d45d62aa84c122e7057c8b8c89111ee1f9a8b7c54f02be15e48b6c7e522d7241c457516987ee1082444c40908e51efe3df8888a2cf065453b51658a1215b4251915f0a5a1612269c4d909a61e428b1c56f0752100424f846ca2c30ea4238515f875215b4251846ca2bb15b4252855d0b09456e367828a8d43196c119469f8d4216ac34f51598e4a0d428abc513029145562b581530eaa05bc8a9c79122a31fdc45b891a8297054418d4141829613940a0514f8c9219aa8a6c5eb0c9a1a4a8a5c12b02ae06328a4c5d50c6d451e182835e8ce719cc33c85baa28b09bc24a9143815e03b28a0c56b029e44e289fc6750cf616ea89ec27905bd44ee27984e301060fba152c279054944e619a9134a1e31aac35390f0a26f159427e85490af544d608f816c8133026404e8544a26703f41445131833206ba897c043016d) (ReplayFast.packedGroup 6 0x23dc47a4875920e21d243bc90710f521364898876908b244c42247bb909a1eea453c84d11bd229642688cc90cf213443343ff91560ffa3e1c8ab0f85210e46e88428fbf23743ef459f91fe167a3d5c8ff0f55228e47f88d88beb23142fa459f9176167a450c8c10b3d149e4548526913f2294293489d9146149a44dc8a70a4d21de44f852690eb228429344db913a136a439c89b09b50ffe43a83fe8f8321cc1ff47bb90ee0ffa02ec7c100b9001e3dd80068f631ec400353b98e124c763aa815326394ede2f781cd833607322bbc5650aed4ed608f816d8ad605b22bcc5650af14ece00d828aa76304940c347958ad21e5289cc56b227149362b8924ca6c3144c9b052258ae64892956c1a7255948f62b8923c887f00dc21f51e583464792905c19d241546ae0d191aaa337178c8cd51a5834e4692444c56f1111456e0d3915a8d43069435041c38342070a1c9c37f07250e661bf83988da312e43684105897604120eec1a303b9077e0d181de8b1715b42c545898ada16222c3c56d0b0d16162b6858483b7068c0ed41d9834607620ebc1a303ad10361c1840c872b0dfc1ca439786fe0e5a236c56f08d916362b6858c87670e041d94233834a08ca237c56f08dd11ae2b7846a88e315bc23844738ade11ca3d4c5710f511e862b887a08f4b15c43d2428b834e0a2a146c1a705190a260d38288850b069c1424287834e0a1a899c1a722654ebe0949156831715cc0c541858ae606120c3c573030d06262b981888f4715c43d147a78ae21e9a9ccc50927314eb63ad9322a7570d1498348178346205a8aec50922b9452e2b9914a831b15cc0c653a9875613e29d3c16b0a46115a9d2c40108954e8e1a49294a74316b431c524d8e4649329cfc75b24414e762b783a909f1405615082a320294e6e1ed84f8a4db1b9c93653998ada15742528586a72f09b436051d98cda21868ec8860a72b156c95553858dce4e129c9c14f22a14e46486887f916e21fa936c4b30ab649b29c7c895121921ae1cf9169079221ac43d538d8bb218ea9c5c129028d49b63b6810d24d94e2693383c6a70f4bdc39a53858ab64d1a2bdc5650af54e0e3a8924aa70310042ae84a108894dfe479872ea6fb125c360537b820e05123f7c331120a132c3f75379909e0d829bbc75f0eba16ea436c8f710d94dd645c92ab0fdb216c3f65373820e4aaa9b8c2b702894c062b4875526012446489856912221e429b7c56d247920b6477882ca6db23ec39b536b9226244492d53698e3a4d9e3798742a4b71d542b4833d0e2a1e42423d25b108d4d962a7875502a20cfc949d29326c7132c2649152a6c31c743a3535f8eaa0cf496a535d8de61d029adc3010e1a1cda910c57306924882260c4b309814d660578162a5ff15ac97f47ef8ad60d8c4278853122623dc3f788f502da136439b53578fca21423eac86d11ee1f529aac619213d4d4e1cf83cca6271564989535184da427a929c55524a54d3e17e826b06c54d362898742a697068415e53498e8e17ec27c5347821a494a9a2c7190e854d0e1c383c6a68304340b0533f853605823dbc00711561eda99ec5d30b7549062b5870509b24904177533b820e058289ac56b068244d299cc4b3020e130a3e9c7e50fa5225645b88948fb7216c3ed533780d20332440c91311014cd62af93338ada06442868588a6631b0494288e0a65f149428b8160a65b12cc280810d0dc61554261532b815e11f4076532990b20d92472c8e711c94c9e27284f70e854c962b08780a517159494553238ae21c643d152bd8ac21e1a45ac8b5116e215c1b2528ba5164b72482c56b25790bb61768904a64349c4428531f8eaa4c7619f91538ad2454a98dd2f70e6549f62b4927ca6331b7c92553178c2a0f3298ac4f509e60bba989c0af02bd4c462008544a61f1504226523b8a0a44dc371923aa5b315942a6874d25b14c3608685550dc6494a176c90711e50bae17584f705d94c2e3f588b712194c263a886df0ed94b36966872ea2a7454c0b653078e4a4b8e2b892e2a60b12cc36e84c2a607185436053018e120ccc93e52ff82da48d691a8362a5fb119406752fb8ad21c24199875504de1e44919d23306c14be606a8360a52b14c42949294a5ef189c47952f58e12497a16fc15305bd492e2b285050a9a492a16fc2df106f0c6c41b92f3920e211a978c4b3070e12fa41ac91310694bbe94288f09133244c44c84daa5db1c7c39185baa5d70cd491bd23725694a2e9458362a5d3149493f485990b62162973c919110f239c44352e58a46058a971c75b0f454b860578ef6a2a315ac1a09150a5bf1b7c399513d8e1a0bec89e52dd8a0a153c2bd52db8aca1c343aa833d25b31e44943857aa5af0cbc1af52d584f2052a2bbc503092e15da969c5fd0c754b4604c8024a59f1d743c252cd89aa0f32965c71d0e85495e3a6927e917f210c2cf88dd117d489e0a7874d067e05849139256a59315cc1a192c700be062a963c57306864a5c9128157004945463a6915122694a964278857122622dc3f788b5254a05b23fcc85b0ff14b167e28fd3053e3e72961c7f305be20e647b8838a58319a489652bf8e361c5c2dd5151a2a249fa95ed23702d94aee4278857122622dc3f788b502da14642bd527b866e49ec9405233a46624421aec84f06b94ae62b88347030e150c3d15299a532)) (q (ReplayFast.packedGroup 6 0x20caa8ecc870dba3222795c1510ab6058a75acee31d6a037c795551b893a15f2a34c54f28d153de2a794f711895466041812922f1545e3de866caa2b19b48d0822eaa27205411755118e9a0cfc952925d0f21543e3f28162aa1b2444456550b82c254263f58848aa0f4a64a65526b8fca49aaa82c55526eb4dd489b550382a2536aa80c493015e237aa7fc6dd0e6553f62fe81dea9f7537489b54f98aaa44dca7bc8af0fca51a2a7ad2a529e749c43f854f18a164b2a96ec6d325b94c7e38a931ea7ab030c9ea54efa4e21db2a62d4c50fc553b605780ab071a219c00354eb81420092a74c8bd0f81539e2e98782a9cb174c3a054e38c16099c361522b829e48aca1b54e188ca12baa6fc6dd2705537645787e52729536e3f28160a9b3502c22d54d78a5a1612a6ac6cb0dfd534e97488aca9a30e0c2a254cf8bc61be2a66c07501dd532e2a48578a9934a6489b54c78dce4a72a62c0d1286d530e38e9345068a1d1c3d187a70dea53062fb9288a97f1e8c3d393450e8e1d8c3b094bd8bee17542dd54bb81a24ed2a5cc153067e1d5494954b78e121ccaa5ac62d0c6616eaa59c5db0dfd52c62ed94af8ca216eaa56c8a110ca0e32a55c74d0e121da439786a50f1d50be061942f08b152a631a8746a94f030c0b554a583f241faa51c8671009528634b86950b75527e2ee8396a93b0e1c08688e6a9171e843d18683065a522c22d549b804a52660ac80c5030944d60a79134a92f053c0b65495876613e2a49c38722194f0608f93c0a92312fc9e78426a2df45bc212548f90fe246a97bd2f70e5d52363a8884ca917222c3fc816ea91321cc48b54878fc603444409439a87205aaa42d32b0d521092a41c5ad0df552062f0839290970c6c425890ea8ff1014226547da2da15eaa3dd2af0af551e63ed890ea8ef0bec399547582520522a39c3a908d551c633993770f0151be03c812702854f163f29271278951b62908424a8d721ec4369260a8d3053c0b05467a55e15f2a32c079024e5102a31c4f702895186023945f8bc20e62a2ec0c302dd4f469e884c2a8b70e642ee844aa8b3019c0ef5457a8221e22405c59f10155156323884ca59b01d430d92cca8a71c643a35451a53215e2a27c75b289b1c643d0544b88b60364360544989c213d40a354478e2a4f1aa22c7bb000d510e31885baa7b721b443d93daa883144c0a3543f8bca474a91dc70d2475463e15d918f058550f627b8148a87704940a4543989ae115aa1bc33b02a64ed2a1ac717050d50ce346943188b6116426b942f8a4605aaa16c60b0d8550ae94288810e9a1a343c784d508b550a619694278d061ea2a12c7e502bd039e03880e6a8470d240c354218bee1a72934c3870aa249a4260541f81862342a0ec6830f1d506e9c78768a83313dc0c35417873e030c9f5886d0799505621285210ed1504e098872506920bbaa08c53f0899503e054844ca81b1c941a487a8a783054c9e054038e12500aa05c8870fe950269bb8544a6731b4c99c54078e9a1e3aa02c4d90e65500e346878ea80313cc3a353ff808200ec22453fd888a011c1cc531ba65a1b8c98d53fb8e420a0c36853f98a421e3a9fbc5250f214ba6068928525d244d29fac91524e24a929f9c6430b7e188433688a911914fc6384878ea7df0e141f453ed8b5a1be2933c3cf24ce12fa9f5c7f3110a45529f4c6630d7d4f9e3aa93e58e121e429f1c3a908d94f8638492d8a7bf0e7c22b53dd80820e529edc6dd0c2a4b329ecc50b0b1945d60999174a7af142c2c25177a2ee12fa3bbc7770a894f56068816aa50f4a1c2bd53d389824f4631388af0af54f3e43e8892a79b22bc2bc53898aa20e1c9c484c0a797226c48d47bf8f7e23a29e4c709278f1d343c853c5a65e1db29e1c6690d7d1c0e200846a8dfb1c0c2d286fca7831d5419d9152a77f148c22b53bd8af245dc2614105825604129ddc60303bd4e9e8be869ca68f1ffc89852dd8cc61e0a96dc75b0f494b263db88a0a58f1c943d152bb8bae0e5a952c55b253947060e791c0a4c31cbc26a83c6a44f1d6c3d0520387ee11528f4c2ad04260bc28d3c63507d9468e38e8744a32f0ea41f4406380c613e28c0c6630ed145d60968024a2df220443c516786f6468a8aac567274d244e2aa9346920f04c4963490182624b2247fc55b244d23de2b292ba91eb159495247b5852a1ed2227c1a3089d23be2b9918091cf12cc8ba48df8aca45ba46ec54924c1236628292da91a30cfc8aa41af8ba206ba466c55b245d23162b292dc918316fc8f448bb8336480a45bc1f5232d22ae0cc91a690b706448b3416f8ad605ba0e3c19b038d15fe2b2857e84ff067c13f41cb8336072a0e4c19b039108be0ce822e871b0dec1c6438f86f60e3a1c8c37b072106b60cc81ac836706640d944578ace115a261c4b3098512fe25984be8afb15942be47918ad21e420b9c56b02e505ae2b5816a82e315ac0b847938ad21e4a3c7c5690f1d1e5e2b4879688bb159c22e445b8ace116a22ac56708a911662b38458836306640d841ab833206aa425c85b1095204e42d8812913722dc44d47d9916e1f623f5c8b70fd521c645b88708f6323bc3d847dd91de1f72420c8ef10811ebe48087ae90bf240442f47fd92021ff2454c90111a121f6473887c8faf239c3eb487391ee21ca02ec8f700b9204647b881090f7) (q (ReplayFast.packedGroup 6 0x570e1f185d700820e62adbc4c322e24c4aa48c4ff292156d62e985db0e7d563607d809f00495566281958ca51b140c2bf500f80ce56427f7c4c709ae15e494c816c9fd7153c946857a9f7718c43a247a58082175c1f183968e3f3fbc7dd86b31fd50b5e971871f064e403c3d2802305ae4eac14690b4a08b1414822857ea96723944595045ab1e22ca807c32725c61c8c9d6900f208a56d2858c3b50c6d403e8079045834a0684007801d064e09cc12e825b0cfe02da807c32705ae069c0d08977201e42c40d181a703d24112858c1a7216141862ee85e10f052a4657a86171521417654c8615152140de00680b68f4b0c9c97187230e3e1e9489f87830dee40da826c0af189d40de19382d72756561c85a4fff88da1a724e8c2c3138303f414647a585ae0c9c971871f0eb61e949d693ab25da194432d87870f0615844e890b5051a006c00689c0944f07a40d649d1a33642d24bec177013e0322403ca590c2a289a16bc3270eb6201c3c382d704760dc216bd3ab25c61c7c39183270eb6201c3c3897b13a24eb490d9459209a40dc3c3906120ca0b5c7ff81e912fa25fc89f504d864e0c5487249d18346077400c913e92f709cc1b8480792f609dc19392e30e461c7c27984e30eb61e949d6855f0ac2274440381b5037e07048e9904d294256d425683e9233243ba826c97b100e06d419392e30e464eb49d5801903ba0dc411a95b520c2417482690bf059252ca82ec315206e417416b94b383e625faa2cc24b06e1201e4bd8277064e201c3bc82bc900f0c9c13b897b25c61d6c3d287830dee201ca2c865b04c6010c15d4807864e1d6c3d28807277b09749a5c2651663196caac4a2394822cc4515849114452cc624b848b1471290652b8a2709022902403c97b064e1e0c37b827713a21d6c3d292e304e6201c131865b0d42007c9764807a7564b8c39181d9275a0c9cada897b0f061bdc2b091d30abe0a3c38f84f309c61d6c3d28239016e007c04b94a1095a0fa440349d389fa4ef2403d199095a436488c9067205a41547aa81ff100d27462b0801d001e06840d2934b0ef2270605b826292f70c9c971871f0e0a4eb49d594b30a8e157c59885a90dfe0dc413995b713a627044e6897b2b7e2742adbc1a104ee54c2598cb31064e4392598c3271662438e18a9062a0c3438c18a9060aa0f1f6c45c5387831e061a598c32716620dc2806c4fd2a0d2cc619394b30ac2157c296875b0f4a4b8c391871f09e613dc27193ad04e608ec35091872b6a1e0c009800b003e028436986ff0bc223bc236847509620fbc03893ad25c60c9c9d58267296615842af85470e0a2cc413c85610abe151c9d6900d16ce2dac53a95b716d140360a9938719da3df480884fd12252cc65ff95c3201a2d745ad95bf1661570ea1b87f50fae2a8460295c1815e03c2adfc301215556f62508584ab77185487a55b9832a4dbaadbc10d25b956d6a738638a70f2ec460e8c21060e185c3719387021a2a8aa59c327275a52caa87d50f0fe156ce13c90acab630cec59d55af82a2244aad6d16d02c54f363f293ccab570c547d855a985223e92ad3c07f00f20092855c5050c2e4db42bd5011958e09e456c500d96be09e45b74f7d996a09e46794f798036045a7b2cf791efa40441508f649efb0a7c14e8f7c9ef342ac7bc82a3201956960218116a8b3003c00892ec82cf180ca2c415d82ba14640b355a38bf21ca2ad0c7a50f4e1c8c944559f8a9615e2acec0c7018a0092acdc0472b33025c05b5597813602daacac5af0b6a1a72ac9c5a30d3956460ef87230c061ea2a69d4d30af5563e47286beab1b15342bc451b8fea221c3f9856b01860e7c439851b08ad50963f880af0ab2509222ac52108a9562e9c98b5ca91f0fdc3468425291e1e3a37dc5db0df5562689f8786ab0f0a1c36786cd0f450fce30a9126831355c40c58189025e0fcaac2c0970199560e84b80df1e3d56062d28286aaff1884abec8a5100955ee29f8444aaf3139427a83eea99353249da55778dc63fd2abac5b30dfd55ce7df8f5f052e3e7296cc71525b155c60ab812b030d55be37388dca7a315249e8556da9460e32082c157020955ae0a98751106d55a62b095678cfe1e1a96ec4fd0aaa124c057857911be22bc29188770c4e109496e84c2aacb19fc22654ed815a53b2152d32d021a0a92ab1c4650959558601d80b6aabf0fdc22c555d84ba556e1329559813608ca972d2e508494c6e280931aaaaf14049865549a65a31a241dd549107650daa59d2e30eb61c7c3c294b30f0d55563738c78aaa74d7c979891524b520de13c833b106e5522a0cd4190b12138c27292b8a83314c4297834728320d1c3d153878a024e1c26155518cd2553e3a8876eaa9b01c41f55549823e552241dd24310755366a6c8172a92315441c39490aa971b7c9c15549867644f2aa3c89b121920ce3ff87ca854b20cc15255458dbe1b7465655438b5a1bfaaa0c33d067e2cf2a5dd4bb111954fe02591d2aa7b145c2bd553b8aa2130aa9cc3e507ae13e2a9bc5fb0bf213e2a9ac54909854f3e2a88425279e130aa96c54909fa54b2a73c5d529cd54ce0ce81aeaa6343f485a8299204954be2a4849d2a5554b638a952baa1a15e2a94c5730ae20d52a93c387098154969c7922eaa471ccc47d8578aa431c243868cf6aa3f09cc1324833912a) (ReplayFast.packedGroup 6 0x1d34b45571f868a4b1ab8ec5a30b661be2b87c2e3051904b617582f3025a0a2ab79c2252de608aa7c1c04723a53deeb8c970e9ed73e0c7b582911ef50b9617382e509f15c6e39287a6ad175a2c9e457198b4a16cc340548d8ad652326a5c5010a0e352ab8bd1c100495c563318260ae27178c0e15711867e31c2b87c5db0df15c361d88472ae171d6c3c3555b84ba1d7caad5709839e0092b83c903250a495ab82d16b25395c0e0df8264ae030cfc9f356ff82d65bf605c8472a8ef1c34a3b56fb870e44228bbc48b070e45dc2bc56f988de11cc1d484b0adef1b7436f8caeadeb176caae56f380c2077aabac5a32ae95bc60d082baaddf1b8c26156ed91ca2152b75c5572aa25ba69908360adcf002400580c8adcb142425192748fdf054c3f756e387ee030c0b5940b08ad5b863b7946d8a2e51b2b6fc6df2dbb19a43b556db82a65b66198969cadaf1c343848cd2adab5b5436f86dd19255b5664d86e31a555b4e0da8222a0bb0e0425b84f895232a4430d905cada3434486f841f1e1d5b3e26e84eb0289518e2719462ad9b069c0d182f0ad9713a425c828b05e12dce1988b72ad930fc41f596c78bae474ab62c05f007602126e7cdcf1b9a13e2b61c91525e60c6ab60c4b30aa221d249cc939127600923dfc92f125a009239cd55f0f7e1b02398c73109921ce2b5fc48d0c2a49a2b5ec68d0f2a4b9caaf548d82a652324acc2c305761b2c146495792ae2564012497192e225cc01256bb81060502b5cc3332d71497e384833924bd5ae638485510dba497ab5bc5090946161ab5ac333065e2b72b59c5570dba0e1c94e938f097d5ac62708586aa4f1544a934b73865e0ccc5b9561583465852abfc1fb2afd534e2a794d2ab7f1c34adf56af8aae554241bc153106d4d662ac9358a4d313fc934538989fe4e226a4cd411a91572624295c892f70c8c4bd49d38a92274a513c5c5144d0b7615082dc87ff0df41ff47c186fa1f023ddc37d0f7549660a79258ad2715c4b4956ad864a5a3ab55c74d250156f62fb921aa70f1574ade4409824a4e1a174c06b05d1029e20480a6a847142c9a241af8262508a0ccc199035d56e628695b8a833064ca0c53d78abe4f5ab54c75506664f92b53c277063e08b413082a704bd5a9609495caad470bfc91c56a18a0249b2b4fc68d08aa1e4aa7cc10d29f159e618d884925e6490c48a9678ad3b1fdc0b7569b8aee125c459969991ca1b0ab4bc0d10ad61d44937815309a22132b4ac2c305761b2c37c526da70a14949365693896e0e04289871909f15a464ce832f13315a3e379878293975a3c4e586dd13ad5a3e37186df14a15a362778544ad1724549388768a91f11eca4756898dba44a2b43c32306ed5a1628585898aba1622b41c71920455a06346834129b144563b28544a227020cb3d4f85a226424435491149edb3d947c282911ed959fe34d8472acfb1a344df4807900e295ab3dc37f070214441f7567982a659de19f96758f2259ce26c816cace313fc489566f8ae212dc1c0966d8e4a5992a2ec33f28b959ae2a495ad299559a62899368accf144c25b83810e3a599609484f8acc7049494d500da01a05b2b30c13105e5597e0da82730455597609284f8a45b04342aa922cacb71bcc862c513268942ce1258782a04342cc86282912041506e0da82bc8ca7571c34086530f414f0e2a9941b09850c6624a93c2862f0c642928316a88718aca2154bf8bee195c2dd47738a161c64a5f476b8ed6145c3b956598a1a48f2b2bc57d253205bab2ac9b7137216eab29c6610b7522de0cd88b6ac530d5c2b8857306a258a474056518ada13c42b984df032e0512b27c8b5226d59368fc95e0ac9717f40ec56498fba2062b20c2192c811f0e3e18802ac8f0f9c04241dd8bfa07726e2c0c31b89591619d8b848f5b17243d656438f1609fab20c5fd2c7f01840ee563d8c9208bab1dc68d18b958e630181d8ac6f1a34555563580ce075ab19c56f0ae62d2cb18c0c318b558be59f80c3185958b6321866cac570ce41a08c14ac5315c42b9962786620ccc5a85625a9722adab11c03d0109588603081daac3f01840eb561d80c2586e2fe81da9c07380c73b53c18e2a4f02b0cc5031a01585e2a694b8ac2b076c00c85baac272cfc19f8c38ac230d44177560f80a657c2b06c5a30465582e32495ccac130854b03c0612c0b180c0ed4e03864615b42b981971c05580e047822e839b014c0e65601887a558aaffc56f0ae21a7aafec64d045d0e6e2ee8047073555fe2e286ad0bd655fc0d655fb8d5a57e62f58620abef0154af855f597820cfc59755f380aa072aaf8c5f1039557be33b85baabdb01542f781caabd7028435055e9829e153c0af54cb89fa532aaf3c56d0ae6065aaf2c8a5101d578e30191aaabc300c40d555dfa3f208baaeec50d0b11408e289874685bb0a7481142db85ba136416d55db805644c2aecc06d00ce11b2aebc5cb2ba646a433655d58bd61714abf95d2a56f194430192b6aba700c489855d187c246daae7c58f0b2e19b2ae6c08b045d572e286819502890ba627b87a10f46180c17481de85131b2c1445599807656626a4cd491a8a11fc6ae4d4189223502ae4c47b0902350a6a0c485092e35026a4c47909163522ae3c6510d0157167b08fa5053a3f327c8cf91205a0a7486c40a7818a029aa04c5612811)))) (q (q (ReplayFast.packedGroup 6 0x51eea3d8856a3ff47fc0d957fd9d7e3e940f38facaff75e7c60557f98e0a13e2bfbc11f066a05c2bfac1a703460bd2bf9c2ff15a95fc647a835eafdf52cc36057ed86523f52bf5c1ed2c1d5fa61ac8fb2afcf034493757e58c2e09ac36057e38a5e1e8aa77c7510aa653babf0c83d06155f7e0839394afbb454466357db81520592445c88b0ff205aabecc40708d55f4e30a861b17b95efe48b97b990f61cba447d3c9111e5f02bdbd1c9089953fe28094feaf671b74bca57a7ad321daabccc5012ebb154c36e976705da4a7266bc36126ae058a473c0af070e239a1c4ccd707125ba67e682ff1849516ea2d844699af335c1c4850d2492041cbb6833102a60d8442887e5156a05842aa8c66ad7701fc08a8140ad670cd497fc11f25fd335e1c48cd718dd4be61c48c6e99af335c0a7854f118a22b445788b901a21f9442c833125f1554613b831aa33b030c62e4cd787122ad23c5d19d02dd104e0a9967887135e9c209838919ae0a3c1ab8c610dba5d743c592a51206243c06888592fa5335e2098cd68f7303dc3dc4413af4e0a3cbdf8412a1a70aacb084ceb8b4e009266bc389155d104e28297b1115e49c4456884501a215340a98412979f17140d943898a1a0e2436e8553253a240c48680d1112a49bcbdb90d287130e24556478b8fda243c3f1884501a2156cb51814f08270cc43a8929d2d2e49bc18e816f06361dbc36a86470236023c3c543898ab614341c484130dba2f3a209c50d0aba161c25096a3029e104c67596d919c92f3e198929d1206243406887eb2f71104e92481072f661f9442897cf18c50e262ad814f0a1a0e2428086dd24a6041c92497cd0a021b740a79253020e5a8c20996bb0ab65a8c66b8bcea6434a7466fc26f2dd1337642c836099af0c2499044138a02335cb598cde87135a8c0a7838919ba5f1467543898a1a51d492481072f661f8c3f387e50fda21b4428890f0b1a0e24a8c97db08265f645f1438988ea4a94038855b2f9e0e226afc26f06c1104e2ad95508713357c6a697992d2e141c1c4872d08260f3abedcbe92fb30c24bcc47b98f7220c2bebc5532fab1b7494e545d82a65172be9c14f0ab64be60b192f902dd5f4695280a9121a1fac79556db818609bcb6d56d984de030cb6c57cf84de0cc41b057cd84de5f2e19897bcaf93019c06447f78fee05b2be3c4f30f415f16334855b015e12540b196e18fd21fb443e890f2dc15f0e28297b0af67053cbd957c18aa6434abcbc90910f65e5a641d7bb19055efe17f92eaaf7b1d44b74876cad63157425096b10e055eee13780c32d395ee60a7816d02c25ede08c937aaf6b12842c357b38ab60582bd8c54d0af55ebe4538804aa471414a9157ad8dc6451a994d32911f95eae2ae95dcaf53118427c478b84fe1e2c11757a786ae0cac7ea57a5a616058abd1cfbd1d7e07e47d2548781860fdca438162af4309a45455795891a5e52bcfc5010dc65e7aabbd57715915e7e0a78912af3b1b8c608579b861242aabccc33106bd5e5e183918a97a7185c30a8bd2af270e1cbc957958aa20e1c30a9260af2714042a884beaf233c1c76480d31e8d5e3e39393a8af1b09bc63556fd81a2047c0a9833b291a05cc1fa96fc8fdf09ac30b83090fdd5e2e2ee8392a4c3141c93057898eb60d2c3d1578782525e16041917aaf07155c94e54058dee1bbc2dd5147860a054c1989147099624128a3c33102a60c148a38905280a214abc0c709283d5dfe1829300aefb182c369872ea68712349a1577b8a12128c2c25261897e224c313863f11e649828c5c6170e611cce8c58732a6430cc494e932106bd5de61378364a2d311f48b444cd81860fdc2ab856b02a60cc43a8816f099a1fc42688874a80b21eca02577786625baa1c4c7510662054c24785570ede240c486890f01a22114b4b887f10b205b40b79739063a0df41fc83fb06c2046c08e80d5045e108c40c83890f6153cea799436aeaf1b7cb7bc6dd181132f6bab96f719795dd628483a909460faa1d6c38107595dce3e880eeaee31f44076576f8bba174c1f453cb87ee4f2abb6c26f18e946768ce80ecaed752843d044cd8ad61332b71c7250f4113361fb80c308fa5b8c0b584cd2ed321d43f857678e1a0bfc39957658ba618dabb1c2c30bb65a52bb0c6dd0ed95d7e443889eaebb0cc4618575b808a5c4aa41c5a12905212e425929caeb314e42395757adee1b8c6be57558b4e16bc31c57258b425c92ba9c5af0b721ca482e51158b7216d41c19114aea3169c2d78636ae9f54dc31b567f8b5e0e042da83832cfd16c62d485b10c715d361808c84ae97025cba3574982520bcaba3c05f01915d1617982eb0e420a2aba1c27306ed50fe026943eae830e541c991b70082175c115489d90e62272b9fc5a30b5618e2b9ec04903855cee1f3863cae7306740cf8320ae6f06d416149d193a20af2b9ac09701915cce07e828aae634f04642572f83ae07640358604a1ab1aa486a40a5814a08caa5ac1a1034a096a213c22b296a5cb2211c4230a2a109ab96c22b044617f48a4572b84da185c3615699ad32242a982c1b52a3d4aee1ef92baa1bb09b45f750d38a024c1283dd07b21ba1abc86957298bbe070ab93c5d5290618e2b92c5ab0d015c8e32a823289cb138c27282eeae13139427182f12d9a5c22b90c0c308ad1beeb8c86faad17) (q (ReplayFast.packedGroup 6 0x3f547ee83671f79641609898793207150c0c659018a1216121d6c511075a009403d83eab1ff0d1c16b58fd90ea24543cb58fb80be5612c7cc15703095dc6061982b2ee163de0ca95dcb1eb2204068814f28715af623d96bcab573f74ad58fc29eff3dfc14e829721593dfe7c382911efd63ce07b810e9ec33d8414b8fc2b1e340947c58297216963be76b83c321cd63b61589132b1d7101c23958e984d209b461958e7802a006c06658e582ce180c06795950d3e1a7491085a32511638e35686b322555c8eb918264b1c303ec0ad58df8d1a62e257fc5490a96153c57f58dd8342068c11158db84ba1e243af823299cf1f94457857c9957339c65592791ae16366605956b18dd595e0a79656b1a762c4a83d50701d963268e58829039a166413f52b9868e63243c698d315424ae4c6a8c0f0a0a156c0c79463020e53742bd52b9831e049495c45778a0a18542bb88fb0e5d635e48692af299563560c781250e324ae2c69cc0b2832304ac68c513319f05240a2805f007a5632675c1a119d6070ac66c03f319717640e158c985ae30423bfc4bb022d1dde3bf8776b18f16e4008828b022e518c17758c58d960a1ac61c153023e0cec0b953cd8aae02bc9e68f2aae7b0ae4b9e485f8b8622dc1c6885f101163060508232b17f121cc425591a65a043444b87ed02b9403e00580cc825f5644807812f0319410e13c82f9208562f6c0798ba92231d3419c814f0fee0d8426c8910b17714142bf58b991024a149fc58b786860dca237d13722d64a921d8c46b08de0ec4064501783f6574a802d005202e07bc7fc4f679ece0a6c80c58b58c0a5252954c75b255162ce092818f22f15a3e194968ea32f127c8cb58b18a96124c2be4f979f2e438414e9034b15f12e4380587b869a62b2b72c0832dc961e639287a8a7f3116c22c84d527f1603ec0788aca90b121cc1588ad30f261ea22ec17102de135c26c85230a4a1174973879691170fdc23e80c30ab202bc0a7816b11161fc43fa88770fae5212c56c1250322062a8b3c5c9083e459ac55c3c30719340ec248d03093634bac54c51302524ebc948871d26c24b2c90382212c3a0bc2c53c33724665aaac52c335023e628e0a787f6b14309bc45a951ab13f50dc94c97c2b13b153c46c54cfa99e0afac4dc061042a076ac4cc18f025245e40408900b12f153c2bd5895a2b61e8abdcc54d0a0a1c249e4952b2d16245c35897b8b127054c198816eadff046427a96fe93bf277cc48c1290e3a5b32c47d5c30899623617b835ab11718bc3149288a6c7054c3aa93630afd622619f83311a4560ae44080d13055621e13494ccb0f715f42bf851530f562162a6857ca863030c068888130b20cb43d386832861620e243940bb0b222b4a055833802e0074064553589fa54d2a93c4fd3065352e2828d4aa3df13fca9340a58cbe02928f5c2e323d647bc119544b8912512ab40c11f2d0156de2aa95b6a59b141c96653db89fe4f6a8b3c03322cd146e241851aa8d7141ca35526789fe499aa4ec4ff293921ae23b886a8d7b1a0c35e588189aa1e5ac3fc54d2e0a5ec2c3ec2af283b1b2c380540184da186407783cd01720e7426a941d08e513862709400acef054c94280d10eaa59dac30c60324455c8608f9860a817030c24396730afe146428a84c702de502cb9057c981425f22c3dc4cb111561e628c857c9117030c4458458a85f030c24396730afa0cb445687a901a22204341942eb0df0cd46114cdd99ba22e2974d2e930dd61de10b8274b0eb01d49a9528d89324a32b39c4870afa616445649119222213a3cac0d1250a1e4c3ca85252ce554f62f1870091ef0ce4427885711ee4a14957953d09a561ce17b927ab0e31c6c3a3586f915a15f2c36d2990af961aea21822ab0d318a43a3586787060dfc22658658e9a1dba7a0cee901be3d02b4fc79509aa5a7ab86c4012e19618e2a685491b01618638a9152b0bf153492b849d28cf519c48d585da5423eea450c6d90dca2282c2dc019003e0e04064846cb0b3220406880c3277f05c40b784d7277d615e0839786addf1414b775579810655e2c2ac119028d55e62889579028d614e0da8bc0b0a31534984584f893a318ac26d7871879534625b94d0a3170c248c554cfa99e0aeac25c49d0afd612624c849d1a09611e300869cb08b185435c5843889a112420084aeac2304a4b0858418b4e16e437f518da31a44a2c1fc54d245d60f625c86fea2ab030c2439154ade3069cb78583b80f645eac1cc40108dd60de33f8788a8ef1b8ca3b56ef8a925bbac1ad16b0edd60ce2a484beb06312ec25c828cb05f030c66452df860a4b7ac16c071028d4c462b79310a867030ca19582987f64b22a17d829090e50bac15c0c328614fa634193e8b053135c22d48c38daa230ac13c6dd0e5d6096200849f28e5608e39283450f4d50e61fb80c3287160661808fccad371854b4d55e9b0322452a3ec54f28fa57a297bd2f709854b46275812725a160861d784f8a87b138ca1e535b8c2e4d6ac0fc68d15c5607639b872f05420582c0dc3292e6d50a63829428b0334bcc18e58178bba474ac0ac0fd3027012408b581186c2213cc07d2852d51603603883ccb017172c0d65149a49a5d948a48780b013012ca2f5807839e01bac02c8f506c1600e24b857eb003229c407537d8c2a4df2bffc33906bd) (ReplayFast.packedGroup 6 0x1d1a81cd04903f640e2a60c719325a53043d15a058fca4d62d01d1c7031968062b896392e5e14eca2659ff80960e520ebd243286d06260ec963503ae16bc0048188b3fb007c011815b29a167ee9af815110921fac9a059718aa265c2cfcc559290d67de38a811f066a1d5416fc27905bd579614a990ca57710dc95d46258a8a1d6c8c143c58d621cb41e282090c4900a60148076a33f17bc31095e5233d67d64518692b3e70b240e459f1a8c6408acf7c0fd022d632607b98c8b3db0b1414652d3842e4b4acf5c8670f8a01daccbc5ef332d527e020949e9f5f3ebc7df59e98b661c02cf3c8cb103167962e591a123e9535eb5d8024a9370494b5d99910292051425580790226526a8a9c4d1099e454a9fcc7f9123a1fd444380c30d1a4fe2a39c5090946535ca3944d3922a1fc43aa84d324dd4efe44187f1277d678e287871d295167862e8838f2947528c0cc59df902e1d02ceec0670199676e0d785432819676638e851326c2479c3a159d78e4a0bca9bcc3392cee4de291ac33105fe48d4a1b4173823e1c541a08172b3ab0e7c241845aa5af0bfc96b4e219c6e38d41648e20b3a71aa43598e98a7f71d749fd53d18dba4f429c8d3910edd674629193ceb39f004c05b59cd83264dbace5c48327bd45a62ac80af22d14c2e98588ccb3930344a4b59c78fc61f9494288af0f2213242bd59c5a27e5a3ace1c329057d6706038917ab37f053c19c81630fc60344942949709b24f1acdec14128c60f9c81152698e824d343059268b37701fc0a359b9820e4c4acdbc8c5061222d2cdac0712881541ea83857cb05b60b407759b3817203540c6832d06c1521e0a780af08fa521acd8d8f50fc566be32c840cb35b1bf4870576b8a1e1c649a287470dea1bb4c45976ab357143c3a359a98bae1cfaca8c5a10bee6542cd3c1232535515e2b0867f28ad66962b09564b34710dcacd59a188ca1a7a99bc125266d5cf62f1973cb33f13e41ed8148b33b1c64bf19188b337069c0d182eab157170cc55590b8be21934c855999a39620548cf85971175665e0e595e50c3d66562e98680861f0a5418759938aa61b7497a541d8e3a144c9b087430baa5072cc8c08322f1663e091811325356636b498a20a4d3518ca1e810700e249a29cbc617272d538e19296ad0e820ddc33194e2ad67053cb59598b85fe49eacc4c649011602c4cc3d1b9045d2d667778b58b30b12e4145598382520bcc0a4814500c2588acc0c70d023e0cec28380c302a605ce28d817296db2d7413c8b6cb2ff09b46894d618dce3582bceceef16bd2d665ac8b609397272cbce4eef9dde2eb43738b9a9ddf1b7c3718b9c9d773bbc0698ebab08f0cc41978b3ca13b18f484e51afa35e02c25acc6dd16b159b62b8966c80c7049c03156d5adaa34ec69486e719315e7652689d50dce29a2babc6dd0dbe2d6265eccbd1b2232ec3738d7aa5a35d5cbce8c66a4fb2cfc19d8c14a42313e48be9846a1ef04a4092834aa1e7048c968404f822a013a878c339029e1d3493e84d9120943b631d86390e3a4842875d0ed21e243a435290eaa1db43b487986b121ed65f636e92a5271e5f02cbdd15118dd65e6864902503ca4142cbbc083316565d60ac8184af7f1c24bdf9700a18f43f439690f4a02b0d9c1b58fd49f033e0480a90c6b12b0d143929895246165ce2b883450e4a13e429d87a2b2e3123c933c38724cd53661cf848301865362cb7d0230baa4312cb6c2f724715f9e0a793852682132cbf387e2a68315549a0582b891260aacb5c5130e3204942b981912bba14ac297853109f251348e38184b2d30644c9059678a2652a28ddc17f019d0c3e18791bb3219073601581cd23ee44c2cb2c5cb2ba54b962ad80af30ca24343f5887f25c9658e34684890e9a0c64470996191024a1490184d50f1d657e3848576b2bb1c74177595b82520bbacacc6df21c1655e2ae97b4b2ab4a449d7803d022d654e2d085fd32a31c043a2594f842e586aacfd25d2d5d45ae8b5959eb1a363440c556798eaa054c19f9678b29b144c094871d0ada53c40ca96a531ee648481193af240e14aca9c85d52a6e0bc410c863ab297045c0a359498eaa0cf4b61c2792d86496aca3c75102956516866836720fd650e17b835ea7c314149f0547ba8f60d82ca0d2a5020e09dcc9fc6d3058164ee2509838a7470984159825ea66f0644286993b3159161e0c8850d026215b43928349035e4e8cc5692250a7a161c27c8463266d64f603681dab277633c0c35939845a097a425c751109548769d792910252144c38c875b268a51349b086eb0de2481c2fb85bb05e2086490e53f78a0a4a1cb5448f7909e23dc47a928509924fdac9bc7850e821d0c2fc9376b26b049c03d9178a6c74d8cb3b88ac8f2b0ce43ca9378a5ff0bdc97f593389d613740a359318dea5392c97c0b3016a0092a56c37b29595fa67e797e91f89478e8f188bab25b1c643d3592b8bfa46aab29c4b7097214e429d9652b2533d7c7e982a11f89649e2eb8398ac071924b01592588320ef41c6592387be0e4ac90c50d0b19647ea9c863c9f5f3f3c18a8faeb23b04a4c8dc5112f1d6466009800b0109645e7de8f3101aa3bdac8ac6a92c59644e353962cb22300d401c8f8eb21f03dc088590d8d8a09fac64c2c93191203e407881f3217072c001822eb213566cacc83eab20f))) (q (ReplayFast.packedGroup 6 0x8b4331832304c1133e9778343068e0cb42a68751099e309c63b8ab7093a15f445688af108a1f94938994725aa4e5495282771826041c3698323057d133e1a192ef2632133c6108c731562496c48a87e5024a5f7c94d44cfa5de0cb41a18751093a4d4c24e87510a9a15940a8857d115a22bc42292852d3e1f9493899472e72496c9e387931e564d64952876f0d8a265c26787130d0a02ac2e394e910e94c66977876906860d1c196932f29c61d44a9593191faa0c8c609552b8ea2153428287092f7254ac36e984ea9c70cb460f8c71155e5b0c605944b86463f52997c769068e0d0c6358c2118ee627455852ef8ed20d0c1a392ef18d6308463b8c6318ea4cbc6398ab133f6303419296ad0cfe313c96e81072cc54cbe2a488d918ed4bbe3b48343068e4bbc6138c7118d231f424e84fd265e31eca6588b110f64d6c5e08343068e309c3b48c7118d213f4a6588b110f651dcba18c12a65f0d1c3b48c71093a0d0c613832d299622b445788b3108a1f94472948f18262adc99792d4a5df0d0c19692ef27863094a258c66a91f1bcca71544b8eaa1c5427e952ea7870c9c7ea5353955a54b4551532f821a4cba977c769202a31bc1938376987714142808c6090ff0e7c1d094e88ed30d0c1a3832d25de21fc284936f0ed231f463a8c2527ce245c43d8c670a024d6c5df812533211da69778347065a1da463b9a4718c51da63a8887f26a64bbc1a183471876309c6348c550e1a14042a986dd0cd24f0c3b48107121a242444a887b097e4d6c39783851782182cabc4c3ba5de4d4c19693c9122a49c461d855327ea1b74b458669155130eeb578c4a90ff4d4c977887f068e0cb46208c4718764f9c48a92712b725abc622535390fe4e649a995b918894d4e196887f068e4e6462392ef187a4fd455352ef90fe4bbc2ae93992312310a977c87f06860d1c9a9875525de512c632918927b2318c60e8c3d18962ab42a384a30e2a19a4057948f18ad512ece6925518cd4bbe1a3887f26a60d0c19684b328964bbc38a996331fa67366218c790a126732c7ec7550ad2462492a93d9156a151c6228c530946054462e868d07ee63f2cb1cc7324aa31d2a25c4b3068e21fc9a987550ad2154ca258c4118e6313c9ec8ab10946054462d83f7109a5ed63f19358a8970d1c43f935306860cb4bda8c19187631449ec944b09465b0c34f8c49180a1a3419190faaf6b1d5443f8343065a5ed43348aa3154e2acc38a93d909462aaccb19a1b291d5ed63aa856902a25abc4819285109a496c3c983f7182e1a0ca398c1aa6a715d46348c77188e31ecd208c5509664f643a88553092a19a455b84a302a202bc62f88798ace0fdc426887890ff15d41a39a4d10fe31dc24d935318f669048c48ab70aba315433480af29221b4c9345353868e21fc63b9a4d316a3154bd995b918f94bbe6129255184521fed268343065a4d4c610849b2b7230949778c2323122a8c2ae8c192d5e19a41c380af121a21fc21152efa7921c249779826a6a74d4cbda95b918e95ed69a9925b349a0cb4bda8c73348f4fd455857b5922a1f948c48ab10aba0544ae5d359189d4d4e92d891710da24543139a4d09fe0d1c1969a4f34a61cac30a81252b721434ae5943b020e01c424d91ef348e4d4c2ae97b518b95d0e1929742b4a70494adc8c7923124a6c2ae810723de314ad27d25b122e21ec38a9a4d304e693448a8627024a693c8f79a51820e572ad27c32d349a1a3ca25582789fe1854c13544b95665a14554468f89362454938855312322394443891710da4bcc3aa856909fe12cc0a89947254a5ce443a96af0ede0c7436286e506fa191c04a822f1032207445e83ff07421a3c307944b26a569361a1834718c63074634925b122a49c4adc8c672d5e5eac6255a4ba6b2312a757c0d51d5d69265538aa9070e2ab2807c1170012403ad23cc5518a2312c4478c52a7eb4f2436e93f4b48b0bec86454db82a2153ca6d5a43af6213249e35a4198f631c492a8c7cab0356040e15a3fa16a0b248645a3d83ee4102d1dc7410e2e1c02a7ec22329fa08aad1cc56126215b0e0a887552d8565863469960a46748cc92d5a37815e52421aec26f066e5a7c1ae51498eb64522d1ac50b26d111561cf84810d1a11549f8507983ca41e29fdc6ef27f568ceb3b87e3255568c619298b6b45f1d54d0f540f8cc6503ad16d99f0e8968aed0998b0ad670bfcb595a298af6132c9375a2589126892b4fd28511021a34244969eb44f020c8ab5a2586721172d11c47b0cd21d34c32868d32c2240a43cc8790849551eaa396aeb443041ccbe5811824a0d340c353f98666604222ec68d27f2030c22e52e58cd212549725a1fa4661e4ad0ec33306c147de8fb95dab4370354b5e451f8a3621cc28f94a6b363053ccd89312b4330d24b8d576982a65da4c6158b58aba63da771c0af1dc5505e2419416afef1c34c5a97f6aa1f1564057814f2a1e44e2c5ac11f0a35542e8e898b4a6bf0544a85935eb42f04344e95a15829e51a4914816cb42745b49ac5a11a26a6816d0287f0908f0f9c25847978e2a1d549af88470f2d683e1789a0d8432587216fc11f05bd63b690382f09f571b2cc764f999f5607fc7cc513b89ee44ec041874922f5682e2d6872734130a2c17742a58dc60bec15258ab805a62aad03c34505e5412638c850f3116) (q (ReplayFast.packedGroup 6 0x5d0c06586a312e212bc4b18487148125c604186352cf5258e7488dd52cfa58ca4aac32d134a0044011801f003225544f94957934a116c482897113e6121c00885b50046007c2d780191842258c4ab98d5031e04944fd869933221a342578fe492e316e401181292cce1c741778e030515257e00f8019031e0494066818a920b144c22d89a5096e0e044828a5713e61224b36974312be29744b4832d08b9241628989a50022008c00f8019120a257c610897f091209b44b1895731aa063c092943b031627ec03880b90d1a62e4bb94963a816521419f8683325a27ea4afc5b50b7216bc2d381290e3a58541794905934a0cb4482818f06d2257c73b966692bf0044011801f003230844ab84892815241619689a50022008c00f8019120a255661084892816133c4ab49058b72008c2d780190252599c38e929103b60bc414582a91ced220ea2894968c4b633449f85551489149e10181f1208111e60a981511241116e0ad89a508b6004400f847912ba04940c88933331a05443aa85271b56280a293c47912ba13360c897aa88f315b4b3389e302d2030cc6184791432157c9eb99fd08ea1d2c3ad8a2102e6285223cc7510ada599c4f180c331861fc49388a15091205cccc684f7269a2624499445b8ada599c4d2801f003256e40ca98f70a62157422d847913ce28fc4b1833b0196030c7968f2f24f20d9cb4389c688f326940ca992131ee14c422d847909660fdc23a855d0a8e56e42b380110046007c00c80b701961334490897102a21d440578527113e1fb443e816522d2041c1c399bd12bd1336266894b01863b8a266c15307ee159c3a896c111061fc40a9943888f363dc2a380110046007c00c8939290e259a22dc01f00320494066818482e71fe448e87f5110e1a3419f988108b5056e0b9815b08f215b44aa862506620d5c4d2801f0032599c4fc855f33fa032c3ad8f5082e7056c23c89550c4a054c4d28567023e05cc1fb890522724c7c26687f0920b67e44a54173823e05cc0a983310fee09bc53041738ada054c198855f33fa1d6cbdd80c3147229245339a1b09fe05ca266c56d0abe67f43a5875b2d8229520adc47912aa18944d284cd0ada599c19880110046007c00c815b0f7e156c48296930232525c3f892712846262636992a4920b1d443b3856d02a6159c25b911513f615748a983f713cd133623c89550c4a269426681530662008c00f815b2f76047c3a887670ada054c1bf8383096e250c51c94a70ab615743f891150fca49c4795942301521b4c8c0844c88f311e44aa8625127e262448289f2931316e401182c5286e4f04cb69239051a1fc452e89cf05fa1f94938965b1312296c0da9395254a041cc9f495588f2269466f89551fb6295a82ec6e724ed3f6e4a19a41032249547ed81510022007c6d597ab147136ae2b3840f07ee15649ac80af016e1f8c6d5884c9fb71d543a88a6c99bf0ccc1979a4127a125562b98479134a16d42d79a412cce1a644aa8a5d13e6496c476c8ed123925560c892550ae6599c0929a4106ae337c536894f0ea2156c94d8107272a25543f287ed10a2243c1b086a90edd337e0c885732cce69041ab868d12ab0d347ed462588f20d5c4d28011070612dc011801f0b5e00644b4856d2cce255c197896b12aa157c0ad99fd0c4a1d6c66f897492ab11e44aa4cdf869e1a3488149558032007c008802312e225a42b6966712ae0cbc4b589670aa616d42dc8cdf2d5e4a74c6b86d328461d92476c8591abd11e64d2905d08f2144c00884b700460e0400f801911da25cc4b39137115a4a144b5929312ea59b49d6965b12ae0cb44aa82f7251d4a4e199996291db4a4c4769693023249bc06888ad2a194a4e19889a526c652e42428549149123b60a983310aea2414c7e44798e561d442a688ed2c520cc40a9929308f2047c48289faac5323b40088023003e0064c5f8975115a4a1492d8957120b58a4b3348ed8e321534c5f88af24e24a74374c6d3269911e62a687510662054c482926f0fe203449799271115a4acc18d831d0ede4a7489b857d0d8a0a5432485c708f21ba4476866ca0bb690482e550daa1a63362a78549319954364d284870af941764d285130ae6049482e87052cce67344fd89eb0eaa0ccca869136b39b0044011801f0032691c49c8a550a9e496c48d92af339a15f2d23c32f226e22b445c928510b2496c1b0826f14cd6906092969282fb1c640be984eb437457451551538666134c8a98874b39b121452459638eaa1a343c958fd94ba2954a6489fa9ea3030c1a78f50a7a329744fd813127a1635e4b189692c521574cfe58cd8022008c00f8019127162761a493acb0fb1b4ca11417da75a05f492a53d18e3a613a479d4ff0dba53bc47953058a0a4f4280cc75b33f93db61919304852f3d947b68293052e4062c27c56d0a164172befc21f31995ee62678372ae871c74b61c57302624172b45c4ff270950960a79425292d55e629d853509f154be294852b2a6d54b632185cb0cd646a4aed4d6f9756030c6b7532b81861f44995552b8aba1612a71c55f0b09531e285873ea6a7178cc3e532f86e20ddc98cc17f2e8d133e0c784cea5df03547a649978a9a635ca6344cfa5de1da41a18347065a133c60f8c71202a2abc38a875102a2156c9e396c3122a302c3f292f324e23cac18e876f0152) (ReplayFast.packedGroup 6 0x11e42a789a506f214144d984850af222c443d88ad01a212dc1c0896f0a2259b44b5943726b624dccbb898f29be260a4b7c9a502b611e44d9848508b625bc2ba9751095e43a430a8a2f29be28924b7c45b08f226941bc89b3090a15d40ad84b70702275425785112cda0c8c4e5938314a225bc4eb49d58b72169c37c83231396448222dc9a508f226cc24283790aea275416b89710ac212b422d49d5934a0de423c89b30a9e14142428579115a4a144ba857502b60c9c4ea9751095e28c430a90e893ab269423c89b30a9e14142428579115e1f940a8857502b6271c25685610cfe4ac4c3349c78a220dfc1c083e907d6020cbaa49718ae225c24bac755280524ee4ba88ae88f326bc1bc815b0b72169c49d95b908f2271a49dc9a506f22754adc893b14a205442ad95b914a20654c7b855d1bfe273c51949d586f22754adc85b50b7216bc2d3965493ab16e40ad85a706f256e437c89978dba265a4e3c6f9132f06547fa49758ab60dfc1c187e524e2058ca07876e92e749743b74971b1fe40624b7c2a513f125ae4fc94df13d524de4b994df12cd247e1a38408920b1a0cc11473394aa1b74536447994921b74530436384de0d8a1bcc91f06f226740ad89a512de27d449b855502a214041bf838308f2295c13793f914ba1444b3789f30e1a0bfc197873319ae1b7405480af14b6669451a4479926e15540a884b30ace12dc1c0850908f22414b368a67132e1d549e596a8920b308417f930114ce25d44b581510022007c482819114c24e643a88dab147111e6284893702a214049868555002216d400f85a704de12244ea847912e2276c05789c719ae0cbc4fc49db8a0228fc4f386dd131b1c3417f832f0e6525c613793f9002216d400f85a7131a271cb37897088f3004400f826f0912275405b93f9120a11e44b889db032202bc1948ef0929f0cbc66b4937927e250c244826f0b6a169c4ea893713f6253c4a586810dba4b024a7c48904de24144a783332d3e1a3447093970d822494305911293f7122428080110b72008c00f85a700321b4c37c8905129e0cccb4f868d11e2223447093972ece54ec49298570f7d27d649d896f123e0de44ce815b134a00442da801f0b4e05445248a4504de12249fc8a5513aa28cc2ac80af138e335c528832d065e4c1c4f549d58a120dfc1c183810aba129422383e907d61114baa822104b242024e3c55b0ece054420780af0cd2273c05b86811b6d265e52b915d147125c652e915d18a925be4d4891f133a0de44d280110046007c00c854912de250c242826f27ee15f44a788af117249c442c97d512961d6c4b887bf05fe0cbc1b149718e4a26942a4942f12425654a06496f8a92054446293f729be22bc3f281630152231445c885925ae12dc1c080af12de26344b8897f18a925c61bf838312e255924c6c4b7070229b44bfc5112cd925c62b089b892df0dfc1c189f9334a279a48fc379133a056c4d28a4d123e29642a48a5f090a15f445688b9250a21649498a6b0a2259bc4fa832f1abd247e0ad89a5133a0de452f894702a2247c0c896d912dd247e4a38011003e4e6451e8807816e4b823fcc55b272a1fb4487929c8c1f1d54199868d343d11fe2a792aa86f325c41bc8a23094e11fc6a5815b2ea20dfc3078a2b14ae292451c8549070e45dc883872d219d183e4b883791446129c23f815b2ea2267c1bf8615220e268c1c389a886f325c41bc856106fe0e0c25787f888ff056c4da437992e2056cba889a506f211fc4038a59123e28b4c318a69149a1214aac8751132e22bc4ea87e524e24a743b786e50db219944bf86190c1e1a944c6859f036a1fec0d69595206525fe1bf910b097a4e544a348078b72169c4b8815b0df25d444bf880714b65a24522497f92e226940ad847f2ea212144bf8a2f0c2a12bc88c497f934a056c4b8847f090a352c2a68579115e49c494e86dd135111fe5158a5f14ae2984524847f29961b74a7788ae92e3056cba8899d134a25c44e3897e93cb185486d49c78b7212dc1c085a70a1a2414b3686f9138e251c53489f5149a05442aa832f0966273c51e855d26665eec4b749cf8ea2159c1fb9546938f0e0425b850d2cda24144e38a2f13ca5e6451249c78c2a271cb4489a8938f24144dc497f896e0e045158a5f0a0e1434482966d14c23084bae8a4892eb250c25b83810a1a59b4b518c2092e326cc0ad8971136911e623c96d912e925c64ce815b2ea2269497d8a310902185488c90f5095609bc2ae909f049e0934c3349698666664a176c6dd29fe0bb4952496381523caa4afc3493209255e3b6927126fd24162b8855f0eb64cd4cfe47f98cfe1112351c349244204c4c81445ba1de0da47f3417381861d542448172852f0a5c7b2829505323d9a0adc15b08b6133c4af445b88b6189435189a512ae258c3518957120a116c31289a5286e1fe448e925b2ce629724b1c96912ea121c4aa49578b5e1a8c4ab90c50da61c6422d8625134a16d434e87a7065a25444b19673127d258ea1b87f124e24a94b398a5a92af5654a27490586760cf44ba415b82b6269422d86a3120a2574092998d141a121c3128955a8ce496a482ca0d090e0ceca0546a38a26116c0ad89a5003e006435189e32cce5d0c4ae80cb032e3712351c51308b626942da84b70702007c2d78019120a255c4aa966d2cce))))) (q (q (q (ReplayFast.packedGroup 6 0x66a20bdd4a1289d03b636e97928023056c0768011134612842ae858b02b603b400889a309420644534401182fa00441f9831901da1c64c27817b133e169c4d4417b82b60dfc1c1801f22be5dd40bd97468b4f26cc0be89b90cd2169c2da840f0d020dfca49417d863203b40ad856f0abe1d6ca68814d0b5e1c649eb817d275a613c251895113520cb408c899f0aa213fc0b683870fe2189cc3e84be8b5f03b44d985af0b4e26d44d4880729c614243124807936a26a407689b302b616bc2d384a30c4b267c31b8615070e0dfc88543f3863203b4b2c83f3002326d44d989b90cd2169c2da840f0d0203b40ad8011003e16bc4948f1d094602dc4cf8637015e185479043f3936626e433485a70b6a103c34080ed02b60dfc008801f27b226a42518929016e267c05783871e310c66076815b07020e0c2da85af0d3611ac25089a30032007c6d580c900220644403892881db26cc0ad83830b6a0e042d789170632189407689a3096211ac7fb869a81db245c31285af0b4e26cc18c899f01da26fc1f989b50c6e18540c78fec87e726bc4cf8a67115a4a140ad856f2cce496c4cc40ed8c4a03b4d2089b481db189448b85af0b4e26cc4d7849d0632267c53388b11166239449d872b0c6e24a44cf8615135e63fc4dc854d099e16bc53388b311ca127407686b92d361a0c133826d12f2063c1b7871f33b60954b7940edb1fe26e405c84cf135e267c53388b90fb622bc3f2849d02b60dfc1c1866312c611941f986a901da02a4226853108110fce1f9899e92c7198c1bf8963089124ee6d598ff348226d41c0815b070611cc341899f136616bc2d3872b1ead18962d785a7136626bc48b8319133e299c45988e5116222b4068849d02b60e0c1c0801f0032254406484731b561a0c4ce8625127626d47abc6370c2a1b044da8615137216e42d389a90df21b749ed80d91ead24ee4ce89b90e3250dc3a8899912760d14bf14625935e299c45680d1133a3fa44dc4319935e245c4d9815b003e006418c80c91b56458c4d198b1115a03444ce8fe2863326cc48b89af093a3fec18c8625134602e46d58ff7b1fe3f8e4dc86691fd118964d78319134622e43ed89b3122e127449480af01d201c4c59431993660c64136897902b6127c4e3815b06fe143c31a9196863326bc4d9849d02b60dfc1c08ff7136a143c18c80b9125218947f19507117202bc3ed89a301de127caa64319935e245c4d9815b1b56458c4d198b1115a22cc06888e5133a0c644dc4ff7922e26bc4d9849d02b60dfcc5d88ad117222cc06887db11ca24a47fb899d13720c6405c80ed015202bc4d1849f304a4fa42244ff782b616d42d7869b1b56609405c914313452676c7f93ab12a250dc4cc431982b60e0c1c0847322c61a0c18c89a2922f26bc4d9849d122e26d47fb899d1ff763342be499d8a1e3f7c4ce89b306fe0e0400f8019117221643ed8ffb01720324077974300e22664b4883ef269e18d44bc4ffb9166239428789b302b60e0c1c084731b563fe634186c10c16514a7fbc917136a26bc7ef89b3133e299c45c8859133a056c2b783612cce5a4248bc9a90b5e169c2da89b30b7226bc24e899d317622cc47288b910b222bc93898bd137e3f7c2a497d52caa1d6c4ce8361065a5a44198872530f22544b6186830a22245c3604f1d9366056c1c0838308d6169cae389a31252004400f80b7092a02bc78e4fe9935e12742a68fe3115e49c44d7854d2a9d3f8e2be89ae92770e0c0ad838108da19a44d191630942267c4d7892914ce054449d4fdf933a09bc4d94fdb812e1194cee48f7867223da7dcd84724f9217e016885e9f6f068cc724f6789264f3251ec03914793d962ad98649ea3028498c4797867a1e5a797c2f733ed3b8e01c99e09d2304a4ceb4dff8b9264926eac71932dd37162e591f494db12ec5364a618ba229823b4c1930ed136de38c94c694d30e0c53443898ece0e226d5d67f02b5109ec35842683ab666c0ea4d6186f653b26a5c4892865337e28092f68e7311ec39c4a6d89d65b2a535c50128ed29a6c2d815a94cf140cc014a6180720e424c9c78f25ce67524c8c9911326302a4c8c991068a2ffcc6a8b3b023e054c19698f70aba2a846029a05292d264e4c8834517fe635459d8153065a532460449918e3265bcb4189931322530252fd4f5286d2976a9481df00d6474252dc2192c41296638d85fd2045295e0c783749107153c4414a418926634a51fc1530a9a601251ec5d12ada066251ac34d099e0d52519c5cb2261040e1558103234916262558589095d28c65198a31200a07ac0f99008946728cc81c81f703fe40fa519cff91fee08147fd4a3183c607a483c4a2f9da2079c80d4a2d8b4667a2515c6df1ac128967f1841f1fbd288e2e595da8e3f1c7c51186a90d5a3fa2511cfb90d4a3eda506c1312e8927ee902830a93eb0b344f3c271238607224edcb8316f61b745c049d78b4a4e824eac54f2cad272e226844b095e0f848bd49a58a26063ca1d498f8aaa02b4085815e930706d48c749178c2a267a442c50d29c51156442891708a925be36e876a88bb122422e496b829e05ba49bc55320b91cce2ab9a2288f322e43ed80e888b7143c1f74379a53262120adc15b136a24a44d284791366153c28284850af222b49428975115e49c422d837914da1ccc952437988b6) (ReplayFast.packedGroup 6 0x398470c8e99171a17f43fd8815045e190432485bb0ba63a7a0d9c02f04fe022c1478593054e3a9c2e095fd10321ffc46581b3089e382a2c9c5c11cda3954afe99e7089d09fe045822d051e393c72295fd10321ffc4658e43171a382415a8e510b26392c2f585c104fd164e0d185fd0bb21732227c5eb04ff081439691dc839f173c0d941679be6059c018808b033a0a3c07b81cf089e57f440c881d0ffe20b40d581b303c207ec0f185930b2a09fc3db82c500a238940ee8e5c8b37078c712444f839e0c5472b81cf1cc2035472a8df9089e37320e7c0f702ce00c40d4831504ee022c0ce828f097212dc27484dd171a0aec16087fb2396205441495fd039e068cb1e822f0c8216742cd87ab04fe014416293bb1d3e176c3bd86f90b7617f43a34599897212dca58444f86d205fc29584dd0c4a065a0e7c27709d213ac178808b045e165c5e58e291bea03544158dc882cf387413b822d04ce02a425c84b70342113c2cc8167057e39b42f186030b761944130416781aa059a0dec2112c41059e15a8e65089e166418a808b037a073c6f78ea501ee059c16295e5105e206cb1e82551d3d073eaf1821101be369a0dec2b5062a09dc0458dc31bae374c6ec80f70c06310416295e5105e206c687963d045e073c32081bc9a1f13ac26e9621028d059e6878c411cda059c6e84d0f9ba6059c73d4c419bb6059c6fe882b86d248022ccce65089e0a3c71881eb059220ac2cc8c41105e643400280f7038e37b440491bd2c153106406881b1796165cae64599905608b413380a9051e166415a82608b330b246f88ea101ee582c40c882d0f6609fc2cc8bca90570b240d08277051e12e425b85df1882343c32885bb0bd22f2c404882b237a57342cd827f01ee379c15a8df09a1f39b415a8ea498831b4c12a82be889f399404595fd10321ecc2278e3103d60b245f1c5f103912f2e0f599f29737070434181a1045a139c27486091ce6173612a9652889f022cafe881d0d0606d40e081bf0b9a17f473982b504aa0ca45cd808b2bfa207c3de881d103219342278e9b1d2e50fc2e386a9242d2e6e26e84e90e8a081435691951d5117360d0808b045a067425c84b70b76594c33b8255302e379c734802f01ee0dec3db805103b5113e045819d051e37ac7358e85005e03dc15a8e9b0d8a20b41bd85cd0f6e22f42f4844e914f1934afe86ad0bd6207c4538690837b12e425b81a30c06076c2dd81bd0582176c70b4b8d806207dc0d547b5971a099c5cd80df1b4a107c05480331c66022c13093a3054e365c3da8d9a97932054b1e47b5897a1ed25cdcb8d04aa037c6cf4b8d9ce6087c1c280a90a7214ac12382b3054e0954191844d171a2e6c7218e4d1bc6388c71a841f097a07ac5f14b9b89d213ac5c682f1015214ac1c28539089a087c5cd84bd1bca37846f6841f1bbe07ac1648bc8973702a429583850a72113410f80331c66022c5cd8be31a1e1ed46f08ded04d61eb25cdc21f09d213ac20f8e3d1cbe2e341788e2b03d60b245e54b8d843e58723dac43f10ba1ed440a963d1cbd2e2625c84e909ba178c15a8b878e8e1bfa582c4bb30252bde020981695e717140f485ef0c41299e207956093b717dc4df485f8786217a4dfc4b9096e174ca5749b98ca21a724d9c2152c3926be021877e935312e425d82a90515015602a81c6934717c4afb98010d25267e0e082bc933b1004a2d47c9918e23248e587c9276e00040584979883e3a0a49dc5a10b461a6a403c41d1d0d1e2e24c849d1a890e560e0826282e3006400f80c880d305fc1b585b502fe0dac1a5817f06d646ec03481970a1a118c97e81292af224ea073c4ff25e101a63c5806902fe0dac8dd8267065a02e41ca835326c204a461a8197110a14349c385850a8e201c0b88d191a5a34fc57780af0a021b740a795b702de041c3fa81470fae039a0b8cc372792245448d8627248605bc0b8814f09962b8457280ed0dba2b7c25f83a927dd201e5c28b8313b64bd21cac78b00d205fcb7391bb0ade0dac0cb8885100e143413a93870b0a25bc4ce83950a5a14bc4bc87a108d259b427c81670272089c0da96d50dfa30a48c68c34933b144404192749333125424e8d4292f313cc3cf846a92df16bc3a3478b80d205fcb73836b2376099c19680b9032e22142868275270e5b941ca878b0b5e408a3c5c78b12de25e424d9109223218545c98387173525e64b1849b2212446430a8b05070e2c524b7c979170e29e45c58b89171a4514334947912dd25e6622896315e22bcc24a8669223a3dec57b86dd22411e2e3c58c4092c7053cb4e478b8f162e445cc848f2df51e2e6278ab1091e41340a7878a92a3254478d9109083a44324a8c951223a106c79249518832107c78f493b86965b8c1a842dd9f020b747b4829f1f1124a659486e7162901a60bf836b2dce205c13a822100d2065c2da834b21ee1434178938b01fa0aa408b49178d36488c90647c3b08612c203bc02b03561f0c03b48078a7613a4295836b02fe065c28686250f4101a61b5817f032e143413a821d0442205c8dd834b06a243dc9c5872505e2481ca1180690a5614ecb718625a5fa1612034c7250ade59b49ce953700d25d9406480970142098a2dad1590695169e32685a68b5f1c7438c83528b4f583c8df822e87e71c848f94319877628f20bec3932902)) (q (ReplayFast.packedGroup 6 0x1eac5c18125031a2ff43ad8a19142e1e6429d85710a2613e48e384693116348439f8d2b090e1b4cd0b47ab8d8a09fc3ad8b8d1a660cac3ce876102d22fa462086418f561902620c75b02a22ff669d8505261a34aa5c6c7990f3a1b1413f87610eb614bc5e7832b266657745c18be90f561954695810d17192fa61438cd104f20cec8574bcf8a5e63da5e5c27f0eb630da5e4d34118cd2e3637e832b2daa3e223cdc00d01091b163ad8c1084ff1d6c13f879b18211a2e0cf81510a9a15943f292f324e221d49ac831d0eda1dbc1be864b012a08bc36285c71032207440f88bd07fe1ef4345866c8f371d6c1ab832b04fe2e345e4852f2666302c2a68761050e42d4092853b0ae22a845ff8c0d065e2e6c8728c0f0f36144c4ed98a1059241425e4c27f171a47b41ab834b0eb60d5c19590e497370bfc2828fea971b2e34415827f181d2e36415827f0eb60d5c19586fd2dee43f23dcc0f7005e1ee4c86435986b2432252ec26f1819276e3028a5c84ff22ac13f49798e32142ca1188d78baa1d1a460c2931f1522ae3b087190eb6431494f9022905f4e54a849946905b4cfc952482b8ae2624440dd6670b2d1ed636f87f884ff09fc3ad835706561bf43da90fc900f1bf487e47b58dce1b7c63247ab8e4a04a4bfa85712cce1dcc0cb465582525ccc17746418ec24a44b999230830f04940c881868c470124c65427f84fe1d6c1ab832b169e0cc4311875b169e0cc432090bf05ee5c6c61246418eb600444db8357069619042cb8c788c830c1486446238f3a43922efd50310a109fe3b1827f0692150c098818d31821c94bfa875b06ae0cac3b0862305e60bbc0e8915b2e66008c2dd85df0c8251040de821504b9190637e81b905b9188e39287610eb614ec2b882f305de019c0ed915b2e661684302800d0386144ca4182dc8bbf177c2ed82dc8b83438c85a427f8eb6170417b8761050e0d5c195827e8b831d6c612459d908a213a0ebc1d71091165e3b087630a7615c4094851326c24124a21953733b1164e25d9984896f128420093fd2749113e33496992d5d09fe13c90a8839f073c4bc8e8e848705fc0cb41ab89d213ac17740059ce6001471982430b82164c147827f0b2e113c2ce81ab100a1ef4751862333a6172c133828f1d3a3a9cabf8643096e0ed4aeb8e8b081e5d022e0c28f04fe165c227859d0356201445287bd0b26001471982430646188c2e046258bae648a311cea71d46172c3548643096e19b4745840f083a175cc918e948b8314ec27487a11d3a3a9c75185c50bd61ab446086430cda47745ee8be92d722ff22cec5971c39166e1f093dc8b2f0014719823d1ce509fe13f81e303d6382c13f81eb000a188c719427f84fe38c225bc6a90c86107c336427f83c2164c0028e330b3a17042cb992b0bfa12dc13f81f703f2367472f859b01aa375a2cdd5c3051e172c45586a90c8620143de866d083e396213fc1e1325609fa25bc1a5097212dc2cd45978b82165c0fb81fb1cb9165e2cb8e148b8317040de80051c66189411e8d9e8c4b001471982030c4708f472a45cd8a7214aca1f87e107be112a2e0c0051c6608f42fe8e6b000a38cc11e82051ca916762ce85fd1bd608146f2459d8b3a06f46cb82031bc916760f08ddd03f637acc9580d51b85166e32a933c8b2b07bcaf64593800a38ccaf580d51bb50a9e30181db00261a8213fc0d51b8d059e25c84b729790016739859d1cca09fc0b3800501520a3c153844f0b2a166c15582a7034e08b4133828f09d2137412f832913b61d141128a31232a164c74e459b897212ec27484eb065a0bcc14645958b2a0d6470e8b8d03ee235a2cac5950b3603542e0459d9cca059c2ce8e728b834adc2ca8dd28b3b0a9c70e828f097212ec5c681f71002210c14682c504de0c2a2cdc08b1c1e39e40d98b8c84ff059c1478e73054e09fc70e8e65171a1fec40a960b1d45113e018802f1bb909fe0b38e7305560a9c0d3800501520a3c29c84b9096e13a429584dd0ca2276c3a28df3005e038c7468e111cb63a4c22781fb179e1cb4401880510ca229406f8da30b363a0c2ee827f008216eca2d85e9076a188a2cdc43f097a02bc58a427f89ce137413f4597840a382a2c9c4b90976386c73e8bcf0b2a1fec1468e2f23960b142f781c8889f17142e08e1a84ff605cbc5804107e1073e20d880682cf059c72941b397921fea002c16701160a3c0d981cf04fe0a9c15a8e4f1bc6388c7218e512bfa00bc0f588190b4e1ecc3ee8d9b2be2001408884bd1c8e570c5cd427f82ce39140e781b3055e022c1168e271cda39bc72a81eb0b26169c7358d9f0f6a570c73441cf8366059c14781cf0116393c7118e092bfa078cb2641cf81160a3c25c84bb04fe38647058e052bfa07ac2f888190f66073a13fc03104fe1fec5c6859b035509fe04584b90976472c40a95fd1cc238b40fb95cd0b2e073ecf681c88367059c045828f0366379c6f18def1bca0a9cafe844f1bb906ce0b3827f01160a3c0d981cf0b9a0aac7528e630b3a386a2e6c08b1cda3954706859dabfa113e8fc8b8c839f0abc1538e6e8367059c13f81a3045a12e425b81b3039e0a9c73585fd0bb21ed4b2985bb1cd219dca1f41cf82ce06cc017808b051e113cafe88190ffe16740e78e0a8b3b0a3c5c68e1c8b2b12e425d970e889f068c04584b9096e) (q (ReplayFast.packedGroup 6 0x23ba6f5cdeb288111e623c94ca9be3133c2044def828e37ae0a08125032d379608398549bc70d844278857250a4abcd214de18ab6125405786690a464d626efc61509361b026eec5c91a8a21843374dd985220a5481a4dd3951a0c2456c4b9b865e2e6a33cc679089937460a983312fe1373637188dc9b9313a48be92be9b8f156c9e24dc38322598a6d2d27110ea1db41fa86d3089a1f841614da3a2e247ba6cec51326cd366e02f8465189d361e15797129adb1a94b164d458b9200cc1c64d438d4a4fca627c0a101992bde2e28201226126fe04581e70b4d1b4637586d0830719fc57b41818ac2112a04fc0690bee027c23299a1230a1a7406785710302060c700953922fa12ac2ae84ae813f01a404f9015137e025c13a8c4f008e6644c934d0f9692302c6308c1f245a2aba4dfd01500d209d411089be944b1c741a649bf9fce3afc0708ef68f3f254455445638bb2087431d4467989e13e204fc4671a1e158c2fb879f0d36027c6ce8d0f1a8a11a40348a251baa26fa627c06523bd1e7e04f8d9d1a1e351423485f700d2168c3cf89bf144b09d40f08d86937f133c139974b1aaa18ea3cfc4671a1e158e2248c4f00d2289204fc4671b3a343c2ba8d4508d215bc2fb801100d2068412485d9043a112413a863b099e143c6aa97df2e8e5ab4bb5809f0ac61a6c8be84e92d9e5cf43a14467849617dc328869b0f3e174c6ce8d4508d215bc008806908ce09d431d8367099e143c6aa9833268a26fc2dd92a1333e264436581372ae5119e6ce8d0f1a8a119c03481e1044209446b68d431b363f9a6b6d1a71ada1e2c7f34d9f8bb2087431c4d9d80d23f9c6ce84cf1a1e205c0348c4f1b3e1124124974b04e65ff466c4d9f9b3a17dc139921a9b3b343c034827503c208746c3c2211fce313c2078d9a944b28946c34c4f893a124c6274d9b9d7e3f847d28d97877a28f23c5c4930f15361e627849d1fcd343e80a8d0e9adb15842234d43881e254432899949a1f09d41108d4508d217dc0348d431ada174c6878c6b1fce126c61f851107d535b62248951324231326a2c5f700d21a742d18d0f1a8a31ac62c84891fcd355628783ea9a8b17dc4dc80691a8611244a88c4f189212147f34d4380d209347ea4d338f0e158405b4d0fa7b216342848636944b289477a4cd9893a2eea65ec2132bc514962a78ce702b9148e291852527221092620d5991dad2ff6877911d04b23c7a5f4c1512f892f3ead88bfe979765145e4d027052242da096c7610e4a04b4c11860303b600540999a08974705442ad97a525492e862f791e2971b0b74b9995308b83170487249f782da0db411b816d068e1d84ab8828b2b5524a63f184cb339122ae18e80a93271146e28d94a691071f9499d481b82a2555a403d01b0526404a32ac49122d65aba0ebc1d70caa05b440d8883093a220c455875b100d220e441852f31ee0544455892913ee361a441c81b0a5e63dc4558883125232ca441c75b093a201a40dc7610eb6220c29798f702a2206c4948d87196627deaab8d72925314bcc7b8543123e054429d8929196a2e8c93c8cf31aea1c940949823270a5a2c9a0868309f635543f1982b273a35b2494cc0b2d42318240dc55b0eb615f44579271253a4b440a88c0f142e3192403c151197a4e0c65d8a171af519065d1927919e509fe6c38c212ad62e820b6c16d1252201c32a81d702a209fc4fb89df1036333450b8cca82db24a4403875b065619540eb827f0c8205b2416d2791841190613f81d7100e24a42979333065a190441689df13c61dca424c7e3268120b6297933324f22cfa0b6c1510ec220b43f8816d109221143f58903272a4d645e48b8d058a0a1c85a4b8d8a5e4ccc28989df171a206e2b8881a82db14bc99981510e9615c496a89df10362d940b684cb270a332a5e4c29b25492e365b28cc712d64e1cc17482d82a2156c3a587e525e649c4416814a942f13f49c249f983a20bca4fbc9290ec20b14143875b06564a8a494c27f1801201e3ad832b04fe5b5440348d78dbe5e5cc28483797d2608a3ccd8350af1195655088d7106e1e640eb9279115624a41a2865492532b64aa58ad68cab1c9409482ef22b6008c00a875b03ae235c93c88ab0ec2195437e8e9113ee20dc3b187a70c0616ec49481b903b524a64948b1d0dbe3e5a494d54b12523e5a4fbc1a31d2224b246bc5430f32247c41b81d70ec21d6c5398a812a962a14441d0c5253e5a0a41bcbcf0f311eae13983748f3309fc55246c591ae4b2a0ebc75b156a150c0eb891f1795075e3ad81d704fe30dc3ad852f31ee31ba0ebc75b169e1e643628b8d03ae64b43ad87ab312e22bc3f2814f1791075e3b087630eb61d2c29d8571065a0d145fe88372d06144c6ea81d713ee27e450b85bb19b23084a9b8503092e046444141d78e96075a41bc14f2682360441b8cee97fb053c3f180d1276a30925c6c75b04fe1b14a7c8d2a83af0cec0eb92d48f331e64b4185f71baa1d843b1875b2ca9285e3ad89f713f2622a3ccc6c5171a285c3cc4be99d226254918837501fa2866b048140942f1d6c637879d0a8610243ad8a17021a319a50bc75b0a9e285c50c9469173928663ad854f142e1eacad794691ddd285e3d587e70fca22444578579093a35f4b778d908f57141427e8d808f332e343ce86c504fe1d6c2a18d3302a2) (ReplayFast.packedGroup 6 0x12745cc8c21195e49e46be4985855228624b2c8ad115e034493892a51739138e625854f12ca2614092818f120e35fc52a8a531b06127428288c5115e22c445c87e510f621b43ed89eb06864a5cc4c95710316354405c98cf0c2a138c4f482f31962019c81f8bef21ba53324f5cd83118a22c4436887b115e1f942828d7f0a9e33c4adf8bef025a66446a8861513d25a1c658490793d63194631849d0eaa23144569285280622c4436887b115e1f942a785050686666c092818f0316004462b9899018e30f4483861532be27a43698c09022a06fc19182c293d7153c4f588d9183927ae67691031af527a60a892ab303a041c26a980d02812596289896512ce62444c2818f24a22694ba1803d120126168718b4692cf42b42a7896716d2494408389851afe361424e8ce72729261692881070a9e44144f489eb130a33ba882c54f12aa0cf424e99c7272a35f25b4cb99173e2da4881c49d12a9259e2a793651afe33c424e986d286d25964b2818f2785259687185610a26153c5cc8b9f12ca259c24e895516d20c9c33f812926c21c743c3957929ce17ec9bb50e3a6ca31a281cc513312259bc81c50cfad4e0b025ceccef286e2e7285fd551057d357e1998d5ea17b22b445788450fca42be93887b8a15b1d543a88d84a1531584193867f2e1541e6a1b8b46a0bb1b0494494269beb01c403f8df4a09b0d2439291c1024a0634477853d00fe0454a24966ca0930d2491885130e4a04940eb98790d061b043058745234a481c8a580b9305940fe092922529ad40e61a28513298638c26b3c49d090e359a81bc0b52e0523ee47d9766a06b0cdc60e50198bb2178c3a25015820e5102809c1db2c420024ca55009915e625a192c3250de64c9c804500f886e0992804c71d26d21bccb56874106e20bcc287993125a5401609883430e3a0bcccae929702ae062cd188375234a677a7fdc0e306c133761378cdc9b6f1b4c3058db6916b09bc45a4ff783221434a3a8901007a5a923dcc151328e156c95293951e564cfc3dc4fe9a6f64e52394d50b0c0a1ca24b9c74d12e649fa7f1c89b121a4c227e5c50d032204940a14a61a94629827e4c04531953f0676b9025040243d27dfd2450f053e9e7d08a309f47603c4624dd99bb242b4809829f2179230646090b49bb3376480d829921c10e0e1c1902f1d82081c8054fa19f420e0cb208fa320fe078c8254fa383ca68f27d0d01b2016080c0f58ec12c823ff27cec3832036402c1018ec087070e0c76881f71d910e0e0fe94a487030e041c1846b02b5039e2a880e69f375c445a443f38bc6070c10981a1308255d48cd917507e60bc27ccd0731ee60a4c8364f97801e008408b4f89802a002408b4f87821a15548b9932c9f033bbcc704f7fa57e1d0a211c48d070e108a7bcc4cf06e93da605181849ebf133c2f64f5785423c3a790c71d264e0bca78fc65124113c7607e95a48367022c0d99964900f3dfc4038f6e9e37020c31a822a9d4f3a9c7054f198a261b4c9654ef5acee1f8a777c00b1ef13a9e70d85931c130a547044e9f8b263a7a151cf9705460a7c1508f6e85473e1c151901a9d4b560c76d4e9f8206151274ec26701ca03647a04e9b8b424fb207fc01501fe525274cc70d0aed3a5e2ec86389d2738c4748c32306e539f62fe96211cf93a3e1a28e909d1b1c64cd54e879d0e3e647d34e879d0e3f2c0f28fa29d0f07a40f98f9a9d0b0514091895886f312741bc412da89604b2741c10711fd39f609493af22f218f273dc53b30f139e6ced95e3031539ae24e86c29cbb017c06780cd02b210225d7c01b206d27de0869424825b04b41b38273175e39ac4fb92c5240e39724fbc9f71cd73f147df8291052a0a4c7e98f9d2e7a3d7a734c5430a62559a444c0c511113986b9e97df0e81397e2d691e09cbb3f147ce829d1ebd39662b0983697cb12742498be49caf3e847e482911f8127de4fb9929234a00346c349f780925ccc2d281c2825b09cc1338373048e0c9c4fb8e571c9e2ebc09695f51cb104b609692c69cb365148138bcb053e0a7488292071f19395e1b98357242a2ef45df8bb105f61b7ccd649f784e627dc7ee4e5582a2212a729c057177d393eab8813103162834d0591aa93ef0dcc4fb98a9176127de19e833b17822cbc4fb93229c97075cb8f4e3d881214c49994e318e32075c3d14e2f824e60ea716c1d72499202e33f85613085171e2e3880a9c57567c92d4987820e53ea4c2c5ed065a671c9ca45ed831e0494c6893b080af015c597427d865e4b542ce994280af2ec47158e2d152e2fcc4c2898700ae2f9a048d2f3328d015e386855b0676054c3a8811f0ad612cc28086dd32fa4a944ab884b02160424481890d04fa0344422948d11322254c61831d0c9e024402b85ed097e170c9644e2d976238ac19d81532992627c5f54e2b976238ac716814f1c5e45445fb4e2f829e50dc8a880d1115a44dc5f74e2da18a1b4c52f4e2b952e0cec0a994c9152938a661293ad184d389e14398c50d9a4d32712d8e7201d3866024811705660dda291c4950cd2148a70bc8c5116623942a7830904d65e6cbf2942925153856350825c9c1b0e14a934e05ab4e05021e1c8b110f622bc31385032a4e0f0c397474f8e9e51543b74e018e3a4d326fec125288201c4040807b1be937e633f968e9beb03bc1b080b9065a)))) (q (q (ReplayFast.packedGroup 6 0x5ef26f1c5313365371e9168c0c942f13f42aa857b115a03446e3814f22722ffc50b8c249b8f2cec6ba8b4e9b6f144ccb382170426542c71b8e350522381a6d2c53d0309361629881849b071d3c6c0c845029e155425987512eee5234b9c837d288935f60a78ce9066a047c3fb4d7b821a0bdc3738d7986ca371c4284d7780ae2fd259cc057167135d6086956e9ae7142ca294d6784de62926a8c7c11099353e9a09357311935362d9869c99e319fc9924ced865e293a673c7e30fca1fb44228851121e651c1af836119ce4a72674c331029e05843fc882f0fc61f94068885124de0d7c1b0811b19cf09ac1874cdd98161b9c6374cada542508a35dc66910a2215493888e52dba36dc35d4c5792f2194a5fed3330a62061a063d499018e0092527d94732824e5244cc40f2b311f5e631835d98ca059452188990a1a2ff46568a4f168e0644c3d80b918d2307481a82ff06c60d7442a8c570fae655c8a28c4a949f290c44c8bfd195a14345a38191247a30745278c66995b09bcb598c1c97fb22645218bfd04de32b42c38b4697fb2ff43cac26f18d20ce4d12879518ad32b69fc8c6897fb143466e826f029e4c1c1968bfd06c24e1c656885099bb2ff46338be9270e312a5fec14f2db2315a3cac14f0f2a0d84b4e868310a202e45fe4cad8fca692a5fec7e53276692a5f3c14f0662335a44ccc61113223142a780af173322bc3f28a5096d35df4115494f82a2253a528c15102c5293e17f977910a21f94938884f108a156c0a8832f0ea24e549848f2b328e0c743b780ad01162916b1e9649321d26164c281ae948705946174985869204c439284a50b064884d0c8543340655e24b3c19506e505960b28aac923f1c841774907810653f2480d59704b923d609381488f1b599c2f64091812224520b2cc63130a23d462581652b7212540a8818f0f1a24048029251020e241c48e916d2625241e674955324b632b448c88e5291d24063c695b9120e31823c6d8ff2b7202bc0a885591af256b448e416591ea312c4c2891f11ea05943b4c7691c7905963c68c4b092a02bc0c78a4324a22694083803d02ca29445278d771202259a0b2c1510ab219a4b7081649487312c24a80af120e35dc5218a450cd238ac5fe8ce9313212c248fc495015e05440928559123e50646c286692dc269440b2491f82a2247cd09891c923f12540578151031e15646bc8d7714862914c6a891f0cd25abc6ba815702b25b84485816511ca041c702972b17cd261647a8c4b16d226145cc8cdd2b72339a66ec0af1afa3bd47954985968e2da44c295b919b9261647a8c4b16d22fa49b281511aee59dc9e087e3130a33ba673d3651ae533769b28c6096d32da40a888f518962d1c63493ab183a6814a1b4cb1acb626424c2d9b92d4920de0948725068a681c918971b106e0dd44c28372987b0024ce74bef894616325f6cc6918ae1a346314beb815e3cac5f487e326d630825cec7192b6a194a5b4c8f51896319c5f48c6294ab02bc5204a5382e65172526c0c3073e120ca454a4bae0e48ba47ad8b511e9292615f8261020e5f6a3dcc33f2e0259dc9e089150fc6240c97987b8948f0d0c1b84a198c2a1a34998897493d70d0cccd8ff693d342244eac36b21c9264e346899292cb08b4b8a48f5881e226463047998a9a1d443cc489989c62ab2441d677115a612c26584c92639138e271888311ea22644b28725069230bc092854f13aa686491086830a86075c0c680b92bd60bccaf18fb718c607840da8465093a09bc833902d2a0e31940d9904493ab0d2409287250a9e318ca8d88af18ce1f9493892ab254a041c36989a68b3b167418d496592ca2266617889906921d6c9d6940d0d06153c631849d2a3609bc45788b318ca1f944728e1725561b045db81070c2a613244ccc2f11320ccc63448998a9e22624e5c52f0a7e150c4e5844b08ca06324d3c5130e8a051cd0682f2835f06bc2a1922092cb30bc16290ad02a2153c6348333338e058c63390bd1bc6038c2be48f589c630742a78c2f065e226636d8c628a3b0cbc3aa88f4874b0d347ee41218a3a1d649648121074a226248ec54f2a3523d60a8854f25022554ce3891d02c621647fd488389c630bc36a8b468db73374a8d46d582a2153c19888f506c21b540b180e301aa275236ac7e30fca03444579a2889c705442a78c4b09c61b54092818f068e247cab89225031614f436d8725340e676c73c9519238e59b427d857b115e1f94ccd827306de0c8c0b098c7020e381236dc125031e0d1c0c580b9123e150429892252ae263fcc6a81510a9e159436d875111062314aa5924b115e4ae43f2927106463cac9ca876f1f8a37ec05481070cc61cb40a08da5089a0f8c7e848838a9e29345258d7b093a15f445788b90fca1f6c9ca81071c0a2fac13680ef00e201d40a185111a9d1b6e2a78cef149e29446be8d812b7e23145f688af1106381236acc4b09c625941a29231207209dcccd81510a9e319446288ad115e22cc42287e524e223940b180a9015627a43a8954b24961dbc18f86db0daa198c1168c0906463db41ca8c63093a19240ce89a700222edcb1e939710321a0c45e98790bd24a224f4cc4b09c625949d58c6692cb259463288c5115a034483c8c1c92cb153c86286d3215225942bd857d0a0627a424e8d67148e2924bb58d4c93d3) (q (ReplayFast.packedGroup 6 0x26d45a6867f065235d41a49a190f12180c17786f70b760abc32d8262939704bc4b6855518da13f436a857b115e1f9493892ab14a2041c054812918f22d343a8876f069268649108663139516762ce836097f30344c49496d825e385c5fc875b2cb206444b68b6f1c5a28ee6708c21015e15541378be692db385c5fc9659032204bc3ad85710abe67f41ab8e3712da543c51d8d9092db1d6c2b8855f33fa25b46c84e378eb638b619495689b230ca495487870dee19d4976978897f304bc5fc8c229af318641e74bf9825e36447168d7917f138b66c8812f04de38b26c8c12f0aaa35e471b81511c72253c05780ab1b220d844289271109e21143a897bd063a1dbc37286492a2938e60978e0491cf13fc4734e37825e385c6bc8191024a1554137836110a21f94286937b25552fe65fc98a5174d2fe60978d91174e2fe48a081b50fe2276e3f292f313b538d633e95ee9c5b62945a64e23892602bcb354e179bf604bc6bc84fd0aaa51ec702c26f18e537ee0978c6c86b30d648724df5822a66ea6f5c0e11dad2fe6137826917f1371e25093a49af30cbc6114d758e4a0d24b304d4fa44e19d49764d4d8076646405b4d33829e2932687cd3304c533b635095eb1ed110ee216843b0a89316e12e8fc904c120ae00a812329290b3e12e975b04c105b693997b0825f04bc0b68c5b18423804369882b059e38c41968b8f1819316e4158dc7059d20ae1688357284625e4376882b18b600444d894a098b71c64289874706ae0b44167882b0bee25e40ad869d0b6e194432c94c1065a43dc62d8ced0fc60344b18896a99db053cae54c5b829e144c2ae952b08ea33743f1985918b533762aa816102c6041c054988f288128de51c8a3729410b3e1688b4a82db04bc16885130e3215c41ab82cf02da38c43d08cdd27ae157c4b099fd069643dcc4893611c0238b4375924502f6196c32886592e163a7c1789877175212ec80982190426051c4d7825e99bb09bc38c8357059e38c4168832b069643dc9b0941d05e261dc8444ba9aa72542a5c7c14f171d2586ada8960971f4d04494891292c3157c37887808dd316b46a646bb84d62cba167c2d10aaa596ca1186ed0d760d5c41587190a261d1ca1186d312f215c4be682cf2cce62440a7826f29825284196919d2d390b3e1ab882b308e1ba416746bb85a2508c37687190a261d1c4bc965b06ae20ac35d8b4e90571c643d3944d10560d2a35dc60b0a261c642b886bb065a611c3d198912cce52fa167c14f2f760b3a374c11f04de628a35dc26f0d060d8442a86bb11ca1b0423a848914d254ac4b094a1171d0b4628987190ae20494cb59969266614ac27c953909c104be374812f05a22ea260dd29106952ea636a8b4a966f4a24a264a17a2822ea459b8995836a33b2168c2d109fa15542bd88af0fca25be606895f821a4aaa168c4fd0aaa596c289871906ae15ec45688af117221143f2927110b20b441b0832d065e30846fd895e85a3099cbb68269253a1d445dd815125562944369876f036a041c0548663219d04be37484fd0a260d5c2aa857b11662394097819705a209bc24e8995275a513c34186c10c1625ba4cac555142e4a44caa80fd24620cb436d42d18aaa09bc289871906ae1b6c1969847246204a494882b105520bcc3a298771f650b3e00889952942306a097c6e909fa15542bd88b311ca144c167826f093a04bc7fc944e825f1274137812509fa15542bd88b311ca22e43ed88b10a261c64259812f20922ffc6ba8c24859f1ba427e85550af622bc3f288b910b20b3c24e826f024a22cc47287db0a261c641ab98a10db60cb4168827512be4aac5288bb1020e3374c1687a90a8666ca4afc1250ae2257a66ec6832c721b0430581f30e8a28c415a903a85a31ba427e85550af622bc3f288b910b20b3c24e826f348204943ed83571bf64aac4ca8107288251946fa42cf824a13f42aa857b1162144c38c84b3025f0b142b2857131421b6c16382d1059e0b341968873073a55e427c84bb097214f4146812f1c45257e4af82f28dd31ba46354cb7a942033a4edd271149d1ba628987190ae20d5c374978d13b6065c65b81293122599ccaa93af2522487425d80fd05e21814195989b1f6532de68789dbaf1a0d5c0b685130e3204944ed834930f248c417993ad196e61dcb048745240e37aa65bc357065605b4c3c8c0b021a3dcc77780fd022e5694350804904b5276e60f8719024a32dc9d685710aaa276c38c93ad065a5e341b088510fca0d5ca279a410a261d0c3a386eb0efa337413a822126e637aa66ec5711f7a41fc720817905ee353c8be89cd288532debc68cdd196d276e2898e7313b641447139a3e99bb302c66e810d05ee35e26a7c2fd05ee2f1265bccb719ea09bc0a8832f1a9d35f6642810d0dce1fe2374c3570aaa596c70281972f1a1ba4948810718de35f45a44e07b2ca46a46e24e058dd2049428987190ae20d5c1a482f32f1a37ec4afce05281a257c29d8605235538161a481250c06578c0ed818d00da14f4b364dfb8e3204941a482f33122690428981d11bf650343b1985d251137eec488513348241341a4923105061c6409282f30ae237ec37a82ab240e5284a2097872a16085471c4dfb8e320bcc91885130e8a269c8fe98770552471c71c966c8dd3307cbc6965b0e3231bc2aa832f0dd2) (ReplayFast.packedGroup 6 0x308a52ec27b18d9293e13d812f18f5285e0578cd6937b04540df82ba9363065c94d499589fe61d20aec0af02b925be1978c26919b04942b99499018e2334012495f8a5614e42264937937a0d4e008802482bb368c0ae427b825e09ec1a993d7126e257c4ca8a4f181a285c5a5493784f60d4c097895f126e1d9c1ab835104de26c438e812905de09dc2ce4937a7ae24dc2aa8b511826053c916810d184e058470087e30da6034448984cb09fe529c62384a318bd257e1a9933504f50d4e1a9855518d644dc45787e512de44dc45787e5115a211413d86f3025e31dc2aa8a6486a70d4c097855518e6337489b88af11721f9442c895f14ba687266ec55518160434199978d0bbd31ce2aa8c1318e22e96086937486a709ec0978ba518e644dc45787e5115a211406886f30ece1554532835706a20d4c955871d0252041c4d3435386ae0d4c5a891411c5131ce5d2827b025e15540088dfb18e527b60a88755066627b49554c73a26e22e43ed8859115e1f943798555137a05449558a5104de127471181070152315419482c31bfa1f84a2b4bf18e3a656a5d5c71d0252269a5d2c27b025e31c437985552f1a0ccc2ce836104ee214419487e526e60afa5c7c51d05e129960a8875506664aac18d810704ee670a531c56128e1293e5d58cbf029e48b49a08c210fc6380406886d31226132c27f816b1aae128c6b74a17867248b46c08b8e93e318d489d9966936309bc1ab834f16e64234872824d048e093c11b8f17204e44044d890648b3b05443aa83330b3927b608390be936302bc05599e52c79265699a893786ae68d41a78b730beb0ca487244138eaa104a165c329283509ee165827b18e9171e38e961084f70b2c097855509661d440a88c770ad20ccc2e3812f04f60b2c63b83330ea20d5c1348fdf177626c44ca8b4b0bea24da4cac50b024a06446e193372876041c1a687f9105e1c7436982770e8a258e10c82f0926f0ccc49b45f5ad56629c2fa8915123609a43f292f324e2490c50b4713922a1f947f4464b80f21f4a2e3da2f06c2335cbde884f10a202bc36c8845250a21349389739278e0df43258f650e26171a49bd25921e231cc47f42cb84f6142c097855505965db40a88c7d066668bc1b08cd72c76213c057967718a62d3c0c8995685970b2c972826f0e9a15a42aa84b302a20cccd1797bd19ae0d8434286890d1a1b6437280ab109e2114426973906fa53a2476c2191cf923366d280628fa765d401242cb84f604bc3e982cb058a23345a842cb84de0b2a3e9c26f0ada15541ab81910fa66244b339291266e041c19685de8fa70644092834d30f6061c05c8531029a162c23a9157253601c408380ef0fa60582466c15104de1554259856b19d20cc45f3810b02120d844b197bb0156213c42880bf24e2360a25bc55d096d1f5624a84ff00ea18641c395c10faa0f3a3b6d33905751a2e25087028beb24dcac5451d89f21814c9e42cb96a26294613427b825e155413d82cb0a3a364c6c4833309fa5db4a3d451d859615546378dfb18f90b2e70086d30aaa1d443b6890d255e44dc6358e010da615541659705226d0b2e70086d318e2233448788591abd09ee097827b0596364c6c4851d18410b2e0978555059644dc45c88591abe364467d42cb99ea363c1378337246509ee2aa84b311da1d4461089950aca13f489b88ad115e4abc42292850fca49c4b55876d0ede299453186d30db21b940a8832f1fd63d9cca38a510e82263c3a7866d0b8e09ec165868b059202ac30587bd0bea0e9c00349958ea2362ccfd96ab24f632cc48a82fd0fca4bcc938899517e123b64769137115e49c4456928513da2334369934d0e0a0ccc9e349eda26e22e43ed8859115e49c43f288ad0aca144c2aa84b304de378436d849d16e604941978ce302a21d449558a51253a21343b781070da60fd4331982d0e82378c66e48ed93da35f44768d6693db15542598a4f0ad21d34972826f314e27c44f681510666335cbde9a2f06c202ac36c86e50d0a1a24346884f117a3542527ccf7174a0cbc13781252f7a0d84369884f10a2214c3a088450fca49c4408860b2556293c08381a9036a51045fb807105fa08326b3ccf7197209bc6bd4ba599ee359c5d24dfb86661b6a476d6ab066e23b26c8c32f0db5104e20982772c21360678c8c2098e7104c084830e98a3175c31d4a3b8e86479c3a349cbaa4a130a4daca592c4125b638e8129283a0bba097c9b5021a04bc4b689cb0a1a075c2b88c5102d2053c9a087e510a231cc2af94e314764c1cb718e05065a0d6c5c78295053e1b4c9548cf10f02095412790031ec63a9c1728eef31c21184cd78776947731cc097896d136a314491681d730de2e3c3698cf1147531ce4da8c51025e5f9c63c4c51825e272c6289335169931464da810d025e25b4628812f136a25b437e83570656272c0c895551fa53146bce87f91759272e4da810d0aaa4dd46fd49b592da04bc607496d825e26d44b6872525c60cb43ad8e0506c221443f2815126b238b462849b582a204bc2aa8e05136a0cc45f38c7918e60d843fb80ad01561d44bdd884f023a046c42296971b02193c18e49b5825e26d44b685871699177e2ef8360936b26d4097815118da388c62849b593961d6c4b693fb0ac204a439296cd025e15546fd9137115e1f9436a8a510152))) (q (ReplayFast.packedGroup 6 0x157c2b6875b33fa0b842c3875b122205a444296e309864fec13d87d708ea4bf42af832925521e1c36986f70cc619d42fa94a122ca28dcd1b8a288beb12ac34e83ab1ce625fa261ce2d0b0d0b8640d8c0c833f24442c385f50ad604bc13d89cb06521f5c61092a9096614042aa870d05fe450419a8c63023e1b4c3f887f3033e1f94313887b107221cc26184bf0e6a0b8402d81090b860edc6b08a5093973084488950f122204bc2c3814f1036328c8ae850d195117d64e58357122205a41a783310be9272e40d8cbe922324444e5826f1b05272e48889cb02a21d54199812f2d522454979831d045a1f9413d87d70aaa206c5ae858726b2360c52883291722099c05489ed0cfe2e924e5d3350b0d12062408a18936f4f74cff8fca933b1b4cbca49118b0e244428694e308ea4cd43ad815113964c1cb71832d19ba1a0c4db827b0fae15542c3855f19ae0d841948e2d015e21543c3899d1721272e2c3933506ae0d2cc2385f5136f161c99a881b167517d62fa8586933b198cac749118b0e4cd45a8471384de31da269c12f0e12134a2c3c12f122215542c387130e1226dc269c99d09a526de6c185869223161c4888712933b23443f280d514a125a628086dd13951c4e286871310360d5cbb68b4f136e3044008819132d24ccc7de855d293609d2389c587133a04a40978969025e14345a381910e265aa24cec74d025e662c4b48c1c90df4d6c437934e8fdf09ac70245878b0e2fe4bb6458797f2161c6fd8dfd0fde206c608814f0aaa0cc45f3969d015202bc2868129017246746298df522c61574250899c8fdf04bc63a87ef177d37f6c528c2497f3161c6fd812f0dba1554beb97cb1746240c06a8bf88b0f37fc6fe8b4f025e161c0c896e89bfb37fc6fd8dfd19ba37f42aa8b4b1c460e945a14e239c461c94094881b0aaa04bc36e8dfd16765b342868b4b1c0a59bc0a887512fae65f45d197bd1206041c054832d108a4e2c91882f3165e0a0c0e882151c6a5a9a711c12f1c4609bcbcc8c209c4737f409786dd0aaa611cbde4e178dba185424d9261070a111433197a69bfb04bc36e827b1bf938161849329231537fe63e8dfb025e09ec36e8b511bfb143409281911fea3f549b886fc9bf709ec3eb4c678a1a04940c893331dee14c40c29599287524464888c669b0b36149994de38ea23f8a40dc12f04f6206c3eb4ca9a70e327465f8ca90eb6660452687251841378641d8c20947f0cc451f4db788fa66c216fc33b05bd368ec48921c9b2717c434941cd83ce07325accb592f39364637a8fba933f0ca44cf4d6d8b7e35b233cc5610cf11b1638e86c499d30a4c6744d8bb36e04ba6c1d3f9025d360623e98f49afb0d149184b9b973604ba57bc02b15ed351620f8d448da31c5c3684d7b805a37fa6b7c5c5202d359ebcf812e95cb05945724d5f808e4aea677c8c5025d09ee395827a922304bc19c93c919de053c488891b248603540b74d578046631a213d8dd084d21fe1be887e9aa31444ccf4d438b5a654a67dc0a1265d0b7e3a882de99df156ccdf44f189e243ca674c1f1319106260d1818889a70cfc2694b598e562d62673c5eb1a8533962b6939932ae542a671ceb51d7603647574cdd84de2d2a661c2ff184d32be1998c7c98e7035475c4c6985fe0c145ff4c658d6643d2631c11f25864502604c191249d2fb6aa98cf2975315bc3939820825f09ec0978c64973309bc9bc4a4f83ae48823cac33525fd16762ad8e5484f7293c13d812f173216746318b4704de1e5470086eb0de24d842b69667312204a4d1a871d0abe4f5c285944f0eb649340bd92450cb21944b858e9f05e22ea425d90131b6e30222cecb9904f604bc5a38bed184216746bf950f189637e47978cae8b3b0cd40a7965b195e167497f4bed84de629460e4b99825e319c0978a4f173209ec5a38bed18c60b14137855b025e628c1b0811b109e21446738845215d2fb62b6966731220cb419c877318d12e9613082b504bd2e66527827b025e2d1c198814f0a162e646778c210ab60e94bdd8c4b270e33925ccc59d3149293e13d812f18c22d1c0a78a45b456138a425d7332c211a2ea349a150fca132c80442d18382097a13dc27b266a0b422cec26f18c50b4613d812f18ce0b44285868b148a212c341859d17d929161688c688d170b440c881250a1631a481a8c1d0e26511a2cecc6325ca09bc625995732761a2c2ce817f04ee4c52425c74d18c609bc1999a1e8f27639c8a5464b8da61fe4149884a8bbf31ac5f48c4c84fb0cbc3a881510ab609bc4a7827d06c202ac056884f10a221143f29271328e0c749ca8a450edd09ee097827b0a47138c057854f173262c21d2c0af0a465f1213dcc61025f09ec0978e0526f2293a0a5c329024a1e4c325412f84f62d34527833302961434097855503220e9492481070bbe09ec70243a583220d5c1d24793824a1e4a532d285278d297633f8dc68f2737d40da949b2876031c33f80792b0a313c131414b94ba1e4c3aa8333021a155495587e3108a052c3f28851250a1e441af84c9052a56ba52ec27b14ba04bc2aa8d8d174a330a3b6c76d0579267e37b899e94bb0a3c3c9ca4f14ca0b1452e9137115e1f944569285108a15540a887550666294418e831b25561e443c9808b0c9a08bc084870f2c85299652e8a4f226e22b4942827b24b6) (q (ReplayFast.packedGroup 6 0x3b2424d9f91a351cd6b3b89028c9734141c38d1288ab633c0c54413929e1cd4209845512de04a4289989118e21c740a781691f36192c19381650d8a39cc73b966726924ddcab488492cee5ed4650464b98de192c74192908c97192c605496f929e1cd4209845512de5cc4424816492df32e467b827912de363c1938e27216925be67b9279197125960a7997b183d253e2098c6d0e6a115420997fb02c921260a788488e6b1da4209c4550e6a56e4209491386825c82209c1690d76244c4a7871d067e104a4a7c6bb0abe053c097894f1932324c38496770aaa507c3f1816319224d640548a5d191d253e0a788490fad244e35d812f12264f0463f4913829e04bcaa98ccb109359dc4244911851223023d5c12f18511cd622a894f0f561cd40ca850d12325a140a7891312223224d088ca692234e4c5f58c808e6b115439a96a5020e05942aa9a328e6b05940a7891112ca555c39a4911829e24449c98c872a3a1c24a884965a78232223d5cc1308aa253c48987aa923304a438e9475283a683c9b04913b16a24643f180d1032a3f347ea8165029e65347138fc3052a0a444898fa50996091c129816b0172645a3d5c455129e11540a78165021a1eacaab87f91b29253e3fb86bb0daa053c0978911185d24660a793592682312a488c6e726164d020b9c1730d1a529c6a584d9110e2464a03487398661a3461648398152259239ad55319f11b560978c3688ab1cd441c86d508aa0c9c5a48e771ce6144c0c792510f1a26941bb8273025a5cbc73099788dab1cd441c84551692063c36a8343064e0dbc1398e4e8dab21cca90816518161b5460f48739b1a2fb465a44558e6a20e43b443cd8c2a141c24d8709132611541cf8a1910da03641e64839ab7204bc99a8b3e8f6b04bc61947ab8dce1b8c6ca47358e6a1ed43b487ab1691192e38e81290c9665748668277105e0a842ce464b82a2156c1b4934d0c9643223d5c18f06861eac727478d8686666c2b9878c8f6b1ed43fb883916751fde0978c008f6b1fdc41c8b4f329a2d34b5281070f6920e60ca81290686355c4f547f7825e2cfc0978c3710721aec3fb881a9073064419581290a1a15b438e93af2522655401e8eef097603f41788b8f1a86339410a81bd016e5c8c12d481b825e30d23fbc1910fee0cb494a93328e6b1cd460f8c712aa6302a3b4c12f18611cd639a81950ed20d545a89541103620e45b78b531c4e0dd41b98267048e2f2a41cc769032a2d4440d954106aa554c5b08b5f2d0a389c5ab90b71c562db240dd54110362dc4aa98b6090375d5c38947f78dbe1c4a39ac12f0e6a2d945c2955316a91cd61a6812f030e053461c8c1532923002389c55b25e91b5617d931a8d7704bc61c45f5832a3f522efc72713f10d7638682ff0e6d09ee36e87d6833f0d4419890e4825f0d740cf8cef1166239445787e5115a4a14097854f04f65aa45cd92ab020e2d445a58b3d0e4a177cbc38b410bea0cb43d3868319ba4df22fac27b033e153c36d8b4a8bbf09ec5a5819f0d76362c597435d8daa067e2ef85f504f6067c1ab81972fda067c1ab819706b917d62ef819f1816359c63045df833e09ec5a4435d833e4be4097427b84f60d747d1812e86bb09ec0cf978d1b0509f60898281020909ee13e827b024a0d740a885df345617d49cf835d024a04bc67785df02a268ac2fa88af0fca153c95581071166239493887132f0a6864291868329be3114bb6937d18e91c4e5df97d7176d17d62a78cef115e1f9452880a92556041c5cd819f176230640da97850bea3094194981b10162564006945e8beb33bc457812f173649c4beb8c1c8bbf09a46c5435d83ae48840978cef173622bc3138bff265a307213dc27d0bbe33bc45786270fca153c0cf827b0bea1c4c1ae87d702a24aac5288d8b34562f0408380a918aa606cbc385610cfe1b4c706984286bb1c4c67788af24e204bc2a7850504f651ec65797d706ba31da2faccef115e189c09795491825177e4b78cef117221640978cc306bd09f613e873504fa049413d85f5069235d4d0c92210fae180c297853b0a7e150c3b1869d031a11a4232897f0aaa067cbc6812f18d631bc61f8e170bbd1cd60cf939f18e109f62fa819f183e067cbc6812f04f61cd413e875b0fae14042aa8329129e263405786d31cb2313213ec12f05fe1c340cf8c6b18de23cc13e4735825e0bfc0cf978d04f60d94429887b181629ac3eb45f5833e31c22c3d5390c6d134e2aa85591895067e488819f04f61f5c2aa84d31b05130e230869c85c30d2c872419f898624440b485870abe15b4170875b33fa22140cf826f04f60d742aa814f0bea1cd498393fb065a5eec66b87f7065202bc08c8fd51ce61e1c62489a10b062ea489f4735825e067c13d835d0aaa09bc17084c30bea24442c398a50abe1cd4bbd914917ce02bc19495bb19a91cd613798a5029e0cc45f397bb015e336a2fac911029e161c40d85f5260e0cb450b8c048beb2444c52814f02d2206c64091ed142d130e488858705c222143ad819f04de62940a7881b22ba1284716875b09861c946038a4d1805130e0b491ed19050b860cf891104f60d742aa826f05c231540578be6896f24ec25b42e185c2067c137827b06ba155448885870abe19fc6e380a917cd0b860cf8c5f1222053cb6c419f833e31dc48881690b0e) (ReplayFast.packedGroup 6 0x43ec45388c7114617ac3528643095a11443494a93833e152e2ba84b088a7152c76b8453013a3c4c87c819f043a205c661905107be439c20f8a9315e707c4864454b813a3c4c76b819f1986114c04e8f1321f20ed42a58d4721cd236e65190ee88a7422452884531dae422404e8f1321f2067c2ba82652ba2439c6ab84b088a7335c04ec8db21f2067c2ba82390492418c81283c52b3200ec2f980b71a9a027457990ef17ca35ec87a81e90bea114a6bdd0ef033e1e941ed90e708da10642438afc97cb124c5494af39c1a38121e2c249204a08e483185751dae0f148778d9514461fec40a8af32c063d32579c249204a288c40288a50ff620548e585cb0472418cab190fb321612c482883b5102e229c87a48db91b600ec844819f0aea02dc04d825d17ca37fc52848dba1123b5c46d8045016e025c4d148db9dae43e4844902503f2288c4018865033e15d412e809b016e010c0238f8b21ce35ec87788db21f6558c4d1c0d91e99236e76b81f914462014452880110861f7c3fd91cb0b965fac06c90511e9a236c87a98ef114d236e0fc802b23ca0b14864829d061663cc1ac91eb2169114e2e290ef1e9a43ec35584530c9a453446d88cb194217ac4d1862120a20ed410a9918919317142f78af3118e23248e587fd039600048984425aa661fec8e588153216482c8288f4d04325b12047d025211215d442390f503f611d433180a9048a418c71190fb2ac612c47a683b507c2023c87395331dc628f43fd854929962054457822f10ee193c2124e23908e43d42e281fb1c460ed41f095fb21ce23243fe95329c47211c87a86ad03f612a4a4f845121ce4534bd795329b1717140fc8805114a03646c54e17a04a42246af90e70ba215d425883b508ea07e433180a92bb63b8c51e87fb0a92532c40a88af01b221dc7a684252ac60fec87d95fd048a418a706c847194243d2702c23920c6172c42390f509620ed41f090e71ace066487d8805114a229a6ffc84721ea37ae10290c897cb43e48448575037a43bc35a823f20c619246f583b51bfe43d42df8dc717ca08448284dffa1de43e43d2821f21ce10645da4deb8aea06f43c590ee837b422487c95d121ce172411f906309620ed41f38deb21ea3d343599603233e206482888cb0c4217a40de4dfd8076591a6fdc419147937ae87c90f50b7e4224359823f20c619246e390511fb643ecafd85eb095a231c22899f49b8f17bc31088a5101d36568128c831dad229e35295f8878b409476b88a721ce320c76b8a23100a22947c185d70bc243d487e83c52191229e8128ed7077a10646418a3c8e1f124c058461d81a63d322a5d0251dae0ed40cf85751bd643bc1ef90f51f82034c7a6956321f61a94aea438fa0c606740458d610a9603547a6956321f61ab432685eb2bfa229c40c88cb235a22f4afd861d071e1c3c10286d72a45363e8448f1301c643ba6abc3b5195e17246a2886501c6358406a88d521de022c7a68d5720c536166a2886511aa17240cf85751ac235b40448d849b1b35bc0fd8805114a03546c5d5fb1b0b3d34ab190fa9b07328432695df0331359eab196091e9a41440f499990ff606626b0c033235e0e326abc3e71b3643d46b690fa9a9746ac7a64c8199aa067c2ba8c8121ea2bdc3fd881501a63d34ab1823b21f657f48314c81833e15d411d906301a612b47a68465102e32026a3d0251dae107c51e8fc103ce41446a1c0d3102e3d3267cd025033233be0fb90c899cb3c4c844819f0aea038c5cd4cdd8422581a66dc5f7043e4e3266bcf1301be422266ac08b0476418a661c575096203848774cbf883a106c87c949f21cd32e62298b0a995f107420f90ef19530f848734ca3883a2aa2650c1ff2191320e0fe90c8990343ec4df905098c709d41b59979025931868738d7b21dd17ce87c90630c920784110821b042a43d413190512b3217bc8f18f4c80b717cc02d81ca98bf189c0734c5788ca461a5fcc0dd01b243bc76b80830961067e0cf8bf9155d3106c0f8aee980f5ad4577833d1599300e552832f15452fe60c88fd497df2a945f6c333156d2fae1378aa497cf14245f74bcbac6e2ada5dbc1251b091236ae48d47091a356a5c8d379161d294687780e301ba0394528460181862aaa2fad60920a1067e2fa819f0c01194e90f85448c0329c41a890e505c30cc4552419f8bea067c3ad8aaf0a1a157ca7182e10f0d130e0618ae285c339cc17096e32cda180426142e19f720b822fac19f0b6b56e4557419f833e17d4557419f94e22abc5588ab51552067c33490f917225c942868e73092a43bc2da90e51f7259b4b8d84c38ca2130a2dac66921f20cb42da86530bb643f45d2826f2dd52e9657586dd15c91cd6a7996ae833f067c39a4b9b896243ba5c8c71918ad1cd653b8ae115da2ba439a8aee96df155cc324b6db2fe2f525abcb770cd22e0a5a3c33f1a7d297662a833f06662dda528cf4d18823c4a052c0a523b528de864902532f207f4b048ed6945346e4afe47658d6616fcccb465d8cba1d9250bc12f0ab2156c68b49f9afba345a39ac7352d5d1ee60978f2b17461ee43f186dd2cee2e023dcc12f1a521ee45bd4091a4b60cf4048468fa4b60cf434749ed8a1a30224f5c12f174634fa4e5c12f17462e0a4d0c12f015e2dda4c6cfab1f1525be52c99d8929f0a4478440eda71e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4094844808f012a024c19b800321de0e4483180f521120efc82881e30bee103c7398e770886439c0cc8a3d0ff60ed4ccc97651e9a471c2898f1f2e961c64b2e4391800643bc049839121110efe2fb8a5a8723091407a4337800643bc844809307220cda1dbc00321de024c844839184ae03d219bc00321de024c844808f081e409419b90f503f60c660718f1308860c648734337a04a000c8779089066e0d6606e8f4c866f000c877908921f6024c04a808f081e0cdc82881e301c63c4c221824521ce418c51e83b508490cde19b80948007024c0018095011e10f4789843521ce00cc21c9089081e0d6487d838f21ea170c1c89063011602c46b087cb076a1ecc66e90510b2a3d3423284af26664bf21c8c09506b243ec049808f087a3c4c1df908886b3024c001808f087a3c4c21a90e70066103c1ac824120c50d660458a290161000e049808f086a439c84488db000643ec049808f087a3c4c21a90e700660254844840f01aa02c47a6808b1b36418a001c093011e10f48128f13086a439c01980952112103c00190f503f61ab46b788030ffa1f3441180d501623d3404583588007024c047843d204a3c4c21a90e700660254844840f19f21fec40191cb0f9a03540588f4d00060cdc82881e32be10cde10c992a812742241db90ef012603d60718f12812743e41c890f50b7e42243598093012a023c207833721f243ec32183b7072243bc84490f50d660254049808f081e03d46b688cf11460f0482881ef1b26120c67343c180be43ec01f840f07810ede87c839121ea16fc84486b301260254047840f00b23c4c1db90fb19ba41440f785ef05aa418c1dfcd9b25dd0ede87c808f012a024c1c880591e260edc84490f50d66103c32185eb1ada233c8e5881511460efc82881ef0b2a642c6c981cb1e9a418c2288051189d0efe01f8061042202121dbc0952112355c6544059a1f243d4207843700b216fc84486b3081e0cde66e905103de17bc16a823f20c5016687390f921ea42247388e7521f6106c82881ef033617ac321837b0b7e1acc6738d6d077e0edc46788d30f7a472c451859f1196209c5f181cb0d221c443a9861f04e20cdc02c948927c9106e01f90f9211201841e0c211010a0ed46f58ce68773017c0424391812a024c10f90892c3a41440f580950126087c545438f87ce336a0f5c1eb2191024e844809321f243bc35a8ab085ab1924169d517101d043e0f185cb3226233c46991cb0ffe57c40008a3281eb43ec877808f1e9a60e465c409384ca43e484490250b960254047840f1ce239d421b90e70072016c87a86b303f628cc5308801100a1f7c3de88a52b9e19c4336861f0ece154c32286470e561b74bb090fd1206243437e884d112a0a3cbe080f5021d016e812803921f242242e58e711cea07e482881e3146628f453087fb100a13fc8e588150f7a645487d8b3120c658f402d8003012643220fcc061043237f204ac0951dae42240cf808f013b10f42a540959dae42242a590891dae067c87c808f086e439c2e4809d1dae4224207823f20c6192404a90f50d664764c554095813a08fc831808f0166422476b81f921f610dc8738045013a3b5c01685c92112023c20780d91e9a32f4828805303da02541da80f3b3d60e3204ad089013a3b5c06c8f4d197a41440f6805308ca3f542fb85d90c9200b41bd81a10c6e471c257872b0b0643240798095154e07b402980d90b92023c20783c107720b4c0e38809101a22a4421866d04de0c42169ce711cea0b5416984db110e672c55540f382b606747398e772c7a20643d987b1038e03cc166802521ca01948c284f8812719242e487fb100620148e5881510ca1ef40e3963d072219bc16a82d3012602542a98751113907e621b90e70b92103cc8a88cf11a6472c40a91ad2fd662ac82890f50bfa084c11f90632c06352a04eced72112023c04e854b211240940fc840f087a110c8778d9721cd027676b90890a96422476b809d033f0394877409d9dae023c207908921f240942e5802b03f228cc40287bd322a43ec4018865086e439cc5590f50bee097462b89a2811f0274047824b071e43bc42383b5204a0274229808f04a23c4c0188cd5033e1c3c3e587ff0836439c3d290f50b8a3284ae9441b8ba2106c6b04847813a114c04782511e26067c65f8af1092e2c0a1c7d02508a6067c2ba808f013a12c41f090e7108e43d41288f1319aa08ec8318d671b0643ea047d08914a22a4c1da8453011e5744873809d04ae3c4c0198c8121ea170c1bd84752112067c2ba8241071d3206047809d04ae363c229819f0aea211a46dc7cb0ffe33e2047d08914a240948448453013a067c2ba808f1e26236c1da83e721ea17146c648db833e114c04e808f19c90d668318fd51ea20d64138445388a6236c125809c91b73b5c46d90ef1902335e0708f129903114c128809c91b73b5c8128453013a09446408f1288a73b5c844854b08a6095c04e44539dae4224229854b81be3c4a229d0891dae02740cf8453076a294481290890aea385c87a8d8b15ed114e844819f0a96294204ec09d21f23c4c22988da994741445f2c1f32191114e0cf857508a6211c87a809d1e2643e42a583b5195e0f846c290e688a702747898ed70c3a3b5c22990f517ca08248644be595260ed487c845321ea16fc0cf85752ac6) (ReplayFast.packedGroup 6 0x3f5413a89e9059a58f440c88410619268e0f48f1320a243e45798ed732f2268c229d73b08a618f411a90ef21f60f8c83186a70f5a439a4d1cbe521e9266601f838f07ce12bc04283b92e19236e44e8786919f143c3f048bb8a5e475a44ec52f28211496092818c83d308e40f4445197ba04bc54c441b9a5e04bc58d41e98152099c00190f920a2418c3248525049240946318451017207a45dc854f19b2541a0f4c1e703d23b5c87a8e5d2d8a566420d982488a3414487282491e9a22ec40c87b332f2114402a4525a0a2000c054826704924094cbc812f17ba2f6c2a7849d2a0e1494ccc80350ff628ca220c431088121866188847825e2aba035c06b21d92036257970d09611f7eb0498232c3d19662ec91ce8caf196430195e32c72076c1a2872500da1e8c29f86571ffd19662fb869f0d3624ec32c93e3239d187e24d89988b8b17bc2e2861f2afa574a3e6c3b71e7d1f2e32d94208f8f17bc30f4753827e04e427c471197d62ac2387d7a115491a462fb85ff0e8d17d62d699508be315c411194fd05d24742229c5d9239910e611286032de50ef68ba82f0876f1804538439780ae2a72032c0cb00ca47521c8c4e90a761e8218cc191176d078e06c80df1dcd03d6042851300c5019603280ca81274714bf5408f811e3b5410190c2811f081c1028ecc80570ed425540018056233c46991cb0ffe0664519904f000257c2015c5cb3229009e1da83968007000c013824b0126000c51b9025004e024c001808f081e00ac76b831920c60944789803103c61f2c3ff91310332171487390f504420f8c953402ba04a000c013808f081e03d4828839121de0c64831802b1e26078c3e587c70f6666641db402b8056103c22190e70ba20ef41c6885d2396036c1dbcf4d076e43221c8d025004e023c2078435087a439c78985d10632418c0f188332bb50c66013823b000503d681280710126009c001808f0c0626e420080f52bb2076c10b90f504760c6483140f5804e024c047843d256e3c4c1c88f4c804f024c00180f521ea114c01384388b8719b48d891f088a7114c0478003012643e407a90f50b7e103c0138ed72c12086c01f90510bde136c87786b1046a418c32491e30cda3d34469805f119602141da862089b75824828821b09b63d3411a90630ac719248f144db88ca4bf4cd08275068e3972013c4db20a2000c049808f21f203d487a81ad1e26009c229840f046a418c8f887cb0f6622da26dc08f0006024c87c80f521ea06b47898453041e578c30e4483876a1f82229c0f521ea024c001902508a63f040f485f488a7023c001809321f203d487a81ad1e2600c4207996510061f340f180b120c6021c3504451859a432221cced72c12328a0d6c1ad049240920d6c23920c6192420784251dae582482881e92c1241442f7823920c619242df91e31e9a017cac2846521de1ac433688cf11a6472c3ff88cb146606b430f8001348a4eda212c5bf081e2bdc401880510ca1ef4c55866d21ce1ac421b90ee81eb43e40498003011e17dc07a905108363c4c21c8425000628dc0494425811e000c04980f520a2106c78985f721f2109481284398ac608d483184391dae0e3c1f184488873023c207802708721f2c8f84439876a46b46a280e121ce0f7c8774425811e000c04980f520a2106c78985f721f2103c018996510061f340f180b120c602248c38f4d08ca43bc22480e12b863b5a20dd0f9049228dc12490250472418c2e585f708363d34ccc87fb1446066476b90e704420f8c628441b8492409486483bf1dae0884ba582750783063c09643bfabb61fec8e583b780a63f5403490e5059a071a07ac0930bee000c0478e731cee085cb1c81db00da01ac87685a312761a7439284012bb21474289991e8127000c049824b01e90e460698ed6866f078c41995d28633023c2078af710061f3443281e33156439c2218f1281eb03d481241cb81a63c4a07ac09321f6000c047840f04a208ec789906319aa1934cc381e2812743ec87c86430006023c207809321ea17ac3528d6d119e205445180f503963b5c11a9063241657f43498f4d0116114402f95851e25072e07a90fb011e103c6b688d50f9a000c047840f046a418c1248f130116009c05840f5a1f6023c2078d6d11aa1f3446987ff119e20548e58003204a2bdc76b80f520c6482c7a681e31e26072c82881e93215078e01891f08397085402f9585304a5b1207ac6a50c864094001808f081e08e47898ca12bad024e87c90fb0006023c207809304923c4c07a8ed7046a418c04595fd103a1f3405880332b86439a07ac00304923c4c047840f004e08d40f14093a1f243ec001808f081e40940498ed701ea3c4c01881cb03c7662483141cba04a023c00190fb21f2024c76b80f51e2600c420789b303963d3404480b10f961ffccbc99648397088402f80a12e8e313cc129623010a4ffcb9d925104e903d611090250b96190c207823920c603d482885f103963d34cbc91e28397172c02f96c51bfa0ed41f190ef21ce644c01c8861071903d640b81f91e9a43bc90591a13225024e81285cb21f6024c78980f520a2350c00140938b9643ec001809320c6025482880f580a6079c2f891f70395025640b8f4d241620643ff8c831445024e11c8003876e4094844809521ea07ec00190ef0126023c2078318812b)) (q (ReplayFast.packedGroup 6 0x519202ac5fd2c3601b40354053807e0184c8e80848053085c40b95ff2c72586c099806d0cae30f40148725068a1e8ccb9853b07ca25bcc8f402992761a7c8b191ce800301540f0800321f24144097800100a6422402c805b1e26043c87a86b309b63d3467d8028821f43e48448f13000604bc0f080d51e9a0284132821f1dae200435090fa80b7414402d823f0449016e04d908921f2043c35486b521f643bc2fb8c571e9a08fc8448d5f21ce036476b8a6700b5043e84481e10f4a3d341ac8cfb1dad01660299089000604bc87c805503c2418c32480591e2657340d98815204a037c4108ed704e2087c632405980a6418c8448003025e414487c805503c2016487a85ef0b7e1acc08784db05aa3b5c44c8f4c80b3014c12e905121120004001812f21f201540f0821f1dae0dc40168801099e3d3487d92fd033d014e000827300a9000682890f900aa078400090f50bde014c84486b300b23c4c06a8f4d2192000c0978fd5048627d48724059800243d487c805321121acc828805503c206f40e3805921de106c11f90f921121acc2df85ef20c6192416a848b1b8d071e0008053044a01520dec00100a608a402a410fa1f242243598003025e07a2029d0f9000243d482885ef000601540f080531e26043c10d9025219265943fd8263239606f435286b121f643bc6cd95f31e9906f6cb288050f7a16fc2e2841b0e5a02bcaeb86710c8a492a087d051000243d42f78003025e43e402a81e11dae043c86480f30d4a1ac487d90ef046a418c2b18f4d036a4bf42329563334212bcc7381d71aea3a341429569216a0b246668c7f199e552c668410f80a63c4c00090f5000643e402a81e1204a659440282630f7a034c7a695eb21f602bc6b64053800243d487c805500a608e42f981ad21f61a94079405384923b5c87a905103c2409407986a50d6243ec8778239035a558c83181bd1e99000687c8055000218ac1df908901e61aa435a90fb21de014c1328261043e315c0f18ed680a743e41df908901e61ad487786a921f601540008635021e087c76b802d29c23d32016c0d92111000602a83bf211200047898265043e00a606f8ed680030efc844800320a243e402a81e100021aa435a90fb21de17dc6af90e70b92043c10f8ed723264324029802d076a03647a68c572ac6418c2078649071a21744328867239623543e281c70cde00a416685e8821f357c87385f72112015412e8c571e9a036476b884117f10006001812f20a2000410f8ed72192014c69a9089000604bc0f08271036a209464b87b305f6071a000d0f920a242243d28f4d03c2409412e83591dae566420795eb21f600040878d5f21dd0d66001812f100243ec07283588f4b07843d29025043e036476b47a5800604bc2e58271104a208c3ff87b31152576c0cc95f31dae439cae7840f0f490efe82890f900aa078410e8221204a3b5c86483bf1e2665943fd82632396034c7a680e121de07ac87d91fb21ca090c7ea43bf80aa414442190f9043a40942e590c904423b5c0f083be9087087481282211dae43e40f08f4d037a08e483145e9859220ba2cac54501461a8200fc01f0d41114e3ad956886230ed425841eb8bee315a0ded9990ff6288a0cdcef101a63cb2079c7b51561015602a90f920a2422407990f503de066c0f5803f037a3c4c1308d8f01aa3d346cd83b921f60ed46578ce6837b422487a81ef21f21acc0cd81eb0b7e016411f90ef20c606f432483b51b8d07ae84481ef21f21acc001812f204a09944648271076a2094b6287b30b2a3d320cdd08903de000c09785ef1dae07ac2a581ef00a643e4359898b0b7e17bc0cd8045047e114c831878321fa19244078bfb1186665a0f5ced721f242243598311033d03ce02a9051211243e40f580f31dae17a45dd86b50d5243bc1c790fa8bd303cc76b90f9211207ac81282650bd243bc1f38d5f1a9a439c420c40f00b517a60de83b507c637ec87340f38006422487c85e901ca43bc09781eb100243ec32c83df21ce00b42e483b500a603647a68465095a103c07945e9a11207ac2f448018d52024a2f4d08921f2409412e8a230ff6472cbf580d921f603947a683598bee315c87741bdad8a0d6202cc0590379136e8e2859488a75cf46c38f8b219242d446082c919d25f82188ced721f216fc844902515ee201413280d9114a3d3431099a331dd0bae01f971283d3471445b41cd8e761cf49cd80f480ab015442081e91e26414487c8267062208d40e690631dae192401f8453025a27a41b590c9059a2ec47908d8705d5114e76b8003025e2f745ed80af123a12745ea88b921de1f6c4cc80ef174243d2188c0550e562104001812f03d23c4c82890f9204a6594400884318c6439486482cd0621015642081e900aa3c4c82890f9046a418c32481cd1dae114c01f90f50bde478c7a6805f010a0ed46578ce721f6136c87786b11775073611a90630116099c0298275025a27a486482cd2c7a46fc0e34055a0a221040f48f1321f2409413199650ff6472c4018865039a3b5c13a8c63025a439486482cd00aa3d3402f80a112fa102406441cda04a172c828805318c6439486491fb059a43ec0e693b700aa17a487a8f4d0c72315c2eb8c60908307a482889a332f243e47898af31dae1cac001812f04ce43240f9823521ea418cbef808b051e) (q (ReplayFast.packedGroup 6 0x1e765f793e68e5b09bc39647338912491a396c12f17211a4e0978b9915951a3e0978a7b0e6629f2338c12f1541183e0978a890c1e29f232bca8914fa286453c46458c9a154c36e86448c9b04bc5564645825e0cc438897bc8c3b65f4303c10713d90eb630e81390dba01c420a8083010217cc39296cd0e56271c0a786dd0a02156cbe28751254a2f54481890d0c2e034444a8957097e1364920838502d6529c14083ad0172181c68644158dba1404259855b254a2e8c481890d1212523444a84bf082a33f426d93da8c3b1b743b3861d1342272a30ec6dd0a0214340a79253020e49242f9d2a5120603445d19437015e331a223c44504b2111a2f5c2ab134d17a653b93c11599174e500812f126917165bd812f14fd169e5ba812f14f116563478a76878b054c9e08173078a33222a5c507262d136e24a849b19f9124620a948c84f71cac13d448d8e5609ec52f448b95922ca417d8ada88ef21cc61c44438eaa57a2212c4252c8a334a212d62b067a2d921f2c09f025e0f9442892712fae5fcc0978ad525d629fa20dc725013e04bc137850d02524e2c08382a9065a0d8442886272f822ab21f2c12f25ae5f3c53a42a985520bba1e2c26f025e629c9bc8a7486b304bc481890f250a2164b55835914e9061609896cd018e06121dfc1532f750d6619c8360859b19a45b742a7825e2fb2142c48930b109160978b2716465dfc562423b8912637a107c12f1551081e0978ab0813b064404e41ff945632920fac12f14e1078e2ab8c4a839704bc55b40e381ba038c756419f81c23b9204fc12f15650276286943a812f04bc55a40938aa65d8202ac12f154500b60978a8a800704bc5534001805a00040338274800300b40338ed7000604bc000809d1e9a015404990ef1a0603841f68f130886566a049c05521ea00b40008ed700ce000c09782511e2602bc125902515ee200c43298ab21ce10d461540559dae00b4000805521de03840fa4055843a409476b809d1e9a205c82880010476418c1288f13137e0a1487d402d805a42240338ed7000604bc02a90f5040e2eca02ac02d0002174c0498e731cee0152016d08900ce3b5c001812f0002078401680df01ca3c4c8778fd5012e10f4cd181ff032e02dc87383b5024a144412b80431bea40947c58c01021a3b8a033c067013e3b5c00081cb0476418c0cf95e3102e092c87d90f5204a19341288af71e261fec66a9512839709cc033419f8396019e033809fa0a23b5c000820f0126027c87a819f21f608ec83181e303eb094478941e383ea000466a85a6833f3b5c0fa81cb033e43bc0fa824517762ee42488bb4833f00042329563095e103c21a824b076a439c51e9024813f024c1078ed720a20004153823b20c6027c87d819f04a200020cfcf13137e092c812409f8002174c76b95bd033e3c7c579846503c60dfc04f897729810a9e04981cb9dae02747a6419f8bee26e204ec00104a2072a049d0511dae000c097908903da067c87d97eb01ca202487787fd013a43d43568092813b42240f6809d0001067e0168ed72112067c00080df2c023c4a107c273041d0916207800110be439c2218cd6841f3b5c10790ef01ca4222107c20f20a23b5c114908903c2000414290fb2fd620243fe809d813a000425883df21ce037c789824520c6095ca999024850b19442329420841f09cc016cf4d005a3b5a0ffc43d096106ce31d850f036504ae095893c83f334d40978b2283d335246a98d6308ee35aa0f1c6510bee4a9c34e84691aa9071eb7892a0837b15c43ce8594836749147bf419b9a821232095c12f1415043e09598f8812b003414240618bb65392014c67b1a9d0006000802900c208d4844809504223b5c11f854a812b000401482a700c200a411a908921f243ec35481b280c300a404a934b0336043c0f0902521f2025484480290006000487d806121ea547c05485eb0c861aa42e5812f04e2218c63588251042208c2ad87ff1196228c4548a230332229c34999150a0621aa030d08904320ddc1b88ed701b201847a6419b812a00a4132809b0d420254001812f21f2422487d86a91865043e87c8095005200040879089054e43ec3548bba821f40946779088812b409404a8029021e08e47898001042a3b5caf5861c821f09cc000821721ea43e487d86a50c86085476b81e10052000c0978d2f04723c4caeb95d5081e0ed46614095800200a415390f921f6066c04a90f50d4a2eea04ac0010052205c4d98f4d1dae08e40e54029a1f239dc7398001021e00a404a90890d6643d40d6c21303790256014810f21f20004107809521f65824af18ed71e9a09240e54095841e39dc73986a5037a43d2014c25d005209cc81280010052085476b906321f2085c87a8649000604bc1318425078a30c2014d0f9204a000413a8263012a43ec301802903b643d40d68c3c812b043c83190f9012a00020cdd0250336000204ac6a50d4e43d487781f9012a3b5a087c001021e06cc0e3820f0422019e8448ed706ee0dc40168f4d00ce152a0e3c1b3021e09cc12e41b3800206cc5dd8e771ce643240de90f504123b5cb0f80532c4106f62ec805580aa592a0d9d02500022eec0cdd0c903fa07fc87a961d1dad043e3da8002811f09d412e406780ce05fcb9a406b811e420c83982091d8901860bf97c880b7066c75e40599f12) (ReplayFast.packedGroup 6 0x31cc75942d9856e0f9c3a0428580ba2aa2076c12f185501ce2ba80ed00e62aca0b7c0af33f2053ca4e8d7109463562076c0ed082501ce03995b901da1bf40b2899700e6208c039819502ca56e419186fd2aed03b6191807281270c8c55f407380e630d404f80738a1a017403980931a322bbc50d8a1f01da4cd4a718b8508ea67e40a78d2326b2128c3f387e91a72342c436889110fa34b40aec6150a0e02bc2ac838702ba4d0c07384230842042c08483a107461b8436b8667305103b66968d3f0dba2bbc02e8d19015e27ac5774093812601cc076816e848b2d54ac885c482e7312c647979f16ed05be286936f0abe1c2402e857508262b845728abb10b61b8c468967709862234bbd811181ce2b7a076c3290127017403980ed012602bc61b87b901ef017463340939a2e312c3aa93f501262972076cae115da2b942a88755174a48bc049890314ee4a14b8040ad825e228c4324073815a01cc076812f266a2a2458c83292f5a2b2a076c05d18aa04bc57d8b1901da2cb2039c07325f60912056c12f156e01cc2af977b266a0914137860f06721174396407380ba01cc32696b9012d01ce097850d160e312c0f186dd12d2497c0838c0914f501761e6812f316a14349c38c2d02e601741e6812f0a1a4e1c0ad855d0b0a11d4c5a82850e32106c0a794310fc60b6452681d7051e35cc4cd89790c161d2c29d80c3029e15b43b99289065a54dc9df816f02324bcc3fa94d906360c74b9c88870d0e4f7c28a837d07fa058c0b0822f015a03dc40c87dd0f62044403984ff282d0b661e6915d316a1eaa142c3cd025e0d7cc5a8c3482e701741e6812f06be14349c3815b0aba161423a9333316a457469a8b7f1422341468e81730e3250c43b0876310d235cc30594431a4e26545ee4173825e34d45bf8d051a3a1c64699405d879a04bc1af855d0a1a4e1c99998b522ba03cc02e8d231a3e33fc0a881731a360a1466499fb1bf23242142c12f1c0259a43699671192105ce5bc8d230656348432b83c480bb4574c5a855d266614342c2847506be0f34079812f0aea171c2ca88030186053c097832b0cae109414293bf02de1f8c97987f30fea221c0b9839f33aa4f7c24686870d1a14841be83fd272a3cacca38a1b19a634b418e802f01ee047c27f822f0a36206416c87b100e601722cad8b50aba4ccc1af83cd025e457407985c70b4e2e1434685950b8a13fc3498b650f2e37e45aa4693825e3804b3486d32b5e2d522cacb850b4e2e0c19585c50b2a2d9432bce010e3a04a486945c79a7a294c5c045538e3a147e09482f0891b34fcb408cd08837106c1e6d8b5154a14349c38aab114e5b6c45380c3079a0d7c286938702b615742c28475316a45740fc894115ea1c640a99431149a1f443b08763310e35cca218a98879b62d41e68aa4877f0b841f283bf0e590f962e381f8879b229c2869387316a2aac0799a25156d0d7e2a983cd091a0d7c28f814f025e1cac2869387316a0f9464895570fad0f968ae855d316a14342c28475025e053c3ad80c30cae29341f287251829195e0a7812f191a555c6804553865212362a9851f079a0d7c097855d0a1a161423a9387316a457432b8d2119fe156c13d8751091a1fe42838615254a255c6648107121a13549c588713019195e097850d0b0a11d432b85070c2a30dc2ad827b0ea24a944ab89030e0a50c232bc12f0a1a161423a8d090ab609ec246929d198a2104481455386be147c0a783cd025e1cac2ae850d0b0a11d49c398b522ba341468e8d370a0e030c2ad83e518421c94a188a4d0fc62234481874b04f63cac3b880a90cc622741c284bf0fad147e1af841b825e157499998b5167d0f361af85750826106c1af857522ba1574c5a93330a1a4e1c1e68329025e147c13d85531a4662243894553825e1d442ad814f02e6141c30a8957254a13649ea89028a3f154c69f41739a1605cc684441b8a1a4e1cc5a835f025e34742ae857522ba4ccc1e6812f2f0234e21e6c12f0b4e2de45bf8b85079a104c3a6832910c90f961cf85070ad6047c386851f27d50d7e1af98b515490d7e395855d0a1a4e1c99998b522ba103c1f2841b0ece0d7c0eb91490cae29c433f8cf10da61fbc3498615224a1e94388909e8f4b08dc123824d20d240bc7038f228d27451c55e465795062bd4585865718421c9443146578a0e030cbfb435f87ca1574286858508ea4e1c99998b522ba195c3d2869305c21cb4182835f050a213a3d2c41b0e56091220dc3e5316a0caa1f2c3290aba1e94453850d270e161423a8ab1156a1cac999826f07ca1c9420d807115561ccea1887d10e65229e2ae933314e11e96194855d0a1a161423a9387266662d48ae86570f4a2c645849a2516251e9617088a7165a2c9c3d286dd2641229e19c999311472c34d12886a8caf2a0c137865691332ca40978d3a90e72c340978d2090d734dc0978b2490cb2e0c0978a8690c7054c526485f8a161d1a42ecb730849210e2ba841290831c94a1848238aea0c8c20948098aea200e1948412900368643518fb71ae91f166208ae88aa734246908b470eaa054c061868d13261364a6c41e38aa6078a3dacd1924b6331a3d2c5190aa635fc5cf97bb1ad103b607697d68c0f1d5418e4245865209122e3c12f15062c9c9e09679184209dc2e340938126243444a86072f81)))) (q (q (ReplayFast.packedGroup 6 0x1c64718944d12c22a841a5871125fa43dcc4893611c021bac0bd84ab32ce0b841f3953904ea36640698dca850b03dc195419383260c9c07b807303ae064cb8f941915461c3414282fb059a0b7c55a42cd950e23cc0b2428580ba01cc07b941903ae5c7c5518285158a29cc39a8ac8850b2afc5838a7b2ad62b420c9caa500ba01cc07b832b0abe1cac5548285110a11d41668c6905a20b641378365109e034416d81932ef645244f28a79286e2b3a16dc26f06ca214c43d884f1102211441a82db0662616216dc3f714ea0cbc13c913d0e1a0b6c18b84cb09ae1cdc43784572406183434391e285b3378454142d1958a29cc55c826f24690b3644284750abe075c98396e30e220cb43418aa1060a0d6c427885511ca0b34555977b15624c0c55342cdb0b229c2142c0f703c74cd4195419394fa2b0441d8ad281ef0ca4191819301ee0a1403982cd12662ba45728aed126212cc2a8849502a61d440f18aeb231235cc297924d289a1a0c168869519590b462b584c315c60fdcbaf845883c72b942a884b32f66273c0f142cd832603dc0b48073059a1c64cce934d056e306a0c9c3290325081e6e982fd05fe2a6a0c9c323032603dc0b48285051e01cc02e850d040e1c646b9817d173a4d344bc86d30dda0aac15a82b705a20b64a2687a3239e0d2c87b896327150b663b182d90cd23e5485d9031221a00d4c7985d123fd0b66305894112862c4c57a944332e201d454c42d195f22bb458b82d901ce054c19894bb15b5081e55a8193050a081c166cab301ee191455a420795d22b7c57597b315c9064e191850901ee05a4142807300ba15b40c987191ae6659c5ce862f269a0ad415b8e2f040e1c4413a961b059a5dec8b283a9094614acb7387532d910b360b480cf0c023d0c79e8f391e6619a40f28a98840f01cc38c934d055635cc07b81691292252ca60961b069643dc178419381ee05a4284807300ba15b40c9977b22ca51cc1d484a30d2a14acb73990930665b244e3974701061d4c050827525da5dbc1684193954a03dc300871102d2033c55a82851e8e093c7ad8669040d020609481150102051a07bc19301ee29c20f1cadf17ce2b8a07bc1e300e65064388828500ba3ef407b89b7049e3f8420f8ff083c701cca0c8711013a3ef404182748327064c0f1832314ed078e03994191549064e0c881f4815b1d4443c4073874201ca049d437184101ce55b83a10126064c03980ad0a160f349ec918924aa11d40b2854706820f143a6838707ae49a448c86d301ce2234448884512120b345418ac503c630821ebca7915ea24643348973159d0f161a080ad00e60f340b293d908ea4954049819315f22a1c93486d301ce223442283230eaa653419f8ac902a60c6c13c8ada868301cc05683cd2312151c0b292550326142c02e8a7b160e0e1c55f89190dce292c56841e38682054c9324093815a208c2b4819300e6142c1e287670e9a024c2ab83cd27b22f9c23a83d7059a240c942996114fa495c0f1891915a50f5e056807302ca12cc5f393d90326142c5418b0b07ee030c0f189192ed230820f1d9bd056e1d043a183e72879024e1e2819300e602b402e8a7b160606540b281e327b22f9c23a8afd018650ac481922f0dce024a1e2c569032601cc056805d078a0f349ec918924aa2f9c23a81650a8e2a1c5928b0d09660fdc061868d2abe221c3aa8153113d0f360ca80ac878b56e458343bf8cd252421cfc751073d0e862ba838708250e7e0a8884c832702b40398193231214c46f84387864602b21acc0e722e24d62170c56d0e3a4d84700812933c60f9ca9c917b0b2626bcb9e8db11b5e0a446d64111825e3244cfc8b54815b02b440480ad0d7602b42ba8413015a04441c3805d142e0d6405783a1073e053c0b187e30fda0344487913505c10e860978b83074a2dfa1cfc14f025e68446684387869a2ff21acc12f16ee053c4fc42e1859a3082088c0730a161c743a3874305560adc094938b05e208644da40ad815a04445778b2704de4cd454482e115ba054c3ca832915950b8608880ad00e62c6499a8a8915de4f5c142850b26c2380438e93690252182c36986eb05c22beccb880711096051a170cacb02521c749b0850b0ada128ccf183d70c5254e45878a9f14da030c18191ab1b9d04461708073015a4954142933510b62b941c385e92cee38041ac888d0da604421c3da350bd10b8603980ad050a0b8499a839f0eaa0e1cc398a75173230821cfd3351c020d643698333073e09bc5cc83610b4e171462f8850873f2a0c57a8b132cee22340734387958a2e645394359a7ae15b49b08e010e3a04a41ef83e72a721dec8bd89af1d163a8c20f8dbe85c30ca405642d99c0204a41cf82b7336902b614280ad05b22bbc5968b2704de0d645448aef05c25baa1accb2d164e19a402e996909462bec58c89b7070e4434127908e85b302b41428073156a0b645528ab1092a09bc166866912160d64472942d26c10b66039850b0ada65a45fe8319024a4ccc231852b144a13e2056cab7050a01cc05682d907422ba43e28ae314ee0b34c15890287430a1403980ad05b21cac02e83e5077e1a3a16cc07300ba65a4255832b32d2027416c8dc2815b2bb45928b0d015a09bc3468bfd06320cb405c96bd0e721c54305936115b50e7e38e87470e86182c369997086bf) (q (ReplayFast.packedGroup 6 0x964002941305560d2409287250552025c02e9787134e341c6988d3b1a6a68645758503092e195491086a31002054452287991a2a1194b358663015222ea002c05d186207fc38c8571056e0b0461b8285154a09d4196854909fa12cc09282db059a001415981e2800b11d413a82d92c961594a20929b2b860f6c3a9852b0a72111cbd884bb09720a340a888ad115e0e7c3f28163000a10447108cc685b7054427e82d90ea20cb4092805d3092532cb3588ad115e02a442287e5063a4e543cc822d020e198c12f9441253606fc32c817f01ea0214002880d1c750b0661b82b703fe04941428275154a261c38c82c109fa0b64289944107b655e43d142cd82a213f416c85490aca12cca65966b115a22bc054839f0fca4e543cc81070cc6105ca20929b07ce570c1ed84490ea62db471d42c182a21c6427e82d90ea215242b284b33092532cb3588ad115e22c40548845073e1f9443693950f32041c331841728825a9c03895c330fe041c30586d3097a0b041e7865919fa22743d442b783fe049414282cd186e0cb40da84fd0e320b6431a98490f320b6c1109441056e4d3216dc6630ea22a94a6588ad108a0544455966a859b30dc28987191b226904092828509fa0b64305862b0c6a6124a6588af11661f9447282db059a4e54110901485b724c4574871120b90b6628987450da661fa166c1510ea2144c0928df5036a13f478d9849299659ac45688af015221143f29395020e51943cc866304be5a9c08281a529d623ba142c05d1a4a148c572416d8a9a05b212cda192bc61a8a122c011288507fe04b8c3483cf004494441e3a26e276c457416f80ba211a04bc16f00ba025c42341db902623f20b7c05d064630c404bc1db02de025a0edc32302de30da0b9c725024a15c428897871c5e14740ed853b0c0650320b7d7c3115e49c40b797d70c9905be19194df185d05761be84b5073d04de1028fec8223041ccbe816481ef09ec9c140ed867653240b240e7a26e0592056c6dd02c901ce557805d81ce0c9c0738073015a1c64285941901ee01742b68b9d01da075c718971f289a0cb41b4836723124f64a11874712f2134c0b2852b08ea1b4cc62860b249a1c042d9869d094611848e784f9023204440a080712fbe04dc9338b4102ba27dc64f415d82ba27dc64e415d8cd226440868f6a826f201c602411182465c7c09b8e190be102b6073832700e6039c07b805d0a1a0654269858d106e03b4088815d02ca50640b780ad174e20b465d40ada83205940b78669015905be5d6816f198102b6057941902a211d40b284b302e62d64056949109462e2a0b9c0af02a267e40b18cab0fd2128c43e84231885057608880e701da1bf40398195106e03dc0b2805d09a6039c039941901ee02bc0b9815d1842078c1528b5c83c7053ca62816282e705ccac88b6082e7053c7c38163298a32220aec6dd0cd23ca412c912c822303b4073819500e620dca0c805d022232946b28b9324f23382088c0ed00e6039c0ca80f702ca506402e86fd02222e54bcf8ca6822307fc7fa40ad975a02b45cb40ed8646039e03980e70222078c718834b01ce017403980f703ce04440f18e31065a142c0eb871912c24f5c097966f312238043fb86eb02f612acb1782e113420b6414280ec8223079c07b80e700ba14340f194e308ea04bc3eb8245029e206caab8173192e270c4e2935902221f9c3f484a310da224443e815d191909160978b811342091215acc21198a185466741e78656039e194850d05b603dc097807300ba15b416f8169029e206c38c8d73284625e437682b5056e079c17f80e7059a2824503935929421f8c1c8944d166e034429f96ff2691039ea1186d3062e053c50b812f015e12549ac87e70fd21fb4448887d121e039c684866928290c5e0a7812f06b2341217fc9792846182c38c816901e6659c31482ff28e6459434a817130664a8217fc15b029e04bccfc849526b221cc5028bd70fd219a459b826d11ca1af20f3d4230dda25e438c814f0a1a285c0978d131406174c68b8c4b0966079c67e84db05fe5284a268b370a7e165c1d7862b198e11cc5ea8b6d2dfa02e403a977285ff33f42558d0d0b0a14bc52641e79406344c38c816932ce18a47178bd516da4a8459b869504ea586c68680cf2c5e12243998f3903ce3cca16fc50d01ee04bc039805d05be35cc5ce942312f21b4c15b8dc316fe2ddc4d08b57092a0bfc2d394910b890bfe4ad895d16fe1c64cb3862916664a8459b826d0d2a09d4067962f1e850b7e07b881b05b703dc39587d706520b7c07b86d50dba140407b855505b603cc334876b120624343f58895097e1554259814f0922058a16fc50d0a0203dc2aa82db029e05a4097807300ba344c68b86dd24a6041c2f9929d0e4a4e2c4818071075a105423a84a32862343216dc72b01ee1f5c07b812f00ba0b6c5bf8329025e2ddc2aa83a510c90b6e07b9335025e187461b42d9829e4d04168d22912d505ce0978172859b1714142c12f109107fe62586dd03fd064e2d0954281ef01cc0c98285064e03dc0eb971f28320174166850b0e3238c4a268b9d06d24f644bc94230e8e1c04c62924d0c4a16cc34e8be715462aa45508ab1156a19a4d24827921710b365638b29150a49e456c428580ba01cc07b8193050a4cd40eb88850ada157ccfe8ab30a16) (ReplayFast.packedGroup 6 0x4940a4929b007a663c0ff85732cce1c74c4891a3119a108c03c822123d2078cac28c4f04b5108e01e85732c4603d402f8da483f3049494d818903f203dc0469a27024a4a6c0fc85730a26052401e8455138204bc1a6845d058e102628989df13c60762046c189024a153c0979849050a15e4456928524b6023466840f7831204bc07b8d3e83f3144c09281490e3a38049b0920703f106260c48459088e4ae2063c03f018d0f06ad48fc2818f062c0638e5c858f3f347e182c91f590626267818904e6295a0c4c4cf058e108c0c781250ae61024ab8818b244a14f4246849100be12141ba818907823a1c01f8cea890b121431e4491891a063c0929571058e108c0a091790c7a045c024837503123a1c096448d831e3a42163c4cf24a2041c211818f0812053424692ad092230847e68fdd058e3f0a248c54f247e2472246c18f024a062c05c89a500e2494401e8107084615cc2a781ff08aa0dbc0b2826709fa44dc46e8a55115e22e436986270fb60e9426080ef0342092c124838508ea12742f68449147112164eb95a31aa1118e0ff82b921651186352909488bb15ccb1a8da52e5d11660c781ff2f71115625c871708aa03d222bc71b2751115628986ed0e2e68b2223c42102c91096008958c884704940c7827b8686062cab8827b06ea682c506827323551086086950488370a0c48f4417a18e432220ac301219110460dd82c287cb1b4c1f243fd89265702159c75127ca24543f292f324e20aca1ebc50503fe153c9c1809107ae1b4c08383e584ee0afa074c505036a03a446f8071020e597cbbe82c286fb08cc1be43d782a23cac3a8876f10720c7a1e6c905272d0f1e32d865104b90f1610a87de875b017487a40ff8a6e03fa1d2c1ff13a10e860ff895883d30174864419b833607a21cfc1ff082504ce0999806873707fc4de439583fe5cda1c3c05d12cd0df60ff8394857f07fc15f42c383fe0b0a15ec1ff05790aee0ff82ba865707fc19543618eba1b421adc1ff135d0d6602e92a8868307fcb7841218ace048219cd571207d0cce9248e84865307fc4c14005800a0dda191c26d0fa90c760ff876c862f12ec41542ab85563a7a07fc4bb01fd0c4e2778dc8861f1c6c9a442ff800a533a170c1ff2ec50b7e002969485b7017487242d9883e377211dc05d2111081e09782068183247445685650a9e1d540a884b3109a0df445787e5131e2114d15831f02c605840ce808b0c9e04241178819103a1ec41ff80c104750b060ff867f2ab638b215bc49f27490ace3a681ff02a2651c9179865063a09dc3698663045a2922154c1ff148d09ee0ff98b684d7517c22640818a22020202bc33900ad096630a84fd0a9e525c7f784d9078e12f42bb41ff865200120fcc8ed05e100be19c802e83eb4a1c92d41e3824a663c3e941d9824a11549d841cb999a04bc56b408d8a2605442a68565148a0a14259913730fe024445688af11621b643728107097a4a141cf87e524e221b40a3925b02c661943a7807113ba33140468417093221fc1e4419983b23e9a0b6c75109fa05b436e8b4c823f2df40978a8081db02b438940738a624c3a002c00500e6017400283230ed1015e1b0802f909e23dc06892850a32145cb3a4005800a0c8c36a8ab4800b00bc02b80051c021b4c155983f30fe2fc448184c9065a299202bc0050a9a015c09793f71565015e19180050e9a30d4925827b1749001600281cb00ae144c191802f0e3a00145778d2d0e861b4c2374057800a0c8c02b402f800a00bc0e580ed1842496c48d92af025e44dc58940ed805e00140e583330a9a1b6a017c323005d025e0a980ec81235374bd8402f800a024404b828f023e00bc574936516fd047e5b29365159900be01785e8812f10946698b8502a653246964091800a025c07b80911842496c48d92af226e349a048c0f70122301c566944712364abc572849d299502463a8854d0aca054404889e113ba332c25984fd17d2247424e987f115a1e64b3586d3250a213433280ab269a1c143c7868d0d120ffc4504091851e00be2a6925b122a49c4c32833d02a24bcc303864912364abc3f28e2b01221d442b292d912aa058c0b09137098a1214045802f321e21d43ee87c081ef2bbc0a88d390a9a04946968be9123a127427e8d19115e22c43cc966b30fe1f94436866301521b4c0b08741020e12f4305944100e2570c1e7844907ce342a04bc0970646333ca6f8cca812f0c8c2a68005012e07e446c8d38812f001402b925b12364abc24e854d0af2532c2828d2880af34f407b8aee800b015c0b7800480af00140978057012e2ad40fa812f156215346e88a3f02a60cc43a892b304d60344422926f256a0c6c265811b061e61fa02bc057033200140978357023e2b6c4358b17065e152436d4199824a1c641a49231055217aa08fc54d025e0d5c601871128f613f436d8b1280af0014097809715650016191805d186230dc0ff8057000a04a4392811f020e0aa4159832d03c61a2c552411f825201744d8405780ba30c4002805719a234dc432811f0676127412c4057800a066402e819700ae0d2c13a8fb931d23ed20f1ca7703c62dea142c4fd2c31096657688651a56053c8064199800a0d2c0f08005012e01741478197036a3ee47e38f9f062620fc3fe95e10332602c7798fd707363f62002c0051aea))) (q (ReplayFast.packedGroup 6 0x13f42a7857b115e1f940a7898f24e222b4440884501a212cc2b2846f01221d440ae8f67291a3cac36986e50db2041c084874f01560afc13b831f033a08bc40c881d0f6222f41ff811d074e45520d7d71d0df2466cb7a418983120dacc54418982521c745f882f30312062e9038e00831304a44da9440830b008c5a7816d830a0594011816c830b153c0b284fd0af622bc9388185131243120c2c1850a9e059427e857b115e49c44c48e00830b059427e854f0af622b4942802316a25504a238b3c83070d1474941639826534c5ff415b837601fc5b4806e82af069c0d0831c82935cf41758140824344dc45680d1286e1084a8e846f191103060118b3a817b18f4b0d85fd0c72486c8b18013187a168c1be40a7804610845af408d80462d42040c023169901be08a841080bf01d46bc402583fe40da011c0230e561f5c0128189025e10846004025831204bc619815102c6049402f9785004606240978081025e0624011812500be5e1401288c5116221ec45988e511721f6c457862722f601c4395806f0fae1d9c1da81ff011a1d6c05386d31cb22ecc46288b90fb622c443d8505025e4d6c13683fd198d029e24e85052a4e1cbc3868bc7272e09b406080f0811b2314458887b115e1f9439587d703fe141409796d70e5e1b4c23f8783097a060c8734025824a017cbc28023031204bc01280818c2e2eca012c12f0312008c395805f04fa02047178341093a144446288b311ca22e43ed88b110f64e2c03881252f0a01bc2828573011a02f40908025014e1b4c39787091871029e0ff82c30f06090412b8663014e11dc35c4121825e2604501810b84da0ff205ec1ff1c5a19fc29d875f0f065e3ca02921906fe465c0ad406f80be07fc2ba806f01060002037c023031204bc46288ad115e21143f29271186e09d41eb405f80be041c011854f0a0a04bc0c498490af2536c457405f804614143958151031215cc2a785750aca04bc03798490af222b445788b10fca189c43d805f068205243ad87d70966042c5078a131a0a28544c781b5072a0aec36995352a4e04241c2864b0716158440580a9016602d40b08c21074260c438681570e5e0f0c98885450c2211e468e83f5017a21d43ab812082c30d24392827d2e2d042e011872b02921f5c259806f0eb6017c0f0854f0a0a04bc0c498490af222c443d88af0c4e21dc45681ff051e05442b985750aca05840c286d32a6a549c08581b505760e84c18801b001a055c0c5884d07ea15142b08b9a83170dec09787570eb2062c30686150c2627f42cf94ad0ff6103c057946d146612c405b8efa83170dec398872f0e1a1c2c4ee8cc506160e2c45f4185872a017a0b0c149273e01ba0a4c05f0a9e008c282812f031261242bc88af24e201bc0ff85750292058469b929d02e71b4c1ca41618312153c09783950da64a946848e9919a105262b987253432488435181af0a76471c3a9800080bf008c097818903fe1cac02f408d824a0d243929a1924620bccaf1818d0a620564341875b03fe1b0435c82670cc61e241578e1480df06240978c330312008c395854f0a0a04bcc248579116221ec0ff808d00de5b5c1ca86d30e5e15dc15a88d91a1501be2ba8189004614140ff872b025e61242a78579011a078445786270fca0a3c0a882c5068206d41ca86d3270630dc37b87d7131e549c1c28149096201bc510995f13fd052681690d90ba227ec0d8406f84fa07fc0928e2d0cfe39a42b0880b0a7e4ddc22280b3016a1c9c0e885df095e00940c2817f075e01e4037408d8e5604bc02fc63d21ea2f4cbe98d04804706240978c350046017c0a8816301190306361864305b10236046965b0e3205440928a452f0a0624079818904ea04942b9812f093a0b3461b408dacb606242a7812f30920a142bc88af0fca030409287192cb602342b981610da60624097854f30920a142bc88af24e205220b0d4410a260b0c3a2821f03f102366ba8151011a058c0b9408d831262742a7812f309215f445787e524e20234060c107272a30da046c349313a04bc0c58baa8047008c02fc151031204bc0b08a45021a3002011c0c103c6023402f81510046058e083816081ef069c0d082bc80471bcc28981250ae651041a082bf3062115c01183db07ce1d4cb4787171e3e0e04ce240238ae6049428986f3057e60c422b834103120d343a28717051a008c3c981510a9e04bc5229137115a22bc94287e502c668ac05487b5227e158415b40c183c607fc14781510312153c09780f72192291427e81f518423344186987f107a03044148161021264320f1c1e30119096e480826482c3153c0b0926b1489078e2b9808103fe04942ba8e0126c2678c0008e73039902360c481250ae6153c09798490afa22bc3f281e3011a1bcc23f8107058606d40fcc51328820b0c15f803f010a005414684b90e2e018a046c1e3011a03da0f1c1890a9e04bcc24857d115e49c4b34812f1c02062e3698149a54a30da02fc513031204942b9854f025e4a6c0a4803d03f21bcc02f9a27326a11540c583a5034206241a6827503b23f7cb488fb48317144c0928149253600f4cc781ff0ae6599c38e98912346233413a81e32c3663ec62782f1055a096a02fc6f330920a142bc88ad250a108c1a68513024a052494d818b0812017c92d9623143a288419c44238a26) (q (ReplayFast.packedGroup 6 0x31bc1a2832d02ca4fd46384121956a2abc1a280c794e21534b12405382ba014c0028f9b073e3f3a029c15d01221c947478571000a031ccc184dd02ca014c083997d18dd014e09481412c42014c0908e9b0586682a0aec15d030a2ad20c3c54d030d061653881851561061eaa594b915950616136837303fe06145618f9b060e65120c2c8d71106304a0aec837012103b6282854d02b9031e74799350a22581473d80808123024402e830d012214342b68185018e03b45a640c7812214342b680c701db0494a0c9753099e27b404e803d024a061c99b98ad244a14c400b80cd2d6e0212063c0c70122143402e856d030a60645b88c210c2e09b4864830716a60444a3181412d9e0ccc03181bf010a4e645b396af092a19a4b4c40c7812214340c280c7150a251c4a2820a818f0244286856d018e0494a0c975301da24b4105c4cf03b103b6092850d0ada5064ba984cf06024cdc4a689410b620cf430b90ca818f06145384091830a024459c812d1ef102460c28091000a082c67a8b6b19e6031c196834701da33da063c12513de27ccab881d909f60594cbe926d020e32140a080c70741082e048800518da0244180870d000a05941768c6e81232a8c0488ab283770c04557854d03762ac20c2c169030a04b419c8d77000a0e5a0c2c20b03090ce602e83768567156c1594185830a0c7e559800518d906160c2831f000a099c0b482b5320d0c7e0488aa2830b0614002968731b2307a18ec3072e9906160b4968703090c360968376859b2a1c540854d150629d4adf8a8081232abc0488ab0857f3eb47d281e51f990ade1bc9436812b0254ac042b5856a307a13fc27f19650ad619d8b48850b4abcc5d425b800a2ee212cc02308250906282861726da612a105c05d1fa907e69c28929268107d6136908c830b061455141e3963a2c7c56186df03c22c6c1368617214e5c9c84f41c5a0222c8c136907083771c3485541b1956a0676550954b1565057624e815c830b2ad45508a712ad62aca0b6ca81163e2b5c561956b1639056e249849d1605055e1368c6a821709b45584109800a104a074c435201d03065a4896518e1029e5f9802315350246adf854f0a9a2ad2046c1711b55020609485710e4a14747474025a40e46940908146800b0094002816509fa153c2bd88af0c4e02049d582d7065a0244996818502ca13f42a7857b115e189c0468091800a0b5c19693ab02ca0424053815129921084643408da65a0302040c1650212009427e854f0af622bc313802301024cb40b68b3a81031084607405f836a09cc7178906804b059427e854f0af622bc3138081029e009446e947d0982540436980a9070a153c0b284fd0af622b4068800526ca50dc02f8c192152309a02fc1ff2756515c62a40258102153c0b284fd0af622b4068800526ca50dc0128c21275631da012c081093a059427e854f0af622b40689437115e1f949b28107029e263c45c87db116221b40848005004a4eac16b90a918460cb460c949704b2046460b978522f62ec4038810a804b0014083816509fa153c2bd88b311ca22e43ed88b110da21ec4578627021231ec6138129004a315402f8bc130365e1c3699795188d017e136832307fa6704623402598f6041c27e81570cfe017c5e09853303609ccbc38f6d063a0094b9680b3050201e449b405f881e26ec24e84fd04da4e5c30b8e6b0c86017ca9392cd0e5e172438587072959017e0948e030022041c0ff86d3097a0b0c72c805f038214ec9bb991b188d02060b281ff000a008c04092dd11ba1b4c3c1867f168502060118b4b01020594083854f09fa15ec457862702ae0014011809101d202349d5857b116221ec0ff8011167a56fc3868b2f303609cc0da86d302b6096c39780290c1610e2048c15103fe00140b284fd0966008c2a78453012103a624e815102ca13f42a7857b11721f6c458887b115a4a1425980230aea15943aa89750e122d0c42693f1168a02bc1fa86832df202e452080e904da2cba048cb51093a15ec45c87db116221b445692850aca1d544ba884d27e22d141fa8683304a2d04caf80910da60e545974081821202020c2c14f29922ffa0b1c9b5028d048600a879a8213059421080051962042400281650046061409084fd11ba1b4c7008162824307fc37996691b3a04841aa87170339061608480050046041c090816da6ca304a090d66906aa0482084c005196204220aed7ef0af5042608480050046153c0c2835502ca13f42bd88dd115a1b4c942934d02da1c5c0ae81ff033b0e942318370830b008c084800502ca13f42a7810702db0d542bd88ad250a04840aecb6324b62d4a090c1ff0de65ab4a2c82c2821300140119669167500160b28421000902ae3869826812301d4a004005800a30440b6800502ca13f42a7857b115a03449b2846f286e1b4c0488121218a322a048c16502da537c9b28005182640e46074005812206140b284fd0a9e15ec45680d1286e30949b28c7d207231e445988e518ea12740028273079a2efa002c16509fa153c2bd88ad01a231d4a1b8c2526ca31f474781c5207231e41a28129083635f400888af1c06053c313815703fe22c44088005035e02ac083813d055a51f4a8080a918a6099471a86050c0639ea055c2c3072a06a45df826d0c2e082c038807522f63112048c165030a) (ReplayFast.packedGroup 6 0x5261d285ad0b7206ca09fc00514e1048600c95b9169104669e18018821755d411940a58f160292084d83302e232da052c61f1aa6123c6b14091af220d7c06c80df1dd501b68258ec303fa3ff200cc0910032052455a4053814a08ca00cc01900a609cc02e806c81eb1ac484140ed8c5661c2060da3b0e8d024602e801904e601b60ca837680cf01e447a405380a60014076806700321e3481c8f9b021206d409f81070231019e00c80670182006403381b500a6001415a8121020e04fa033c06700a60014076801900da0244209406d800a0d1c209406780a60014076801904e6019c07a800500da104a07ac01901da014c00280f506aa307c5a49279132103d6139809101e9019e209968306ee43240338e27043204ec10f90b520a2201c1648c8481db014c0768019036a25ec196813f020e042a09fc82f0ff209dc36982bc82170aec08582c282430ad40da8119872a0aec085c6d304ee1672076c0530212392c029810900a60014076816525720434085997d19e5042e1528c6c81db014c002816501da32145ad8cb52a8a297a076d6a10c81031e0a781f8818309cc0c79686817b0b0c07e82bc80a72abc029801904e602f4060878d055206c2060c0c7155d02f65578053068a0064048819d068a48c4094809104e607fc20d8165035e2acc98281070729014e5578053030a014c00c84cf12f606c2048c97b1c61014e538805301222ada049d2e91545014e538805300321c64cb3812d01a222b4557928d310a127457a405394e20544559401980a60654049801904b5024e00c8a8a80db07fc1b48e308033014c00c836903fe024c7188109015a014c00c805d06d207fc0498e3102120db4718806d16422c6c19f81f480db38c44b6806c8127014c00c809300ba02f4002818f169102f60298093015b063c538409380a6006402e81ff06da0da40b48093021205a409081e3030e06fa049ce4b03ae561c3d1870501260014056826d04fe3622056d07f20e20c747be40939c96024c0b681c5164a122c120408187ca4a9200cc053032a020400c406b8e36143cc34401980d6006405e80ad207205942aa8c6f1c021b4c5a48c712cee240c94e40ad817a01ac0298019056a275428980c10ae24314b419a0102ae0462035c06b0103063c029406b817a014c035826701023e6c4f44081815a01ac74798232c120002035c0bd003201ac6368f9b082631bc1598c7080d702f405680531afa01ac1418165035e31b40ab8c6f0dba421a035cd7d0b26020409f85110c7a01aa05ec005003102b600c800518da105460f401980a6065400c409783ca3b0200cc053031e00645388aaf2c2e2ad200cc019156d01b60368755297214642a6891315b501b65968add056e2c9a00cc053032a025c81c8e8f1afa0d14ccd810b156602b472598232e3e0f1414195e32c0a180c29d8763003201b434e85bb12fe02f40e08a91205e436c0fe8edc815b40e46be80ad050605940d780ed0dba2ad2076d0391c7e02042888a91213902b61a281d730f21a0c55a8ab101da2aba04bc053032a014c0c780ad15b62a1c04b8b1e82a32abcbe188ad01a204b6a1b8aa2815b014c0c7857101264314b418dd52c96042c08c836b264664b40568761127e24f4a5f4119a0fe3e8472085271d9204e401f81cc815b3754b4190c50e32144c0c79323325a38c429d87630bee473c34e8165273a44dc09a88ad038e03444909437125d024e0498ad703762c72049c09315b22c8c15b8a8481270b34be188ad01a2024cbe188b311ca22c4436887b115a0344282854d04da127430b95bf0d861b04334868302a62b44056872f259a136456794a7304a2b4a088c00518e103b630b80ec81eb0e7c1b7405380a603d4096833902221e340c19291020e04640028bf5166a23fc5fb4119952e2a7454f961714dd044607a8053022207fc729925131aa041c08c8005179a2fd45fb8bc50ab64d7a08cce53124624947af4111861a03d602980f5329a03d402e805306e6059425993d9231214ac2b685132e5e05740c491890a5615b402e83770a26099c1b9832d27b211d42a3852f2d0a25e4a0c93450e325a0ca268b9d249a18ec3418be7337a54e48c381072e7a046413180a902222d3ca128c52822305445a58b4502222d0a0a8d4252ee23122088c1510ea204420aec05301ea4624295856d00ba144cb97837327b205740c4c35513da027418c803d07722f9c1f38e250e820ae474341118cd221e207ac18900a604440c180050826055c07a418980a604440c1878d155e031c0df8a8681eb380c0c48df725224ebc01e871d0252144c28e8b8f01ea35441568a30837f2cb44418b2482930014637411182223f54002839f1faa07fc0298513268a3a4cb41814906ce3e82088cab500a6057408881858022249c7af415d80a6144cd00934515460b1c15f82af1c4d044655b8a7101232abc551985f1561014e0298bbd00a604b40488375065a0d140ae96a5151604445df415d84b62a5c54e93e1153d014e04880532d4a041c0ae838706860d145598c7918f623fc5a6415d8122014cb528107070e0d0c1a28165030a68845a7850d02b906161c383452d4a2ad41968107111e2ada0aec15118fa1c24b8089150fca507c9898c5d32ae314a090cb1d16522a14b0b8b2a80a70c7c048812904f602440298121000a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc094859301fa08640fa8eef022e00f47ce816f273a1ba420692270eee638412c871082df5d940b74277854604f4035416f845600b20b4c033000a10fc25e88670f9e02c409784e31a49058e2b797a881b3124c24a8c6a80af017459a802f17b501560b18346805f0d1c017812f15665eb4556402f805e01541ab832b02d201740cb82f4805f04bc55b835702d20d4402a816f06620d1c01780572cf209dc1499315035613947ee8e811f1a04d409d84f91db21c1406c88d0812704bc0494055866a01521aac12f15b90cd619a834705ee48da1a3c005068d061e0028186868f07fc0c3434585761e8a1a1ce9d1e82034c78241198b9247d2084c6c3296615fa07bc11901ee1acc08442c98b56100c1644341804630c219fc51303ca468ca1a418b83164ab2079c00501e5020647f96772cf2041c4818080867b65d41a9415d863e1d120a9c15302b9017e32d82ae8023004402f41618022058219dc011325d0ce6008959c83b300440ec433380225682197c01107790c960088b36829700440a54029802200a2190c0111f7d0c7e00892be86270044189417b802205ea18ec01114c50c6e008949a861f0044a60430d80225012185c01109e10bd60088da285e7004421342ed80225c2216bc01122e90b36008877285930044a0442c780225282162c01126ed0afe00892a0857b004492242bb80224bb20eac01103a90ade00888ee856b004433942b3802244fa157c0110b750aa65538ab31556120455842a5824645fa14cc2f9060e333a142c3b50c750a0e0528f9084ff0014195427ba266376210cc2191ccd096e0cb825b1f9909ce1398a8f05f22b32139c30305ee2a32135d00b20fe0a44838425b832e0f02120c2411c16398c14c8e42848309047048e1a84830a4414f8e508433387c14f8eaa841740b414f912083f30a7c7948ee101c244820fad00b20fe0a7c853406b9f9a01ac7d241e58a261d120f1c5930ca5025e30189b880db01b451781f1012d071e7088e130a8907160e381c508fa121c6b141c78912125424e8d5a838b35ac2498d5c837f1c6451241bb8042003c00e80170f7e62444a241b3916a612a0d8c7250346069c1a4813105e906be0d7812f124d06be002899a833b15cc2a241958b42564a0c7c52f2af5062600881a529d5061e3fb8aa0830b481cb9986cf0f110186008878300c2157c28599368307144c907902282e32bfc2be41578a0a0cbc96b8279109e215c42292af02ae15ea0b6c50511f65f0a0b2c6f520320b0a017c02f2ffd058e7b08fa482bb0cfc22193e682b741040f88ec882af146428b831a81ef099c07b810882a307cc3e34149825e266a09fcd11025e2c02096cc95060e2f6a090c13b1fa90476599812f14dd00b60168bb282374ecc11941198232424484c86a72135046608c86b10d56428208cc461212504267c286af0d6a448a07bc6ad0d6e446a05dcef9203e107480e409386060c1454d408d860a2aca035c29f1fe9007e34f866080331eb48684007b18a4b3c1434005800a56e400c40058032001c08c8005003e09cc1b583250e3a144c0948e0117e20bcc375973302c5007e002801f000e006428986c526c262440948327148e0234049956901ee144c094989126c21b140498e010dd659a4193806b33c644fc05d878681ef12c405290ee817714ac289871d025214a427c93612a5e2e3ccec973307b645ea049c53b0a6a54dc9bb40058032001c0498273000a1bccb56935d01ee19ec33a824b0291001608c818f01760464049836b003e006419380051f364392002c005027d02ee08c809304e6007c00c8007064e19fc3c198c5031e19fc3c19569011a02ec08481a11f2e201c4a989d9139a4d9449541098a261bc43af853f0a6a14ec33f856126ee4afc035830f0e8e12bc27a8127024617dc239992f2dce09aa05dc08d0f061bc43af853f0ac2111422591c928c201ac9bb869b30663e5cc1c880713922f3c4a998831399024e00f80bb0031007e00c800702320c9cc7f93ab05ae1d6c854944f0e320dac6ce8e27269a408c6ea8361249a024c08d8779021212c4256996702f6007c1674109a89e04243ad924d0e323674534817b230e0b3c12e996719b6466476d909701b23d5208dc75b064e1e1c4b8913e8127007400780b729690016002815b15fe024c55b411182460a2205dc3270241001e00c95b9000d017e9bb9588800f001c0c78118800f05440038c6d0032017c9d58c7b26ca2d32003c15100be0014088801927563e6c5a487090ad24eac1628357029e26b44d58c6b2cee5c049dc875511a2507c47887e311c2245448d84cb09a2046c08e80b9017631649798413051e05942aa898f1136001c3d787b10f6e0fd441f8819106204b462696f9092a0fe4341822f272e0c84185990d296d04b662c840f22c61eec0968c3e8223006402f93ab0222054600c805f27562abc55b8a7111062ac2090ca3506e102b6142891a80bf02b402f8119031e0482096c6470d0a126cc2240e78a021b8c08695b680bf02b400c95b9183e017c05680192b724f04638405f815a0064adc8c1f01ce02b400c95b918da04640b2818f003256e415a90a9054a302c6358501029e4ed43f9887b0fe21f949ad8c4d26262ee4083839500be1b4cbca8c3e81cf02b42da8018815b001408c80ad000a04b406888ad01cd) (ReplayFast.packedGroup 6 0x1740cb8e5684e7017454b80a1251e2a5207bc0f701e508a60519190842753e469841eb85ea428c85286a7212d079e5ed812f152d06f628980ec835b0fdc346847b22de480a0bed5690cfe22720bdc55f0a16017407680610dd600420b3d15d28c24e020b1d073052a41b20afc6510575054e38e885e81ff0b7c37e40e5860209ca063c0c706060c1417b8bd0818f0a645ef82fb178d02ee0cb80a186be2f6a04dcbdf17c2054c5994065874a0dcc0c34045800a142c38c804504ea0c540d7809b00ca513434a94230d2e0afc991832d02f60a6c9c3805f00ba15c44bc874706de62bc305863502fa03fc9ec80a109f20e740c398f11dde0644897822931e23bbc89798f1020e02ec5748adf15c22b9424a938881771b5407280bb16ee031c62540bb815e253c05d40ff8e32142c0d7804504ea0194a26809b12f24e1c3a3863528461a5434b82bf02f60a6cc57836f062a017c369805d08ea058c23280a101fe19c41ba8c8f181a323464d8c93015e0efa07fc05d31e23bbc897805a814304d4c7881868137142c0d7804504ea019499194230e32026c034831904ea017c1a5938b26c204a4c3b98ec8137142c2c694a90b11019638c87610ec609143a3405f84421d1a022d4230e32142c02e8571000a0b3414d80450a5614bc991944d00be4ef49a982b90e8e06b46e1806480bf0114297944d264614ac166829b28461c64285805d0ae20dac02f814d01365d6c1679187014203fa0a6d7df0e8d03fe06b858119c5028623480a108cd026e28587190e8e017c1098635008a017ca1182cd05364d4c2979323000a65ac032c5530695017e16680450a5e513402e93bc808b0b3402e8045277a0b3402e804504ba099404d944d0ec608ca022c50b0e321d1ca1185e302ce46242858585059a0a6c00281af0e3201742b8830f065a017c3158635064a079c0de82610152011404c81eb095610b42a2814d02f203fc032835328ca041c0af812f0e221f320afd62f1e8e0b643888b3f0ab60b440af41eba70e02da0dec7cb08be06f202fc05f2846178c0d7850b0b0a0b3414d871900ba54f462d85ad064a28ec3e581eb22c9017ea1181af0bc61bb402e850b000a0b342c281670572017c157830f0ae20dfa02fc5ab0ec60c941c7805f04c20114185814682cf0b3414d9423035e01741c88d730baa059cc5783c7036a01f432c429b80ba0a6a166c2cd02f7142c38c95b5284606bc9c38b9d0dd605ea166c37b0a161c64ada8005035e15c43a382cd06fa079c1bfd0f72a6d0df628587190e8e513492689b886f7142ca1181af07221a442cc429b8abe5c2a114c12f0f3d073e0e78db31b7210646da407d853601f41bf91c880fb0a6ca1f84e709ba01f410e821b07e21294123800080fb0dec14d943f034239cc129816f00fa1734114407d8a7212ec29583e100fa0cec225437b85360844026993306fe1dfa16cd76d186d0a6e1bf837b05b25f7c1be823d1c662e2458283b505350df616c97df097213a426e837d0bc62e1a1bec2d9007e0df4041972886fb14ec2958789160a001426e82d92fbe13a439f8381097612e4145837c85b32c141cf429b82de00141a384b909760cac145876707160e5c14d864905b10e7e275917a853736a46dd829b1b5d0e5e6f68ea1053639321c5ce891bd20a6c7234387800a09d21bec37d0ce10e06b6a8ea886ff07fc739437d9bce39bc14d8e4486f7094c7394315843a1d1a16ecf011e2a0c5478542c385860b721bcc4b72d610b7616e818686ef5d3c11341c588ea07148b080a486eb19c455d41ef83de1d921a1c76306850b262d182c882bb06bc0ae4373851e2e3219ac30506690dc6367865c80bf069402f436f834e1b2c157414bad76052a1b6c1ef1b8d06660f0819886d717fc2fa4369979603ca0cfc0b506d1039678690c101c23b32071c55d033d035e0728edb01c6035c75b4369836e09920cfc50d0b0903960cf80e486cf19fc224435f80462a3a071c0e31d3a3b6a19ac12f05ee2b6217ccaeb004634c2071ce9d01c5017e2fb805e84f30c1417d8273999a008c56641ed8eb633c20eec1e104e9060e3b3827e823f001461a4057800a0cac37881ff066a631407c86d3068e0d7c123973d05d6070c0c1800903ba0d2c7dc805720de41d41498f7480af015c1a3811f04e63b3c0f69046823f0d1c02e8279021a0be42aa84fd023e48ac0e542f9ab5e0d1a13cc347183a0be413c904303da3b2a1afc1ff066a63141af4057868e093c02b812f24c62f621afc00506963ee48668bc9068d0cd607c800506561bac19a93610e3a07fc94897331f12586c28f4111ae7a0bac0a340f983fe0cd407c811126c20a247d599a6822303e419a816f0222091c2f199f106be1c7c079435f83fe06bc002832b0efa3e04189902282230cd41ab834681f30cd407c81ff03161cf494d9249022103e619a81ff068e03e41a381ff02825f7c40340f981f20d5e1e08fcc81f306dcbef811701f2455a1a1c57122fa513219ac05d066300140cb42f585ea1abc35a912a85eb4474354911e84ef0a8c1a3425584b22a9206ec807068d035e06e80d71d61067e06d834281cb3d04072819e80ab01740cb8054849f29bc0178a8e82df05bc13f42418b2609020fac6cd2e6505be12a824f000a19fc33a83470ef60a8c0ff8dd92e6616b49568721269a)) (q (ReplayFast.packedGroup 6 0x8f40b7823703fe1df4c1e8098805f007c0028347023a093c017814f17be555c5ec4055847a08dc002822505c601520ccc01f047a01a20c6c27f0eb65b8c3d08723003e08f40b78237000a01a40cc81212de611420c5c16f046e05ee07981218242449c89286a9213d028e051822882b307fc0d781d7068904b61a381ff1bb24ab41514121b1c6428c35286b3214904462ba80450825031e063801f01f3031c1a3812f0426044418380f882230d1c02e812f04260c1c0968dcd17b1031e09790c90222061c063815921fa0a847c5862321ea105c5ef820902423b5a0acd73d23362302063c1112192061c812829d018e3e2a088c187219204440ac90fd269a0a541508717216a44cc7c54159829a4094b89973d001a24420a6c291053a263485a41118a264324700812902224094148829d216a062c7c540c7a04a39cc73b90c9025e053420980c70e4a04a40ac90fd053e2f0c64a99790a1a1472063c0c718fe2f0c1808c9882b343247398e7702521c949038b8f216a1434148812d1969053609780231faa04ec76b81fd17be53dc599413f8cfe1e0a082c5ad0b4a0b1472c40ed80ba054ca73817a807b0cbc01e822681bb03b415e405784ee0b0a021ca8f06022b32012c347240e571200fc05703fe007c02180dd024a144c00281050e3a4d8436597330b260c3c012410583fe631207cc10d17b10376002801f04ea007c02e851301ba37bc021973d00ae50ec1a3805d01e63e74135826f0175015e02b804281bb010c00f834703fe0bac0028057100e04942b9804303fe007c28981af027600f43bf81d9039a06fc3a340a59e4a1acc7914049a21a1acc8854043803e380428981ff068e4d343a093270e2e010c311827a80870d1c0ff81472fbe0a1c14b401f8a260d1c00f80430e824c9c0a3821f0545010e13f801f008603e42b9816f00fe020ca3281bd0a2607fc0d7877d057a1dd437886eb009204141a98159081608c433080dd06260532024c51303fe0a1c14582ab0e3a101c18b4043803e0674a20401f8086007c13f404380860d1c0ff8e01269a1d0438b821d04f5007e02181ff00ba1df43bd8f89049a007c2a080fb020645fc08b844d009200f44f88005014a1f0c09f40a58efa1dec00f8541008609340ff80fb22fe11344f8805d014904fe76d80430a260a64a1d823712fa05e416e80d31ea9007e021877d0eea09343bd81bd03fe06bc15e801f08061134c04804b32ce1dfcb46401f80861df43ba824d03fe3e243bd81bd035e0af43698107068e01743a489f1031a087439d8005027e0ecc253819b003e0ab40e38343135239241488e5a827f15bc20385450f86073c09f8c4b014a274a00fc9f1008606f41d982ad046e007a156c5130a7214cc27c819d824a03e20c6c77d0a261dd40de81ff035e0af49b0874728a613dc27484ef0a8a101c00280f9069a38940c64043837a07fc0d7804309d213bc13f819d055a1cec15e822b0092045c07d82c922760b42156c27f037a06bc3a08631058a0ab4298816f0f010ab60ff87410c6a06bc0218717037a09fc318831d1dde09140ce943d09d20c9c0d7805d063212c4156419d84fe010c38b81ff0e3a44cc0de8347010601fc0ce82d189de13a40ff81af00ba1cec3be82bd0ef6045c07d917d059212c407b419d8e82087c6ec404384fe659c2898743301206f40ff81af0efa0af43bd87751dde0674ad2835b00860c2c07d82d122ae0c9c18cd5e7059244ba168d56102764c4420185890889067628987430eea1dec0de81ff035e0af43be996730120174168807f029a1f0cc21877f022e097c00280a501f603f432f819d05310b46cb385130e8660243bd877d00ba1f0cc2182ad814a3a9207ac2ad0d6a03d2156d0e90d66420212dc2ad3029090654e802317e908669a388d283eb1e745774157825e0d1c02e82cf15aa055c588410b868e01745728ae724762b32049c0152b0a043a036d3bb069204c415b406980ba0d1c002831900d2481c12d831900da01a41a3920703fe0934135805d000a07e4002871080db01b418c806903fe3bbc085406d80d205bc12f806d0bfa085c90c406d80ba07fc1a3800504fe0c64034920703f21d9c0b781f500da0dcc049830705f101b680d90df20be3c3c2e5808b0c920b44868874930120f8c207806d066d07e6097825900460be4a0981cb04f256ca0fac16f03c20c64034800503ea406c86f905f1e1e172c19b840f0e925b420fad2070baa07fc1a382df02620bc40e2c6c70dfd01a613f831902de00141a381ff00ba37641208219255a03f40fa97330b4a16b42d986cf264a54fc7c48eef1e3a045c094803d06d60c9412c823304be0d0409e994f141a01b403483352e9e161c72f939d03f207141b4902a86e70d1c02e809301410dae18c83471bb207fcb9986cf255a001402e922106490d7e618802315490d062c98d510c6d0cd6870901b20be3c3cb6885cf066d0c960cb806a86330d1c151831581ba17540ff94d485b30b648e44229a43e08ca109caeb042634a204cc09904510c3e8bd814507b6579c3a942298452097a120c34703fe090217ac12f00ba0d0216fc33515d60bec56642d98c6a1f82168c0330b92107c8da418383062262109c12f068e017417c821317010b3e58a812f1a510b363eb8ad48577096415cc0a1014e5dfc54f4299868e) (q (ReplayFast.packedGroup 6 0xb3a012c025005e091c00c8091002601740cb817f03fe004c02e8197149e561c012802f048e007c00c834703f20b7c83f80339e1e037c7684025802601740cb82f5005e0094133801300ba065c0ff8a4f003e0d1c16f803315ce2c740e5836510a621ec5358b108067004c02e819703fe293c00f802f004a099c1a382df00ba00cc08582f88067593c0ab401384fe00bc77b80191d7e004c0698f3080271d9c00c8ebf005e3bdc009824701be3ef2009c16f1fe2006475f80131f6200bc77b80251f4a00cc7f98037081e371446987ff32ca0784af197fc806f006475f802f1dee0174ab180e11fcd00ce4df8fad102e3fb410086a52a5900be00c801300ba094c017827f049a05bc3b38fb11d7e3e947de97a31fe2288c2e587fb100a20543de9603229e371479886a90d6a103c7f995631fcd00be017800500ba00640198dee805f001402e819703fe00dc527802f049a007c00c83471f5601a413581f904561c3a01bc24d000a01740cb801f00320d1c0ff825900d23e7411582b880670934002805d032e007c00c84fb00d23e7411580a106e6079c0d98450805f07fc0178baf2b4a09da017c24d000a01740cb801f005e00641a3805d00d23e74115806d04826564053402f868e07fc678875d04ee5ccc6ec4019803200cc09d802f00760d1c0ff811701fa0d5a019c033000a5942019c347005e0a8c0b78019049a004c01b905f1cca406c83f90df0c9209fc3ba803303f601ac86d403782de00bc1a3803720620a747ca4037800a00fc195802f1ede00641268e1d002640041a382a3100e040c0b7803b0ece1df43ba82ab013202dc207843b08623e4481480370b92046446991ad071a0eec817806b803e0c5201fc02f068e0a8c00c824d00260a747bb8f711be607dc324827f0eea00ce2e58347005e201c151816f0032093401d87670efa0aac04c80b7081e10c43379911043100be12980198032004c1a381ff1b7a37047818f0f00d6091c01f97df1e0e3c8c0b78f25014a022c77f82112e263ca4019802e811716fc32482050bde062c40782d52c7a1ef445283fb02aa19ac0a885571bc501ae00c8f0f068e3bf414e8eed006704ec77b4025802600ca00cc019068e0094403813b06ad009600980a902de006412f800504ea07fc035827f234a00343be8025027602a400c808328be05bc1a3805d10161f0c141406d800a0d1c1b98307030500960358019004901ae00c8347054604ec0354055800a083c615404984420e1a019c16f04bd006605d808b03fe01248e4803f2e2602a412397df00ba00cc09d809b0e8201b400c80c700aa1acc20f90a702d23dda063c34722520a847c9406d8176026c3248033011600fc0ff8049038616f48e480a9048e00140368018813702a4123803f006604ec0ff80492e2605bc1a3912d01363e52019c0bb048e07fcbef803f02de01248e481c30b7a031c7de8ff11fda3f8432486b30066107c2e140c7809202a4123800503fe031c00c40bb802607fc01f80492e2641ac12380a9068e3ec409d8f7101370a8400c40498152091c0098347003201247d8813b1ee20a84149906b20b6007c8cd4049848e02a400c821103c205bc0ff97df0092035484f9041214617bc324809b0b7e02ec16940d58422091c024904103fe5f7c84f85ef03c201740b790a30242158c3588f4701f2425a024c24703fe5f7c0b780d90242012435986b7223a05bc02e80d51eb603e62328083095d01260b7808b068e0174892960b0d6a205488c80d51fda3d6409d84651f2612bc8b383e10091036607c816f0116091c054801903c207fcbef834700ba047489280d50bde3d6c0c5822f2bfa1644895812d081e03644a8846509520ed431088c7114a472c41381588317206440a87b3104205660e482f704e104b62f7812d04e2279c41282fb11960542096c12f060a0bdc3e4815081b305bc02e840f2ba2036488e411d81f2091c0548019042207840ff97df068e026cb058819103e20543d987bd104209c417b81c90b1e02ecae740f982de022c12380a9003208440ff97df20ae416435985bf0c92026ca8a80bb8c92103c20e91b72ba20ed488c905506da425a04dc1ff2fbe0d1c0f082110f5a423c88590530b7e582c40c8815119620840a8830504e101b601f81ff2e2603e409d80550066107c8d9866c80ab0d1c88882a11f1d006600981ff20fe417c0b7825f21be5f7c86d86b300aa472400c4055a1be16fc359864903c2084482585ef06da0b541da840f236e5b42017c3471eae3bb2009c055002600bc00f823d046e01a4518960703150156009802f047a08dc7ce4013803e004c11e823700d20894c30818a805f004c00f8005045a00bc04d812f049d00be002805d003e004c1a381ff0575004e00f823d046e01740cc8013005e089451880a7000a07fc0178a4f047a004c11b8199031a0494676822500ba28c405d812f18060d1c13c8272805f004c0cc823d046e0154518802e80ab004c0cc823d046e0892009c11d0b4216940cc827f031a57ac3ad81ff035e0ba4350801300164ecc77781df2c0a01b4392805505dd04760cc818d2bd6196c0ff81af02b21a84009800b1dde0474b02806d00aa4eea08ec11d047a066c09681ff031a1a84777865b02b206645278055005d066e0cc823d046e28c208ec27f031a1a843ad8571003e) (ReplayFast.packedGroup 6 0x4bc56941b186aa080a0b4d5ff274d05860d88160805300a40b4423d8c2e08f213bc4e72eb109d631a8002826304c43929a19244214bc29d8543242103b60d780ec847b08f40164273af665e5411786d306b109c6252800284d70b14159812a81eb03d401d42658d6a1a9c83e426382ae062467142618ae21c8c27c41798a7201f4222417582ea05dc0bc82b6845f08bc55a425f8946000a12ec5110005096611583830059070e0e187a684ab116c00142298a924f4a0efc5331c065eda06ccaab025e077a06ac0d501b2047206dc369025e08a206cc0db01a60362129c3ef0005093e8ae8002849b0b14992410f824a043c19e42478752000a121c6fd01150906022809e847b182c30a96e5000508de284800282bf6404001401785360d642ed92e302be4b6a002c005002d01ae002806a8463001416f4043800a010a117c0050da908b600283748453001423b4225800a300a10cc00517dd084e0028242841f00142d74207800a43da102c0052da9080e0028cd28403001466341ff800a33220fec00506a107ee0028c2a83f3001459f41f7800a0d3a0fac005187107c6403818683cf143c1cc41df800a30b203ec07d0fc107760f88203207904861f68002823f14b429f81208107020c001409f813e047a0eccd81265507560c8802483a719a401d41b38a0a0c140d940618de606bc030400380060014614402d800a00b20e8c00506bd073e0028c14839b048c08981468397001443041c9800a2a920e3c1a1034a00520e1c005069506fe3a087470e360afa036c03b011a1a9403641ab80ca007c069808e820b091418f81e48027004c082414d802605320d1c01311b503d600980f482c7004c0b1417d802605f20cfc013078d0676009819e8337004c734419980264af2030c01300c1065e00994b4800f004c003401180260042074c01301d10636009841680b7004c02d418b8026114a0c2c01318b5060e009832082df004c7cc416980265c2a0b3c013122d056600985c082af004c1304155802643aa0a8c01331b505260098264827f004cbf4413d8026408209ac01320c104b6009955c8257004c3c4412180261e1a08ec0131e9104660098e6c8217004c84241038026409207cc01304c503ae009825c81cb004c7b940e18026401a06fc013210103660098f1081ab004c76940c780263cea05dc0131f5102b60098fb2814f004c7e240a180263d2a04dc0131e6902660098ee68127004c839408f80263c4a046c01321e9022e00990fc80cb004c7a64051802642249778f12806b004c2b082c500421bbc3c2402180260b1415a92bc802f0a9cb094015802619fc00a825d000a103c3b380171f1600ec8128dc5006a234c3ff81dd1465005e0099062802b004c00b867f04c6005405a8116802f008499a801680471f5c2aa8cde802f004c01080150cfe0974131803d08a61b4c08380b50166001402880170256008c46e893880a3004c2b0867f000a1e1c3af853b1cd202d409282b10ae602cc19d830d04ea01e40e982272a6e04f417698108043004c33f8783002619fc1318015016a045c009867f04c602d400a81af06760014010819701660ac4028806705da00140cb834b2b550146009867f000a023a01ec013027d008600980050cfe0a6c00a826304ba158413a83510042033c34f803d00a204d409d850d00ca061404c8187025e11dc81040658eba1d7c29d867f053615b405a80b300ca0b2c4cf86f303aa4574394837680cb069c4e0833b238213cc0994051802600f43ae875f0cfe0a6c002835104c6097413a8015016a02cc2b0858b086e01440d3920713820cec0ea85e723820884a1e4051802619fc1318015007a1d7c12e8021016a024c08b80130cfe0a6c002939904c6097413a80b50166022c165403d802619fc13180b3016a343a010c013000a09d40f0867f05360d4405998e1016a12842009381011a0ec472f893b0276008472c9a3922fe602490381ab051e0ed48af885d01923684707805100ed0086009875f02ce07540324015802619fc1318021002a059c3c14015802600f401080050cfe0a6c00a82630166033434f80fd0226064404c812f08ee58bc7ae409980261a7c1b4902106e9024e33f829b000a026201ec0130cfe098c04980210536001407e809a8043004c229801301f603f425d80210cfe097413180b3000a158405085730592004c07e8021002a041c13380a904ea1e1c3c1874b0a7e1b4c052810f2ae202e4ac2832d069a00040388215044200f427987050e4e1a6c186846b04b211d407587d1250a1e4459088dd163100060098000814b004c09d80008143004c002819701370d447d7409980260d3c42e8fce811b4e641bc408b811606bc16b408b84ce1bcc13a808b05e21c9c186814905522532045c1a303a20c32036c01321f501ae10382f901ca0282034c013211101761da9808807f17541b7403b802643e201bc013219100ce00990ee805f004c3c1402580263f5200fc0131dad00662179816802700140ff801300ba065c0128259003e0d1c00c8ae7163a5dfc590401983fe004c02e8197004a096400f834700320234009805d032e07fc0128254803300cc009805d03fe065c0128259003e0be401780191e1e3b4407080ad03e900ce0ff801300ba065c0128259003e00bc00c80370066593a01bcb192602)))) (q (q (ReplayFast.packedGroup 6 0xe1c0c2973f00de02cc119406f800e19fc1b391c90291014e83d826521aa41da006c00d00a601bc37880070cfe06bc02c811f0ac219fc0c08445016a0cec15b812301065102037c023045a06bc0098cf10ebe091419f810503723762006c00d00a7001c33f81af033200bc3af88bb031e1bc415e80b52b4a01740f3831f024602ba006c023045a001c33f81af033200bc3af88bb031e1bc4bad82bd016602d40f3831f100e01bc15b80ae800f01dc0068007047e030a010c3870291001e00380770ac23bbc0cd81990a7614d40294007800e07c2006c023001a08b401e8077000e158433f819b033214ec29a88070042017444e80b300a5008601081990eba14ec01e8077055a0202010c03d0de2001c1b081bd004100fe06d869f0279003603b823f02fa06dc03b823f007e00f42f182350cfe003415b827104f60a5c15480e7066215cc09284f928820712073d46f0286048c131400d807a178c02e827b0019037615b825c80ef19fc03b802e81a3008c0e44077802a01dcbad80c3a39205f203bc0150bc606bc03b80c301a1036613781c881a306bc0cc875f01b9030e28980150bc606bc03b40bf84f20a5412940778326006e1628198801b06640d7875f0eba037437f4007835e00f400d8199234a1d7c0068007002a466cb89820301b9001e01e91a5020206643af85930ac2001c00d82ad0d9619fc0d7807701021c740c180af84f255e2040c1990a6a062c33f811f0336158437f81930baa04d433c9183047205ea03bc01b04b901be0d7810105ae0a2201fc5610cfe14e403e844c8037006c01e806f035e066429d875f318a469408080f305762ea415e803f00ee027a00dc03d0a26137c26e86cb03360afc8d2801b0dfe178c119801480df19fc037802e80ef1854046406f84e201bc2f082b7001a4692037c5610cfe01bc8cd8007034603b4bad406f8ada158403784030ebe078a037c6cb02360052011c08103a201dc011812f008a062c037408183a2008c42140778046061c03b80f3004607440978111013e1f5c996889112125b7c0fd4077825e07ec0e880230aea104c0228081045e0d64369829b0cc61f5c05780768103008c0c34077821a03cc26981d1025e07ec24a824d046e538c12f807701b2027c1fb8045279e07d426381ac80ef043428099d101cd01be1028242804707440378023049d01be0798077004601bc016826d010202fc04f86170186427c016827f1d2e3e72061c0f300de01dc016808104da008c061827f0bfa056c83f40c380de00b40798077010202fc04f861726a102fe0e8802d04da01dc011823720fe02fc13c82910e3629643488608817f00b41368077017e427c9b0820903e63b24b1f9040817f0744011825f046e09fc05f408181e604bc04080f300de00b41368077212d01be0798077032e07440118237010606d4b6982590bfa0a4c06180d1055e01bc17180be80df01bc365839a81a301dc0e88023046e067c05f82472fb1030e011808301e6074411b825f017f075409781f903f603646db8de51115020624a81fa80ef02fc03b81d5025e015404081f8817f075401181d104e204bc079807703f2036406780c30912047203bc1d10046093c0e880f30046097c06881d5051e04bca1f81f903f60e1c057849503c2020c17180090016011c76d80c91dd23bec05f807681a30744011823701a203640e8814f00aa008c13880f303aa04bc24481d9005a06d40fc80cf01863cdc51e8f5283b307841c3416b8472092400a414f83aa04bc0fc81d1004608dc04080d184be091c15880490565020613381d901b1008e0ea812f03f20744040809f004600b430d82b50759008e174822f0102027c09780f30fae5ecc0fd82e9010208bc01181070fae06d417082ea8047027c3eb86dd01e6185424d855b029e5f04011888d1126225c26c84d501a218fc3f6816b2506152a175c09f01e61854117849b0ab61b7493083852fa207442ae81b528fe03e4226840304650ba6040809f0a0e04bc174818b0cfe03cc30a802f0da65efc0fa42e981020ba4016805501e60c8c3eb42e9825e07ec040809f029e04bc52188e701e6041c4ce8394810307440408061045d02060e88045025e02040fa42e3846e091c16442df835e0d4a042c339010907560ea81d0832f007400780b7032d079613a81e4825714b429f812a85bb0974041814683a304bc0e882d586620092167c0f308ea126c167848901b1025e4dc809724250b4e13c80028587126c01941458932072a09bc49d0395044e08981230289029e0568137014d057e138815e810b1004161406380c613e4042829c85a3178415b42cf848e11c2165c203048e000a164c0032d8e0ac2161c24708d909362479a36820b06bc08241df8a52077a114c4fd0451071e33f824c806b071c01a4021838e00820d1c56103450afe2db82c882f314ac0bc41818cfe06020ccc67f033102161da808485770ed425742b9876a0e4a15bc3b507310ad61da863c80070fc400142b387d2000a158c3eb00050ab624f800285570f7c00142a987c2000a153c3d900050a761ea800285330f4c001429787a2000a14ac62d00050a4e3198002852318a4001428b87b6000a143c62f00050a0e1f1800284ff0f9c001427b87ba000a03dc07b000509e61d580028407143c0014201840204bc56841ff83fe) (q (ReplayFast.packedGroup 6 0x3c9c76f80d31eba0644067401b83160114117809f0712133400d4031804e128402d84cd019d009e07984a104e2157423a8071004e198c018802d0c3209b499986c311d21f6406180ee8063009c33f86770942157407980812bba4ccc09d80c3019e06bc7a38031049603fc02b402781e6009c016826d04e21864286855d0012113429c856d2bba04e400f8387213d009e004855d28fe1284138803d00f24ccc06580c3004d00f610f8221029100c6022850b063e036c34f805f2149009e0798f59004e1854120869e804f3d6c7ac86a51eb9008e0448022803f54dc142400d863e17e431c400980120aac154800d003e00b41c38382803f007c004825f04e20aac14b82a904f60034013809f013a089c06780c3006213dc09481272776070c06d8f5c806301ac0a340278ada011406d869f013a033c06180051e9e375c0fb820f2cc9007e00481cb004e0cc409282a904f6051c1c2801e804f072c15483850282007e083822900a5002600f80090001007e020800d004a04ec1688056802736fc6d380d31bb5002e7918f5901a63b72004c00d001203a4009800d001203a42ee82b88013002400585dd0cfe0ae2005c00b00120a6c13380f308ea0e1400f8007094237e406d809f1bbe1854471946b0da600f200fc009026a009a005c04b00120a6c13380f308ea0e140058007094237e404f8615070e036c6ef88e302e651aa005c00d008e03e4005960d0571002600480f28027052407580472b2d002606880130b36007c02180270012002c023804b011e034c0188064808716842d185dd0bae01b41d6869b0c2a0902018cfcb0191004e00680e9070e003421a843701f203a425084290866103c009828f034a143400c80672d76044c0c4835300b6043c0438221042a030c05080c70132026c5138031004720cc03b40198322030c0678064802712840f481870ada0c1404f80450d3e036c01f811906e2028c2a2400d804650fc03d800d002600640268023002601ec0219157054a0502026d1c9085210cc21b84350bca013406e806300fa016402e827501810166198812503425194a2080590436075c364865d02ad0166198857302ea151200cc023002601ec3a097df0001004e0118063045e061c04f86df0116008c03186fc801b008c0068063003208bc0098186803300342f2804d01ba008c8e48483010609d40f284f3000500362f2804d01ba008c03191c900fa0684006825704961bf415b82d900b254f404180030d92035c2769449084a0062006c02300c61bf402685e5056e008c8e4943f001a179402680dd00c601f4041827500b254f451682cb00061b242769449022e3bbc07d84410d3a033416780d480f7179402682b7049e50fa035c7490319018e003943e8087008c0c385e5009a47241c28071043608440418027000e08bc0218475086a072c9468503116221ec4368105079213541d180d125be02b401d81ef0175010e04181451fcd008e011943e806b1d1414c84f8804703d4011813b0049008e0d0804d01be03d4241807b05060aa408085e501ba06d4701807d006a095c124833b01ee048c0318023253603b418940238bca013406e8e0300fa048c0318705005a01c40d4809f187603cc136861705aa044413e8022806b068402680df01ea120c03d829d0552040403885e501ba06d4701807d035204340928063006a4a6c18f81750cee100c45d8544806b1c1401680f304da027c61d8617022201ac39387212cda00d41c382ff081e0b9c14080850d3e010a088c20d03b61cda086c10105a904161e584c7079d04062f2804d056e037c0af40f581be000402685e5056e057a011c309004503b60ba833081bf157421980f3036a00b413680ed070e037a076c13701e5039e13480d0808702bc84580db048e1c0c02a40238046010a06cc0230375030e01183b68163008c11240af8046086203bc023016101be0118aa280a7008c556401b804629c200ac1a7034a0562006c5ad0b42001c38080f3002a03d40068449016a0924011822d1bb267bc1514015804616b400a81af0b56091414a80f3000e08b4117809f0dbe126c890400d8046005407985ad0b56001c0d7800d052a091400d822d045e027c36f849b0416435a00dc00d0bee0054079821d03d50036011801501e616ac2d08007001a08b41178053003603dc10d815d05a6126c04f86150dbe445a00dc02301e608b4003822f001a014c2ff873f0035014e11780f3119e006e04f86df006644a4358912c801b008c003822d0546003402599ee802b03cc1c380150bee03d200ac1eb01e5004e04f86df011500362d685a10e023762003c0070cfe014c03780f7007a003400980150316488a006c00d0325004e33f800700a601bc07b81af0036158400981ed127609aa00dc1af0bc6006a037c053001a03cc00385610cfe05ac0c093a5080604ac0c9869d02a9014e003806f00a605ac10e8181002a100c202823280a703cc003867f00a617dc0f54053804608b4037807701e60204057816f0372001c33f8179033a00342b081af038e0b14aba81171dde03ec1f9931104621a7402940af80de01dc0dc800d01e606bc057849b052a466c0e340af81e6020400380de80ef19fc0798081000e052403b849b01bd020601180d880ef02cc2b0867f02a2175403781af052a006a037c00d0cfe) (ReplayFast.packedGroup 6 0xc4001850d0086003c03f81b7001601141ac829b002e00a4a71809f0cc619d419686830012008c475885900b60c140c386ef009e0944179400b800601fc000809d2c4e002c00040198ece000c00c81b5003a000400380310036007c009850d024a06446fa80670226043c02c8353018a036c7f2401d8b52007400781a50b6e01e401e80f8803f001c3b3801b127601240424019800e00fc3b380310002010c0c3803b003e027c01286d32f06242c47280190c1600dc034815304960534081402580aa061c045802504960a8c6ec94f122650096049816305420a7c072825b01c1007e3b3872b0dbe0144045401b800e00040188043007e00ec022809f0ece01340c6860b00b9005612f806c801b036c34f80c3019e3d12001c00100860e1c11d40018002000c021838720fd0006001802d0002182c184809f05fa408c38e806e80030094001802d0612027c2898303030e0bf406c8331024a15cc0e5802700860034038813b000200540b28e950ea6006c1c390908037007c1454015804e13cc38e8719036201acc5888b911661f6c47280ef003602e4341804108e207fa000c0710a26009c03d8001054e09fc02f88b911661f6c47280ef003602e434198eb037d00360128003005a0c2404f85130606061c17e80d9066204942b981cb004e010c0a381cd022a017c45988e500361a0c00a807b000200d4123833904ee0a1cc75800d09f100560168573006601d403984f309ce0e1c00a4033870e3b1a001c1cb0006009c0194003804a0cc409285730396009c03d80010012091c12e80830006094c04f860b0a0a62ec458887b06ba01bc00480250002097403d82470106094c0238331024a15cc00180bf1b3e182c02181cb004e027cc5d88b311ca006c3418889116221ec28280630cc60194182818704fa37d403c80f9034a0ce4099835280cb1cdc73297f8808f000403d8247004a0cc4004825d0106094c30580430396009c09285730006027cc5d88b311ca006c34188890a0a018c331804700ca061a023c1b51bea01e40a440358002021a001c51304ea020ca2080870006048427984e7008e00d2043c07b0012091c12a408583a603ca000c001062100ae000802a810309cc079407d847a03ca03dc001095901e600080b680ef00040cb407380020b22036c00105c501ae000820080cb06cc0794063821203ca02fc00102e1017622780f280b70d8c079405980020c6a02bd79501e50156000971880a3000437d404d80023dea025d6bf01e5012600095c6808f00043a4404384de03ca020c68d01e500fe33480f2807b000434040398002474a018c49501e5009e24e80f280471afc07940218c2a03ca00dc6c101e5006636180f2800f0154000c0f3003200040408007212d006600080e301e600041618031070d005628e81dc802702bc005c1fd05b5001e24e849b049e072a000c001005a001c0738068800f0e1c000c00b01e6128400080b50166004c0038187035e011434f80db0102143400c810b00ce09241a9803f01fa669a003c013030e002c0798271000e08bc04f86150dbe0054398830501a1005600580f30102027c13884a111f223940688ddf01b6006400d40138016004c2508018800b033c061800503ee036c34f8f4e80270004005850d016a02cc089806705bd002e01280a501e60004003822f087a02a405a80b308ea009419881250016510403881cb0a9a15f445c87db010203c2005c22f013e004c00581868027027c61d8125045e06d41ca86d3065203fc00981cb148615342be88ad115e22c4942927110f652ac0fa8161039e02ac16e4013872a1b4c0098161127601b2009c1cb013e15342be816d115e0b3493897d680171b7c1214007800e06d4000816b0581000600585a3000219f400981b9318203e2009c0f3001619f42d185a1005a00842ec85e3011a186430b82ad013e080c39f87190d3201b2000c009001619f44af807300260524000855d094216840b48015009206aa00ac06d01e50006005867d00260524000800b0cfa004c0a48009070e078444e8015055a020c12e819500825f1c12940158012004c005867d0bce05f40a4838703c203cc20782bb08020054270902308e61c6449d4015813e1bf430a828f205e3c8c7ac910b2bc200e401140138026002c0dc8387001606e401680f304da07040c3867d03be1764004895f00e60054138833104ba1494048813b054e05bc1728094802b03cc13693548027002c0dc802d0bb20e1c053400b804a002c079808100d1002e07980810026002c23a838703c2009c01e80410cc610ac33b82ad002a027c28386150212072a00ac387004e06f40b38015000301240004015a046138418f84730426005201ec009070e05f407980130016009c000813b007a015c07f81bd02ce01b2020c009081e036c15d869f221e28f4819402784360002009c00b066215cc0098213002a0ccc23286e92bd60aec0ac825d0262639c14640138016004c01382bb00620e1c028403181060002013c60b055a03cc30a9683013d004e01380130119009e005800080270124028400b84e2128407980270062160c0208045013e18540218013001642c42fc85fb0bee098410387a6808703cc13884a1004e00c40208045013e18542ae80cf130a05dc0bf80b1002a0ccc73f90ff0bee05a2020c0db0d3e))) (q (ReplayFast.packedGroup 3 0x1b4c1ca80bd0276162c09f814b03f900160008019045e018404f80070006002c1ca8107000a01c4041804b00a5001600c822f001600041ac8061013e002404e962703fa00442d285ad27f6001400a807d216243fa008c019045e0004005835900060274b138061013e0024008867b005d00461ac809d03fa06d40d7855f0a1a00e413580bf004243fc10b85f92e920e92005c003000200641178061036a002400386d30dde1bdc005800f0106005404e80db0d3e030c0678f5c801f000400c822f00c2027c003805700a5002e04f800b01060204029400b8536157c0d7801100521a5c04b400980020064117855f000e) (q (ReplayFast.packedGroup 2 0xa404f8663065a1a0c18280232dda016a001c001003208bc2af80030a1a06d4002807700120d6414d94e300521bbc37b8675058e0bcc01580828013001400181b5003208bc00080610012010c005809d0456088c2fe800d002a42c42d1867b0259002e0018083000a01dc0da8001003208bc2af850d001e) (ReplayFast.packedGroup 1 0x1a2000c0008019045e4cd400940038006061c0d78001003208bc2af80070062010c022829b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37606 : (runProg 6 (evenMask 217) (s37606,get4 s37606 0) p37606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R (R Z7422 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1005,Z4558,Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3680,(R Z7654 u30 30),(R u76 Z182 76)⟩,⟨Z1283,(R Z5068 u78 78),Z1283,Z1283⟩,⟨Z2055,Z5590,Z2055,Z2055⟩,⟨(R Z2781 u120 120),(R (R Z6628 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R (R Z7814 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1422,(R Z5167 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2245 43),(R Z5755 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2997 u106 106),Z6965,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z764,Z4276,Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5274,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,(R Z5860 u106 106),Z2476,Z2476⟩,⟨(R Z3205 u128 128),(R (R Z7248 u30 30) u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7458 u30 30),(R u65 Z31 65)⟩,⟨Z1034,Z4588,Z1034,Z1034⟩,⟨Z1965,(R (R (R Z5528 u23 23) u87 87) u120 120),Z1965,Z1965⟩,⟨Z2651,Z6354,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7682,(R u65 Z232 65)⟩,⟨Z1323,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨Z2077,Z5627,Z2077,Z2077⟩,⟨(R (R Z2838 u87 87) u120 120),Z6694,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4124 u78 78),(R (R Z7842 u64 64) u128 128),(R u43 Z532 43)⟩,⟨(R u29 Z1492 29),(R Z5186 u78 78),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2309 45),Z5772,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z7027,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4390 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1792 43),(R Z5303 u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2506 113),Z5998,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),(R Z7301 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R (R Z7511 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u86 Z1128 86),Z4656,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1987,(R (R (R Z5555 u23 23) u87 87) u120 120),Z1987,Z1987⟩,⟨Z2681,(R (R Z6490 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z307 8),Z3773,(R (R Z7735 u30 30) u92 92),(R u8 Z307 8)⟩,⟨(R Z1357 u92 92),(R Z5120 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2177,Z5650,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z4174 u78 78) u120 120),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1591,(R (R Z5226 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z5789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7112,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u86 Z927 86),Z4422,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1852,(R (R Z5339 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u49 Z2524 49),(R (R Z6099 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3343,(R Z7347 u16 16),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7600 u30 30),(R u65 Z117 65)⟩,⟨(R u86 Z1145 86),(R Z4716 u120 120),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2028,(R (R (R Z5572 u23 23) u87 87) u106 106),Z2028,Z2028⟩,⟨Z2731,(R Z6558 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),Z3826,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u8 Z366 8)⟩,⟨Z1385,(R Z5149 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z5684,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,(R (R Z6883 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4222,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5245,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R Z5825 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z989,Z4475,Z989,Z989⟩,⟨Z1876,Z5381,Z1876,Z1876⟩,⟨(R u113 Z2556 113),Z6186,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3418,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7429,(R u65 Z19 65)⟩,⟨Z1009,(R Z4568 u106 106),Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R (R Z5515 u23 23) u87 87) u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z6306,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1304,(R Z5072 u78 78),Z1304,Z1304⟩,⟨(R u8 Z2059 8),Z5596,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2792,Z6646,Z2792,Z2792⟩⟩,⟨⟨Z466,Z3876,(R (R Z7822 u64 64) u128 128),Z466⟩,⟨Z1431,(R (R Z5172 u78 78) u106 106),Z1431,Z1431⟩,⟨(R u107 Z2273 107),Z5759,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),(R Z6983 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨Z1744,(R Z5279 u106 106),Z1744,Z1744⟩,⟨(R Z2484 u128 128),(R Z5864 u120 120),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3209,(R Z7263 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R (R Z7473 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z1040 u92 92),(R Z4606 u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1970,(R (R Z5542 u23 23) u87 87),Z1970,Z1970⟩,⟨Z2662,Z6370,Z2662,Z2662⟩⟩,⟨⟨Z247,Z3741,(R (R Z7688 u30 30) u92 92),Z247⟩,⟨Z1339,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1339,Z1339⟩,⟨(R Z2097 u72 72),(R Z5634 u120 120),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,(R (R Z6710 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7848 u64 64) u128 128),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u86 Z1563 86),(R Z5190 u78 78),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2313 109),(R Z5776 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3047,(R (R Z7036 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z883,(R (R (R Z4400 u23 23) u87 87) u106 106),Z883,Z883⟩,⟨(R u107 Z1815 107),(R Z5308 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R (R Z7311 u16 16) u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7526 u92 92),(R u65 Z69 65)⟩,⟨(R u86 Z1133 86),(R (R Z4680 u106 106) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1992,(R (R Z5559 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z6510,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3794,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨Z1362,(R Z5125 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z5665,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4182 u78 78),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1617,(R (R Z5230 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2330 45),(R Z5798 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7139 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z958 u23 23),Z4442,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1859,Z5355,Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R (R Z7356 u16 16) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R (R Z7626 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u8 Z1218 8),Z4724,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2041,(R (R (R Z5576 u23 23) u87 87) u106 106),Z2041,Z2041⟩,⟨Z2748,(R Z6574 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3831,(R Z7782 u30 30),(R (R u8 Z375 8) u16 16)⟩,⟨Z1403,(R (R Z5153 u78 78) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2233 107),(R Z5693 u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2970,Z6895,Z2970,Z2970⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨Z1654,(R Z5252 u106 106),Z1654,Z1654⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5842 u106 106),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7193 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z993,(R Z4490 u106 106),Z993,Z993⟩,⟨Z1884,(R (R Z5404 u106 106) u120 120),Z1884,Z1884⟩,⟨Z2575,Z6206,Z2575,Z2575⟩,⟨Z3455,(R Z7388 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7442,(R u65 Z23 65)⟩,⟨Z1018,(R Z4574 u120 120),Z1018,Z1018⟩,⟨Z1947,(R (R Z5519 u23 23) u87 87),Z1947,Z1947⟩,⟨Z2636,Z6326,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z207 1),Z3710,Z7673,(R u1 Z207 1)⟩,⟨Z1309,(R Z5079 u78 78),Z1309,Z1309⟩,⟨Z2063,Z5610,Z2063,Z2063⟩,⟨(R Z2809 u23 23),Z6664,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z483 u12 12),Z3880,(R (R Z7832 u64 64) u128 128),(R Z483 u12 12)⟩,⟨(R Z1438 u12 12),(R (R Z5178 u78 78) u106 106),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5763,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3015 43),(R Z7003 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4370 u23 23) u87 87),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1756,(R Z5288 u120 120),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z5869 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3234 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R (R Z7485 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u86 Z1078 86),Z4620,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1976,(R (R Z5546 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2669,(R (R Z6398 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z272 u22 22),Z3760,(R Z7700 u30 30),(R Z272 u22 22)⟩,⟨Z1343,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z1343,Z1343⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z5642 u106 106),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2852,Z6719,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z557 107),(R Z4150 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1575 29),Z5195,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2317 109),Z5780,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z907,(R (R (R Z4406 u23 23) u87 87) u120 120),Z907,Z907⟩,⟨(R u107 Z1828 107),(R (R Z5328 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6062 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R (R Z7538 u30 30) u64 64) u128 128),Z88⟩,⟨(R u86 Z1137 86),(R Z4688 u106 106),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1996,(R (R Z5563 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6526,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3811,(R (R (R Z7753 u64 64) u92 92) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨Z1367,(R Z5130 u78 78),Z1367,Z1367⟩,⟨(R u43 Z2218 43),Z5670,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4200 u23 23) u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5234 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),(R Z5806 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z971,(R Z4454 u120 120),Z971,Z971⟩,⟨Z1864,Z5360,Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z6134 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3392,(R (R Z7365 u16 16) u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R (R Z7642 u64 64) u128 128),Z141⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2047,(R (R Z5580 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2760 u22 22),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3858,(R Z7787 u30 30),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1410 u92 92),(R Z5157 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),(R Z5697 u106 106),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2983,(R (R Z6923 u16 16) u30 30),Z2983,Z2983⟩⟩,⟨⟨(R Z749 u16 16),Z4246,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5256,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5850,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3183 u30 30),(R (R Z7226 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z997,Z4495,Z997,Z997⟩,⟨Z1888,(R Z5408 u120 120),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6226,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7451 u92 92),(R u65 Z27 65)⟩,⟨Z1025,Z4584,Z1025,Z1025⟩,⟨Z1955,(R (R Z5524 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2647,Z6338,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3716,Z7678,(R u65 Z225 65)⟩,⟨Z1316,(R (R Z5084 u78 78) u120 120),Z1316,Z1316⟩,⟨(R u8 Z2067 8),Z5614,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2834 u120 120),Z6678,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,Z3884,(R (R Z7836 u64 64) u128 128),Z512⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5182 u78 78) u106 106),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2301 45),Z5767,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),Z7018,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4376 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1781 u106 106),(R (R Z5299 u106 106) u120 120),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2496 49),Z5982,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3248,(R Z7293 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7502 u92 92),(R u1 Z45 1)⟩,⟨(R u86 Z1124 86),(R Z4636 u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1983,(R (R Z5550 u23 23) u87 87),Z1983,Z1983⟩,⟨(R Z2676 u120 120),(R Z6458 u30 30),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z300,Z3764,Z7714,Z300⟩,⟨Z1353,(R Z5115 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5646,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4166 u78 78) u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1582,Z5206,Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z5785 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),Z7083,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u86 Z922 86),(R (R Z4416 u23 23) u87 87),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1841,(R (R Z5335 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2518 113),Z6086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7339 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R (R Z7563 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u86 Z1141 86),Z4700,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2020,(R (R Z5567 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z6542 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3818,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u8 Z359 8)⟩,⟨Z1375,(R Z5135 u78 78),Z1375,Z1375⟩,⟨(R u43 Z2224 43),Z5678,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2952,(R (R Z6862 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z659 109),Z4208,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,(R Z5241 u106 106),Z1630,Z1630⟩,⟨(R u45 Z2338 45),Z5814,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7166 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4466,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1870,(R Z5376 u106 106),Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6162,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3397,(R Z7373 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3671,(R Z7647 u92 92),(R u76 Z175 76)⟩,⟨(R u29 Z1255 29),(R Z5064 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2051,(R (R Z5584 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2777,Z6614,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1415,(R Z5163 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2241 107),Z5705,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u106 106),(R Z6937 u30 30),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z753,(R (R Z4260 u23 23) u87 87),Z753,Z753⟩,⟨Z1678,Z5270,Z1678,Z1678⟩,⟨(R Z2457 u16 16),(R Z5856 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3201,(R Z7238 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z1001,Z4508,Z1001,Z1001⟩,⟨(R u45 Z1898 45),(R Z5412 u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3467,(R Z7401 u92 92),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7423,(R u1 Z8 1)⟩,⟨Z1006,Z4560,Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R (R Z5512 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3682,(R Z7655 u30 30),(R u76 Z187 76)⟩,⟨Z1284,(R (R Z5069 u78 78) u120 120),Z1284,Z1284⟩,⟨(R u8 Z2056 8),Z5591,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,Z6630,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R (R Z7816 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1424,(R (R Z5168 u78 78) u120 120),Z1424,Z1424⟩,⟨(R u43 Z2247 43),Z5756,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2998 u106 106),(R (R Z6970 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z767,(R Z4292 u106 106),Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5275,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,(R Z5861 u106 106),Z2479,Z2479⟩,⟨(R Z3206 u128 128),(R Z7253 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7459 u30 30),(R u65 Z32 65)⟩,⟨(R Z1036 u92 92),Z4592,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1966,(R (R Z5529 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2652,Z6358,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R (R Z7684 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1327,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨Z2080,(R Z5628 u120 120),Z2080,Z2080⟩,⟨(R Z2839 u87 87),(R (R Z6698 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4126 u78 78),Z7843,(R u107 (R u76 Z542 76) 107)⟩,⟨(R u86 Z1556 86),(R (R Z5187 u78 78) u120 120),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2310 45),Z5773,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R (R Z7030 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4392 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1793 43),Z5304,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),(R Z7302 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7512 u92 92),(R u65 Z66 65)⟩,⟨(R u86 Z1130 86),(R Z4674 u106 106),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1988,(R (R Z5556 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z6494 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3774,(R (R Z7736 u30 30) u92 92),(R u8 Z309 8)⟩,⟨(R Z1359 u92 92),(R Z5122 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2178,Z5651,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4176 u78 78) u120 120),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1604,(R (R Z5227 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z5791,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7114,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z933,Z4429,Z933,Z933⟩,⟨Z1853,Z5342,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6102,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u86 Z1146 86),(R Z4717 u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2029,(R (R (R (R Z5573 u23 23) u87 87) u106 106) u120 120),Z2029,Z2029⟩,⟨Z2734,(R Z6562 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z369 8),Z3828,(R Z7771 u30 30),(R u8 Z369 8)⟩,⟨Z1397,(R Z5150 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z5686,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2962,(R Z6885 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4224,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5246,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5828 u120 120),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 Z3145 109),Z7190,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z990,Z4476,Z990,Z990⟩,⟨Z1879,(R Z5391 u106 106),Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z6190,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,(R Z7384 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7433 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1012,Z4570,Z1012,Z1012⟩,⟨(R u109 Z1936 109),(R (R Z5516 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2628,(R Z6310 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3688,Z7664,(R u1 Z200 1)⟩,⟨(R Z1305 u93 93),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2060,Z5597,Z2060,Z2060⟩,⟨Z2793,(R (R Z6650 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z477,Z3877,(R (R Z7826 u64 64) u128 128),Z477⟩,⟨(R Z1434 u12 12),(R (R Z5174 u78 78) u120 120),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u107 Z2274 107),Z5760,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3007 43),Z6986,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z775,(R Z4299 u120 120),Z775,Z775⟩,⟨Z1745,Z5282,Z1745,Z1745⟩,⟨(R Z2485 u128 128),(R Z5865 u120 120),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3210 u128 128),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z7476,(R u1 Z38 1)⟩,⟨(R Z1041 u92 92),(R Z4608 u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1972,(R (R Z5543 u23 23) u87 87),Z1972,Z1972⟩,⟨Z2663,Z6386,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z249 8),Z3756,(R Z7695 u92 92),(R u8 Z249 8)⟩,⟨Z1340,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1340,Z1340⟩,⟨(R (R Z2098 u72 72) u120 120),Z5635,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2846,(R (R Z6712 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z551 107),(R Z4138 u78 78),(R (R Z7850 u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5191 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),(R Z5777 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z7056 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4401 u23 23) u87 87),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1818 107),(R Z5309 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),(R Z6037 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7315 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨(R u86 Z1134 86),(R Z4682 u106 106),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1993,(R (R (R Z5560 u23 23) u87 87) u106 106),Z1993,Z1993⟩,⟨(R u49 Z2693 49),Z6514,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3795,(R Z7743 u92 92),(R Z348 u72 72)⟩,⟨Z1364,(R Z5126 u78 78),Z1364,Z1364⟩,⟨(R u43 Z2214 43),(R Z5666 u106 106),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z6829 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4184 u78 78),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z5231 u23 23) u87 87) u120 120),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 Z2331 45),(R Z5802 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7140 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u23 23),(R Z4448 u106 106),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1860,(R Z5357 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2529 49),Z6122,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R (R Z7357 u16 16) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R (R Z7632 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1219,Z4728,Z1219,Z1219⟩,⟨Z2043,(R (R (R Z5577 u23 23) u87 87) u120 120),Z2043,Z2043⟩,⟨(R Z2756 u22 22),(R Z6582 u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z376 8),Z3832,(R Z7783 u30 30),(R u8 Z376 8)⟩,⟨(R Z1407 u92 92),(R Z5154 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z5694 u106 106) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2973,(R (R Z6900 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z746 u16 16),(R Z4240 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5843 u120 120),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7198,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z994,(R Z4492 u106 106),Z994,Z994⟩,⟨Z1885,(R Z5405 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6214,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,(R Z7389 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,(R (R Z7443 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1019,(R Z4575 u120 120),Z1019,Z1019⟩,⟨Z1949,(R (R Z5520 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2639,Z6328,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z211 1),Z3712,Z7674,(R u1 Z211 1)⟩,⟨Z1310,(R Z5080 u78 78),Z1310,Z1310⟩,⟨(R u8 Z2064 8),(R Z5611 u106 106),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2810 u23 23),Z6666,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z488 76),Z3881,Z7833,(R u76 Z488 76)⟩,⟨(R Z1439 u12 12),(R (R (R Z5179 u78 78) u106 106) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5764 u120 120),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3016 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z813,(R (R Z4372 u23 23) u87 87),Z813,Z813⟩,⟨(R Z1778 u106 106),Z5289,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2492 49),(R Z5871 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3235 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R (R Z7487 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4628 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1980,(R (R (R Z5547 u23 23) u87 87) u120 120),Z1980,Z1980⟩,⟨Z2670,(R (R Z6446 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u86 Z283 86),Z3761,(R Z7702 u30 30),(R u86 Z283 86)⟩,⟨Z1350,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5643 u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R (R Z6730 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z558 107),(R Z4152 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1576 29),Z5198,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2319 109),Z5781,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3075 u64 64),Z7070,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z908 u22 22),(R (R (R Z4408 u23 23) u87 87) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1833,(R (R Z5330 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6074,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,(R (R Z7334 u16 16) u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7551 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u86 Z1138 86),(R Z4690 u106 106),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2006,(R (R Z5564 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3813,(R Z7755 u92 92),(R u8 Z354 8)⟩,⟨Z1368,(R Z5131 u78 78),Z1368,Z1368⟩,⟨(R u43 Z2221 43),Z5671,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R Z6850 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4202,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1623 u87 87),Z5235,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2335 45),(R Z5807 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),Z7152,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z972,Z4458,Z972,Z972⟩,⟨Z1866,Z5373,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6138,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,(R (R Z7368 u16 16) u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3665,(R (R Z7643 u30 30) u92 92),(R u8 Z148 8)⟩,⟨(R u86 Z1238 86),(R Z5060 u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2048,(R (R (R Z5581 u23 23) u87 87) u120 120),Z2048,Z2048⟩,⟨Z2768,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z406,Z3859,(R Z7788 u30 30),Z406⟩,⟨(R Z1411 u92 92),(R (R Z5159 u78 78) u106 106),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),Z5699,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2985,(R Z6924 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z750,Z4248,Z750,Z750⟩,⟨(R (R Z1674 u92 92) u128 128),Z5257,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5853 u106 106) u120 120),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7229 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z998,Z4496,Z998,Z998⟩,⟨Z1889,Z5409,Z1889,Z1889⟩,⟨(R u49 Z2591 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z28 65)⟩,⟨Z1027,Z4585,Z1027,Z1027⟩,⟨Z1956,(R (R Z5525 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2648,Z6342,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7679,(R u65 Z226 65)⟩,⟨Z1317,(R Z5085 u78 78),Z1317,Z1317⟩,⟨(R u8 Z2068 8),Z5615,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6682,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),Z3885,Z7837,(R u43 Z525 43)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5183 u78 78) u120 120),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2306 45),(R Z5768 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R (R Z7021 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4382 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1782 u106 106),(R Z5300 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2499 49),Z5986,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3250,(R (R Z7297 u16 16) u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7503 u30 30),(R u65 Z62 65)⟩,⟨(R u86 Z1125 86),Z4638,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1984,(R (R Z5551 u23 23) u87 87),Z1984,Z1984⟩,⟨(R Z2677 u120 120),Z6470,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z302 8),Z3765,(R (R Z7729 u64 64) u128 128),(R u8 Z302 8)⟩,⟨(R Z1354 u92 92),(R Z5117 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5647 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),(R Z6767 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4168 u78 78) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u29 Z1584 29),(R (R Z5222 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2323 109),Z5786,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z7086 u30 30),Z3080,Z3080⟩⟩,⟨⟨Z923,(R (R Z4417 u23 23) u87 87),Z923,Z923⟩,⟨Z1849,(R (R (R Z5336 u23 23) u87 87) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R Z7340 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7587 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u86 Z1142 86),Z4704,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2021,(R (R (R Z5568 u23 23) u87 87) u120 120),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z6546 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3821,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u8 Z360 8)⟩,⟨Z1381,(R Z5136 u78 78),Z1381,Z1381⟩,⟨(R u43 Z2225 43),Z5680,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2957,(R (R Z6873 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4214,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5242,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2339 45),Z5818,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3134 109),(R (R Z7169 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z985 u87 87),Z4468,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1873,Z5377,Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,(R Z7374 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3672,(R Z7648 u92 92),(R u76 Z176 76)⟩,⟨(R u29 Z1266 29),(R Z5065 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2052,(R (R Z5585 u23 23) u87 87),Z2052,Z2052⟩,⟨(R u86 Z2778 86),Z6618,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1417,(R Z5164 u78 78),Z1417,Z1417⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨Z2994,Z6940,Z2994,Z2994⟩⟩,⟨⟨Z755,Z4262,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5271 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5857 u106 106) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3202,Z7244,Z3202,Z3202⟩⟩,⟨⟨Z1002,Z4512,Z1002,Z1002⟩,⟨(R u45 Z1899 45),(R Z5413 u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2604 113),(R (R Z6257 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,Z7406,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z7424 u92 92),(R u1 Z9 1)⟩,⟨Z1007,Z4562,Z1007,Z1007⟩,⟨(R u109 Z1925 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z6294,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3683,(R Z7657 u30 30),(R Z190 u72 72)⟩,⟨(R Z1301 u93 93),(R Z5070 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2057,Z5593,Z2057,Z2057⟩,⟨Z2789,Z6634,Z2789,Z2789⟩⟩,⟨⟨Z455,Z3874,(R (R Z7817 u64 64) u128 128),Z455⟩,⟨Z1426,(R Z5169 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2248 43),(R Z5757 u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,Z6976,Z2999,Z2999⟩⟩,⟨⟨Z772,Z4293,Z772,Z772⟩,⟨Z1731,Z5276,Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R Z5862 u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3207 u128 128),(R Z7255 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1037 u92 92),(R Z4600 u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1967,(R (R Z5530 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2653,(R Z6362 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R (R Z7686 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1330 u30 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2086,Z5629,Z2086,Z2086⟩,⟨Z2841,Z6702,Z2841,Z2841⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4128 u78 78),(R (R Z7845 u64 64) u128 128),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1558,(R (R Z5188 u78 78) u120 120),Z1558,Z1558⟩,⟨(R u45 Z2311 45),(R Z5774 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3044 107),(R (R Z7033 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4396 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1802 43),Z5306,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R Z7513 u30 30),(R u65 Z67 65)⟩,⟨(R u86 Z1131 86),(R Z4676 u106 106),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1990,(R (R Z5557 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u49 Z2686 49),(R Z6498 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z341,Z3791,(R (R Z7738 u30 30) u92 92),Z341⟩,⟨Z1360,(R (R Z5123 u78 78) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2210 43),Z5663,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R Z6820 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4178 u78 78),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1605,(R (R Z5228 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z5792 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3102 u92 92),Z7115,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z936,Z4431,Z936,Z936⟩,⟨Z1856,Z5347,Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z6108 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R (R Z7611 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u86 Z1147 86),(R Z4719 u120 120),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2032,(R (R (R Z5574 u23 23) u87 87) u106 106),Z2032,Z2032⟩,⟨Z2736,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z372 8),Z3829,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u8 Z372 8)⟩,⟨Z1398,(R (R Z5151 u78 78) u106 106),Z1398,Z1398⟩,⟨(R u107 Z2230 107),(R Z5687 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,Z6889,Z2963,Z2963⟩⟩,⟨⟨(R Z696 u30 30),(R Z4230 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5248,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5835,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u93 93),Z7191,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z991,Z4480,Z991,Z991⟩,⟨Z1880,(R Z5393 u120 120),Z1880,Z1880⟩,⟨(R u113 Z2558 113),(R Z6194 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3452,(R Z7385 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z7434 u92 92),(R u65 Z21 65)⟩,⟨Z1015,Z4572,Z1015,Z1015⟩,⟨Z1939,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1939,Z1939⟩,⟨Z2633,(R Z6314 u30 30),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z201 1),Z3707,(R (R Z7666 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R Z1306 u93 93),(R Z5076 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2061,Z5608,Z2061,Z2061⟩,⟨Z2795,Z6654,Z2795,Z2795⟩⟩,⟨⟨Z478,Z3878,(R (R Z7829 u64 64) u128 128),Z478⟩,⟨(R Z1436 u12 12),(R Z5176 u78 78),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5761,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3009 43),(R (R Z6992 u30 30) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,Z4304,Z776,Z776⟩,⟨Z1754,Z5283,Z1754,Z1754⟩,⟨(R Z2486 u128 128),Z5867,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3211,(R (R Z7271 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R (R Z7478 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1042,Z4612,Z1042,Z1042⟩,⟨Z1973,(R (R Z5544 u23 23) u87 87),Z1973,Z1973⟩,⟨Z2664,Z6390,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z258 8),Z3758,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u8 Z258 8)⟩,⟨Z1341,(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106),Z1341,Z1341⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z5638 u106 106),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2847,Z6713,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z554 107),(R Z4142 u78 78),(R (R Z7851 u64 64) u128 128),(R u107 Z554 107)⟩,⟨Z1572,(R Z5192 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z5778 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,(R (R Z7059 u16 16) u30 30),Z3067,Z3067⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4403 u23 23) u87 87),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1819 107),Z5310,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z6042,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7531 u30 30),(R u65 Z71 65)⟩,⟨(R u86 Z1135 86),(R Z4684 u106 106),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1994,(R (R Z5561 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u49 Z2694 49),Z6518,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3800,(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨Z1365,(R Z5128 u78 78),Z1365,Z1365⟩,⟨(R u43 Z2216 43),Z5667,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4186 u78 78),Z618,Z618⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5232 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z5803 u106 106) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z960,Z4450,Z960,Z960⟩,⟨Z1862,Z5358,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6130 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3378,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R Z7634 u30 30),(R u65 Z130 65)⟩,⟨(R u8 Z1220 8),Z4732,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2044,(R (R Z5578 u23 23) u87 87),Z2044,Z2044⟩,⟨(R Z2757 u22 22),(R Z6590 u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3845,(R Z7784 u30 30),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1408 u92 92),(R Z5155 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2235 107),(R Z5695 u106 106),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2976,(R (R Z6916 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),Z4242,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1665,(R Z5254 u120 120),Z1665,Z1665⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5844,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7200,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z995,Z4493,Z995,Z995⟩,⟨Z1886,(R Z5406 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6218,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7444 u30 30) u92 92),(R u65 Z25 65)⟩,⟨Z1021,(R Z4576 u120 120),Z1021,Z1021⟩,⟨Z1950,(R (R Z5522 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2645,Z6330,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3713,Z7675,(R u1 Z213 1)⟩,⟨Z1311,(R (R Z5082 u78 78) u106 106),Z1311,Z1311⟩,⟨(R u8 Z2065 8),Z5612,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2827,(R (R Z6670 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z499 76),Z3882,Z7834,(R u76 Z499 76)⟩,⟨(R u29 Z1477 29),(R (R Z5180 u78 78) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5765,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),Z7010,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4374 u23 23) u87 87),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1779 u106 106),Z5290,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2493 49),Z5872,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3236 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7488 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u86 Z1122 86),Z4632,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1981,(R (R Z5548 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2674,Z6450,Z2674,Z2674⟩⟩,⟨⟨(R u86 Z292 86),Z3762,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u86 Z292 86)⟩,⟨Z1351,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5644,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2856,(R Z6732 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z592 76),(R Z4158 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1578,Z5203,Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z5783 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3076,(R Z7073 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u86 Z920 86),(R (R Z4412 u23 23) u87 87),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1837,(R (R Z5332 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,(R Z7335 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R (R Z7556 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u86 Z1139 86),(R Z4692 u106 106),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2017,(R (R Z5565 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3816,(R Z7756 u92 92),(R u8 Z356 8)⟩,⟨Z1369,(R (R Z5132 u78 78) u106 106),Z1369,Z1369⟩,⟨(R u43 Z2222 43),Z5672,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2947,(R Z6851 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4204,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5237,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2336 45),Z5808,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7162 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z982,Z4460,Z982,Z982⟩,⟨Z1867,Z5374,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3394,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3668,(R Z7644 u92 92),(R u8 Z160 8)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R Z5061 u78 78),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z2049,(R (R (R Z5582 u23 23) u87 87) u120 120),Z2049,Z2049⟩,⟨(R u86 Z2769 86),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z411 1)⟩,⟨Z1412,(R (R Z5161 u78 78) u120 120),Z1412,Z1412⟩,⟨(R u107 Z2239 107),Z5700,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,(R Z6926 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z751,Z4252,Z751,Z751⟩,⟨(R (R Z1676 u92 92) u128 128),Z5268,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2435,(R Z5854 u106 106),Z2435,Z2435⟩,⟨Z3191,Z7230,Z3191,Z3191⟩⟩,⟨⟨Z999,Z4504,Z999,Z999⟩,⟨Z1890,Z5410,Z1890,Z1890⟩,⟨Z2600,(R Z6238 u16 16),Z2600,Z2600⟩,⟨Z3464,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7455 u30 30),(R u65 Z29 65)⟩,⟨Z1028,Z4586,Z1028,Z1028⟩,⟨Z1959,(R (R (R Z5526 u23 23) u87 87) u106 106),Z1959,Z1959⟩,⟨Z2649,(R (R Z6346 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z227 65),Z3721,Z7680,(R u65 Z227 65)⟩,⟨Z1321,(R Z5086 u78 78),Z1321,Z1321⟩,⟨(R u8 Z2069 8),(R Z5621 u120 120),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6686 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),Z3886,(R (R Z7839 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5184 u78 78),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2307 45),(R Z5770 u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3035 107),Z7023,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4384 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z5301 u106 106),Z1784,Z1784⟩,⟨(R u49 Z2500 49),(R Z5990 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3252,(R (R Z7298 u16 16) u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,Z7506,(R u65 Z63 65)⟩,⟨(R u86 Z1126 86),Z4640,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1985,(R (R (R Z5553 u23 23) u87 87) u106 106),Z1985,Z1985⟩,⟨(R Z2679 u120 120),Z6478,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z304 8),Z3769,(R (R Z7732 u64 64) u128 128),(R u8 Z304 8)⟩,⟨(R Z1355 u92 92),(R Z5118 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2175,(R Z5648 u120 120),Z2175,Z2175⟩,⟨Z2863,(R (R Z6770 u16 16) u30 30),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z604 76),(R Z4170 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u29 Z1585 29),(R (R Z5223 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2324 109),Z5787,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3092,(R Z7108 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z924,(R (R Z4418 u23 23) u87 87),Z924,Z924⟩,⟨Z1850,(R (R Z5337 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2522,(R (R Z6097 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3328,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z113,Z3632,(R (R Z7588 u30 30) u92 92),Z113⟩,⟨(R u86 Z1143 86),Z4708,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2022,(R (R Z5570 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z6550 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3823,(R Z7763 u92 92),(R u8 Z363 8)⟩,⟨Z1382,(R Z5137 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2226 107),(R Z5681 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,(R (R Z6877 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4216,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5243 u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5819 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3137 109),(R (R Z7171 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z986,Z4473,Z986,Z986⟩,⟨Z1874,(R Z5378 u120 120),Z1874,Z1874⟩,⟨(R u113 Z2554 113),Z6174,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3415,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z177,Z3675,(R Z7649 u92 92),Z177⟩,⟨(R u29 Z1267 29),(R Z5066 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2053 8),(R (R Z5586 u23 23) u87 87),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u86 Z2779 86),Z6622,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1418,(R Z5165 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2243 43),Z5753,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2995 u106 106),(R (R Z6945 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z756,Z4266,Z756,Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5272,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5858 u106 106) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3203,Z7246,Z3203,Z3203⟩⟩,⟨⟨Z1003,Z4553,Z1003,Z1003⟩,⟨(R u45 Z1905 45),(R Z5414 u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),(R Z6282 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R (R Z7410 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7425 u30 30),(R u1 Z18 1)⟩,⟨Z1008,(R Z4566 u106 106),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),Z6302,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3684,(R Z7658 u30 30),Z194⟩,⟨(R Z1302 u93 93),(R Z5071 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u8 Z2058 8),Z5595,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2790,Z6638,Z2790,Z2790⟩⟩,⟨⟨Z459,Z3875,Z7818,Z459⟩,⟨Z1428,(R Z5170 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2250 43),Z5758,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3002 43),(R (R Z6981 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z773,Z4295,Z773,Z773⟩,⟨Z1742,Z5277,Z1742,Z1742⟩,⟨Z2483,(R Z5863 u120 120),Z2483,Z2483⟩,⟨(R Z3208 u128 128),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R (R Z7467 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),Z4604,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1969,(R (R Z5531 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2654,(R Z6366 u30 30),Z2654,Z2654⟩⟩,⟨⟨Z244,Z3739,(R (R Z7687 u64 64) u128 128),Z244⟩,⟨Z1338,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1338,Z1338⟩,⟨(R Z2096 u120 120),Z5630,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2843,(R (R Z6706 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7847 u64 64) u128 128),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u86 Z1560 86),(R (R Z5189 u78 78) u120 120),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2312 45),(R (R Z5775 u106 106) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),(R (R Z7035 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4399 u23 23) u87 87) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1804 43),(R Z5307 u120 120),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2509 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7523 u92 92),(R u65 Z68 65)⟩,⟨(R u86 Z1132 86),(R (R Z4678 u106 106) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1991,(R (R Z5558 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z6506,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z344,Z3793,(R (R Z7739 u30 30) u92 92),Z344⟩,⟨Z1361,(R Z5124 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2212 43),Z5664,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z6823,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4180 u78 78),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1608,(R (R (R Z5229 u23 23) u87 87) u106 106),Z1608,Z1608⟩,⟨Z2329,Z5797,Z2329,Z2329⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z957 u23 23),Z4440,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1858,Z5353,Z1858,Z1858⟩,⟨(R u49 Z2527 49),Z6110,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,(R (R Z7354 u16 16) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R (R Z7622 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1201,(R Z4720 u120 120),Z1201,Z1201⟩,⟨Z2038,(R (R (R Z5575 u23 23) u87 87) u106 106),Z2038,Z2038⟩,⟨Z2737,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3830,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨Z1399,(R Z5152 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2232 107),Z5690,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2965,(R Z6892 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4232 u106 106),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1653,Z5250,Z1653,Z1653⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5839 u106 106) u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3158,(R Z7192 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4484,Z992,Z992⟩,⟨Z1882,(R Z5403 u106 106),Z1882,Z1882⟩,⟨Z2574,(R Z6198 u30 30),Z2574,Z2574⟩,⟨Z3454,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7435 u30 30),(R u65 Z22 65)⟩,⟨Z1016,(R Z4573 u120 120),Z1016,Z1016⟩,⟨Z1943,(R (R Z5518 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2634,Z6318,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R (R Z7672 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1307,(R Z5078 u78 78),Z1307,Z1307⟩,⟨(R u8 Z2062 8),Z5609,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2804,Z6658,Z2804,Z2804⟩⟩,⟨⟨(R Z480 u12 12),Z3879,(R (R Z7831 u64 64) u128 128),(R Z480 u12 12)⟩,⟨(R Z1437 u12 12),(R Z5177 u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u107 Z2276 107),(R Z5762 u106 106),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z809 76),Z4308,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1755,Z5285,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z5868,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3232 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R (R Z7482 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4616,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1975,(R (R (R Z5545 u23 23) u87 87) u106 106),Z1975,Z1975⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z262 8),Z3759,(R Z7697 u30 30),(R u8 Z262 8)⟩,⟨Z1342,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z5639 u106 106) u120 120),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2850,(R Z6715 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z556 107),(R Z4144 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1573 29),(R (R Z5194 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2316 109),(R Z5779 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R Z7060 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4404 u23 23) u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),(R (R Z5327 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z6058,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R (R Z7323 u16 16) u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R Z7532 u30 30),Z87⟩,⟨(R u86 Z1136 86),(R Z4686 u106 106),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1995,(R (R (R Z5562 u23 23) u87 87) u120 120),Z1995,Z1995⟩,⟨(R u49 Z2700 49),Z6522,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3810,(R Z7748 u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1366,(R Z5129 u78 78),Z1366,Z1366⟩,⟨(R u43 Z2217 43),Z5669,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z6840 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4188 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1621 u93 93),(R (R Z5233 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2333 45),(R Z5804 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3113 45),Z7149,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z970,Z4452,Z970,Z970⟩,⟨Z1863,(R Z5359 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z6132 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3380,(R (R Z7362 u16 16) u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z7635,Z139⟩,⟨(R u8 Z1221 8),(R Z5057 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2046,(R (R Z5579 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2759 u22 22),(R Z6594 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3854,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1409 u92 92),(R Z5156 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2236 107),(R Z5696 u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2979,(R Z6920 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),Z4244,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1672 u92 92),Z5255,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5849 u120 120),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z996,Z4494,Z996,Z996⟩,⟨Z1887,(R Z5407 u106 106),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6222,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R Z7392 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7448 u92 92),(R u65 Z26 65)⟩,⟨Z1022,Z4582,Z1022,Z1022⟩,⟨Z1953,(R (R Z5523 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2646,Z6334,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R (R Z7677 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1315,(R Z5083 u78 78),Z1315,Z1315⟩,⟨Z2066,(R Z5613 u120 120),Z2066,Z2066⟩,⟨Z2830,Z6674,Z2830,Z2830⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3883,Z7835,(R (R Z510 u78 78) u106 106)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5181 u78 78) u106 106),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2300 45),Z5766,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),(R (R Z7015 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4375 u23 23) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1780,Z5295,Z1780,Z1780⟩,⟨(R u49 Z2495 49),Z5962,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,(R (R Z7292 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7492 u30 30),(R u1 Z44 1)⟩,⟨(R u86 Z1123 86),(R Z4634 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1982,(R (R Z5549 u23 23) u87 87),Z1982,Z1982⟩,⟨(R Z2675 u120 120),(R Z6454 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3763,(R (R Z7711 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1352,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5645,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z593 76),(R Z4160 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1579,(R Z5204 u120 120),Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z5784 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),Z7076,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u86 Z921 86),(R (R Z4414 u23 23) u87 87),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1840,(R (R (R Z5334 u23 23) u87 87) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6085,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R Z7338 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R (R Z7560 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u86 Z1140 86),(R Z4696 u120 120),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2018,(R (R (R Z5566 u23 23) u87 87) u106 106),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z6538 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3817,(R Z7757 u92 92),(R u8 Z357 8)⟩,⟨Z1371,(R Z5133 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z5676 u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2949,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z657 109),Z4206,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z5239,Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R Z5813 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7165,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4464,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1869,Z5375,Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6158,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R Z7370 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3670,(R Z7646 u92 92),(R Z165 u12 12)⟩,⟨Z1254,(R Z5063 u78 78),Z1254,Z1254⟩,⟨Z2050,(R (R (R Z5583 u23 23) u87 87) u120 120),Z2050,Z2050⟩,⟨(R u86 Z2770 86),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7791 u30 30),(R u1 Z414 1)⟩,⟨Z1414,(R Z5162 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2240 107),Z5701,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2990,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z752,(R (R Z4258 u23 23) u87 87),Z752,Z752⟩,⟨(R (R Z1677 u92 92) u128 128),Z5269,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2456 u64 64),(R Z5855 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3193,(R (R Z7237 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1000,Z4506,Z1000,Z1000⟩,⟨(R u45 Z1892 45),Z5411,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6246 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,Z7399,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7457 u30 30),(R u65 Z30 65)⟩,⟨Z1031,Z4587,Z1031,Z1031⟩,⟨Z1962,(R (R Z5527 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2650,(R (R Z6348 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R (R Z7681 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1322,(R Z5087 u78 78),Z1322,Z1322⟩,⟨Z2076,Z5623,Z2076,Z2076⟩,⟨(R (R Z2837 u87 87) u120 120),Z6690,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3962,(R (R Z7841 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5185 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 Z2308 45),Z5771,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R (R Z7026 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4388 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5302 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),(R Z5994 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,(R Z7299 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,Z7507,(R u65 Z64 65)⟩,⟨(R u86 Z1127 86),Z4644,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1986,(R (R Z5554 u23 23) u87 87),Z1986,Z1986⟩,⟨(R Z2680 u120 120),Z6486,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u8 Z305 8),Z3771,(R (R Z7733 u30 30) u92 92),(R u8 Z305 8)⟩,⟨(R Z1356 u92 92),(R Z5119 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2176,(R Z5649 u120 120),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4172 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u29 Z1588 29),(R (R Z5225 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2325 109),Z5788,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u128 128),(R Z7109 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u86 Z926 86),(R (R Z4420 u23 23) u87 87),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1851,(R (R Z5338 u23 23) u87 87),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R (R Z7344 u16 16) u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨(R u86 Z1144 86),(R Z4712 u120 120),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2025,(R (R Z5571 u23 23) u87 87),Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R Z6554 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3825,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u8 Z365 8)⟩,⟨Z1383,(R Z5148 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2227 107),(R Z5683 u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2959,(R (R Z6882 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z693 u16 16),Z4220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5244,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z5824 u106 106) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),(R (R Z7179 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z988 u87 87),Z4474,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z5379,Z1875,Z1875⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,(R Z7377 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3677,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u76 Z181 76)⟩,⟨Z1278,(R (R Z5067 u78 78) u106 106),Z1278,Z1278⟩,⟨Z2054,Z5588,Z2054,Z2054⟩,⟨(R u86 Z2780 86),(R (R Z6626 u64 64) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R (R Z7811 u64 64) u128 128),(R u65 Z443 65)⟩,⟨Z1420,(R (R Z5166 u78 78) u106 106),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z5754,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u106 106),(R (R Z6958 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z758,Z4268,Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5273 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5859 u106 106) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3204,(R (R Z7247 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1004,Z4556,Z1004,Z1004⟩,⟨Z1913,(R (R Z5509 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2612 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3491,(R Z7414 u30 30),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37606 ok37606)
