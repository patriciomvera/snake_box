import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358987) (lf 1062957274937262148) (lf 57349)) (node (lf 819747502366670982) (lf 1117009263874179107) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 105564391079976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 116011631509572) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325701) (lf 3260741) (lf 104465013653546) (lf 92919001325701)) (node (lf 97318390243469) (lf 113259898847256) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 9150666019036560490540) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590572) (lf 93467615510536) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 130855843250256) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 100067101212700) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 1117009268035223636) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 114358605185036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595987) (lf 11543085091) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 8855193846986918133790) (lf 140200686117023) (lf 140200686117023)) (node (lf 2072797) (lf 9298276037806919712880) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 7674692292762348781588) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597587) (lf 3473689) (lf 8707628904894762926116) (lf 1597587)) (node (lf 97318121824421) (lf 1144052852273938467) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 9371810772940340330536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1071979319478042684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3473749) (lf 1062952877964492860) (lf 11476770955)) (node (lf 2886000655) (lf 8855301930079440338968) (lf 2886000655) (lf 2886000655)) (node (lf 7584096337) (lf 113262583201856) (lf 7584096337) (lf 7584096337)) (node (lf 15906676909) (lf 127552476479496) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 10200834072) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 105565330604060) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120901657) (lf 9150512907644345892928) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867109) (lf 1071944681774759950) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691389105) (lf 109961766567966) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 1071979316256817164) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599019) (lf 846766900637040676) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 103365099356196) (lf 13221568645)) (node (lf 128105521225897) (lf 6198817661073102192664) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906463941) (lf 109962706092076) (lf 15906463941) (lf 15906463941)) (node (lf 132506789388457) (lf 16376291444) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3195235) (lf 1099005864239333480) (lf 1171471)) (node (lf 132504104607917) (lf 9298113859841822457880) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 131955220676686) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 96767761809420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 12215148572) (lf 1253401) (lf 1253401)) (node (lf 16845889707) (lf 954873077803057180) (lf 16845889707) (lf 16845889707)) (node (lf 679963) (lf 9150539933640156676168) (lf 679963) (lf 679963)) (node (lf 1135043461982863572) (lf 101164599672846) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 123705863954585) (lf 105565331415104) (lf 123705863954585) (lf 123705863954585)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1062965520469164052) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 828755800662409258) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 103365233573926) (lf 11208351879)) (node (lf 33538124898317) (lf 9150341748868272947224) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970471896088716) (lf 1144014372453990444) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960523) (lf 747685508200841224) (lf 7449960523) (lf 7449960523))) (node (node (lf 1006739465) (lf 3482023) (lf 107764756545596) (lf 1006739465)) (node (lf 101717107957911) (lf 927828389891653660) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 138555109113976) (lf 729111) (lf 729111)) (node (lf 13577312605488510992464) (lf 6936741460621285212172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715094446217) (lf 100066498166814) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656064000028) (lf 1080987063388209180) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 2056395) (lf 9298276019115222040654) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 1071944682177413140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 139651064447102) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 950373881590972452) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443547838) (lf 1441952) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1062977066146562152) (lf 1138821)) (node (lf 1035927981061849222) (lf 1144030862041055267) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 123156577386536) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 134154580000884) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 3457353) (lf 8707908131370195288106) (lf 900803497552822404)) (node (lf 130304007577741) (lf 136349643374616) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 9372062976718496792620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 882802293115224072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 3506557) (lf 134155988795496) (lf 46731190542357)) (node (lf 11511308769138242289688) (lf 1080958476085461020) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023575) (lf 1135030263614505056) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302683) (lf 1491011) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 94568603549726) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 1004380791356112904) (lf 778271) (lf 778271)) (node (lf 1121531563521802424) (lf 8781505944386189901844) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 855780697230000164) (lf 1409359877)) (node (lf 101716705222823) (lf 774702701744455704) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443753096) (lf 8855364989270316662824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 950373883335802942) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3424599) (lf 936853187909517374) (lf 13624270987)) (node (lf 7449436175) (lf 7600959361861928157208) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573321) (lf 136352327729216) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574827) (lf 720654015100207116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080563219) (lf 107214598766616) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120665752) (lf 123157516910620) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 14564368537) (lf 9150539929242110165056) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250681444) (lf 8707601871202370748430) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88521357615247) (lf 16643981347) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557171361) (lf 131951999451166) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976446263456) (lf 116009215311886) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089211) (lf 11007164452) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 114360215797796) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 7084261376612771282968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027366541) (lf 131952938975276) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803241) (lf 76974940848136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 253967) (lf 3228009) (lf 15973351534) (lf 253967)) (node (lf 131953275011240) (lf 9371954879332323426328) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632900) (lf 123159530176596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017742) (lf 882793497290637324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 116559171977244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004373065187498) (lf 1135017065582231580) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 9150666034429723279432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 103363622961166) (lf 2023543) (lf 2023543))) (node (node (lf 123156108132504) (lf 116560447045667) (lf 123156108132504) (lf 123156108132504)) (node (lf 1613893) (lf 9298023791147809767454) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 14161412256) (lf 1925283) (lf 1925283)) (node (lf 1139548161054572732) (lf 1044928582776586282) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 846773498377895978) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 819749700382326808) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197556295) (lf 9150485875051465343020) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 846764700003172360) (lf 15906726059) (lf 15906726059))) (node (node (lf 149534520999944) (lf 3277173) (lf 129754989428796) (lf 149534520999944)) (node (lf 135802102669479) (lf 1116979577059786780) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 954868686333313088) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 882802293383659532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428072601) (lf 900827138461597726) (lf 119309428072601) (lf 119309428072601)) (node (lf 139101174472877) (lf 1117024657037197340) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 6936741465019331723284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 9371900839435329765406) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 14966620196) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 1044936279357980728) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 15839002732) (lf 1138823)) (node (lf 57727112241189) (lf 1080987068958376032) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 139649252048936) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1062965522885083192) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294652502148) (lf 3359055) (lf 134151828045866) (lf 900812294652502148)) (node (lf 130304812884109) (lf 1008906382290452504) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 13825917006) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 9002839845076273135624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107875993) (lf 13422362652) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385289) (lf 1144052856032051324) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 738678309348737038) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 13422362659) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441187619047702584) (lf 7822194193255813709854) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 14161084424) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 9003056024455457079316) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 1098975077108449316) (lf 2483134469)) (node (lf 128104447402121) (lf 900803493189877784) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 9298167911833444024360) (lf 1925323) (lf 1925323)) (node (lf 108807751488355205353373736) (lf 14161576004) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3375457) (lf 936856486444400708) (lf 1155085)) (node (lf 7449600015) (lf 9371846792941266337816) (lf 7449600015) (lf 7449600015)) (node (lf 16174948553) (lf 116561655005256) (lf 16174948553) (lf 16174948553)) (node (lf 69826438324303) (lf 8707502790911056789516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893319) (lf 1080971123154092056) (lf 10268893319) (lf 10268893319)) (node (lf 12685041835) (lf 900825483422728220) (lf 12685041835) (lf 12685041835)) (node (lf 16711885001) (lf 9150593972437638709312) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320661) (lf 828759097989333006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014166282383) (lf 16912449571) (lf 105014166282383) (lf 105014166282383)) (node (lf 869299194305118384) (lf 864791194616987678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 1044957718626762766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 846768000148668454) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 134151425392676) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 8855148807692109463576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906611397) (lf 864791195556511788) (lf 15906611397) (lf 15906611397)) (node (lf 9150666052579048063144) (lf 8781289765007005958152) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955787) (lf 3195245) (lf 103366441533496) (lf 113810124955787)) (node (lf 168228701880338) (lf 9372062965723380514840) (lf 168228701880338) (lf 168228701880338)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788341966) (lf 10738565132) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520954929301) (lf 136352529055772) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372394033306) (lf 1117005965339246620) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056413) (lf 9372081006510169096264) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 134149948997646) (lf 16712130803) (lf 16712130803))) (node (node (lf 303139) (lf 123158390030432) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 8855337962174994251806) (lf 14295834821) (lf 14295834821)) (node (lf 7315726437) (lf 129756533358700) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 11409817642) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2751668233) (lf 3440961) (lf 1098975077511102506) (lf 2751668233)) (node (lf 103915728511147) (lf 8264916047727113371672) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929432590) (lf 8855364991469339918380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1071944681372106760) (lf 16846250155) (lf 16846250155))) (node (node (lf 149538950184968) (lf 3424633) (lf 127556100358206) (lf 149538950184968)) (node (lf 9076653869361651925158) (lf 100066832744476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 954873084379824200) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 1098975075497836556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576596) (lf 1080971123556745246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523358271) (lf 1144050653250650140) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 9298276022413756923988) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164280) (lf 936845489449074708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412490009117514285188) (lf 1135014321366990912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 9150666011339979096094) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 1004417077522071594) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 936852087324147772) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 91270471270436) (lf 1204363)) (node (lf 31338833158153) (lf 1144037463741677664) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013001) (lf 7379562412976084877352) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 950367286131720252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3539279) (lf 855787295105073212) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 7379562404179991855128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7583965263) (lf 16644489336) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 104462731952136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116558434312338) (lf 3539327) (lf 116558434312338) (lf 116558434312338)) (node (lf 136902151184553) (lf 16107044892) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967257) (lf 9150485886046581620800) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 828750301896310798) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 14228676692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028280) (lf 9297933719155262193694) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 122607358803980) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833459) (lf 747687708834709540) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 101166076067876) (lf 4630814725)) (node (lf 101716168319113) (lf 1080947480969052184) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772246155) (lf 9372062974519473537064) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915945) (lf 1099008065611399276) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 1044949474571255888) (lf 9887652997285959254020)) (node (lf 1360147564766511118) (lf 9371873814539030609944) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 696403) (lf 138551887888456) (lf 696403) (lf 696403)) (node (lf 8523735119) (lf 81373255860236) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546503) (lf 92369915805724) (lf 10671546503) (lf 10671546503)) (node (lf 12819259563) (lf 1116998268757737500) (lf 12819259563) (lf 12819259563)) (node (lf 1007709) (lf 9372081002112122585152) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 1044931880103510030) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191210140627843104910) (lf 17046683683) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869298094524989600) (lf 1008906382693105694) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876163) (lf 116010289102868) (lf 1876163) (lf 1876163)) (node (lf 14020088513050138345532) (lf 1098969579281874982) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 1044931881714122790) (lf 10134560903)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791108) (lf 1008906383632629804) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052578913616040) (lf 6936642379230459625480) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113259295359110) (lf 3285391) (lf 129754720993336) (lf 113259295359110)) (node (lf 16308920467) (lf 10603446300) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 139653010145376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 8707601870102859120652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715631349911) (lf 10603487262) (lf 101715631349911) (lf 101715631349911)) (node (lf 68723839311901) (lf 1080980466318344220) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826971) (lf 9371900865823608832078) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 828750302298963988) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 138550680248444) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 7822347315643144585246) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 1826976) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 114361021759568) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 7231970447087142141994) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 9371720692151699734552) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 9150539918246993887276) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 90169080578056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403094675) (lf 3539321) (lf 130855037943876) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1116985074618007580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1008919578443251790) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 8781496932788888633356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 11274616867) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 7379454321087469649950) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 9298240000213807661152) (lf 1843421) (lf 1843421)) (node (lf 13872496542763149099064) (lf 7010591491709087449108) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10847144904496058220550) (lf 1135017070347386952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 9372062969021915398174) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 122607895969848) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 12617777212) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 13154648132) (lf 90119)) (node (lf 1035927981128999074) (lf 1117009263874179139) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 109962437656616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 122609506582608) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3293509) (lf 107763548586026) (lf 110511187370117)) (node (lf 130304007577765) (lf 116558433779736) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 9298239971626505338924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358828) (lf 828759097586679816) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1220629) (lf 3416479) (lf 134154378182736) (lf 1220629)) (node (lf 66524279021593) (lf 900814488306286620) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 1135023666544738388) (lf 2023647) (lf 2023647)) (node (lf 1085498367919390896) (lf 127552744914956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080595979) (lf 11544059948) (lf 2080595979) (lf 2080595979)) (node (lf 12819292319) (lf 9150341752166807830558) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 9372063014101892137072) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 8707709960891962720276) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 93469494558756) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1144052856904466556) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 7822320299542938452008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1098994320172548156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3490133) (lf 1071960077219250236) (lf 13624254603)) (node (lf 7449436199) (lf 9150449835259330035736) (lf 7449436199) (lf 7449436199)) (node (lf 14027448521) (lf 116561118134336) (lf 14027448521) (lf 14027448521)) (node (lf 16980484269) (lf 129751499767816) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910035) (lf 10939990040) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780440) (lf 109963377180700) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272277) (lf 9298086860234290741312) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867093) (lf 10738581518) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399822) (lf 16107044899) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389089) (lf 113260301500446) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 1098994316951322636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2072827) (lf 936838893184614436) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 104464611000356) (lf 10000375941)) (node (lf 128104984289417) (lf 6346391613663047041048) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906463885) (lf 113261241024556) (lf 15906463885) (lf 15906463885)) (node (lf 136904835899561) (lf 16376389748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080497675) (lf 3309923) (lf 15570698344) (lf 2080497675)) (node (lf 132504104607913) (lf 9371900836136794882072) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 136353267253326) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 828750301762093068) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 31337759301641) (lf 13087719452) (lf 31337759301641) (lf 31337759301641)) (node (lf 12013887643) (lf 1008916274136809500) (lf 12013887643) (lf 12013887643)) (node (lf 1007691) (lf 9298113886230101524552) (lf 1007691) (lf 1007691)) (node (lf 1117027414004498644) (lf 7674692289463813898254) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 123708011454623) (lf 107215270101056) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1098994317488193556) (lf 1892515) (lf 1892515)) (node (lf 139104127525053) (lf 846770199171924010) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 104464745218086) (lf 13355835527)) (node (lf 59927477723179) (lf 9297915701458217795608) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298741900) (lf 7600959372857044434988) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040960235) (lf 765699906710355976) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940877) (lf 3506545) (lf 8707800054874742849596) (lf 5435940877)) (node (lf 135802102669491) (lf 954849988058529820) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 139654620758136) (lf 680007) (lf 680007)) (node (lf 1657386792662171728) (lf 8707628891700623392780) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119307280490633) (lf 107214598815774) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 1117015860944044060) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 9372062995410194464846) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 10738630676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274378863047984037892) (lf 900825489529700416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 8855392005370522796062) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1004417077119418404) (lf 6778560549) (lf 6778560549)) (node (lf 1148555359906676926) (lf 1044932980823097394) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 1099005863165591656) (lf 1204357)) (node (lf 1384489) (lf 1144030864524427348) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 131952670539816) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1728688) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3490121) (lf 127554758180906) (lf 900812293645844612)) (node (lf 103915460010125) (lf 138548666662936) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 9372080991117006307372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 1044931879700856840) (lf 16980484331) (lf 16980484331))) (node (node (lf 46731190509573) (lf 3539325) (lf 130857722298476) (lf 46731190509573)) (node (lf 106115288719529) (lf 1144008871808172060) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 1144037462869262432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 111830139851395719213236274) (lf 720657313769357326) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269907) (lf 1597622) (lf 1269907) (lf 1269907)) (node (lf 1144019871287656606) (lf 819749700784979998) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843423) (lf 116010289004552) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 9002893894868871446548) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 936845490522816548) (lf 2483101701)) (node (lf 97318121824393) (lf 10200776728) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 9371873823335123632168) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 14161526846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3359067) (lf 1062953977476120638) (lf 11476885643)) (node (lf 4228177935) (lf 7822320290746845429784) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595529) (lf 138551351017536) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 6051171644292049518604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080563207) (lf 878307490654584856) (lf 2080563207) (lf 2080563207)) (node (lf 12819341491) (lf 136351656640540) (lf 12819341491) (lf 12819341491)) (node (lf 15101272265) (lf 9298113881832055013440) (lf 15101272265) (lf 15101272265)) (node (lf 13724918087124272316500) (lf 90169483231246) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014166282395) (lf 16644333688) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557105825) (lf 136350046027806) (lf 106115557105825) (lf 106115557105825)) (node (lf 843877) (lf 122606285078542) (lf 843877) (lf 843877)) (node (lf 2056435) (lf 765703206855852070) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 127554355527716) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 7379409281792660979736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906611409) (lf 136350985551916) (lf 15906611409) (lf 15906611409)) (node (lf 132506789159081) (lf 720654014831771656) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5301854223) (lf 3309929) (lf 16376004724) (lf 5301854223)) (node (lf 131954281685164) (lf 9298239960631389061144) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 131955623329876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 1044923083876270092) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330573028832560988180) (lf 116561319460892) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004373065187482) (lf 1144024264971190300) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827037) (lf 9372026963314640552008) (lf 1827037) (lf 1827037)) (node (lf 8523817079) (lf 114358739402766) (lf 8523817079) (lf 8523817079))) (node (node (lf 1008911880453079192) (lf 116560447045699) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940559313576148996) (lf 7600959365160463040542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 14966718624) (lf 1990851) (lf 1990851)) (node (lf 1139548160517701820) (lf 1062942981286101034) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1122313) (lf 3350935) (lf 882802295396925482) (lf 1122313)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 9298059827641410191404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 936836692550746120) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023080049508360) (lf 3252619) (lf 130854501072956) (lf 1225023080049508360)) (node (lf 105015642841255) (lf 1134993975837704220) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 1008911881861857344) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 936845488912203788) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007049) (lf 927831144039825438) (lf 119309428007049) (lf 119309428007049)) (node (lf 138551351550124) (lf 1135039055815114780) (lf 138551351550124) (lf 138551351550124)) (node (lf 6510321749) (lf 9150666041026793046100) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 93468420816916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905692598437) (lf 1080971125838446656) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 9150593953745941037086) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 122607359016998) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 1062950677867495480) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 15973220462) (lf 1204359)) (node (lf 31338833174537) (lf 1117015865977405536) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 900819992307105832) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 14161477688) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3440975) (lf 936849889374634040) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1116992773347541016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 14228570196) (lf 5436465225) (lf 5436465225)) (node (lf 16175177957) (lf 101164197019656) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297257) (lf 13825064988) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901717) (lf 7822320312737077985344) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 747685508603494414) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 13423108168) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 8264916051025648255006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 950340894631034892) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 129752305074196) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 11812503588) (lf 4630618117)) (node (lf 101716705222821) (lf 927825091356753944) (lf 101716705222821) (lf 101716705222821)) (node (lf 1663115) (lf 9371954888128416448552) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 1062977069569114216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263563) (lf 3408225) (lf 1044942877501489220) (lf 1946263563)) (node (lf 1360121175145234446) (lf 8855364980474223640600) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 16175079633) (lf 123158724870216) (lf 16175079633) (lf 16175079633)) (node (lf 8523735147) (lf 78074720927756) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 12282175639) (lf 12282175639)) (node (lf 12685041819) (lf 927847081589604380) (lf 12685041819) (lf 12685041819)) (node (lf 14564270233) (lf 9298167925027583557696) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 846773496498847758) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 105014032031887) (lf 16912769148) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118368) (lf 900819991636017182) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 14966439950) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 1044926383753330726) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 93469628776486) (lf 2617319431)) (node (lf 11611234443) (lf 9150296712871999160344) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 900819992575541292) (lf 14832672909) (lf 14832672909)) (node (lf 8855486620552901755048) (lf 78074452492296) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955783) (lf 3244397) (lf 104465953177656) (lf 113810124955783)) (node (lf 1378164161560985618) (lf 9372080980121890029592) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 131956428636256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144045712696983758) (lf 6272631652368769122316) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 84122774184073) (lf 138551552344092) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1135020364117164060) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 8855392031758801862734) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 738678309751390228) (lf 17114800375) (lf 17114800375))) (node (node (lf 319523) (lf 131953610481776) (lf 319523) (lf 319523)) (node (lf 13490495621) (lf 9150485867354883948574) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 134154579869812) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 101166882226232) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4899151881) (lf 3473729) (lf 11812552746) (lf 4899151881)) (node (lf 97318390292621) (lf 8855211858086892765208) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 9150512896649229615148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 1098966279136378888) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3449251) (lf 130854635290686) (lf 1204243)) (node (lf 9076653869361651925142) (lf 864783491727163420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 1117002670965456968) (lf 1827033) (lf 1827033)) (node (lf 132507191877809) (lf 11812306956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822186296669536392) (lf 1134996726899245086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 1144052852273938460) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 9372062998708729348180) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466033208) (lf 1044931880506163220) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026913085091496068) (lf 1144021520621748288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 9298239963929923944478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 14161362986) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 1044938478381236284) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 792727003911766052) (lf 1335435)) (node (lf 57728185999397) (lf 1117024662070427760) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 8265006128515753967656) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 950373883201585212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80396297311661228071944203) (lf 3375445) (lf 882808892869345340) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 7600923333064909127704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 16912924796) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177901) (lf 107761266884616) (lf 16175177901) (lf 16175177901))) (node (node (lf 954846693886673028) (lf 13087719459) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184537) (lf 16643981340) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510288921) (lf 9298059838636526469184) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867123) (lf 846764700405825550) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10478164998020038557708) (lf 15033172003) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 175926223011896) (lf 9371720695450234617886) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 950363984375562252) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523833451) (lf 765702107344224292) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 7231970443788607258660) (lf 9463472261)) (node (lf 128105521160357) (lf 1116976278524887064) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027415749) (lf 9372080988917983051816) (lf 14027415749) (lf 14027415749)) (node (lf 128108608430249) (lf 15839420524) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988683) (lf 3514795) (lf 1071971072335528016) (lf 11610988683)) (node (lf 1360147564766478350) (lf 8265096191712208519192) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 942163) (lf 139651399532616) (lf 942163) (lf 942163)) (node (lf 140203907735787) (lf 738678309214519308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282224791) (lf 107213658325020) (lf 12282224791) (lf 12282224791)) (node (lf 12819259547) (lf 1135012667535654940) (lf 12819259547) (lf 12819259547)) (node (lf 761883) (lf 9150512912042392404040) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 1071953477867782158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 1116992773750194206) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 950362885400789012) (lf 1876131) (lf 1876131)) (node (lf 14020088509751603462204) (lf 11141382182) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 1098975077242667046) (lf 11208302727)) (node (lf 33538124898341) (lf 819747501359038488) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280788394124) (lf 1080963977670688812) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 113260302033034) (lf 3375473) (lf 130854232637496) (lf 113260302033034)) (node (lf 1089971177395601554) (lf 100066161573916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 136355548954736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913489) (lf 90169349013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462601) (lf 10940039198) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570745373) (lf 1117009263874179100) (lf 68723570745373) (lf 68723570745373)) (node (lf 1728715) (lf 9150666037728258162766) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 846764700808478740) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 138550679928899) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 9150512888952648220702) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 116010289233956) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 127555161292904) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 92919001325703) (lf 3178821) (lf 7674692304856976687146) (lf 92919001325703)) (node (lf 130303739125925) (lf 12215058456) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 9371900847131911159852) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 792724803009429512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 3187075) (lf 134153572876356) (lf 12013707411)) (node (lf 1515577) (lf 1134999473395925020) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 1117005969500340302) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 103363488743436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080612379) (lf 11274838056) (lf 2080612379) (lf 2080612379)) (node (lf 17114341567) (lf 7600815249972386922526) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9298276029010826690656) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 9002839851673342902292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 116011094638652) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1044939577892864062) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1044949473497514064) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1117009268907638868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 113260972589096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 127558315540584) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 3342661) (lf 8707800044979138199594) (lf 110512261243017)) (node (lf 103915728511117) (lf 123155503644696) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 9372026947921477763116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 846773496096194568) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509587) (lf 3441021) (lf 129757942218856) (lf 46731190509587)) (node (lf 1405158271937216536) (lf 927836086473162780) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2023623) (lf 1144030865799495764) (lf 2023623) (lf 2023623)) (node (lf 1085498367650955440) (lf 129751768203276) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579283) (lf 1490979) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 9297915704756752678942) (lf 17114325175) (lf 17114325175)) (node (lf 778319) (lf 9372081028500401651824) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 9002857866071852417044) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1089541) (lf 3522841) (lf 828759099465728036) (lf 1089541)) (node (lf 92919941079177) (lf 711652306021744664) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 9298059825442386935848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 14161510460) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403045515) (lf 3539285) (lf 1098981674983522364) (lf 10403045515)) (node (lf 4228210703) (lf 9298023787849274884120) (lf 4228210703) (lf 4228210703)) (node (lf 15101206735) (lf 123158187999296) (lf 15101206735) (lf 15101206735)) (node (lf 9298240007368016167084) (lf 130851011411976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579607) (lf 10201096216) (lf 2080579607) (lf 2080579607)) (node (lf 1116994424628641944) (lf 113261912113180) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14564368585) (lf 8265096213702441074752) (lf 14564368585) (lf 14564368585)) (node (lf 66528306045013) (lf 792723703900438542) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777367054) (lf 16107462768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691323553) (lf 116558836432926) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 14161117196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816755) (lf 1044925284241702948) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 86871619387416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832771269) (lf 116559775957036) (lf 14832771269) (lf 14832771269)) (node (lf 128108474212521) (lf 720652915320127496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122891) (lf 3342691) (lf 1099008063262589036) (lf 122891)) (node (lf 105564995944616) (lf 9150593950447406153752) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 138552290541646) (lf 1744981) (lf 1744981)) (node (lf 140203773485263) (lf 846764700271607820) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759285257) (lf 107215269134364) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845791403) (lf 1080973869248479260) (lf 16845791403) (lf 16845791403)) (node (lf 614427) (lf 9371900862525073948744) (lf 614427) (lf 614427)) (node (lf 1135041812513980628) (lf 8707709957593427836942) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 123708011454617) (lf 109964250497096) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 14161182740) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 882798996190953514) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 127554489745446) (lf 11208417415)) (node (lf 59926403964941) (lf 9371702677753190219800) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8265042159511796252716) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 96767761776648) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435940873) (lf 3391859) (lf 114361826410556) (lf 5435940873)) (node (lf 105015777091751) (lf 1008893184392282140) (lf 105015777091751) (lf 105015777091751)) (node (lf 679959) (lf 139654889193596) (lf 679959) (lf 679959)) (node (lf 1657386792662138960) (lf 93467883945996) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715631349897) (lf 878307491057238046) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123837) (lf 1135030259721961500) (lf 16980123837) (lf 16980123837)) (node (lf 2056347) (lf 9372081009808703979598) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 6936714443421567451156) (lf 2039929) (lf 2039929))) (node (node (lf 10773348921001831055364) (lf 900827140743299136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 9150539910550412492830) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 1071979317867429924) (lf 15906709733) (lf 15906709733)) (node (lf 1148553160883421374) (lf 846777895753318456) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 15570567272) (lf 1335429)) (node (lf 31338833174565) (lf 1144030862041055299) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 136350717116456) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1826992) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 3539273) (lf 9003074050948594499626) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 139648178307096) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 12886392896) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1071953477465128968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 134156257230956) (lf 10182981046450943836164)) (node (lf 106115288719513) (lf 1490972) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 1135043457754038392) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 792714907807285262) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7379472335485979164702) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 950362884595482632) (lf 1827023) (lf 1827023)) (node (lf 1121531562716496056) (lf 8560226080294565445652) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 1044931881579905060) (lf 4630585349)) (node (lf 128104984289447) (lf 100065758904344) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328513094792527882) (lf 9298113868637915480104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751456828358694338600) (lf 14966833214) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624500363) (lf 3391835) (lf 1071961176730878014) (lf 13624500363)) (node (lf 7449600039) (lf 8855337958876459368472) (lf 7449600039) (lf 7449600039)) (node (lf 132506252353743) (lf 139650862661696) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523751535) (lf 792711609138135052) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 12819341483) (lf 138550679928860) (lf 12819341483) (lf 12819341483)) (node (lf 16711950553) (lf 9371900858127027437632) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250566740) (lf 91268994875406) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88521357582479) (lf 16643981379) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288670369) (lf 138549069316126) (lf 106115288670369) (lf 106115288670369)) (node (lf 876647) (lf 1004392886386851854) (lf 876647) (lf 876647)) (node (lf 2056427) (lf 96768164626470) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 129753378816036) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832771213) (lf 138550008840236) (lf 14832771213) (lf 14832771213)) (node (lf 136904835670185) (lf 792711608869699592) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 647183) (lf 3342697) (lf 7674692312553558081592) (lf 647183)) (node (lf 131954281685160) (lf 9372026936926361485336) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 136353669906516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796814) (lf 1062937482385784844) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573028832560988168) (lf 123158389325852) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004373065121946) (lf 954876376337989660) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810643) (lf 9298276015816687157320) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 127552879132686) (lf 8523800691) (lf 8523800691))) (node (node (lf 123158188531870) (lf 116561320263764) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926681115941660810297348) (lf 7822320294045380313118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 116011094507580) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 1071950180540858410) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1677795335) (lf 3375425) (lf 936845490925469738) (lf 1677795335)) (node (lf 59927477723149) (lf 7600833261072361553944) (lf 59927477723149) (lf 59927477723149)) (node (lf 100948774286038799349235726) (lf 9371846803936382615596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1044923083607834632) (lf 16040943819) (lf 16040943819))) (node (node (lf 149538950201356) (lf 3375481) (lf 134153036005436) (lf 149538950201356)) (node (lf 135801968418983) (lf 1144001175226662940) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 1116998272918945856) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 1044931879969292300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6789122479188201341064) (lf 954870333990141982) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 1144046255204073500) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9298239993616737894484) (lf 8389402717) (lf 8389402717)) (node (lf 66528305946681) (lf 846773496901500948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 774711505958748292) (lf 1116999922857476160) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 9298167906335885885470) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 122607359049770) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 12349341752) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 16375873652) (lf 1335431)) (node (lf 57728185999399) (lf 1135030264486920288) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 1008906383364194344) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 14966784056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3457359) (lf 1044936280431722552) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1135007171857055768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 15033876576) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 9002857859474782650376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83572884127876) (lf 3473791) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 14227767324) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385241) (lf 8265042170506912530496) (lf 5973385241) (lf 5973385241)) (node (lf 16846315699) (lf 765699907113009166) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047702584) (lf 8855211861385427648542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 116009215295500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 130851816718356) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 6936804524210208047140) (lf 2483200005)) (node (lf 97318121808009) (lf 954846689523630104) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 9298239969427482083368) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 15570985064) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946263557) (lf 3440993) (lf 1062957276011003972) (lf 1946263557)) (node (lf 1360147564766511142) (lf 9150512885654113337368) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 132506252353737) (lf 131954818023496) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 720657313635139596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 16845873331) (lf 954868679756480540) (lf 16845873331) (lf 16845873331)) (node (lf 16711884953) (lf 9150666030031676768320) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028069) (lf 882802293517877262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191075032088930599054) (lf 16912449603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194305052832) (lf 927841589400289310) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925349) (lf 116009215361044) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347516) (lf 1062940782262845478) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 828759099599945766) (lf 2617368583)) (node (lf 15772000427) (lf 9297870665461944008728) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 927841590339813420) (lf 15906414733) (lf 15906414733)) (node (lf 9150634525732254580904) (lf 720657313366704136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 86871016292486) (lf 3309933) (lf 8707800052675719594040) (lf 86871016292486)) (node (lf 12282388627) (lf 756691601501437980) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 136354475212896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 792723703766220812) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 139648916504604) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738221912093) (lf 1144027563506122780) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827019) (lf 9150539936938691559502) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 765699907515662356) (lf 16712130791) (lf 16712130791))) (node (node (lf 352291) (lf 131954483052656) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 9298059819944828796958) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1310803) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 103365905481788) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4899282953) (lf 3506497) (lf 6936804527508742930474) (lf 4899282953)) (node (lf 130304007577771) (lf 9150359763266782461976) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967755) (lf 9371873825534146887724) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 10738532360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3473785) (lf 8707800059272789360708) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 900812289282998300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 1144024268729729096) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 101164465455116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 1135014319085289502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 92369580261406) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 9372081013107238862932) (lf 8389369885) (lf 8389369885)) (node (lf 113643491687329514818043960) (lf 1062946279015677972) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026915284114751620) (lf 954873085252239432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 14966669354) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1062952876890751036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 6936741473815424745508) (lf 1597579)) (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 8855301938875533361192) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 1004417078730031164) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3391829) (lf 936852088397889596) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 7822284261949826400280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 17047142526) (lf 6510223433) (lf 6510223433)) (node (lf 16980484325) (lf 8707800026287440527368) (lf 16980484325) (lf 16980484325))) (node (node (lf 116558232961156) (lf 139651063988259) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614182553) (lf 16912449564) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901705) (lf 8265069192104676802624) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 1044923084010487822) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 12215107614) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 1004407179904008204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114833147) (lf 96768030408740) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 7674692301558441803812) (lf 10000343173)) (node (lf 128104447385737) (lf 1134990677302804504) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513099) (lf 12215222316) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803301) (lf 15839518828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988677) (lf 3539297) (lf 1098992670099800144) (lf 11610988677)) (node (lf 106114751766697) (lf 8855392002071987912728) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 116562057658446) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 747685508469276684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159239) (lf 1335324) (lf 12282159239) (lf 12282159239)) (node (lf 16845889715) (lf 1144019866924613660) (lf 16845889715) (lf 16845889715)) (node (lf 680011) (lf 9371873840927309676616) (lf 680011) (lf 680011)) (node (lf 9298276040563618513108) (lf 1098975075632054286) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1135007172259708958) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 950363984912433172) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 96768433061930) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 11812519974) (lf 13355786375)) (node (lf 24741897609229) (lf 7084306412609045069848) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963874826322060) (lf 1116992774689718316) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8255283307) (lf 81372987424776) (lf 8255283307) (lf 8255283307))) (node (node (lf 113260302033030) (lf 3441009) (lf 104466221613116) (lf 113260302033030)) (node (lf 105015777091763) (lf 864777994168942620) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 138554572243056) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 91268860657676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954912905) (lf 10603749406) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423172670715166748) (lf 1135023662652096540) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 2056403) (lf 9298239990318203011150) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 1044923084413141012) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 138551552819324) (lf 1400995) (lf 1400995)) (node (lf 15369543813) (lf 9298086841542593069086) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 122607359000612) (lf 7315693605) (lf 7315693605)) (node (lf 140204578824383) (lf 129754184548460) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 8707709972986590625834) (lf 110511187370119)) (node (lf 130303739125901) (lf 105563317338136) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 8855446056262632734764) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 91268592222216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3219847) (lf 127557308317776) (lf 12013723795)) (node (lf 35737953443865) (lf 1144006672784883740) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 1144027567264612430) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587536) (lf 8781505939988143390732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1946378259) (lf 900827139132686376) (lf 1946378259) (lf 1946378259)) (node (lf 106115691372703) (lf 7822176178857304195102) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 9372063005305799114848) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 101165002326036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875314855) (lf 1008922877850550356) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 94569274638376) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 122608164405308) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 1098982773421408318) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1106053) (lf 3293453) (lf 13959954512) (lf 1106053)) (node (lf 8486322021408760414342) (lf 1135023667417153620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 116559507521576) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 129756533489772) (lf 15638257863) (lf 15638257863))) (node (node (lf 756688309476966532) (lf 3424585) (lf 114360618450986) (lf 756688309476966532)) (node (lf 130304812916909) (lf 131951596797976) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 9298276000423524368428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 855780695350951944) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944596496389) (lf 3473789) (lf 130857453863016) (lf 15944596496389)) (node (lf 1405189058732695592) (lf 954857684640038940) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1630359) (lf 1117015865104990304) (lf 1630359) (lf 1630359)) (node (lf 1085497268139327664) (lf 130851279847436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671579275) (lf 1491107) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 9371702681051725103134) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 9372081032898448162936) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 103364025614356) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 3375389) (lf 846773497975242788) (lf 872488965)) (node (lf 128104447402149) (lf 756688302966538264) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 9371846801737359360040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 14966816828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3359063) (lf 12617908284) (lf 11476787339)) (node (lf 7449600043) (lf 9371810764144247308312) (lf 7449600043) (lf 7449600043)) (node (lf 16174948559) (lf 131954281152576) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 13087473688) (lf 1677910023) (lf 1677910023)) (node (lf 9150449853405433495704) (lf 116560447045660) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 16711885013) (lf 8855392024062220468288) (lf 16711885013) (lf 16711885013)) (node (lf 68727329300565) (lf 6936714440123032567822) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557171377) (lf 123155906297886) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714698912) (lf 14966423564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114816747) (lf 1062939682751217700) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 819742003800817688) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906513093) (lf 123156845821996) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803273) (lf 792710509358055432) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 122887) (lf 3211625) (lf 15839133804) (lf 122887)) (node (lf 1080969475564863656) (lf 9298167903037351002136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 139651802185806) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 855771899526365196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330428896601853558792) (lf 109964249595932) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855787295240175770) (lf 1117002666804314140) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007643) (lf 9298167929425630068808) (lf 1007643) (lf 1007643)) (node (lf 1135043461982748884) (lf 9002857862773317533710) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 105563922088088) (lf 113261912809550) (lf 105563922088088) (lf 105563922088088)) (node (lf 1663171) (lf 9150449838557864919070) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 116009483894820) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703804) (lf 936842191719497770) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 129753513033766) (lf 13356032135)) (node (lf 33538124849165) (lf 94568200896536) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806735) (lf 8855337969871575646252) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 828750301493657608) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435924489) (lf 3178869) (lf 127555966140476) (lf 5435924489)) (node (lf 101717107859607) (lf 1080950779503951900) (lf 101717107859607) (lf 101717107859607)) (node (lf 778263) (lf 927847088569040960) (lf 778263) (lf 778263)) (node (lf 1657386792527921232) (lf 846773496364630028) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307817394313) (lf 900809546275553310) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980091053) (lf 1144037459110920220) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 9150593983432754987092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 792727002838024212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348923200854310916) (lf 954870336271843392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181639) (lf 9298113863140357341214) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 14161313828) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 855785095008075832) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 1099008062188847212) (lf 1597573)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 138549740404776) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 950362887816708152) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294652502150) (lf 3293515) (lf 129753781469226) (lf 900812294652502150)) (node (lf 130303739076749) (lf 954863186761908248) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 13423263816) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 11812274184) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981046451145187332) (lf 3383707) (lf 134156391448686) (lf 10182981046451145187332)) (node (lf 136902151184567) (lf 12885426204) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 1144050657008795768) (lf 6510288981) (lf 6510288981)) (node (lf 16846332147) (lf 8781316789903305113614) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738356260921) (lf 7600833264370896437278) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 1062965519663857672) (lf 2089183) (lf 2089183)) (node (lf 1121530463204868280) (lf 8707800032884510294036) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1062946280089419812) (lf 1409392645)) (node (lf 128105521160359) (lf 864774695634042904) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695947) (lf 8855446054063609479208) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205487591464) (lf 1062965523690389572) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 12752126014) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 9150485864056349065240) (lf 7449403407) (lf 7449403407)) (node (lf 15101206729) (lf 113263120072776) (lf 15101206729) (lf 15101206729)) (node (lf 7584211023) (lf 6936615359831718608908) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 12819341467) (lf 139650191573020) (lf 12819341467) (lf 12819341467)) (node (lf 15101272217) (lf 8855446067257749012544) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028083) (lf 792727002435371022) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282391) (lf 16644595832) (lf 105014166282391) (lf 105014166282391)) (node (lf 7121298999747529801888) (lf 139648580960286) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942183) (lf 1004403881503293454) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 828753601639153702) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 130852890460196) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 139649520484396) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579048063176) (lf 7674485120582419595272) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301854223) (lf 3178861) (lf 8707709980683172020280) (lf 5301854223)) (node (lf 1080969475564863656) (lf 9298275989428408090648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134705007206549) (lf 138552693194836) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788374734) (lf 1071944681640542220) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028832560971784) (lf 131954482479132) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126003272882405530) (lf 1080977167783411740) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810635) (lf 9372062992111659581512) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 130851414065166) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531864) (lf 123157517459552) (lf 123158188531864) (lf 123158188531864)) (node (lf 11953940565910645915652) (lf 8265042151815214858270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 116011631378500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 1098971778305130538) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1677795333) (lf 3408193) (lf 1062946280492073002) (lf 1677795333)) (node (lf 97318390292645) (lf 7822194189957278826520) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 8265069181109560524844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1062937482117349384) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950201352) (lf 3408249) (lf 114361960628286) (lf 149538950201352)) (node (lf 7010591510958326464662) (lf 11274616860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 1135012671428460608) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 1062946278478807052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969714099905612644488) (lf 1008895937332641822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592287) (lf 1135043453861691420) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9372026969911710318676) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164312) (lf 855780696156258324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026915284316102818) (lf 1135012670153392192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 9371954882630858309662) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 950373881993625642) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 882808891795603516) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 792724804888477732) (lf 1597575)) (node (lf 57727112241161) (lf 1144037461594194016) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 1144014372185554984) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1004407183125233724) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3490127) (lf 12349472824) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 1144014371111813144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 16107618416) (lf 6510223439) (lf 6510223439)) (node (lf 16980517101) (lf 103363220307976) (lf 16980517101) (lf 16980517101))) (node (node (lf 954846693886673028) (lf 3506559) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288604825) (lf 15033171996) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 8855337980866691924032) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 96767761825806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 14227767331) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028284) (lf 9150359766565317345310) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 116010289037324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 134150351650836) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 128104984289445) (lf 1008889885857382424) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 9372026945722454507560) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 15571083368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3020136461) (lf 3473761) (lf 13154779204) (lf 3020136461)) (node (lf 1360147563424301070) (lf 9298086838244058185752) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1080987069898670280) (lf 136352864600136) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523735143) (lf 792714907673067532) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159251) (lf 107212987154460) (lf 12282159251) (lf 12282159251)) (node (lf 16845873323) (lf 1080969471201902620) (lf 16845873323) (lf 16845873323)) (node (lf 761931) (lf 9298276011418640646208) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 936845489046421518) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 954863187164561438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990885) (lf 122606285127700) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675216444) (lf 1071947981517602854) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 936845490657034278) (lf 9597689991)) (node (lf 1053936882281627786) (lf 9371657641756916432920) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906611341) (lf 954863188104085548) (lf 15906611341) (lf 15906611341)) (node (lf 9150666052579047833768) (lf 792714907404632072) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927828394254614662) (lf 3342701) (lf 127555697705016) (lf 927828394254614662)) (node (lf 16308953267) (lf 774706000279355420) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 138553498501216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 6936714439023520940044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929289) (lf 139651063988252) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311917) (lf 1008922871206674460) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 9298113889528636407886) (lf 2056415) (lf 2056415)) (node (lf 16712130743) (lf 96767761874964) (lf 16712130743) (lf 16712130743))) (node (node (lf 417827) (lf 138550679928867) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 9371846796239801221150) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1728672) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 107763951992900) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 8707691958588081111082) (lf 40134926082057)) (node (lf 103915460059301) (lf 9297933715856727310360) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 8265096202707324796972) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 792723703497785352) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3506553) (lf 129755526299716) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1080956277062172700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 954876382914707534) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 8707709956493916209164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161560200) (lf 1144021518340046878) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575607) (lf 819747501761691678) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 9150666047623862812768) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543862660726840) (lf 11812372500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9298275992726942973982) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 116010826203192) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1098981673909780540) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 7674611236765148987428) (lf 1335443)) (node (lf 57728185999369) (lf 1144046259834699888) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 9150449844055423057960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 1044951124644003900) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3424597) (lf 1044938479454978108) (lf 10403029131)) (node (lf 4228210727) (lf 8265006119719660945432) (lf 4228210727) (lf 4228210727)) (node (lf 7583965257) (lf 109964048269376) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 114358336749576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116558434312324) (lf 878294296514854936) (lf 116558434312324) (lf 116558434312324)) (node (lf 864792845495894168) (lf 17046683676) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 8855365002464456196160) (lf 5973286937) (lf 5973286937)) (node (lf 68727329415253) (lf 1062937482520002574) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960965571011592206) (lf 15033172035) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 105563719991326) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 950367282910494732) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599027) (lf 828752502127525924) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 8707709969688055742500) (lf 11074084997)) (node (lf 101716705222793) (lf 1143997876691763224) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027415693) (lf 105564659515436) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388489) (lf 15973736558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 94567463469188) (lf 3162467) (lf 13960085584) (lf 94567463469188)) (node (lf 132503030833321) (lf 9150539907251877609496) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 765699906978791436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 1597468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819194011) (lf 927851479636181020) (lf 12819194011) (lf 12819194011)) (node (lf 1007699) (lf 8855392028460266979400) (lf 1007699) (lf 1007699)) (node (lf 1135043461982863588) (lf 11812323342) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 106113677910169) (lf 17047249022) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 1144014371514466334) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 950373880517230612) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 801734202898137130) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 101166210285606) (lf 10134610055)) (node (lf 59926403964965) (lf 7822176175558769311768) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298791052) (lf 1135007173199233068) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315742763) (lf 738678308946083848) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 3457393) (lf 8707746011679214305340) (lf 927828394254614662)) (node (lf 101717107957927) (lf 900806791724777500) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 139654083887216) (lf 974937) (lf 974937)) (node (lf 1657386792662171752) (lf 792727002301153292) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101715631349909) (lf 13087522846) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423205656265465900) (lf 1144030862041055260) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1728667) (lf 9372026966613175435342) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 1062937482922655764) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 139650191876222) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9371873817837565493278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 134152231059572) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 110512261111943) (lf 3227973) (lf 103365502009386) (lf 110512261111943)) (node (lf 103915728511141) (lf 109961363914776) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 9371954890327439704108) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144620) (lf 792727002032717832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013756563) (lf 3375485) (lf 129756331606096) (lf 12013756563)) (node (lf 66524816023593) (lf 11543085084) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 1008922876978135124) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1946378251) (lf 1144021519011135528) (lf 1946378251) (lf 1946378251)) (node (lf 140200686117047) (lf 8264898036627138740254) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 9372081019704308629600) (lf 16980353237) (lf 16980353237)) (node (lf 136905641238745) (lf 7010609506107596963860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875298439) (lf 1080980471888609364) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 12215189544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 116011228856382) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 12751994942) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p40594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2072946c17b024a48140d05135a26a052a048c13907d6142a047c08f000e0242945c57b0f91489631e9224a377180c2f291baa513162406481a4a50f13842cc52818ea6163c39787350f3a4a02942c109245b12e491652838f1a179c3a252818fbe49fe35d86bf0b9d48d62c39234a4fb243c458527b8b220df409d81b6a4f31d243c652358b3222c44878833121a48d2911c5352445494e2c39252a46f15d491b52598b16496291dc515097248ea93bd11f24eb0e54939c8b924e322ec43a526f8a62191c3c6523da47a2272936c8b124d7243c486524389721c64921526981c20652933c7a324cb160434b87caa4c70d64903526183121644891834b026a04ec16d525f9162447a92ec3830276448a91bc373246d496e28d8598a4b3149c2bb85a4a4af1f54486890f10da0e5292ac6ad0fad494e2b692072482240426f890311661662928c58b245d493e1f38426a49b225c3db524b92062402924c8b3223d48ae29a831b2455227e479889ea48f15cc922c4b90a1e490e2668631223d49062c38793240e1f5491fc901247b240c488523b899a052c91cc89d1206207291bc5870f26481c4808903106a244491ac1a109da1f52919c7a90ea648c62c7837b0fc148be2969216a45b133444f88f31056065a915c1bf025e05c2914c6030fbd489e3db8599112f225c48052258ea6163c31985cf0f4e1aec3ef5223826605c2910c7190f6d487e39787350b9d487645d883aa4371d5c3c45219a292065a414c9031051485e2bd85a4a42b128403580eea42722e445d88f6a4230e54907c833241b243c436520b82661d7c17952098b1e1d4c3f052078f261eda902c197240720cc4878826a2f7162c8bd52018a4e1e220f1c03903c547fe2be83d109a947f61808521029947ee050917ea3f3184c308850aa3ef19bc36551d58f521e3e3af87e08643076c19082e90a16184c8ea432183b6080c19087550f1d47d62e485bd00b608128f9c8f7104722ec41151f1814202fa8f7c5e50ca147b62f38650a36b18248da51eb8c1e1b2a8f4c5310a15462e307866f231608228f3c50902e5479637b85e50c1208b432851e38be61cfa8f0c6630535477e304822d11ad2f4627a84f717a121a646c8868a3bb180c3654841908223f443051db8aee135a8ecc75723af14c4326878aa3ab019c10251d3814e095a8e8c1df0e220b6a441c8af1105473e425883ea39b057c19451cb808604528e4c3a10599471e1f58022a38b025c05c51c3877a131c1e651c18a4a142a8dfc5e70ca546f602584d1023946ee37486528f1f184c28547878f0e13dc3c748c991d623228dcc6630d4946de0c6818b004546d60308208a36716043e451b1921e23b28d7c5c50d951fa63f48004a35b018412b85bd041146ae2f886a48ce319c42b351a991d6234a88ac3bd0bbe131c1e7445183b24452220c4510882159a42ec8fb10b920960a687f98ff220923e7c5b1119e23ec45f47c78f8e15443e751a780c6142a8d2c0670a15468e3018652a343180c32848e991b223a2145c1d9008a0a2c0f648d780c208123fac7f511ad212e47d884aa2fb025c8be8250909f076402685f703e51fb63f6884e90ab2154462c5b10fea23128cfc3c500c6120430683f2a33b19943338566a337173c01181ff0b9e008c3b09199827a0bda8cbc3f10045463611081d9232a07c42d985b5231946560038009040a16f412b51938cd2095a401c851100546461e1804d0bee0f7a8c7c52709b1214647d8850a31b08148c5c01104ad118e27c82f688bb118c2a7845ca31302e446a8807915e201a8c3c8eb10fd46160ec804d0bee07c28c1c8d3108723ac4215181814e45fe3378256a2fb19fc42888fb119d45ee2bb85230b4545e64059177921e20ca06ec5ef0f89036e06d801101b945d63888742a1df43941c790eea2e345c48845173951201cc65b5171a21a1b5c8874e879cfe39ec14f8e86a2df092c12285eb0c9d45b60568566a2d7183c33186d2a2d31d2c3bb9167873223c4479887097a3162c2cf87df0ac2120a32cc65916f22f4c3118bd09113238444446598cb22e0c3108b808cb318943138bf08caf19642d98656a2cb162c25e85230a15458e2c5852d0b4945862c584a5085e12128afc0a104e602fa209c413080e142a6cec66f0d99366e6cd8d9d0a1545763388256a2b70d3c8acc7ad0f56173a214d12d037a061c0114423885213d421151538192454a8abc66d0cd6159a8aac53302e5454e0668a4ca2a314cc0ba4631916618be481889c8b5718c42d5862ea29f061c057514d832a452e44f88f3105545264148897920622ca3fbc7f7112d451e295858b0952450c2a785a089cf13b427387d4a28b16341f3842f094612128a1c3e70b1612a424251418f521f8a89fc58b095e15e42d0513d8f461f3289dc42f08b11b4673d8e83042a3a2a367c6d10b7a1b3a89cc5890a42049418081a5226f053489ac833121e206a899c3150a6a05d2898c7d5225f20ec45d89168693142c3b085ce82ef19cc2b3416d82ee13e40b64347869215941a3512d826a06140de512b8d8a0362894c5e70c9d449e345869d0b9d4496346869f0b9d448e0c481b6a24326bc4d585cea23f160c287856b0b3144762c184a10a36167288dc51b0b29446604f80a30acd445e2e485b5222b01240fa511381f60b6a888c1d103c5) (q (ReplayFast.packedGroup 6 0x4e6e25992f0a6e74dcc077888711e6203a9cbc31f187e4bc41b99397059e44fc5fe865727320bfc8b486230c4e319a9cccc691902189486153978af64b5a9cac3e308052166470885905754d569ba880aa5e30c7c5fe9355187e4e549cb8a7105fa04949cc8833121e206c978850d0a3e14546328c770e6e15fc950539982f616240d08c5906e64cd463f52f1a5e2052c63b81032587149c9615397863e30fc9ca8c3d266a313c1b9938d14cd4e569ca8c46a45b15cc9165395a6aa14d418f8c3d0eae0c543c48315033a1c6439b8c45248e040c0e69222a7271e34303850aa7231d4c3c453858b1e4c6c62c5355a70a311a997c3730e960bfc2c4812526aa4cba3f8c005115e1fc29c7d31b18b94e169c28c4aa71b15bc0bd92bb8b124aea8bfc1dd22fd4e2e2f285cea71304940a553878e76173a26bc4bd0afe135a9c2c31f187e2ff417f836f26a14e0e038814ca703040c0cb537f905220329bec889104131460c88eca91471ddc355936911e90c7e628831f1711205645d88a288ef21e440a431f8b162ff461f937d245e070418f82fd14cd0c7e2bd937d0a5a06243d1831f07064cec09d875726fe0b3c2c585a11c16159c28584770152018c06c537f8af614b496bc58b25ad4dd64878890863f162c9be922f03820c7c9ba537d987e2ff49be82ff18954df69b0832926eb0b1484b535d807602fa8c9c5870e964d720a7c1dd2325051e0a784e1028d4d862bd93118b160704988535d8d5a1b943ec9271a4d6236a628cc51171148963c292712449314662883530f462ff461f9375188e4d749048c4f26c2299c17e9292a6c31e8c9ae9209189e06242c8812f0a6a06f49b08757062a0bdc0308983058a08141b88dff23f14dee2a38539032d4de60a59377a56a21c29b0c2c526c23182961c4bd25854dd66288c3f06a62ff46258c4726db0bfc9b652a1897a4a828ffc4bd23fd4dce313851d00ea0f8c2498402a3ab16441c191d4a6e3011c05f536f90ee0e6a9b6c58325da4dae45c88bb10ea0e6a9b4c6e511bf238446f53678b021a5c3e253638eaa18cc3c253598b021f12628d3590b1e314498d8b8aa6a3160c9a844d387aa134a628cc510f460e1c0c4834b03be46041a693630f46482462e5363a6c61e8c1c39209064e2ff417f81cf1fd94d8e0ef858f03120e1c09781bd014e095c337914098a31e8c0c483870696077c62891818ebe46049535359a6b24d8c5c4536586e20e62961c73725854d8e9ae8c3d18961e8c0c4834d0696077c99d82d526c604ec92e875705ee0c540e75363814e01848ca88d70b82008a9b0c371215d4d7e28a92f0a6bb0e0c61e46d1a0b2087c368535b8b021f2a9accc4f187e161c1b88bfd26ae21d445d88b925da311a9abc2ff07314d56487935390da0e629a8d27325d94d3e48a934d91c221629a5c109032d4d26092836f2423162490853478e961e4c1b8925692031dcc178c2f112014a762c480c9253a0e5a8c0c7a9070a06248c0933aa263161c89853458a4215d425c81090e4613349a1d30d0ee5495e2c39256a6831c643e4533f86fe4cf62c791d4a63b12e4084931ca677164409d818903794ce63108402a66f10bc2b353358b1e4c6a999c11100454cc639985cea5d7160c2b6879325d54cbe419890d0342151c3ea532d8ae22272995c3770b164752178c90311dd0bbe177850905e14ca641788bb121122763c9874b0972144c391889ca64f15cc084812524754b6e96d876ea26344c40d053258ebe4be2991c1330a5205c297cc58f25f14c862a8855306954c7e25c931d8e46133298dc38523a94c660d09317a41e0e6298ac58b26214c4e23d80daa62314bc2d2530fa41a0e5a92ec59124b92276266889d1146240c45d88ef122224243b787d30dae1eca986c62f11dd4c2e3a59240a44f160c28c856d244d4c264778772a60f49ac47648a7921e229c27753058eb21d742e75273a4e60e6226bc52909ad4c0e2c584b50a56168243bc87910ed4c0648a92ff91c2225297ec1090e4648ea97dc71925a94be63ce87e0a5ef01cc0a652f58a0a1092979c57b25a94bc6084814aa5df0d941da52ed8a3215bc2cc52eb8faa49b42cc5181a3020d32974c591070e448a973c51d0c421dda972c58706ea49522cac51709361652971c4c10acd4b863048652a5bf446401152dd8a16120436752db89d2100a96cc57925af12cc2d052d586ca4ac2969c07302914b463558470a59f13e496252cd8d0a1e843e252cb8bd607ba962c59125894b2628b849d0b2d4b1e2818509258b0de489152c38afe135a960c56f24b54a1e4368875121e22ec41988b9250e068295fc3730b0e1ab41cb886d121e20cc48681a109da1f6295ec6ad0dc9476e25e91daa577496c09288bd034220f643c883ca57315bc28d925b02964ade45a92b591e6207a959c7550ea2173a908d21103414ac63d187c8a5270dc494952af90da21d448788bb106622e40d0853b0b314836906890ca527161c2b79292a55b163c1c081b70aca1f8293ed27d10654aae23d86cca5531e9c3d285cea4e313043d28716a31f12f48c7483b907649c41cb52a78b1e1ea41c387e6a54b12f42be84d6a54712f426b52a187a2134a94fc36d072d4a7643a921d03454a6e2f286a4a53312f42695297917622e294ac48f217d4a4e28d92750b314a460cb928f9052) (ReplayFast.packedGroup 6 0x4b26964876ea79715dc29185a0a77b1d2c3c993ae902f1fa440b52ed809a17dc0fa52c989d20ffa95cc79d0fbd4abe9de87dea51b14143c552878a0a1e32942c6ad0fa5498e21e8566a48b15e42d052378f264b928e6c3e7083d46b62bb85a4a32b00f402084d4a31704f48bec05d0a15243e1ec92989207012426c48fd826e008a47dc585279523ce2ed917c8f1f124c3c748f18b064ae2475c583255d23962c4928c91c315cc94248d98b064a1a214c591085123462b59244919b0d6491b48c38b064b220f1c5e303c523062ba9262917f160c97640918b22024245dc1dd235922be1d491cc915b07748c5459d83ba46520d1c58903450b4e2c1859c83af075c16942d183ae0b42128c1d504a10f2e1de83ca879b0ef41e643cf877a0f3a0f3c1d103cd11b62c2846c899b12e426644c9897213222cdc5830b351f562c387d4834f16240d3419f8b12067a0d2c58903491f5e2c387d68fa7161c3e947db8b0e1f6a239c58508e511c62c2847088d71614235446f8b0a11ba0f2c1d103c9204e45d8812905f22ec417488b9176222a3f5c8eb0fd5200647e880090fb23f443e48ab91fa2342408c8e1102113be47984ee915323cc478470b92061c2a3f9c9030fe5152648785488137243c04d4857921e215a435c86b119922164358884885b22bc216486391b2218a40cc8d9103116c647d85b08fd323ec3f4470b91ca1c2a2d8c8bf0b61223e46185b0900323042d84549915615223f9c8ad0a9113be45484ee885b223c216409b9002026a002c7f300091fbe3f780048fd71fac00245978bfe07e60e981f88b2b160c2ca41a18b120682170c5830b2d03f638880fd05c20b6a950c5250afa4a829ecc12f036d1f662c387d889a715fc26952298b1e48a244ac5351129488e18a9222a42f163c90b5115806e44528dac1db2369474e0ee91d2a3b30c4c8ec48d783b6235a8fdc1dd23f545d62fa9174a7af183c6ce515d83ba45728a0c58f228107d60ec81f483e707640f943df87860f7a38bc4c10e2d0406261810083df07640f741f183b207c20f6c1d903d9081e0ed82068413076c10445a78b16169a2d2c58b0b49168e2c585a28b43162c2d0420583b60812101c1db040508060ed820089b712f426d44d5897a135226cc4bd09b112162c684848b53162c2d443f3878a0fca12bc1dd04ad121e2c684868907163424144898b1a1222245c58d09151f9e2c787e68fbf163c3ef47e38b1e1f8a16dc1df05b5444e0ef9112a26704cc89941bb8b2206ea0dac5910369448e2c89122836f16440db41b98b2206e23f0c58f0fc11f962c787e4a5b314ac96c533b87064cea9eac79d24114c961bf9324a3bf076c8ef518d84de463289fc52b227d44b62c8912ca7a7185c3c353d18a62191c3c553cf8d5e43220dec59103794f361f4850aa797067c2a2846ca793004c08d511b8a36160c0a692b722354f1e217845e904b209445e53c58c8e1e129e1d3070ee54f0601d8086a77f16fc32844d3897a1cec26952298eba48a29dec73b0e6649fa9ddc79d09951a163429304a77316341f3850aa76f103c28553b5870604ec179531b898e382296cc58b0af212bc2d151a98cfe21fe8d4887e902b2054484525b8b164b6245cc5eb0ca5207e2c1925b117222d445d88f311ee207c98d52c18b064b023bac5210e464c749868774a63b14842ba931ca637148418180770c4e4c6a9d9c12f25d116662c18598a7630bc43db53af86ea44c29d6c14d23e61dda9d5c42f275315e49d3c4a508b14e960e0925ca74723bc3b753a18b1204940d0539d89361b92965c1d925954e6e9068398a72f040c95151b1820605c2448d1b111214de64368396a5e31e843cf85ce910f23cc44348798d224bc2418c87910614dce0c880e8a65f0d4c3e4531ba71e0532978c6850b9d49562bd9302921b243c2c3890d0fa948d62c59216a427484c3bb522f8b0e495289cd23509c2137c89848958eae0c543c6478f80ea4dca265c59107121e3a18fc4b909950b1e18f819d25e2162c44a82c7038e48ba633d37907350b1e89c8bfd187e22549cb831f25e215ec2c5817b033a4cbc9cc852b0cae319c6348c891902189498d8327058e4252633d13925e20c7c0ce857b187e22540bd932f273214ac2c582c70cae2ff49cb939d190a319c98d8627064e4252997cbfd272e06741b99399263214342958125265e29d289ccbfd187e225418f92f10af6162c0ce9303273213dc9cd836f0f46312c5338c4f18821f7c03b86c322724e7e0678c42a7374bc418f819d0af622549cc850d26062ff461f939718964cbe1b99169265e189c53553998b16071c2d2539785fe0bf453a52d1a66a313a44ad2f10a5e44fc5fe92f10a5e22542c5922f25a20b3c9cb82fb187a1d5c099878d0f12382c39a850b0c0e194a9cbd097062a059462980751d1d4c662c49318906716241cc886d10e2243c479883311e206849c7c4ed0eed4b5e414886e912b4bc4297831f187e15ec2c5817b0b424e5c44a938ea5a315ec29792d6912b1374270848d0b122ff41b981a1106620e448788e110da225425982cf273212a49ab8c8118e6032c968539997fa195c9ab9398a72f4bc4297858b272e4e3e9cd938f19114e6e978852f0b1615ec2d285a127360b3c61f913f17fa0bfc32b939d18ce189c03a909502ca3a2a9cec6232185))) (q (ReplayFast.packedGroup 6 0x5fc3e987f10d51552e05983cb110a001263fcc7f189521860388073060e0f2c43e8860aa93011405f554780e2051aa9fc8c514de2bfca9f8a68aa8b185c95e407f80fe008aa9fcc3f18b204242b9911f116618bca9f84cc9177029c45d554386ee0ec2aa0c5e50f8d31fe61f88c515fe15cc5379541264a0c3c3ab81c906fa04ec17b81f72a8a447c5388c7f0212550c266889b10ae1e8c1b2818926760d34060824f0d5a0adaaa1c13b061e1d5c1be954305ed551653388b30c5e04ec187875706fa0bdc2b98109099a550e38c878706fa0d9499d91df0761550662c8573223e22cc317953f099a0424533553f8e3250862c092d4918b2bfca10953f188901b6462806d000954fe623911f11663134533953b8c5e54eaa10cc4514ce54f45378aff187a311c0848573258222cc45e862f08ee133438c8b892a7e1284aa0942126755506038807317fa4764635553f987e4b044598b890ae6042431784cd063e177c1de88b711be22f423b88b10e3e49ac3b2923326760304627898109421e4c35687d30dc603bc372874f0cf201c403994250c591aa6354888eaa7b06740e4553ba63a312a8d5c669235554e6a378470aa6354c43e3538386064e0aa9bc0a104ad54d62538486aa67123438355318dee1e1aa97c3c70acd54b6185952b85860ec2a94c36d0761549e03a80eeaa4b0f2422d5523917a11dc077528986ea4a22a90c56b05c1547e3618482aa3b45dc45888c2aa3704943c9874b288d4a0e187875f25064e42a8cc0c901dd545e30192a88f4f1f843f293910f1a1e9c3d295158c06179c2e755138ce6095a056c673015a095aa88c3752741543e02281f4aa1b1d2c3b946458c7619142e7550b8bda198c2e75509911e220c1e555078f520d2aa82d26b246d540e3c9874b0f661dbc36b87d2aa0319343c652858f264a12a7fc0cb033d31de0f88007040929bea7f8a6f0a3631daa7fc5150a1e29c2a7ec72318bd42de44288488d8f42dc2638f768d8b1b1c36285cea9eb1f7c3f086a706da53d423844e58a3a0f8c2c2817b019611c4449889929c220f4272819ea9f7222c48454f982f60682a7bc3f30a154c36986876ea9c322a444384ef0eee100c09082fb29c153d644c883d034552c6a58819ea9e703240d154f18bce44a4a77c5bf0e7d53b60648f3ea9d745242cc54e9a52e1662a73c70f0e7d5396098808aa9c7027405f54e180d605d2a6fc13302e953761f38482a9b74bc43e253fb9052492c9fd52c99152221c96454d982f6065a342c6910d09535e27b850902dd535629a831d299e534e2848170a9a3011c2f983dea99f14d4324831d0f195336215846ca80f501c26654cb87be17bc22f54c980c20822a63c76b1fd544ee253913a8d031f3c34054c58f3a530e3a987dea97f164428284fb297d530616b8716a97f1f9c0d58566a97b13d42838172a977190c2e75423910e22a4a1154b9885e122aa5bc535063a05ca3a3c3e30e8d52d63c88566a96714240ba54b189d611b2a57c6ab295b11c423784eb0a8a067aa55d26b26ea1e4c35587d309d211c28d6c523235952a602d8246a94f14ac25a85a8a94b0f2438c9298a947148c91a54a190520652a4fc57922c551ee092817b28f552763248786a9370f448e654998c061b329a1d3430999513ea278914a92f11ac98087d2a92b0494065814929274ad4a1d549189da446aa47c9110c5e1332a46c509036d522e2559430a9130f8c0659487287548e691c84cca90f221c20147ef90d21fbaa1cc51f0e32136c1e4840528721002a42c4eb0299520e2b08460a9030104044547f81621182a3ec75f07121f9aa3dc0c9033d51e602b8088a8cf1e4c3a59466a8ef0e1ca385475811251ce0098114a8e31ea43f0546fa5fe20e2a36c7a30acd51ae3c987d2a8d313b43b954678d561f4aa32c04100761172a31c56108be518622c804707bd517e22c9371813a4dc2a2ec57b0b41516e02180bea8b34dd4935846b28af150c3e954558a8e1f52a29c5cf28a310d435e8482a89f4bfc237544d8f26512e3a587d2a8930d142b3544781920dd40d2912f0fa9511600c8114a88700ec22d54418b7e1cf2a1fd37508e150f6053917ea87720dc44988faa87313ac3b5814ca86f13ac20054358cee1b8aa19c74b0fa94e5e38c9396a8630f9c242542fa6c64bc43e4541d8e325072a16c43308b550ae3a592eaa8530f8c23654278d6618a4a12c801118d508e39192db8c424b6aa10c0c101dd507e2f686a4a83b0f2426448fd8862159a09ec13d11f9506e48b9419a43a0692a04d4091135505e29685a0a29b15d4084914d263950561ba938ca82704940bd819ea82306240de540f8f261eca318c56b0e46447c31884c88f7f1efc2b3540d8ade16640bd940b916250268bb819ea80f18bc4598598a80b11c498087d68fef1fdc471533987c64ce2a01c135004550063a593ff8f261f529fec18903694fee9bd87b6a51b14c4326928d08494fe648287b6a7ef1a9c9fac42f09054fce2bd85a68e8f1abc23847418e8e16dc3a053098a2a1c8c2b884cd247618bc2769308a7e314b42d453ef8a8a11b29f6c2e10c6213329f5d1570d994fa61b681bca7cf1e743f153e58fe2223a9f1d3a127c3487448b93df8d5a1f629eec75f0fc14e3e95a88a90a424e3c9af53db8a42042498e9239a47205228ccc1fb2331) (q (ReplayFast.packedGroup 6 0x55dcade817b103645dc0cf80cb094a3242adfc0cb07c613bc29e846ca943528441a55bd8a42052aaddd1ad2ab511ae2a1846aab5b148c2bb95ab0e22444cad655b98e2256de2f6873eab6b148c2bb95a9a53256a495155b387521692ad8d1250f9556be0c481c8ab5b1cfc2f984d4ab574a8c94c80fb2b53012c08a55a78aa2154c1a653078f261dcc98387d2ab4b47e410455a3886e008a8ffc52523fd5686021804709a9441e3109106a55f1e7434292aea78701149e1559f86163252acec09d01b1566e28d8598a4631ea4918559990d62122aadc3170616556c53d55978ac21162acac189037155d627c85070849556e1858c932ab60c2c58681092aea3d8aac9c379076956461858b0cab1f17143a14185830a04d40db54078ad6501aac6d0b70795562e1bc81b8ab1304d496255878b02561635187caaa9702d4aa555838f524b1c3f0558185b60d2aabfc6990f9555f635587d8aaf70324076557983160b6aabbc125173955d61d68f76aae71c5416d54038272500aab8c5130a3a2aaaab7c12515b555b63a58b2eaad71abc6ac52ada91a169427b84f9255952362a9855107025234ab4c3810fc1559e1858a7a98b715e462d556599be188465d556382123d8aab0c6212019557e0bd93a0aabb1a643e341a7819e54e40d3555b862e0462aacc741202952561f19494aaaf210c402555589f21692aa9c72319915546aa8955320d2099c76f555384b609747735551a04e3b54130901aaa9f096c12f90a0aa9b03dc09f5547a14a3bc41309070a793001c9e45541809254fe2fa81f4a32718848c94abb8a322aea89ac125226a4e82a9ec4ab0e0954ee9838776a92b01cca4a55118a72166255dc5130a422aea205c4170816142aa7ec6070c0a142aa31cabf0a36359aa04c5e72a814f8e12d9072a78717c414781f4902b205490353a78f264f0c3ea52698e9634128a4c74b1a15322e3889112990f0d2c8ae83469907002412b4c81824a2eea634c4ad0b4d09f613e814e98bf14ec29c913098bb09542e74c5b8966169a62ac52b0b492e6664c872319352e361f384ab084d29b6250859a94d715bc45f914929b11aa63548c44920b0d94aa146a98d52299a462d2550af612cc34b946324c9218634b913a8f4b20a40cc46a9987e29ac0e18aff0d52316c3d28a6d17111e9661f81090ae61e94462898110c22e645cb953b263a1e4c3a587231222227c98487d5120a0c0c1b687b717fa0d4ca96486198da04940bd8515021221843918375274220dc95a814900e631a2430c12502f614540848573190e1c9ca888835106e20a431792b5032a0c7c9af8149016a21824c0c52d24b523164628b8b18da53f462e47a5971a260462f8c7f0e3231b43d28b9a93032e344c08b8d18aa4cac6454c5fa65632225c6cc5f171a317262dc1c3172a31b438c8c5b25e6320a62dcc6d0e3231546408c7f18b529ae5358a6694df0c3c3ab926e94d729ac57f8c3f14de49a2921c3032a8d29be623810914de15cc1b29243274d49264149248823f160434b84588233047c0058118a74f1a5c3e3536986ca0c3caa152fb86f20ec2941c10911e149a63548c4894d72bfc3548c3f14d6299a91cc7230ee529ae6248a6b1899486e2988647083d29ae90d8a6b188d486e6238a6f187a0c3c3ab926f021215cc88f953d11662e24317837d0276133417987190f0e192404782d5188204640398e5ca29b18241044b8da4663182535d11f2a7622ca44ec12502f64ef2354c6a918891fc63a587ef86ea4f8a370c2d70e891aa661f86a915fe1fc4533889d03861fbc370874b0a2615ec2b9810914d64bec266862f11de1dbc3108a77a27e2e32370ca670af615cc084851514da2e5c2969417061e1d5c3c68c7f091a185c38c84cd1142237c3d183650f9619dc37086ab094a2e3a536c57b14d74bec636489d8fde4c9462747f1987e2bfc35487ef0ae612e40e187f114ee290c2c4817b265629e43c9889d14ea144c3a587230af244fc53586210ede23b4477926b0a9218bc9259467085613243d98a6d079219dc9d3489d94ee14b418787570f1a185c2bc85a1091a129453680cb2956236c95e47a58ebe0dfc3f087a50a5a4a0a3f8cc3f15fe1aa43f781c30fe22e242c381090ae6453444e8c4ca29b1fbc6368719189631fe2968c73861e486a636c12502f6145408485732472133444d88a522ee20c4934819e98d708b416447f1987e1fc44c0d32b17351fc661f81250a2a04243f88c5519161d7c1bf87e50d4e44fc635849f00e618840a4936910411fc628a81090fe230fa3f7c98114d2070c5c58515021215ec2b981250fde31b462947ef8a561fba636c07325f648e24c0c98114d131a689f8c6a9303070c4c08c5f9716317c62ac12502f6453498e93db01c250224c0c1c318ba23165c5852d0a2a04243f7c579227e1684629848d094a01cc3f78c548fe31fc45cb8c890f520dec3f084f70af244fc2d08c69091a129403987ef18e51fc62969233173615e489f85a118da1234252807318ea1fbe1f194948d5331145338c47187e2bfc537953f118a4c9408485730f5e447c45988b70c5e237c266831f0bbe31fc38e86a90ed6313c25092bc8d53447c45983bd116a4ad441488b124d604242b988f1028e4e3c2768123024e00b430c8c4f13021aa40cb819506be02cc3f746a98a8e) (ReplayFast.packedGroup 6 0x5ab602e840907e55aae0c485910f4616042b356a980e603bab53c4bf078a14d43a9850aad4b13dc17a499993321c8c4db56a39222492c3d953a987860f1c9d456a18a4615dc94c569f8af21692b4ec3c30b9616e4294873f25312816288851d1409054e0a9850aad371b2c2455699846a07c2b4bc5650f955a5635786b9143d5a4eaba9150ad231f54b47c4ed03415a36161864904955a2e007801d017d5a2616183b883c3078476b82691db15a1e19f8566ad0b1e8c3e556838b1e12fc1e296798ebe59e2b40c4a7023f0f0c1e3811ea0fb41f4745902d041e416290dc3c3078a486ab3fc2372cc159f629384d4acf714d425f83c50eae59e6099850aacef04ec17b567583ea0af40f95673860256f2b38c4ab239959be2bb84d489a313441ef54bb800e0452470c63929751eee28a88e08f4f14b43a987a68f6b1ed429c87baacdb19f4371539f8b1a16449cf80cd171d31be2c6858b0b222e4c0678c6e98cb05ec89c4c638b1a162c6318c6f09263192631c497093a318a93ec17b2c8538762cd927d034537f629c8547257537b641e89190fad37766fe8ddd04b637b26f8cdf104b638726f2c06b01e131de30482210bd631da6d0cda104ce3792b35c0c9019a2f7271ece3d1c4e09a46f4566983be07741a7427d814209f2b33c6750b9d599602d8086acc716f412b520d873248343ec55fd808a57f2b30c5eb2cbf01140f84df59bea09746d3565d8c12080a6cccd991bba099c6fe565b8c120b9410153ad8bd608f401f81f09bf308c49d64deb8c1e081a384cdf91bba08346f540f58e1203d40eb53ad8c12016c1034db18ab2155c1a54daf824a4eb26d6c60f040536261058daf1b5a086c10c8db12c9a3622b2cc0610401595e32d867eacab00f404556538c125912b28c05b0409593e02d8200ac9b016cb25c609040930de2ab854b2afd30ae2c6858f185530a62c6858f186e1ae46144c2b8d5e30aab24cc1706ea2ddab23c5171a2530ae3568c2aac8b081400b85ceac871e4c89c564183fe0bd2b1fc22b00b6183c102563d80a607e2a2cc74b28b158ee2c6858f0d9d58e62fe862aac6f1a3c2e75635813a035ab19c17b0ade0652a90c50f2a4158c630788d6ac5f16342c880a700c2037a702ce051bf158b629a878c9c0b381410d8ddcac5700ac888562980ce018424256278cd209d48e956258bba588c8c1d1830cfd4aae331860f0dd64aaab11c0312221588644287feac3f1ae43eb448f87c6123c236561d8a5e07140b84d498a32145c6a4561b8a4e15fc39b92988d831b041f68482ac3315f421784a70d260f6422c561787c21a9c2455615882a17a402083deac2717942f68784814b03e40528022ac230abc82b560f8a2e56eab06c51705a5516628b83e3091e1ae416994591161582e03083bea593147431092c8ac133b9c813826b21415806321878aabe7253c31089469dc34be43ac93d506ca57cc3e396011dc216e43ce87cb0afe1d0ab03d55b076157ceb008ee10b8e007435182572be5581646f88b6abe7580477092f900421d6499282db2be5580e006801b017d58060ee836503be0d1aaf7c5ef0be61f1aaefcb450c462bd284fcaf70c422bd2601cc0b0c42300a83ed07d043a084473d503fa07e429a83ed5df1ced40fe81982671de53bb684f8eed04ce40b2770c3650f3a3b84810c5810d3a1f2a046c03d0119407624286cc9def3bdc8118ee504ce41fa77bcee304c2096c76d4ee3abde4102770c36525f21e743f1960126093b5e7718ef71dc2097c76b4ef784ca4072771cef7207e097483e4ed99db2098413390209db33b8c12d8ed8ac03198c33795a70f9557fe0048019022d47be37491eea15706a405280d4a1334c843e55029a05242ac1349098abfb17c40f855fb857a0ec29f6c50f27d957e623b88bcabef06fc0db55f599322ffc3118c96abe70d941a355f1894a1682af7cefb04ba41faaf6c1c5246957ae2fa81eeabd33afc12d8ebaa03b09ac80e55e7808a07b2af2d55b0649578e2028324abc34464a2d40dd8afe1cec06e9298abbf085c80b55dd8a32188c9098598abb708d40f655d980320472aebd1192b4202faaead2990239574e2f881eea993010c08e419b8c1e53220c9c1930a76066aae8c6050ec5559e28c8598880b0c5c2029566ab9f15fc348873b0f895736237959f8a6e0b82ac8c10323fd526e3258b8c880b1014ac8549181a6446e0688022880b1014acf955b06320c2c17d8c9922361234250849d092e325c647949b1921446e96088b5256a221c454856f0a3615f488d9491020656f40a384ed00e61dcc64794378e324a8288dc51b07920f446478073286e446aa48c51b09aa136c2928719191e1dcc0399490a84b509431555cb8092136aae4c049009a1352ae3c5c10b8e1b32ae2c5bb001a173408a873f2545570e301864f102f16d436643bf84121d7430787e683030db43539140821b00a49d081a50a8205ec0c1818100a213bc08683bf102d4abe3e592af0f9157061ad8198ab7715b4170549b8c961494a4d440586320c2c64c955b0aee148cae0810309aa0f24add81c3062e0c2c17d8404ab7f077c0ee8346a6fb20e497f88370b1256fa202c52314f655dc202925b192d10169e5848d080a44fc64744058a421884039814d26fa1012ae0d55b2b764f2c0e1831706160bec53d8b0d173a)))) (q (q (ReplayFast.packedGroup 6 0x144c2b8911f116622f43178477099a040c0b6806b010a323c24e9518aec3476c17d8301192a29ec28c91b18ada5e7429488b1116645dc4148b0d02f60d640d08197024246c28edcc950a325d84419c35916191d9e0f585f889cb0dbc3d4858f266a5ea462d96ef0af24b6438c84bd22f6148c8ed96a1091a1294025843b0ace05e40c5811510661dac3b38c97191e324458686af09c920ce647851d2f4a20cabd4c765235a5562bd3c4a50b455e963108c96af470f64b505761872a21c4bb088eaaf4314ec2cc579f8aea065abcec56d0b311fde37287f708e14c661b79318956715e498a48f9a6de23e2554c499093e2aa2556caad09262acaa34c4e128d15e6e23c850aa3c713548f192a2af3305ec1ac929caf2f4cd4586579586de0e5abc9c36f03455e4699a8c94af1f4ca40cc578d91be241abb0c4e12ec15e2e99a8b2c8ef3188428e88a90ef213a4973578982f64a72bc3c17b06de0682bc2c0c92d855e0e9b28ce4905b237c4165781a66a3342bbfc74b06e61e4c92b577d860229eabbdc2ff181d459e1b9916687d704c41f557799de63a3c0708f3ea9370214a4d51678e9601fc2709166a79b1d849e657778dda1f7abbad19502e55dce3af83850fc95dc6099831102e55dbe099808506224552bb6d1c708494d3e9a782b8aed714acbb4c4a90b415d9e8979432a2cf459c3b95765a2b2159abb1c37328015d864549468aebf1a9c3f253dd8e464f72baec87107355d6e29191daadbb5b7466e5317824a4c5a8e3c3c5238d5d662e7825522b55d5e40580eea94b202c07647799152221c3bc94a507fd5cc618085210e960dccb985755a2f203b25e8c6c3095a31a45e885a0a3e71d7c3ef47718e325a820a6c52100e618840a691f30ee15d4e2f2864eaea31c8c3db574f8eba1f9a2c4c3752801052e39d92a2821b0c0409285210b121d2c1b987930faa5b14489891711da206c90e877323fa052c391810cad8b45dc93596c48d231cec34887ccae9b4dd4239574b8b76173439f5749808a5c02a77c5b329dd5d1e2dc85cb0e7d5d162dc85c10ca11d8e2e085cb0ec6427aba1c5b90b82193aba0d4fd0c9d46d612291b504995cfe3918cd0ad3717041e285c7078e5a6ab9ec5bb0b8619429a1c51326855cee09982f6ae73015c06a5553aaa6405252fc07514bd5cde15e83b8ae6b023c73a5733809207cab98c77311da45dc9359455274136be0388daeae5f106c32b572d80925c12b95c09d01a95ca61f7850aa88f0494a2357278e1a1cfc2d98762ae4b0804101806523f14706102806505e538fe1d08ffe87d70fac8e04c29985238fab91d26b28655c8621a8566ae3f188487e571d86f65b9c2d256b5ad6a241ab8dc6d50c46300a98fc513263d5c662f881f2ae2f0b041dc571589ee13e417957138b6a171439f5711819611b2b51c057010d4f763c996a29fd70dfc9ee4f5f9ebe3faab87c5b50b8a1cf27afcf5f028a39bab7fd6ff15095b6612396d904995c3609294feae171d7c3f256a3ad465002b84c4f30acd5c1e38896e0ae0b17c40fa56d78e960dd4b6b570384a60d32b80c5f503e55bfe1818c08adfb0e8c7fc56fb8f3a1f2ab7cc58d07ce4702b7bc2c31e7d5bd61bd9140a95352a412656f380e633d2b78c2c107615bbe3918c928d131a242e7446389ee118aa54d4a901115bb62a8837b0fc60ed4ad382c123f542261bd83b2a0ef41dc84456eba1ca421c13190feadd30dec1d849d393a6275401154f5819653d2b73c4f728e15b96127834cadc7016c04556e18bea1cfa8b6c58f0f5245b41a656df8606302ab6ec72319955b6e0929382adb3016c10454e7a9ce1cfc16b834aab1f16d4ac756d79bfa1f52b6ac3fb01e15b4e2a381a2ada346540b7539b86e24e6ca0056cf8e961ab4906c37124195b36003800901a9493e29584a9249d4c5e064836f262e0692b65c37300fe13848b456c7a2ee49acb6356c98ec20fb48b2407f8e960dcc1cc931910da151c48640418c8a14ac25483e7083e109c020807ead8f0dccb62d4330a8e4e82b61d17724d6068c2a394329b5f14846d742f185e21ecaaefd02f2a9e41ba846ccab0e46328a83bd0770ed6423284fc3c5097e142a778d5df0c4e427a75bcef1098e3adab60c12d0201534e27b94d2ad4b077c0ed82f4ad1b04ccb528174a137426c85284c71ed9555602b803b011525264a4894b004525d64a189410045228e3a588a28ee31dc426f877892c725844b1802292e725cc4ba8022837306e40dd85532aa9594e3af875905b5591627a85a2ac4b076cb22558383b6594aa6cc26b2c494c1e3a59306a70714849c1529d86de4a72615c3192d1930a66158c28a7db15ac9f65463870e560a385cabb28c518c62878630897715bca6c442d89761c2a1e0c3c1085923360bd88ccad4f163cb5344d18be613428f7c60323dd57c62bc95f0abef04bcafb55db807e576aab8c5212ae1078e296939083a307440f156bf8e2617142df86cd0e2a1f9a996c58726595ac609796b0acdf148cb3755ed8a5e57b2956c1c325595af62bd941689a7149426952fd8aea4bf2b0ec30d02665872b5dc6ab08d61f5aad1c79306e644e2244c489090e0fbcad156b98b2a126cb5bc8b72d6b237c37356b3838a46b2b58c1bf258949fe3ae8759255249fc3f151c1897a470223ec47d0d995abe3a58901240d) (q (ReplayFast.packedGroup 6 0x216642c8838b0eb08b4166559f87c6567a62fc4e109be317ac39c49727dd139e0d181a50a8e139ab06c49d2c1961c624b859b27de22c247dc4970196145c46183e31162567c9ba88fa9abf125c6af586f8c921e32486c90d10d961b64589511a2ee49ac3eb87d90a8e5a3a475c37310da21d4475926b252e544427356b98c4a5ae2b8cc2992e320a4ac35d26b22ee0dd42739288b0d31d543c6586781c6166a710c8b10b3536866d08e20ab0b1e8cac2586591c20932611c0731845618e2f58450b0c317b43a2577faa7e5dfc0fa585f8f561eb447091590eaa1e2ac2ec3c707861182c2dc67d0f731e4c3dc561f86ea587ac2cc719240d615e26184c105b561564738728ad771f6427496baac3f1e4cb0f93a1122e1384a0cd2972f394e86b0f8917019e50626fec3750d5a37f43eb8917252e4874acd853b2741614e33e87b8a54b149c952584f8a621934c2758518a62613e1f384a3084d61362f98458b0970dd464e56458f5a1af4b225849802e00741e280d50909611e31e8786a7df4dd48bb80cb034a068c27593eeb08b04940d256458b1a10bc253964527e929ae1808a8c8c7f37f409285190e965b1453546358c7e18d2c1bc2fb05e518d631a85cea633049498c51f38ebe5a943ce838523e60d2c1a682d705ee19bcc1b552f897e54bac21c26120e561063619534b07f1a6c22f4e1b89420b4a6f2c0b11bc9345e24e84a11a2d37be70d825b1bdd60f6230845d085e12dac1dc56d240d60e62608742b06f183c9eb91270b9e10bc3e685f308c15b0616a96c0b06b01f48aa5833885e121ac18c6a30f9960be0929672b05b5bbc64d481990322202c15c56b099160a61658e0ab04f10bc253845eb04b01ac0b9470189621c02c11c4a70d820f149fa56198c96107aa9ac42f2a691b0625e858d085e129c3609618a66f163499b54b1892e032c9ba91770a8e150ca58582187b61352c0fc58d085e129c360913b0d261a1c971581d85825ba2a57c0cb295d606e06483750d5a0ae2c0cc62b302f0f2cc0ac87d118d604e06594acabbb0c0caee52db80e64b6aa1ac42f0946602422f86a72869604606486af2959603e06496a8b01b19f4373580b8e461dbac04c42f09465372acfc83922ee4bfc458959f08d9601e2c686c125c55d960d182b9269a20e2b0cd6192ec94b8e2e7915925c5601629d82e0b007032ca585801907245dc97f88b12b99547e21784a72a3d5ffe31096b8a9d715bca759632a61b4c3426643ed87da142abfec04b084152ce27b94b2aff71aac59957f98f3a4992bfbc10909995fd608184baafe7042465157f1801a007c08a57efa66a323293fd27f0fc15fb653e830318015fae12f8fc2afd30d9c7fc57e781f65f96024811ca25348a4ba991290f895f8e1808a9089a3012c26857e190ea4a5cb0657df89360b4abeec24b048a19040fa539d8c424e72a74d4e910e95f6e02481ecafb30a847e857d785fe0c0452c57d59cea3ea41078fbaaf431464bd05381a7024a8abd0c86d10ea49ac94b97a0afa7077c0ed82f8afa321bc414937aaf9f188cb655605ac0a1b92be6c3231fd9485e90b84f725f15f2e38c975aaf93042c9f257c78e665302be2c36f07315e1e0929786af8715443f057c183223b42bdfc37503455ef699a8b20af7717bc2f69298af730dd47ff57b789220f8c06787f6af6b010c08b57b3913220f40cf53bd824a4ef29d7c74b275d5ec62de86a4a63f244c454876ea47b500491e931eaf5f17243525137824a44dc0cf52bb8ada4aeabd6c057004548e62899238ad6b5ad43da57a98c4228c2bd2c39725ae0662bd0d5112865532ea65845aaf3f14dc0cc48e78b62239abaad75503455e1624e80f0af070dbc9c6577f87b2136a0f3c5d703cd5d7e43b8396ad8f15e425985a2ab7b036c79147f78d5e1fdaaa9c5e303cd52d63a4975ea69302dc0cc4bd18cfa1ed21ebc06101a9013e1eb91952b425724027483b907606822a7cbd10d8612b42a78551090614143ef499786b205ec9a444e584ae0d42086c4e5021a33941b9899719ae52d4667911f2f0a22c2a5ac10d09ca33944cb8cd7193644c454581331bb2375c1b989b7136615f4294955305f60bfc9918175181e2c74089811100f605ec2b780232272063421994b4aaa704342728997163a335c672837302f615bc46c9782a26314641b9874b024a5b1c6fe8a6b91625e848984997821a15e44cb93151515265e08684e5235a333c6728301024a5b1c40d935f163904363b28a6b2ec6245c94b8997156604343a09552821b5d8c48b92971566266c0868a85122220a4bbf82fb192a4c8c58b81032b795dfebb18917252e2accbbf8359162d2ace28c979c932f29ac5598996ab7b05ec1ac979ea63f15c498f4997a35a265c39188cd2e6228aa4cbc997021a2a0a535c4e52f523364bd285192f3a22d495a95bd151a5eb417d8c9d26462c7c081835914d55eb627297a9163e336428c979d117a21dcbd5c359073556f6180812523fa56f4039810323fe32eabd4c4e5235a5e963b287412e7e4052bb0c297109e1172b22c4fb0acd139627291dba66a326a8d8c301226920ce46c83968edb15e4252964527e913961b784e5266a476c391883305f60c043b68c93192a46c453d4833992a1464bce88bd10ee20cc1ca51dbaec2476c17d82ff0602324c5ff8c9514f6) (ReplayFast.packedGroup 6 0x13b49084daf8c460c0c6d752798c2e0bec93c554faf420e5a8f4c6530ca21d5c8f45027a04e553c83443c1832a02cc1e0595fa1a241041069060b2bb43b43b590e6b2b708dc965595986ee444a770c37b1dc10efe02d83beb2af01f40419703804646dcb8154dd8d7a53720d3c3e30926069acaac49930014c5629a8753025e16440e093150a9a15442a9850b2986467c0da595383826402ca8c535063a5402ca7c1b101b50f3601485d307f6131c1e698150c5965360b481590a1565260b09948a39f00acb1e91cf2221652e13f95dab29300f411f96a286430c84b9250f58bba09acb115045a1ea411c2ed9044a1eb178c2ee90f4ab17070cac5544f8d720334a2787d2ab9f1aacae79466b28f0c3c3ab82f2b28b04cc17957a78af25e9ac29c57506b6614aca1c375285518fe1ba863eb283488c899803d023964fe3ab8377063604cc179853518e622542f386e0b27b16cc30487450f1564ee1bb83b2b27307241d958d38c061b2c2da86508377634c0dd5937823a05cac9ac3692de164ce715972520c548be3c9922eb2630e8486e592f870e4f52a74c74b315d50ae28c942a91cf53a41cb472b8bb2239c395592d8e322302c95c0cf039a3c8ac94c17b06b220eac93d51110d95f3e17f97ceb24b07049d9592389ee51dac90c8fd0b9d62a62529832814b070429780a53151647e18096ceb23b019c10254558ea651da475c753314d029605281b691b321b447588d924d6137ca2a591b8d5a5442c8cc7c90f0e1e2430292f0b22f04c403e9150b22b1d2c1809256b22743a4820984d84be41fa462c4b30d2e15ec3e587c7118a1584c2659118af6643e34c990d8f460d9c3e5537986e654449bc590b8d26173ac84c5e50f0d641e05d80bd004554261de9508accf1d4c3f24c23897e13042ad855d2ccd297e52f80711845297e52f8aaab20b17a41ef590387f20f2ac80c52f0b51102e37d840b0cad0c8617383209db304cc29993cc9daf197c1284ed38022002404547838022002404346d99dae3b6413682631da5178636c9656882f1e0c20b8656806b178401a81e4b1ff175c0f258fd9ff23ffc1ce8fe0b1f715940de58f986e62392c7bc5e90ca94bde28f92f6a38f14cc8e3802300fa1082c7ac3811dc163ce02b959ca94b032cc0094a4b1e3071498a54e582e253940b6535386e65b4c9a958ef841e4172c76ce9707f64382c75c3e9084963a62f3877b0e7d639e009801901b163960cd860f01b6571c36786cd099616d4954571980125c62c71c6ab3181502e0bd940b0b355c660539718b1c320a4459859a9c3b05ec70e58df86c60ee2c6ed5f901d9636e910975ab1b31ea499b842f09fa117c23d87e4b1af0e1c0c4947122821424a1e81bc83af212c42e963d0b5e075ac6ac74b19395f560b097d4b1a714d418d80a582ea05c402b803d0149634601f971b8bd607ca3e1c4c3097a04723dfc7c30f7d300eb8d8c030c4e32d2c67d0c30ed6432a85fd0c30db642fab68c52902265b42ae7d30108e14cc62bf95cf26621f121fec5d10bfe0ff436e862ab19b125cc4658cb80ae0224c5bc00901b15826b0498b6b19313842758402b18f06243d492a7287a0d32b05c3bf2c1604e40de41438a3e13ac0a18402809f149402758c5838a1aa2486c79306e605ec1ac883b072e13b448658c38a320b4ac60d37524d611bac5fc57106b26242be5c1032f9562f6294857d23c5611e3aa87510b9e487cc2344878906121c1f780d4b17714d43c458b98e8a59f439f5609b1723bbc1339608b17309a41358ee6b16f40bc76a826d2c1162d68fc94f6b0074dd48bb9802a39b128c8e658b38afe1e743e240f981f20452c58c4bd09821d12c57c37127bd61e60e0812f27f95aa624f96a8af671934927c085249d515e1c287a68fe71274b5444e3abc60c8a234c4e308d21fca3f3c75f0fcd11be238846f09d2515a906c6b924191f6e24b9801116261e4bd94473834a068c27584ed0a8a151c23993010fb562b624b987309ba62ae4589804b15304bc0e081bab14f1ea43ef58a5804e1744c51c3fb0795628613d9704ad130c64b444d159a2e345424f8d2eb13f0c6cb16589d8afe1cdc96a589b8ea6533ac4cd36b14d944d60849134b12f05d41d7805b04560812c4ac56f0b31624e3558f20a3830bbc2df875b2381624608488e489cf0dcc273588f93825a960998757062a5a92273d26b22ee139ac02c1a503461384c025801a6ea45dcc0944dd9072600497f84dd08e15ece2cd82d30a6e5ecac46c56d0b3552b6065917726ea4fbc1b687e50d4e52b2c45c4972e234fbc4589710b113005400d80d4921f1ce4293890eabcb5794191588786ca499ab60c18b2d8160ae287982aa9831d6ca6054e18a3a5382aebc4bd2bad571600f95c4a8471444a1155a38ada568a9bec49326f94986adf926091e707544795885861e0ec2c41c705088e1bfaacfc517093a032cacf5881886219d2c3fc737254161c62939870b0fb1c443a2587b91625b4e1ba96d2b0e31cdc639528789ea4a1ac36c3750d5a61b2b22c42f0f4659a4b22586b869a0bdc30791f6ac8b1a5c2539645303e1f342f9980698bf12845368c5f05a55b4e8bb96d330d55c46065849730e20b4c29d853709ba068ca379710af671384bd956d381925b4ac3cc53b0b355ece06597b308dd61de1b780c90575))) (q (ReplayFast.packedGroup 6 0x3eb40228e4b044654fc7e98f55840e3f7a394c20b0bb603d41328fb504b23e6c3948f551f3a3b0478b8fad008a392c111953f1fa6684c7ef4f558e52082c2ed80f504ca09647d58f5533f93eae7da8fa89f37176c07a82651f6a0a84c0b820b0bb609643168f9b1f3a3b047d68045044654fc7e9876b1fbd3e6e7d48f55846608847d78ebd0ed60114a9f8fb89cc33d5473082211cbd3d5611582351f313c5e12c8f9d1d823c5c01f94e28e53082c07a82651f6a0a843948e4b1fc208d47d44e4b84b2397c7228e4b1cc70114a714729b14658f443d45ab81ea098c7fc42078ed6176c016821f0796220444188e911961ca433e85aa81eb3f0c7e09a151f8a67ec7da8f9b0cee096473780f504663ef207acfcf0bb60fd40f681ef000e012401f85b30bd63d547318fc9098e470c43d885d1f9e686410b8fab040e0b7c07a8fbeb4334a846034fc3b42a67ec7da8f9b04b20bec7e181ed03de012401f85eb1eaa398cb498fc9043e051452c5a1784b2579c75f4fc39f6a3e6c33b8e6f1f6a3e6cd0b8fc31f7a08dc7e49a15046a67ec17d86771f9e4a343d8876b0f8e3382d0bc20b342a3f142ed99fb07ea3ed47cd867704b23ef4737995b329608847e78fc91cc63eac3b59a118bfe68428e1c037238568567da8f9b341b096497659fb9f6a3e6c12c99fb25da3f12cfdc6771f6a3e6ccfd8fbd341a082c11982371f9217441108fab0bfe398c1fd8fc11cde3f3cd09c76b342318b44639a0f90fa682ad06cfbd1f6a3e6c12c9a0d32b63f22d06cfb51f360964bed99fb1cc63ed47cd8259230a3f141fd8f5503da57ac7e784c7196215f4ae55a0b805a628ad04c5eb2a1d67eecfd8fbcb40f00fc0f659fb9f6a3e6ccfcc2592bb5043e88a8037098e043ac01c23f0589056e02c815b010d4b860449009802202fa800c22d25c13ed612f8fd09d6b3e7c12f8fc09cdf0964af595410bea54fca87820b004a013401f8eb5300639bccad8221046667e480090091ebe3ed42ff805300f21fecb1ec84b2c7967e61328f551f8a3f247e08fab07f662940a280531d9322143ff80789d6b082c12c8eb51d823b347648e4532b6088411985db1d963af476183fb00a605143fec07933f61ff275fd9f91d8a3afc1318eccb40b3e6c7d382631f415faed0282692fd568167e5825b1fe939be73782651cc55a6601f9698b4071e143ab875105b56806d008f9b04ce3f0ad00c26104ba3e82cffc5c50e8967f6c0b862cb3f721f41e554c784661e1a800d00907f64002807d00f298e4022cfcd9f91f9609847fa59f984da09947e159f7a02a67d6806876b1fd92066c0a85aa821f206408758039fba09947de579f819605ec05b80ed10162034c0188292f3d5f1605b8ef4a41f53cc90797c4a3630dbc8d859f380e60c0424f8621073267c64388887256a6326c6492f6a613042498459ef82f653ca910c791244167b60bd83590ade20cacf5d18509b167a60e091acb3cf0dcca88446f907a246441c92ff01961aac23759e5b356678e89792e4aa0314c43ab83132a01678685b81d080df0af4b7f8cd480db01bc03659dfa2fa5952ae5c04d2b9555fe1b4957eb3bb073c0e6812f2821676e25e8527061e142c17b878d0c0e192446b59d980e6124c07559d7a806142aceac30d0ebe0bdace9c75327221e74a62872f0f1a1f2c33188e0b3a30f8c2498470a80b1ae4a0252258ea64892ce7d42b199d5f86bf08398b39b144c9d3c7230e964e9a41dc17b10760e5c276886d10de49ac414937b0fa9672e2b799c9816e669a1c9c3550725671e084831e8f8b15fc25e87372c3611043e259c586e64e32ce1c723280d67063a99470b37f06242b357f78ae65fdab39c793288d4fe618094692ce5227e44f854727f14dde9bb8146aed315dc2919768b37b02cc3f4887b079d66ee2bc84a508b566e62b98109032966663269998a873124ca144143a872040c0a381490ed6050acdbc57f0acd568e0bd95a2a9b714bc2bd85a10e6e586ccbf98bb0f0e1d542f4844729b566d626f8598b3671604cd8c6a3321966be06698c0af1f5e3c90359ad810205cacd5c0c92f7d66a61a3834d03164742cd3d8dd0b3560961cd80ef05f66092cd2c0c1253e06f2cd1d4f322f255eaae0c0b72b8153ce1b794f2af0b01ccbc259a1818203a2ccfc125060201facced6d3101655eaccdc531277166662988426b32f11ec36759958bea5ccc1a395a70e22213cc5c40a5825e0292cc9c5f52e65103e285840f02e95f0e3a997c322c566460ef81db05dd663e57e837515aa497457858a38baa628acc6c1890f520e1c1a645018a0213d428384fb29fa090c2078652b317090432959898e961f62ba7c2031b5a5d3ac93c6ad324e5f12b5bca6d09425adacc3c57d07a21162cc2d0eb20fe660e1519060b30315c4391930ab2ff46b40af975ab2fb1d5c18a8535112a1e242f3987cb2f70dd4972912f29f165e60429150b2ef188c3725275a4ea4b02cbac0e10291228e24c88a2b2e7077c0ee8350b2e305bc11f8170b2df04cc17b817502e265b602d96548fef03343fb596b8d5e330acb0d961175965a64cc89aeb2cf02a406c56798b1e59e28bec13122f96596132901aaf6316ccbd85963a11a32a2cb0c72317495e86b6e8cda98e31ab435c8c70a4af10bc9fa848709f6063499b521186e605ec3c9835924ae) (q (ReplayFast.packedGroup 6 0x474af7c007316d544e02b8ed301b1392e72583c32c355336bce84df27fd392e2938e4a990f321c12b85c505b54c66b5f82daa29b09148a6824ca2df08248b752e78b024cda968c36d2b291f163d187c4903b0bec40e8146a4af0484a0840a9815230f2894c7370f9142a693598ae815302a49684c718f3a44a253ac17b263123de8c59195010d11ae1f184910d5611aca2548f5a6ea5332444c0730c42127c97388f511ee222441198c888f3083484a40a9989a02a423c8a7518e24206297925a98e302a45334a7594ea299a634d12f335529d657f93a52bda30fc2bd8b8906e205eccd5883d12326624a1986a718e21e44539c4a524ad11e662680a914e6312caf681330a5e162cb5e875709660b2c3e88e0b0a1611e486486ad189129ce53a925114e60e34c3886a894e729d4b5e848d24a228a416381c72b9a29cc854933a83af127c94740a9989a02a40eb4b8fafee671c476c5df30a902a60548141265a494462580a91fc20c043a5838d0af60b2cccf8c69241a2e3a440c3031d25075e6268c3f0282075c354888130e20dd4625874b2d8a23b440d908106062ff457f837706ca05ec3f7952d1891420629093892f961dca0ebd1ad0282075c7ef40a981521ca461f40a9871a0dc405482cb070642ba054c3710af6162c3d183832676062471585670152544c1a6908106a60dc41c690af072e0b14436926b2b9a312c180998921a60a8c1149062ab9b14b4acfc7570c920c4c3c6447988f21b3a947c371232542a635686d50fa2567c61f8371251e06c416590f3332e42a2acfc57b0386169ca9cd9972025545e081982eaa170dc48695493838646b2a44c75b05ae0bcaa3ac30d29bd497ecf3925ea85f0324a0654258a5a61ba969c49925a54d7e37187990f361a029aad26b26ea1aac24c96baa65b0e340e3518186d64602969c37325a502961cd839705f60db405252d38d5611bc957c0cb08e54a3e1658fe0a4071ec437151b3a61e1f5a8d2c3012611463e3a5920ca26b0dcc72f500b8e4a1c74a124c41a5b23102802c6ad2899400e084932c9fc704247efc1191ec53f4e967923483af075c57f454187c61aac065953929fd13be9be84ef0a8253fa7e7c51f25a53f261b78e5e9f8b032c24983e3024a524c97b4fc38af263c27e0d5c92a7d3efe28f807329113ee60ed81d9048d3ed68d298b49f6705ec25d9203034105de0bb83509f5702742434f9b84625932430c58110c13e667d9821b1f313d5e065959f30e662aa319c7550c661e32382c7550ea21c1ca8587049eab4a3c0a4479f8f3e46ca7a9c03d28e93c5e1b2993a9d974a3c9af4ec78a121e74c6b8189070e50443f183510d86639cb294eb5802e008409f909e9ce7149c3c64e6f80e60f8c066849301de4d542384e6d833e22c4735c4e105c139963a996672a2e1f82731c58f1b5a5c942ae94c29cc30b946d64e5f82f6145489a46c18afa1b02725d61b0e6e15fcaf7942e9c8b080c6d686110fc919562f3873d0b7e1952474d5d32bd61f1a440c1c317111cb606598012ead1ca60e1925c8b5f57acae581ec8b57146c0388497019a03bc405881126ea22dcae6428b89664f2a103c5733121069e0bd81a683af042462240f5838e46b2079c57f0f3a4aba04cc48701b501467da8fa900a268348014029828a00a403c405181ea09947da82590b56014404c8fa901e63b04d048fda81e708cccad828b1d9502667da8fa9013200b403580510b56176c07a826504b216bc7ed8ecb008a54fc10384510b6e0a2c10582211f661ca47f1872d0232045426280f3079e075c43d472d80d60f24b49968d191e0fe480280bf089a0064112811c8e5303ec8898115065652ccb9d420784b20114a9f900b1fd201ac1e48f5d02da051426399f7040d16be07a826504b216bccad8ec08b5f0964d04409980a216ac07a826504b23eac04c8e651c8a59fc736409984b24eb4ca58fda80a316ac1e480f504ca3ed412c805107ea0fec1fb85af01321ca4396828b03da00fc722472d846608e473247299f3a397c1d398028b5f16bc7ce8ebb1cbe010c05f94e31da63c441508e608b5f0124aa085af1d8239947ec80bf089a004400c8089023a058c94c45afaa820124ca58e451cd602fc2268019023a0454112c5292531026602883fb0b563ed404c8f531caa652c7ab40999f6a3ea402883fb0b56176c1e480f504ca19dc7378099098e16bc7608e651fa60a2c3b5820b044a3eb42ff91151102220c47488cb0e5a19f431445af8132185cca58e670ed616bc3c38ccc8b5f15f426d42079512463c54140999fbe652c73940518b5603d41328fb500a202647ce828b1d81026602885ab01ea3eac132825905160264763839d0589026614f82a7054a3af476796311d51014607a82651f6a09640288025005a026473082071d76538c1508f10840f02647308265046a0a84725409984ca3e7473282251e2e0a847d6405181ea09947da82590e5216bc2ff80511f3a3b047d6804504460894a9f8fd31eaa3992028c7290bfe16bc07a82651f6a09647308051046608847d78ebd008a54fc1038fb880a33ed407a82650e52398c2ff8e6100a2026410585db03aa3aec7cc82291d6a0f2c1de887b110a1fa43ff80f300f205040a291cb1ea5398e7cd8fa90bfe09641108ebd1cc63c4a7cdc5ff0b5e09647ce8ec11e2e) (ReplayFast.packedGroup 6 0xd943e349018e962404460496d86e266024a5d5ed31a113262e385c10d9a5bd225ac52b0786003c1e28017294e586425a8421038a021a0d3c4c912be26bc4b6899512fe252c6d589f30ea66704c5389fd30aa0db43539a05024225140d389e49b5726bc91989bf129725b42bc894a93a70b6c990494b929626544bf80cb002e132400e80d712da26bc4c087d1132a171c2e089eb0d921aac7a7494b935e25b4296899531e21684c68848d13a6252c497817b024a260489f89ff0a8227d24e9c93f001e25b44d798f10042634408b852d0b42123400b84c9003a035c4ca817b0fa225b44d785c70b82260489f86c913a624c449685410242670c49449d38196145408494951e1e1aaccfe497f9b5626bc4b689d3132a25fc36a89fd137d25fe2c5967b266a24d450f9a052b9a27ec4bf82fd1f8936ae4d7896d1b5626044d34daba5a6265250ac58b078e12fc2bd946c93a726bc4b68995001e008400e80171302274c4fe92d313c127f64d785c70b821d4c36698a692e705ec0d1497186aa5e7a2ecc49908dd1326264897312e20e344d785d913a125ce4d789730a5a605c4bbc981192d25ce4d78973038263442969817099226542e385c10daa51543648f610d56003c0e08021022e3e544948db7128525cea4f89ae92e326bc4b689710a5a605c4e14971803a005c06c9a3692db13244d04969b18238824b1c9f306de5c4247dd29731991f3e45e847701d51e56298842489bb033c35c837509ba11ca2ecc59124ba59ec0e744c9932a26bc2c9896d099217643e7879513fa07344b189571cda688c18d84970b82005cd2189fb1eae23ec1b6812113c21d5c17b94cf0409258e3ca89950d721f6a3cac593099217643e78995092e25dc3ca89710d5627f42cd99af11611f3e91981cc8f2b690c4b48517092e033435c99d126ea22c4a90979d12e5176600b801d0992035c4ca800f004203346d5967b0bb204844b18995019a125c2c9800f0042007400b89fd281625d22ecc9950992033400b801d01ae17046d5967b04123c4c2e396a70da63c8435784970d720ab44bb8a1f1eae690c4fd44c9932a007400b812f099203649fe44c98a6a0f1c25f96ab302e27742ec8535302e68244f0448f8a1e0d6424b859b117a21dc459924b0c5e22c49ba84c927da1edc3da80370a861e5c3ca85db334a123c23683e52a111ad61e1857d25324884a9745d9ad62125c2c989fd0b3622cc92588b124d6164429a812f213e1d24c0b87930faa0db4cee80c10bb20f0c0078021003a005c4ba89cd138615f4c9692988bb31e4c24b859313fa166c458926b0fa61ad435886ab1166492c1dd800f0042007400b89751236270cd1d88c13396176433f871f0f9d25b649389af142a005c4b6801d314668fc0078021022e005c044801d138a25d44e68073342928564d7896d0a62690cc0b8c970a36265424b89af0b2625b42989817142a27f417088b1039e48cc4f086ab335d28564b68531302e003c010801d002e68fc08b8a1512ea36de08489cc942b007400b80d9132a0334785496d8b2626540078021003a005c06b89fd347e072408b8e550a62690cd22893712da042450a8db70ea6571c75a5a4581963c8a72ac51b092e0b844589177001e008408b85930392005c0448e55024a53fc47d817b128d39564b4893712da01cc72a5a438962486a72ac1091ca953e61b694f8b483033cbdf4a1592ee26542e385c10d9228544b85283916620a49415a3f8786003c010811534794a0e941838f269568f62be967cb4770d643dc5a39824a05eca7f5a378312562a736c56f02f6125c06584dd300239b2d1ac01d002e628ad19c8b131854d2e2b7934ab46326542e385c10d92288c3558f94b45f1c8c0e29014b45b033c7a74f159e263c541518f20b45724bc3918932b453283c3918a22b44f27fc3918a1cb44b1c8c4fc5a238d5e287aba2c72327450a4629583c3001e0f1c1e2801d0af212bc22d841f0842116405f974504860a4484e497d81963d4248fc97d123d68862be969cb43f12c434d9986b43b1c8c4f35a1bacde5504b5053a38f6e492c9d1561987860f1429584b52c3163ee1e1800f078e00742bc925b227e12cc29194cb08b21a6c05f44cb8712132c09d98fa92fb01cc038897cb43303640de5a15821239729c4c93300e627e236cd81713a107860f086d892e70f0c0078021003a005c4b6961b12e527f69c4894d0aea15cc4fe53898ada4e22d09c21320b94e262b7856b2711682609796a6b40b12d490d59fd930244fc4fb59fb8af64e66296939893fb0f0c4fe4f619432278409d99c2942b1aac7b049fd942a586c4fe53898786003c010801d002e2524b0d8952a5234a449c459c38eae6152ca5c7a32a5d63461e1800f00420454b3758b78a4e1d5c84f58b58396043208fc4b3023d62aec57912f29e5628e06c933aaa5f16440c4952eab8f571cbb958918a32670ac39c00f00420474b0e586f8aee5a72c2ac58b0a5a427a78bc30f1e2d60be11e98d0afd75facd0258178eae164409d909ea4fb0dd493e580b91ae0bdac01d8dd05c15a5e2a99696a1331e8c84c55f9abf21fcababc23102e95cee13f95eaad8b15fc94c4fbf824a3efa344c6950d11470e8ce929a8ba7174c1fd91c2ad7f14b43c256bb8bea61f2b49c26f2d3108e611c9700ad1b1444310980aaccf))))) (q (q (q (ReplayFast.packedGroup 6 0xf14c7d8a1d25a6288cb3c89dc896b069c3b184b5127e01b44ca89a10ee226fa3b1d335131513261ba93a0896b172c06f85b9034e1d9425a83c30e7a59bc081986f0aee148cc7d84c90ec61682496c793024a65ea3b1c5c70b821b2449f806d002e067400e80d702f6037c0d38995001e12342578089019624b43b1846f0d564e24728476392621d8c4fb492d93f624d43b1c51d091d11be06595cf08de13aca7f44b587865a8406f806d033a26542e3801d0b82005c49684b501ae24bc50e80cb13321d8c51186c9038a624a4ccd32b13b924be4ca81a700da24fc496892f002e067400e80d712fb1c8c4be492f896a0f0cb50817b13fe12644e6932b30e6283c497846f2e1924b61e196a100da24fc06f81a7125a61cc4e683c32d4224fc0d3806d01be24b4c3989dd034e01b406f893f345e24b61e196a1133224b47878c6d13e926661e196a11332003c1e196a10042045c3b289d531f65d0c4fc8933143a04243108f9093f3003c1e196a10042045c3b2974312e224c4092810927b63e2c1fd8f9093ab0f0cb50876531f627fcba189718c424422247c4932929037e4b880df091e2746cd98c3e891f621c247497181be123c036819d132a007400b825901ae2744b45897093a3621c4a24971816e032c75940df891e047c06f49638af6169ca2e891b8a5e071a480da41225e502a06fc01d00da067400b80df132a0e340ce992a89bb13dc95c448f8f5e01b44ca848f09ba240499a89d113aa250c24c8962920324042478a11129e13743d7806d132a246c4fb849312c725c448ed9b30151246e89f8a109203171c2e086c909ba123c03681a7132a24043558a19227e01b40ce81a70eca265400e80172e8627ec31080d701963d32480c901143244fc3b29743220e27ea480c74b06e655f448b921d255d137624784dd034e26542e385c113d627a424a89f30d921aac4f58765227e2794ba19106892b4cd44e1448f891e125450f88a7a66a325a24ac48f09ba01b44ca8495114e4cd44e183e51285229e4ca849512c601b2247c4dd00da069c4ca848f0fa227ac4a788bf11625a54cf347718a3205ecc4a88b122ee690226ec77100da3b8426e8994912702dc07647718b8e170477086c906ca1e8c03688930ee228642bd95ed12ae1f24c6889350e3231b45074893942215ecaf687c931a224c44a7871918da27fa3b8c9950d5601b40ce801d002e035cd1644ddad2a1f6a247c49509b90f962b780cf06de3872036c06d12be007400b98a312be062400e8017091e0f923b1c00f0042045c4998953143a281c0849a308d6b1c8c98343e587ca270a247c0d92b150f960d3895f07ca123c0c48a150d691c86887909f21f1123e4af848f0e371424a3b46b5925227744f083010a420f0c0078021003a005c4ba91a512021dc44e6448f92be007400b848f070e0364a08459f860224a2247c95f091e167c96289c28b3f070c4e1448f834e1d944af85910ec6148c295848f0b3e0f94007801701120e344af8189142a069c91085cb0eca16e439e89950786171c2e086d30d723a94887910121f20fe4787448f834e1d944af85910ec6148c2868189142a0f94891836d13ba273449489e106024e9a1f2c95f0b22069c3b2812f07ca01b429793a50ec501b6036895f003a005cc5189d087cb38844af43bb9126244c235406d92be01b4b5881a7003a005c0c483790d6a036499d848f0d6a0eec1f289cc8d6b36ac1bc81a70eca007400b80d9282213e423446b1ae8e136e08a84da891f172c01082db13321e8c1b2834a88d30f0c0078021022a5d1c26c43e5834e14640be9a3512850eee00e8017314624a20bec109280d01b64af81a70b221d944ca801d002e3954247806d13e605f44958dab128a4b04458926b0d723d82036c5931caa069c2478dab00da288c4ab8359117e22f443b83bb126a0c041ca836d07ca13e40e7912287cb255c45f8dab14460d64459924b0ada1ad21ddc1a70b221d9400e801702fb04bc294817c80db123c6d58e55034e16443b28995003a005c48e852500da04bc0bed8a30ec501b603688b1156622fc4a9406da4d61d2c2c987650a3216442c281cf24ba37543b18121114e27741f285190b0a0eec0078021003a005c2b687932f3a513445988b50d6225d448d8929249611a495a88c123fa05f40bf871b0e4201b248ec48f1b56069c48e93ed13f136ae2bf994a923b2654a2c81a6891f069c6d5848f0b961d942dc994b0e7a39549fe89e713e21c8c48e53fd834e1d2c4ca93fd28da254a9fec1a727db0dc4a154dab891e54bc3c881a7329639544f98a23345236ac4ab491d932a171c2e0891c891f15a472a8189034e1d944ca800f0b8e172c010801d0b8216e400b8db70e7a123c9fe950912a64fb44a455098e9651b645f88b124d6502e35c83710fb14ff64ca81a7031239542b48db7091e172c3b285b90e7a171c2e089e713e24fb6391891d8da61ae4887448f93e624745078a233452255c910812f091d48864f98a0f1446255c8d28934a13f131c7ca4f618e9651343ec837113e13c3ed1289f49e176774aca4e55a66a250c99a8e550f5254bc2be89cc9cab1ea4a978569034e14642cc88b30c5e36dc99a8e55263a277275ac06b01d539564948e21870e062400e8017025e68626dbc3c7097e5aaa6d5c359244d27f635c944c92ff) (q (ReplayFast.packedGroup 6 0x65ae12b80ad031a159aca7ce1d04ad64b61638afe829715fc0a553c58a621d4c9e2592b863223843c353fb8aea4feac81c3a91fc1521628f8887256a5214200522f870e48bac74c05708f66382b2bc6d72cad63962ed80330795638605380d8b18f17c41419699088e0a0c8c89185046e109ac5cc5d7043a4442c5ac72f0e2d62b6c5887849f9701447668fcb04ba3e9ac51c57d266d624e293850ab0e715f49e358558bd608dc3294ac58bd608dc3284abb8ade63840c9470b8e162aec287851515895b7e66d96df150d612629195a8aafb55f432b56a7a9c6001cace537da6fa53faa39c2051fe7001ca3949cfad4a273a7d8d9932d4d39a67d88e691fe54d2e0fe82f6a49349249a5544580125112c11c1331f6a0be2c10d1f905f15c66cb19718afef149cbfb5811878a01b49df86c309154f4e7bb86e5075a4f4abfbd7df0e721e12be3c37f2f8d5d1e187974718e55fb6274948711695a2eb4582f8afbf17a42f39298afaf0f6423049d9ad4a2762be3c30f0f4d5eb62508c96abf357e4461c56f11855e7e1808a8aaf270abc830577f8ea614b40f197478bce1e32ba1cd6703822f92b8cc74121d95c4629191e2ae1718341f957098a52478ab5fc7392c014e5e2ba87910aa220a49258197272e1edab53c84f0bea62e2734c617042e08443c28e6904723e82b4fc16902be478ab4dc78d2c5a14b40e55695ac625c2ab47c2932aa23132b45c3110641482e18a920aa8c312942179461278d5a1e7da82f6ad075a3c9ff5681836207329c5c54d0aba1f2a71ccdc11c72131c71744bf83ba130425f938aacff156c25e854d2322104422f565b83ba130425f86690be2173a9c5c66927150d760c8835caa2b130425f9514ac8b1ec47205619848e11e45fe55fdabfa20fa42ac85504a157f64288ed6abb3605431555cf897a130c27f84f1326d571e11d971aab1712f426197e4ab0b175c10885ff0c5555f62f48420aa972c640848ccaaa5f312c3918c44aa131bb4a83c6630d9953763b58c0ca98308acb2654af80861f0a9fec7c127f9525601d84bf09860274bd6546d897a130cbda54599b7605146c650a189e25c22834d0a120d23b7c1318ee6a0d309b41329068a1433bbc8378261214149061ac9240a80f05ec3c999e4a7fb17b4c5853f985fa30329edc5b30b6a1b2a9dfc017003a03529d4d87b223d0e2e18e838b0f194e9e3919102a7435e245d7447f8b1a13ec23f8566a713258c0e653498026006406a51e18d9647dc8f0530d874a06c4ca781c7039a14bcaf8530780125762300c601239d0e2e3ab875307154c061a09686a5b70fdc4cc4eb79d6e3ba2957c5b50b66158421786cd0fcd4a9e14382caa45f0624a835221a4da513246cc37311b147f61c398c6a3e70274b8c51b183b66392787c5811e1d266601c899882fb143c0be448f8a3e123a7abc4931ead46ae09999d4a3371454ce3516d8bb6640a891c0cb31592ab62c08aac91e7099447943cf8bc60f3a883c27b23553f4e0e18fd2a2031d4cb5f50ff8a2a5fda87cc43529b908be117965aa13f1c34c744dd5878e3752511c7ab144504363d7810ca12b5a6c0364239807e08e282cc2812cfd415614795fc921f15f4487502da75201b2812c8d70b7a474a80bd7f923e53e4628e92da9f1766448cd4f61877a552a787d6812c893ace24c98109ce71264a574e558afa608a728c513261938862be977e955b0d94ac24aa995522ab270ec18d22d923ce32f88f29bab61240364c6d8a2e5f7a511c75b2f8d287ebeb97ec8d2315fc3484a1d809204521e7c039079d28563e9930133a128463aa86092c5927fe2d985bf0eaa18e4739874493f305ecae049f786aa4d224fac03b29c5279e5468109163d27763d594c093ab00ec8f849cdabd667aa4e2c65f012e21ec42882509333178cac681d0932b1774888497db2d6336a4b8ca87151a2a2c5448a7f15020f8cae749358afa6082363c6c7219524ceb4f84b68da324cc3689055126724cc7418217212924ce10a82131d1511e64998479204a08548164933a02e415410d905888f3084423c49319d26083c81c492f8b6a67fa495c5dd2c5524a678090ff04d641223b8d80919691d8e2db93be8b3f15bc70e44b5a5d21424953429186de2eda0d3c371245d037e1aa8396816b15cc05a810b032901b64ca81a700da037c49f817b096a0a4445f88b122ee1d8c2cf89f08ec7069c49f899500da12d414888bf116245dc0bd87630b3e270a3b1c995034e01b449f84b5052222fc4589177266a1d8cb0f89f28ec705ec2cfc0cf2f250a460d3806d01be24fc25a817b05221d8c2cf89f112660c043b88fc9140d1dc64998521078659bc08191b08b3f12d4148859f1256270c4ca81a700da24fc25a9a39107a24642c4933513e5167e0d3806d01be24fc25a82910ee2167c99a9221242223341809a2a8b3f167c494930913991dc60d3806d127e0d642ba80df096a0a443b1817b078659bcb5081030e32065c466882b11524ad49fc8929266a24d23b1c19d316a27a2148c9a1132a069c03680df127e12d40ce87650b9600742dc801730de1cf406b829113e225f44f342918ec60d643b2986f0a5e63ec1488c97344e5a0c4668a1e852363ec06585cb0eca16e4c37873d0a5e4b4c24c82912e861dc4b419a291ea11dc64e689c50e4625c23b1c52f097e) (ReplayFast.packedGroup 6 0x613e649830d02660ddc3ab82f7328e2254cbe9887155a31ac48247058e0a1e1a616cb15185a2a0c6498593309e61460e7925cb09f4cd46688ca3338a2e92a3dd38309da5772992c06b30a1355e4599894985b4c945418c9328f65e0492e933b031204ec61692c1116249ac0608ccf199a513435386b92bf232f4c048cb0985b03041c6851b34a630b43c9979d1166492c6ab83630d52614c6654d578a360304d298c2d2f3a22f423b87d1061e0ddc3ab82f72fa6651c0608d57309e07f4d2a980931096956365866b30d5621665896a91995613e03080c12c620814c04861314be4fd424680ee9aaf01841bb838d00da5674c70834d0f5a355c35480b706b63bea6abc2d71aae07f415e85cf03d60a4a6abc061061e08142d98609310930b66b6911d0d5a12847f395f91162630403580711a86355cc278c2cb4a70c3c3ab80c124de57e465859eb8b6662163708786a8f7324c992947b33d65e02a3dd23319a2333c93e8ba4a64b2a0c649932506fa1e8c1b2818926760d2c1a682d706ca1e8c2c092d533fa4084b1398850e854c9696088b122ee4c94d29947b17d1694ea0a8ba491cb0dd447259ed86de67b2d28d17729e549f62b7927cb3e357042a39852b37b112414e591b86c6635aa4bc0b703255216c438abca5d31284c3d859a8e370dd4c8d461d8e364ba2083c359073621cc4088871256a01cca4b92f7028e03c4a42861d0246049c08399bc8a7f19f4808453d8a7e14f29bcc6ad26f1603e35c8a14a92f01cccf897aaa2f3127c064980f22f2504a7ccc6571f3114f629e9496b49f1ab43578d64b49b14bc0e0812f02dd659e2bc933688ff018c27d856708fe659acf0d0ad03623cea1e7d9e1079d692eb378449279569262c882db30ae1c54cdf5a47aaa20a4c4c15a45aaa20a4c5fe5a43a6763232d1dc0452e3568d6191914cb4632a2c1ac8a2ab45f41f480d8bfcafe75fcc53e5a2d9d2e410410e90e6b4573bec874826520fd11e66fc8478943f287c64c53f9943e2a249fc8ca8b45337e45fe5a25ae0a54fc3e35a239d0a096c73f5a198f460d3ac21d0a730863bcad0ac553069d40be839905d053e42ba6fcd033205e37e484b95df841a41729f1d033205f3a3c10c9096a04f429c9f1903289070f141e3848300d9406e81395df205e098c80d55dfa04e09a4aef566184765982d02cc8303e153e6092932721fe0bec44d83b122ee53e2cffc7030c061c1acfec3652d0967ae5d28ccd0c7e2a0a765c17b024a3b2ccdc596582325fc4cb259e58b6616d436959b7897a66dacb2d2f12661611e29a8633243e611cc5d4163861a0eda0a9c1630f86054aca4c013000e0472c80c5293201641601f93ad2a7e1e1ac80c57f25da3f04b625539826605cc27b82f2a3bb3f0494c4eefaa7240ca76fc6630dd2477276aceef1daa09accb24ed59daa097c76f539fa73e36cac6ed177335560c628c80b729d55f0e38c8c72abcb02dc5fe55738032002c05f5539a0e60974779552384d63bcaa6bd465010d518e0ae803d022951062fa950ea4f713fc27e82f2844f089c9655261808e64128d7c405049946ae2d99440a2a340441d590c69f6f48cc1bd865123421d743f24faf8942167a7d2c6092ca23eda7cfc37f23553e667cf8f991f5d3e7e7cf8fe9041a3e927cfc211042a3e7a26ec4dd24693ffe38c93589ff70de41d94fe78942548c88e4fcd8942637488e4fb7826644cc8a886569e4344bc944418780ae036c06c81872bee1e0a78acf21055e3c52790cfcd1f6e0a847904e3f9fce3fec3b58ffc987306241a64185830a0ddc15e8bfe982b16fc8d74c07ada61ab446d86e296fb0d1cab9834c90d31e8c3bac58130611a7e484882f03250d765c28375187506e65bf8375186506de2db81f2830b06141b183b2830b0b0415e83a7074238fc1ae869f061e5f0c8b196490aa606dc09c81b9030a154429693f12b4e4c8493098e123a2680c2db85bf0952194a34fc35d235a38fc1d083a705820af443495e5267e1a7c608874106ea1dd4603925d16f9301e80a872318191dd692e8b848d3f1dd41d383a106ba46b42bd87c90f9609d434f87430e220d1a3bac3a707420d7415e82c11c7e21a48d695e5267e0bec2a8856518aa49ec3d1998f180e1dd45c1837518711dd660883750e9629045c286590ee921a6186990131e221a42a896490fc21f8c3ae87592b4e4c846ce82db222612a4009800b0116535a1aece3f07420af460a830d2d6259243d4974f06b9305671f82bd182a3ffc608837516e9401e2bf913c9fff4cd49198324982b0e8416082bd28c6565492e8c97182a305c25086ad2a72401a434d5f70aa64c421aec3a1074e0b0412c838d1ff23ffc7dd829f055a0aac7e890131e4609d4137827320223ea476890f5108a21a41ae8f63329239d40739007332e518c9895835826260d2ceec5610fba122aa02c7a924514f660669404837706fc09781bb27b149fe3d4927eaccf639cb3353e9879260aa4fbc56f13ee037cce5817927d1675645a88a9116618bc28b982b07f61dba9f4c0c127d1671e18e99c7296d1f3e3e79520b38f05b409781cc9cd7202c4089177116e39ac0cf506f8a5a57c2777d02f20de097477753b18ae21e4c180874b0e464ec491c59c3872e21b443a926b252e5332cd7c371261e5002cd2cfb505e96606310849f0dc9))) (q (ReplayFast.packedGroup 6 0x1db612296e50a82316c96c85792e3a1db45db92c5346e13e406085a3094a340c68292690f2633c464b99a519ed1db612296e50e522e92237d2bd24e25132122d6e50a82316c96c949f0af2067423787af2bda1e8c1b293f30f9666cc24684a5089e02a476880b716b209145ad446fadca150462d92d9293e15e4b8e87f10a5e168c24684a508de2d645ae8b5b16be2d045a6876d0f261d2c0658a1488df1f0c6808d051a0605ec64b846f19ed1f0e297858b2c3a0c34099837728ea00f43a0811d0f86004c16a808b30460bbc3b08231312e0d4c1b1892d199a0dd471f492db39e31ea3f8c7f116291db635386ab0eda2d323f8d6e50a82316ca4f85792e3a1fc46b88d6b1ae624b455f47f195065b942a08c5b0af25c743f847f78f26642a3f8c17b19961fc46684541adca070c5d296e50a82260466696e50a8212cc92284f72462621c0e287f7146a2d74a8d8b5e8e0767fc38187a7085e44ca3fbd6e50a8212cc922988702f613dc9189a63199d150655e96e5038a150489f81c3174a2c9ca4287f71ad52c9eb7281c50a822af489f8ee1164e28d45ad8b5f168241bc039849f169a2d5e355872c964f5b940e2913f150645e46584abd8a820d94b7285790f461f2c34599b32042070c2c58bcd16ae2af45934bcd957a2eda5abcccb038a66cc1b285790f461f2c34590210b162af45478ee124d205ec3f78ee11a092af63b283650f461f241bb874309820b5ccb583468a835b940e28579071e69942a08a3516ae2d645ae8b5b246614b489f906f282e2d7c5a08b4d091a1e4c35580cb1f7e3f1493c8a148a836994b7281c3038a150455e8be31ad644fc3fbd06f1a7e354caa5848e8a836994b7281c30af215045f2852d227e41bca0b8bcd17b212341f18bb7061e1d5c3c686170fed1506d3296e51a860714547817b0af204946aa8d01227e41bca0b848d1a0a33c42a08cf69aab0494919837b0f521f8489f84f70e923504af8851f26fa35526a1d6e5038a613c560913f22f2350ac27d32b038a613ca038ac2b09f501c995913f309d699664996e5038a0e3c9959a65146a2d7c5ab951b16b96996b72932b038607145d2817b34ca35b46ba87f1158169960bd932b34c769746685a6182f61fba237c49908dd697e0bd9a5db35644bc2c453df8c061e32634cc6927bd677e355978cadcb0e3c664557daafa109a930c0b71da11e9e383845924c2117a122cb410c425b9200ac52d0f4e1d4cbbf80150b86076c00681d90f1a194c0448244af1b614cbc6966c9f370bd47cd8894b39f02dc0e2852f2c3a51d4081806b26ff064c9bf80f0b36b429c1d290dcb34b1aac50a590b8aea614c99495c0b1ef1884c4cc3e30fed464e24f9192b09f45e46a256e5946a2b8c5a08fbf16992d5e5ab81c315c5577629a83150f1605cc7cd82f6aa3b0c543ab98baa8ff0bd4c278013040929b62b78a6ca79f02dcbd252e9810a671a957d97d3349494e38199ff226710c43695017b1ee1c1a6fbc74b2bb90e3e1c78b14997b49b4c46468186e21ab49ef81a701be1f5c37286e30e9a1d3c3cd85d10d011d1e0678746988b0dfcce04c2daa3a66aa1c7cc2d25d244cc1c749d18d0e642a1c7c56f192632f41c789d1266a494c99a8d271a5234ac69685190d5a48842cc49d193a21604099856f174a652c0c4933b070603046fb92af19961284c4c99cb334e0bec058901706ce3112957c7a30b0215bc1a999df0696332c351886905ae12843a199a7255e17cca3f4df78f461604cd982cb1c1642bc99b83710d9e35649e78d6e93a315bc5e28d271a524cec28c80c10b3222f42508477112627421c7cc93197a0e3c18a8757174a65f49da438fadca2e9499a87a30b020c543ab96a50a6a04cc2c8994b03124cec1c180c105ee11fc285993d1bee37fc1c783711bf635bc1b384a1339631eac9ec7a305960b341b3886903fa0d3412a921eb19b0dc41cb886d10ea49ac94b99b527bd5b9699a87a3062a1d5c099856f178a349c696818926760e0c35680c105ee07dc250859b334e22c405b8857187e0adc6e5c3672dc932f66e58cbd19464cd4929ccd106e2673c6664cbd99464cd45d2818919a20dc466688bf0e96553c458835324d63c3ca058cbc9b97164cd2e8dcb266a0c543ab853502662e9499d8383276a030417b82d700c264f410286490f161c6437085f324a60dc46ba9a5f2c1a63346a296711ab1697e1ac8133116622f49fd887708ee040cbb79825093a3512929d2531aea0d641cb886f10ea4fec94b81032c1a5dbc6a25253999e0d649294dcb862a1d5c29a813324ce372c319980ba99e4cec1c1980ab4bb0c543ab8133178a0e0c9da82f705aa613e29a8633299e613ad2dc36710d13b1e7639476b4b312c40429998b3870dc4ce15133a5d244cad2bc35526d9677e1aa8c44b26f0d6468153e1a57e35d2899d3e106a65e246514dcb862a1d5c29a836724de533c0e682c52266488c6e48dcb33bd4f86649933527c1613e1029651000e64da9f0cc93309e4f842b78ccb06de33443569511116229b29f0c17b1a4e34b41ba86ad2a2222c4c4a84e109be4f840d0584fa66a499cc27978934ab0d64667584f9a5a49f4695578184fa409a974cc2d25d25ac45d252e9b09e324c9749780b4a7032425099c8a5d34ba493e98851ae14ba62b7988725d235acc42d87b117d) (q (ReplayFast.packedGroup 6 0x354c3c29281132e670473086bf06da1b542c78d551ad60cb41978d6f2e925c0442785f5000e62c41f9994d1fae3f7476088f31f7935be38387a90b1e0a5c0e6843f089a37242b34d6ba8ee163c4b78d6b053a5c042fa800731620fccca68fd49ad70cfc38387a90b1e07346e6843f089a159a6aac99705f60e341b595eb1aaa47ecb04927717253556d1781651ff1354e3d494c333821b0c036863d0f021ba4378922506560ce43e38d4303de406c6268359214d350e14a9a3b053125ae3d494c30d7e1aec36199c131361d4c2c784c51aa6350c4c3819d098a354c937806d06da611c4b5835910e633147ab8cb89aa749bcb1698bb00da14d409996a5308e54549574d438f52530c3a986c300da1afc35d99c13136163ca3b895b308e265c4b5d62d0dde1bc4374863d24de62ec0368535071a611ca8a896b039a3fe4196812d2ec202f4a6494e4825b004c09694f692df0a54ba4829892d70dac0f7896b345247ecb04496b852a406cd1449678ea623aca3b86c30d761bc43778d410b9e25bc4b5929512cd35061e39810881b4934bce438b8b1e2f841c5840d192e34a618a96a52cf6515a206cbe1071610340bd87530f521f7c3538535098a34a40f1977f0f1a185ca028d412d7a12343729a5111b535063a987a90fbe14d43a285c51a5b57c43664d2982f60bec907440da66a13142068b9c940316fc5004d01aeae3e92206c5350ea6163c09793150382654c98884a90a9a154c28581b5081a599cd26438b97c20e2c1c69455039a13146948c9699d34aa4a61438b99d2143c5f08535071a15cc2cc88b711be51540e684a11a024f54a628fe10d4e0b343728617071534062628d291a01341636280da99d32f841c684c51a0a07346748d29b282488c07d8385241533a66828ce9071a34a4695d9b3059534a61c68d13839a3f82682cc9507124f544398535071a1ea43f38753025e0c5417b8d0524165a942628f0b23020b5468998752c7e1e2cce386e1237a599ca6485ed08f61172689c38924160b5c16a93b30ea60c5429a812f05ee34148cc93d52d4a682468983311a525774bb8976f0dc25aec8cf85ed052e5254b3c4d29a60e057408e912b03d26192689d98d1bf64f5c240967899d333a4bc48bb89a0b0e24097860f2c6208140de80670abe59e2680cb9d33da326a674c3591a1131e699487b497c30e345f09455038e527a5f0cabf28aa4cd42b98a910a1e1664458917733de291a55fc109071a073c2628fde940762fc6844a018b8a1b324cbc359175921ce1ac8cd68edb04940bd938d25064b02395c4c503963f7a34ad33517790a466668a8305221cac4e48395266a2eda148c9c90e560a441ca8be906e22f841809350872b0c0498b429193921cac5f2829110e50e4e34a86410e0d0a462a78301266a0a443b6839507261ebcc8880a8872b0c043b6993707291db63b6886c90e70c0443987af322202a41aa839b10da45dcbc38ba490e70c044398be9132e35d2439cd05199d1cae674824517ca272455f872b30a23402395c72b1a2635ca395c3710e5635c4c88925518f2350405b80df00e621cc680881133424cea395c3711402280c1ac85750f260e5c8d9886d10de1acc35b926b24961f5446087b90e9a1caa674ca8317ca2724674824530a2324a674cce91a271ea41c387e109ee496a674cd130f5e644405483550a420c041cd8871115233a438c950d19a1344e6678359335e3342682c3710f260d64c8a4d03896660fa67bc073092603ba678c6971ffd33a63d1936698d34e9464b4be5834e332a5e2c6af15c70334ce841a7999a069c4e496e50a5e2f145f28c69176e0704bd381c115c531a64e481a72dca2f145f29925176d315e2bc931097cb5e241aa835918ae66cc6814bc5834e5b944e48bc5274a2e925e2d33502f653cc41e891929d23342560c0c11e152a3e0bd837518d129d61c38f0a834f069c6654a09831215ec2c5838725f2450427b84fd0eba57c49f541a7950633344e481a72dca0c045048a75151e647c6824a8fa8ee1d2489f888919e129d69dd991f19a128264e483011412272499a991f060234b2504ca75176d272e35384dc9393091465141a7834e34044e481a7151d27260d38c97034e340c50481a715820c044e589c9020e44fc6784ac1834e28241ac830119fe4dac9604a09834e091467441a7871e09145048bc5158235c46b58abf1ace33dc5f2933b018244fc6a08073093e03bc405926b034d2b061228a09178a344c560991f1ad9344e1228a091a262f12693c3713229344e1ac99ae99ef0d649bc4bc5953a34a46938d2b1a4a1d2c3c986ad289624544089a61178a4cec06096a9227e344a506c49f0776221c6584a0999ee4cd45618d691ade35d45048a0d1ae60c0489f81071a8934fe23f850a820f127c083410d833a071c0864d2d94ea2fa267bc245266a34b2658c52100e64ce263dc4350ce92f662749486979b07141d94b9186c65bc25aed57b019239aa0ddd67b03752d36a8288fe8edb45dc3b64b27a2ee0dd4aaf4ae38d9e404c496c92d0d721ab46a94abd84aa560a496d56b1add03ae41c881101d51fc6aad952a8f8715842b1834a8edb2edcd1c8cf68a831e1c3a88744848b09142a096e50af21db47e987a306ca4fcc57187cb3366113c9308b908edb0914b7285410eda527c5f2925d1a01) (ReplayFast.packedGroup 6 0x3c2856c6ad06e206243d1812f0b220e3464a87572d4a0c541c1967b2676497417b80c103ee0aec42b886d072e0d4cc35993d33c136f60e9812f0a6a227c0678cd9223e22f423b8dbd062a4cec06090ad020648540b950ad862a1d5c9da82d505ae4cec097838305ee49742c8967b2d4a447c45b88df0f4614d42b984c511a21c64aee878b02ba599c08e861723be182402488d730ca10d425096b70dca19dc353867506621f1a7abc36f177d2b063ab99448edb093c19c8ac10571074e06781d30eda2a1454686ad24be29123b6c1d3113e1ebc0678573021242b47ab911f0eda22c4459926b0c5e466c1de83710d5a62bc3eb874f0e9a1e6c4ac88ec9eaf033c85685150ae61ab44cf899b174e0494d3099e71ead42b666c8efd8eda2eba0e9c189113e1e8c3d780cf0ae60ad40e98a850a1e447c45888bd24d621dc1b886ad315e0e6406f88e70fae1d243a7874d05f6299c1a9879b124a248453d88ed070604ecc358191069a42b41398efc83a7033c15a889f0f5e15cc28a8b8f223e22c4459885724d618bc8cd83bd06e21ab4c5781d30fad2e3e1c6985119290ad61c698511939074e3a7874d0f362e3c0e981d50569450e0848a86a2672a1c669876d1751362e1aa8c489a034d843d799b30ae62e74450c17b06e63db241dc49911261aacc60880a8ff30dcc41d468182121ab41b885150ae662bc3eb84ed0e9e1d342a3879b171e228445288df10ee1fe4418868118d3052407399b8913f31a466e8c69113e3404296858b019e15cc1c68ce522662eb40bd837325a63db44da89b1198a1ab4cd592bf2da6649c2178839107a0d4c43688db269a2464340849f30ee62bc65c8c9b0e925ecc8a183e702660b3460791f30a16084cb9c8d8aa2674e9464d4f898af251827b6cd55279e02a2734c4a527e931a644f8d01019e39a466f8c69121a2ea2734cfdb06b2227c68080cf1b7a4e949d04e3f8a1647e4c8e4dbd819e327244fcd01019e227c71f8cdd019e340444f8e3f1516033c680889f1c7e14b4262838d0212339408c8dbd038e3f7c4cb92d32f4e33126dec7570a5a162c1c1933b02760dc43568f891b7a4b7271fc52d1cd23f6c54383590eae15cc262838d02121454c7c88150e3204645d48383027638fc189878b05ee61d41b88f6e9c7f042471f8c0a9cd3337c54683590eae14b426281091c7e39a43dd871913ba04644dd89bf18220c4c8ec96010f1632ecc2f88e100e6127c12a8f7704861a3cc408e5b094a1b3a3ddc5730f7539a60848359098a0e3408c836b05963db244fc89f193533d60a480c124ad305e6aa94970151227e64b83591b92227a34fc0b70d3e614a44fcd0106b2033c2b98a97021239a417d82fd182e33d438c87bb8f76227c87f4cf58a5a1e1c30b864d19ea127cc4c95f119f939a6bd58871256a44fcb7981469c7f0bf403893772f553406262838d1cd214d471f8757062a2254a8e85e702661b849da82f5039a3402476d11f116618bc28788d111da0c7a734c0cf1c7e0e340e78e69098a04647b1912b82122a2a891cad31afe1db45fd4e69871a073c92e9123098a04647b181091cd2568c5425123871a073c809c4c50232279c7b14e3f819e326c1ac8e3e9fff1e248df878c83430dcc27084df034244bcc574fef840e2a2a7efc3711ae65f441cb4815902a13327abd97b0e9e1d3444d8f569faf0d647eb4fdb8f260d646b94fd78f2635cc64b4fad86b233927d2da4f19b93d5e3cd8b8e9cd71d5c099831532fa0bca734c4c51fc6291271fcc97193632746e4c6ad06e21e4c8d94d738d5a0dc48d94d6f86ce5572067c0cf266a32626b0c581224e0f7422c4747894a12bc6b087471a9935ae35096369aab0d541ac80a89aa702c4cd14be180e6124c74f474789221d1a4e3c579130712949e34393857e0e4a4b7c71902f925ae0848a8892cf44b416d48f38ebe0e24b3b46e99eb63fbc2638ff68c3b073c30e46bf8c06205c8d04391b3ba1f7a1c5c38722810cbea3b83870a12504214bc38703120d42067c38b1302033a0b7c0e51e91033e1c58be102de13142e685bb12d60c541c687a92986626c29a8573019e1d1414b86ed065e0d9c1c682c4865f5a5cb3442978d2e077414b836712dd0a5e0ee81d9001a006c16380bf1da9033e3d494c30ea61e143749359071a1ea4a6187530f0a1bc437493c50b9a07740ec85bb0d7e1b0cce0836d12ce05ec1978d43052e0d4c0588199104e45dc4b980cf138d0cbe0ee81d906d6406c4c1428db45a2ff20b7cbe1071625ac18a82fb0f52530c361806d0d4e67041b6989b0a6a1d4c6a98785250205bc146835910e6448c662428da4ee325211cc359193505be1c58be10f52530c361806d0a6a1d4cc4d896b1aa61e149409477338239840b786ed0de62dd44cb85350f0a1c6417d836d071a0734162839110de18bc11c83c91cd20a1422e4239b0562e9a0b7c38b17c2626c3a99477071a1ea4a6186c300da14d44b58d530f0a4a044cb99c11cc223cc6aa816f051a07347ea416f87160e345f085350ea6626c4b58d530f0a35542fa82392e66213ca3b832f2aea07340b74d5587162f84c4d875328ee1ea4a61853512d6354c5ba99c11cc241f40b28fdb1f3a08447d648f396ea265c1c6836b2bd641f40b28fd4865f0e2c3a9947717c20e343d494c30d8601b429a989b12d6)))) (q (q (ReplayFast.packedGroup 6 0x6843518869094a10bc44d941d08b11a064c180cf011a1a049b08baa8d0302344b589830f46033c3d78b77135226b4544837117de64441b3868119b5260e4c18abf019e02349d28c98957f02345d5808d12d6131408c8b77071a33845448359157e1eec17e83711fbe0e0cbd08c0d1efe3dbc15f836a99e3040c0c94c178af2340a17ec2fd00e24ddc9b24bef8152305c96b80de958f13b47e746818a2a04242b987750d021c64a474983811a2eaa15cc6a31305033e0468ac7019e2ddc88f88b12da62eaa067cac7011a033c0c48bef06a60d646718ce106e2447c3d188b110ae2afc1c1933b069a030412782b90d5a1ae466d8f0f19852fbe563850f0ae62ddc1b888e6979f0e34c288c9896ef02340678ce2958f023466a4abf811a3262501c19130051cae12a82530b9e008c3b096408bbf4fa423041d38a66526a046c1d3130202320dad5cd32fa2b1a046c5df03a606d40468a030e562afc5bb4ac9871a2b2255fc5df06e6074c55f8dbc96ef13141c68c9515931d5ca678ac88e57280c5bb95a319360e34a8e87190e56491a5bbc90d19ad280e262838d1406082c5ce8ac9958e0b540e69940958f0c5429a863302661d5ca3f4a0394061d5ca678b7494072ddc1c6831d299e527438c81cd29a6040c9238bb88bbf02340da81d3019e26042ef432d865a0cc417945df8bbe0e3464e8baf02f633642878a03157f0d4c9334a03aa3a1c64916872b8206073491145df99ca0d649d0408d811a0bec0e981b5019e15cc1c685df33f6280c3958a4506e62a1446c83988e5704240da85df071a67ec3954a03951a1e8c5d78c9d06262afa2efc08d05f606d406785df151a29149088a8a8bbf023417d81b5019e177c89a81d31302023417d81b5132e4a4c5d345df85f63f245d7408d83a606d406784c5071a02342ef99fb03960464501956306e615cc54288d92301280e1c699fb0f4633c4522810911a22e9a2efc7a30bbe280c5468abf98220bf467893269407177c262838d14ae2e1c08482fd130204640e58f588bbf0e343248c9d0eae5a6c809408d83a606d406785df157e023450195a3338a0dcc7ae4a0394062954527c3593385280e1c685930396280c17e8b749407042426281191eb1023606781d3036a177c55f8a0313021d5c0468373149e24345634a4fb17e397c17e8c30811b0e340e584c517da293c5bf835902121eec17e8f590e324f249e88bcf011a01dc7334a03819e074c0da85df157e26045014abf93022afc5d799ed22452afe2b98c3317de35fc56482fd02f60d6408485152521177e0da81d3019e2afc77e8fef223e22c41b896d30bbd3fbeae68f5790e65e245d34efd819e074c0da8abf1dfa447c45e887724ae482c5de4efd819e074c0da9241157f2afc77e8a8c957f48947ab8981157d3d76d188fee8bbf131408c81b5071a164c0e58a45036a265c88f88b30c5e20a4458926b03a6192410586d50ae604240be919b26f63d744ae8959175a177c3eb85fd0e3e509a92bd5a3338a2a52920c1d3036a15cc1b88a03293a509438c87492482326a501d2571772280c548525786e62ee2912d5cd17de0dbc55fcbef1afe62fc56441b5819e2afc0da922505f6495c930911f117a21dc9b25261862a327292bc31524ad489606781d3157e48940da525f8a0a6962912d225193a497c88f88bd10ee499c1a991f2a4bf489492bd3611929489629a8633025e4892926c25f1e0948963ab980aa42b0d9c162511b84d63b120dacabf03a6131488d812f03824c442a981b532a612b4a539667349a5354a89520f892e609288dcabf242a483a040c0812235485626283831cd5483e0678c9d192a326c88f88bd10ee482e1ac91f386e20e5a8dfd30f28152afe0e98981157d46f6189949c957f0e3455f8d00a30366cc06f8a66a15b04247c34d01b0a229ea44fd19108b91db61aa83591899074e44f81d30eda3404b5e848d2159450e35c8f3aa15b1ebc5d4817b334602dc48e4d018eda227c0e993612286131408c857b0a5a162c3d18c9703121d5c09d933b08fe3714285476d913e074c067876d23020dc435690ad2d7a123468088950c2e4af446d935533ce12945d14d01a15a34048c0c7a3274244ce1a995871aa942b6996925091db1ab4864476d913e074cb5e80cf0eda1ab41b89361098a04642bd858b0f460624476810914f634ae1c1933b332e43ca476cdc51f2a159c23a86ce8edb4d844f384c502320e346958f76856734fc99d41d383a60acc3b680cf19be447c45896d317510ace476876d019e227c0e98cdf06e204bc64b8757062a447c45888570f4606241c1933b05ee03040fb8dbd06a60d3412782b29b7b143c2b988e691db074c64b9133071a61423b6ccd303a7227c3d780cf0ae60e340e985350eda36f41b886ad215a447c92f88b1117a25744ac926b10ee62bc3eb83990e9e1d345ce879b05f604cc8c088eca15b1ab41b88535071a2e9c0bd81a1324e4de4cf382fb06a60d5444d8c47192a04cc8569181820607340b850ad8ae6133438c88689b7b336488f88b122ee67bc5d7476d83a614d444f87af019e15cc1c687a3031236f41b886ad215a143c88f88e7116222f41a9885724d621dcc5787d707321d243a7874d0f360bec8c08383276a1db41a65181a23e22f423b812f0ae626144c488ed020606440b9806b0942) (q (ReplayFast.packedGroup 6 0x3f7c081966f02e64654204833c88271d5c505813322ca162c18a8577097a14b42098719142e040cb378173232a462c204808b0a5a162caf88902867b14b43ab858b062a04cc0b9918b2cf65a94b6091b700462ddc2198fb50ace0bd419e82f6942f0d64040886f1fbe0d644e78bae93b3340c47b91b6939f4a7cce0441386b21d5c505813322ca162cb3d83152d4a12f4296975b2d42273c3c581030c2e104c7ef89d8941f59ec18a96a502661d5c4ee8d03236e46640fd833b05e927665eb849f13c20fbc4ec4a0b871a03d20bbd15902ee173a4f0cbd731322f7a4efc1550c7a018c4198b9d2f32326c4c5898729b5276629697a7121e15dc25e858b022605448db8b76939f65fc0f1483382aa18f4031838d0aee4e6231ec15500c6023431e883311e366cc6aa4833af122e9231ec08d00c6055431e883311e2273c6b6817b0b1659ec18a96a528ae35d4d2a92be939f02340aa863d00c65e64419c8f117c62f9c1ac883312c3162c69448f1b4aa23c40bd933506de25849f08d6c92c32434c948125158523c65f18be706b24cd4419cdc917d118f6031808d326e5e245db415580c6273c41988f10a4e15fc39b92c32c364b349b183c302aa1d5ca8e863d0d2e65920aad2c302061cdc2bf8c9512c205544f089df13b127860bd856f06e644e417c8791265d25864b089d9ac361cdc1e1852726c615fc96686970f464cc2478c833011a018c6498ac9174a3324649933513c120ce4e78063011a2764b729335141623c450b8833266a4b0c0818cdf06e6283c6c582f8906705ec39b85270eae0c543c596a50ade586c1e1857f071a288c5078a1906e6236406f82c70c72449c89e8353106528669618103189e0d5425d8829116631b4c3f8cba91e3285c3ab92c302061cdc2bf85272b565fc4b0d83c30096511409e88f10ade4cd4546837311b2037cd2d8a6691e304949c688f106da60da50bcba9266a4b0c39b8103175e3f7c1aa9a5b1711282eb728ba7266a282c507c73734b5282e961810319b2311c1aa87f893c33344ce28a8293b3018c4e7808d192632545ce856f0e6e27641b988d901be696c61e49d9993a0556b0d83c325861cdc2bf8527097a163c3a993d5298a1e74c5993912fee1e143e4866324520cacc5a85cf2fe20c740aa84132375273e031808d139e3d5c4ec933513c25e64505813302f615bc3ab97891f5a0dccc458cc52df230b465c4a0b914268c4bc449e180c62eb403189cf1eae4cd44cb99c3175d27661c78f56939f018c11c896baf122e72496c8732f1118f629387390c7a1e120f9d5c903e523f6036858d316d23ee36188ea91ef044c49a48c1868e55e41a648a1b38a3392419c36f10651b6699a8b9c85f312ec7d9882909c2355a040c35927f5018e046808100c61a044c08c9327765af46688ccb020f0dc43568d2a80c702340318080814b12f447b4063820e15dc9888107014a2604c688577097a14b42c8838d19361d5c09d838326765f4c0d0916505f20d1419a80632b561ce48ac96c923f20364ace82f700120c4c0f982cd2d1d02964c080a48567639c89640a5814a041c1ac85770a5a16441c682b302760e0c17c88c12b550ace7eb80a4820f260466780a51fb6332a052d455020e0704c3c80c124b214b46ba898106b2282c50781c1014a21b49ba92d92f4e35146ac892d33a1041e08394551519041e450898128aa3394a2a857731a214b489f890f097a041c0c4859105f632744dd875702760e0c5bb9686820f26f44dc8cdf020e32ea040c08d01021a04b7241a1831216441594081831206842c8808d071a2afc25e85270db223ec0978a4f13b2326c3ab8383267662dc18a82f30a16018c04048fb871a073c92e8c9b0342023452786d9957e149c25e81890b222e3c09789cf0db223ec684875707060c5447e82f291f7273c439812f0a4e12f40c4859111f61d5c1c1933b062a0bdc8fc88d7118225aa47dc79306e235cc8d98c970d721b0467c48c18e322304485887723e50ad637990e4834302340d0868105690ace3ab82b2856b0ad41ac945519c90ad604681a1056a285a236d4fd1a050ad6a2a82b511f603040978527097a06242c88a1908d923f617b82d71ad111b629384bd13c234444ef890f0afa2ddc47e8cfd0a16125c23648fb825e149c25e81890b220e3499d8f0b13c234444ef836d121e15f45bb839719fa23ec43a4d69a3f2340a50cc757070662dcbe983152a3a4e4c3988d02856b515415a4a178342515429384bd031216441c68a19142e342c3ab813b24ba0e0c99d850b039e018c18a93b501030bdc16a91f91c7e25ac39c915908fe133c974817301023ed2681c4bd121e33fe2be859ba2b26482236c3e10ade166c458846d116523f63aa92b322b223f2236d37508da2fbe25e854508564e5c2b34b77a66e1eb48ac92b307d90686a2a81a0957f0e3455f925d070639ac0e74abf871e33fa17cc7570a4e12f417c82f29307154c0bc938092d71d5c18992009207149c25e87570a160c4ca80939307e52286a2a8cd085f30be4189832091370a8483f4869a5da240a3e2c3d509b11a062c881890f890f768ce86a483430e3c6b440cf8d2e231492d84f5227e12cc2bc8861085e45849e38f8907ba1e9c14294e2811b2ddc340817b019e02342b9890d19c222842bd991106ce336c9698cc32da6) (ReplayFast.packedGroup 6 0x28845698833811a0c0408485730a26319c1cd84ed0246049c4378871268620a431792b5271e1c940c98ba5028e0fec7b0447d976e2a321f7c34900c620ca1a4c08d06921d2c1f7847d02f662aa23ec3ef06923344046913f03ae2e82235c6ab0dca236c9ba926b08d50d2623e834918f64cd44df89bb19f205ec0998a2307de148c2bb84bd227e32ec24f8cfd198e0fb4252842f224e354c22f4cfd98f64cd404683ef227e32ec36a95652f6e33e663d933519a22eba63dcc7b08fa33c63d191332f1131ee6688b9c87df023463d874b069223dc23e852324b633443d184bd175205ec1b989a7134a53cc480883d198224641f784a527ee662263dc52324b631ea668d9e906913336c5786ad269d317662e834c98f7229c66f43498a460e341a481c7246a11f21a4cc7b027611f4c6885230aee12f42c581890f464cec1c18a232d5665cc1a4896a9927173c3b08d3e98f70e3463d81c7294611f263dc063071a0c8c046977d0a4615dc2d0847d0f5e12f4b5599b3087e5f140544c6d80e601d45324c2d841e473a5fcd96117551226241848897d30e349fc4be78ba2595a5f1c3a732052f7e3ab9746939b5f6c4e64bcfa6da02321fec21707f90a5e3d48296805700acc5c4bb7a34a02325d2c57323352e3e016916c966b091459a48f78a5223da571c4ab21f12b2e45f808c80c71d9403141438a3a050a564c75733b51516adf9956878315141e0440f8a66103a561ce2d32652afe24f8f909507124c7df49f98aea27e223ec47d2359293e1808a44943357f4b114a178a4222a495a950d2f96490a505c8292b8127661ac99af0119265e1b79347175d25c6282875b28a525ae2bb85230b1612f4ad5984913ba5e8c0c5813702ed1fe63608189038d1f56a2282b3297603620bbc1770ec260822a1c18d08664b8a23ec28b0faa337423e87d50a8607041ac978906b20234cd78bf48fab150c0e0847d0faa2eb42bb87f92ed633949698cc48ff3150c0e0847d011a1f545d693cb091a1fe47d6928f19711fe60468ce506e61fe41cb810310e259bcbad83c90e324b2465c47d58a86070423e83591b924e8223ec7d5193602342a18765071a11f23eac38d011a1d942a1847d06b207044b5447d8f5261bc2bb85230b1612f4bb983850ebe59e4099860d2fa6265c16b91e30226057c17b8067236e159c8ab847c8a870e340e385430fa923c6b67808c8fab023429195f10faa23c45658d5d1b0a0c048c748f18faa2a2c04687d5323e33923eac7d5150e0d640468301268e337a3eac08d0a461d94af8913f279612343ea897101824cec53d47d58aee148c04683012f5621b4438926b0ef232bca338cba8a870e3404687650a851d1e9769a1a8a87071c1c387a90312162c2bb84bd0ace4cdc21882b3309253bc366838a867b03240668bda82ab03342a1408d811a055215cd7df0c9d0456ad09a4b2ae60452083c1112d81023619e859300c6023415c810717ca0a446b8852f06b25b1cbc49742820f0cf43a3813b0aee148c15c858b00c623c43ea81892676041c3af87a9120711fc8b241079b02361c08385a08fab0cf43a3813b0aee162c3ea875f22ca062499d87a908fd1f561ac8063067a1d1c47885770a464c4489f95f10d9e4cec06098cb0faa360c5688d4f1ac601cc3578ea48fab37246ad85438d720dc48f991bf236621b427485432e991d1e15c80630faa2fdc0bd88f11b020cf4a79883925fe1d1c9e547d586b25e241ac88f100c62fc46e487d487df659c1f791b691e30a2c19e48758aea20a49258cf131b50ae619e8063011a0ae4419cbe521020a4215cc2b910e91f5699a8bf885730cf4478833d0a460dc419e925b0af61ebc0318cdb23e635cc43685470a724d54bd28f6d198602c415c44078d722b8a1f2c4b113be661a19ec063067a055409989d90a5212f420387d502f620cc2b783e510ea0dc489c8a190f220fb494e80c9185a0d4c481859f196e1a444d589af1446123487c85ce90eb018c99a8ce287cb125c1f2446588ca0334ade46bd8d7a095463d43ed8b1a1d841f647d580c62eac50b88330ade282c0c489d9097a15f4527886d10ea49ac94b859909be286499b879106e21f52527c9d90afa285c5058189097a286499b87a3120647ca50cc0631985285e419856f1416055499d80c112d3125c35c8968869311fc218873b0691283e3a496f894170cf40aa89d9267606242c88529097a018c67187a92cf215f423f49df886647fc1e884b10222471a4ecc063011a33324b0d38d1775101e20389611066277c505835500c62762505c56f3199277e0318ce293b3240ccd98c4a932f04ccb4582f292c34cd40aa490380c60d6467048cda8ee1d643d48387266a04bca0893b302ba057c8898297245e635c1388277236a4f8c5ff433d867a018c4198a892f06018c5d5483380c6335231ec73b2279101e0318cda867b018c5e741559932018e0aa898102aa018c31e89df067a20cc20387190e6e240c4668cdd0e32233439887370eae04cc8b2858b2cf65a949698cc52d920fbc20449038e6e25847d6978906791026296858b13b1101e4ef87570c7a0554419813322ca0c542bb84bd0a5a162cbad96a10f16044cbef840729fa1022209c4a5198910265078652867b2ea43ab8577097a14b45058133062a4594209951d0e6e1ce44cb896117f6))) (q (ReplayFast.packedGroup 6 0x164448642c78186023443999af19ad05a6437816906220e0ca854169871a05a4163818906ce030c046874b241a5b3c65f8f0f19a505a6061886f011a1644439870124ba0e0c1c683712736434c86e90af1c5630c40b2816904fe3a641909043041e418a380c08d0eda66bc626468d857e42ba13bc69b0e0102061cc8081120209dc097868d266a2b2c45e8877116620a4bd689f68d1b2b2c45e8877116620a43cb8cde84ef1a3456588bd10ee22cc414835504b204bc1c68277193a02dc4fb8193093a040cbb78cba8d1b04bc3468acb117a21dc4598829011a695c6058797894227da346c08d34ae09641c6827718210bb62be95d684ef1ea40c48ec7070e0dacc6b834c84735c9482e408192020e6411c9335011a2b2c45e887704ee4cec06084770ade146466f89bf189e26ec25080ef300601ac05899b31f5a33941cd8bcf05f6304404081fd05da15443c885610f5645649138d6b2fae5cfa176c08d00c666cc7d68bcf182226fc4dd8ce5010207f499d806119be0e0c0c4868d05ae0bb46b587970e825cfc8659103045a665c8b84797825e164425e85290afa34fa346c08d00c649eca9c835102066384c4893370afa2f92040c38303122b2c459808d025e164403182ef05ee0b5c27b84fd0ec205cc081989101022f9438c857d25320f642cd4277989e09dc1b3926684ef0e0c7d6899104ee076c7d6933b0182062456588bd10ee02340978591179e0e6c60889bf19ca0afc0fe8e0b0d1a277486598cf2e7e190467f468d959622f443b8ce5137e3eb423b88b300c61c643a093fb0a521b04081920f198d09de7d68acb117a21dc5e7839b18220bec15f82ef214e4174198868c847324041cc8c9d04ee08e41c680c314ea03041c38189011a15bc28c8c970942600c61e80b10b021a8cd2d836731b223c4917423981860e34a3b84f714ea030456588bd08ee21dc0978239192e1284466982484ef0e1c13b8ec727ce0d9c3619477245e0accb294277871a030c53a80c103121ea41c399732c1608e461e81890b22275c15f820b0daa2b2c459882911624dd4046856f0a32018c4738c9b0d362764b778741244e431482d85470f2e0a7c0cc94d920e240c413b90a493b3262c25e85290d8223dc2be8c910ace2fbc4ef9439191d275e5e78bfe932302342b7851911cd2406480886e8d2b002434a490d8a5215fc3488c9292034cd40618cd88ef3127c3bc48f98d8623c615991d090df030c64a40df86e2037a346c29f20e511f685488b0873311f43468acb11620e64419d6d314891c9634c90068d1b030c1c68d0087330e6423e8645959622c48bb99ee88fb030c54243efa66a2a321ccc0c3071a073c046806306924cd492e8a5686930e34bbe97cc83af12cc4b141a7a7b63e22067c5e91f11030e0678cf10185033e419808d05fe1c9429783ef0daa018c1a481a70ae6144c1cc80cf0e96030c2bd895f12b62e745ba8371315e075c23e891117420d9c31780852ede040c266831f0e320f2489e89dd0d1a449432298ea90670fbc47883988e4b0e6406783ef011a647c52243ef8732033c1f7908117510fbe1f78399019e2ea21f7c0c30f460d2403182910732033c9b38a450e320fba067c0c326c2062406187a3019e0d2403182910ae602343a5872507064cec0608371199a372c23e4725811a5df447880cf8692018c148872507de1c640c480c30f460d2403182910212033c2bd8c97070604644d1883306e20d4c6aa8f6f227a09d41a64725819e2a1a38ec49108d71884235447d81861ebc054808d1eda037c2a3972310d9033e06780c324aa0d24031829114fe2644c888d551065033e0618349019e12cc03182910f5e1e8cc88936701521c641f78a8114f602dc249933b2d4e3c021f7c573144202321ccc399266a319c1cc933507de11f46aa8a8d137220ca23ec39901860d9c99a83ef0ae61e8c2bd808d151a279c535934111f10e661cc8c7919390e661f78349011a018c08c977d09c63df40a3c10914f5030e23e814706e602340bd80c30ae624347b6819d0e962404c5594f3198a337441e84ad12326624353842f2a6a3eac60b40c3869211f40a3890d199d01fe1b9817b011a01fc8b396cb073204a4095871d0e4a21b4437926b2a225b0c41494330bfa030c05a879b27c90bf628987231029051e0a389d905fa4e945d642fd93b2326a0a3c9d9028e11f40468a8b323e33720a3c14713b20bf45d68d5508fa0dc41a48063052202341c683832f3e2a2c08c81091ef23dbc15f832885fb11f41b8834900c60a4404691f310da21bc9358829286644ac9bd414793b211f41b886d5011a0d2403182910a262edc4eb89db152a042418082fd073245a4436887124d64ad4a199989028e1e6c35b8073201527664ec847c98f364945ce4c67a74a2eba23ec47d23b6339423ed79908f92fd624f942293c319f463c89f88d2b10cca65447d87de11f44f08695266a64940468349305a2eda5ebc49931ed2ede2b9808d152a2886084830111f127861f7847d13c21b6404687230692018c5104ad393a211624f0d335176e29ea23ecfad08f923e691d84ed268511f623e88f917f64e9468848f988fa14bc1f78349011a018c39188f914422fd489f92452be22f5c246862113c128860e0955891f328845d7477391f21dca510c52f03825b1a23ec3ef08fa) (q (ReplayFast.packedGroup 6 0x263c4c083490d5a329a437c063195a32ac0bd9a5d19511766b698826850f4ca416340918bb21aaca7f8e7309da4bfc48a946a811b501c64b406f811a024414388a1174e311c1b48c9510de32541be836902821db486883b130e201ba450c7af12391db60a0876c850f02440468063187e32945cf806302820a1c08c8ca302120d9c7c342878282018c1b382871919207603980711831053644484ed029911b635686b91a3d0a1ec688523027615ec2c587a30312288c1c1933b2cd211b2048c08d01220a1c5d38c47103a32541b1886fa4ba0eb4853481d988e26744d08cd9192a04ec1be881d10de5bc466988a1057a030c35690a303121a449ed887291430df4b788cd302761d5c17b933b2c621ab4875486f86fa57ec4374873a2b23172437ccd502825bfc868481d86c6311a401c10302124a9412247f9a1a21ede1d68ff885fb12f46b4428785fa0a1c3cbcbad175e14b489f906f248a2e845d1848d0a3e01cc5ce8757061e31fc3c687190c2e0b1ca7d93948edb091408c90ac8e4b0d8caa142878282070c92c828688031ab435c8cc085fb10045d58bad175e15d4234824502120bf2234cbab0e961e4c2ba85210aee148c234930317524a841e891ff0e32040c9fd93a31222185ca3391cd174511a62918bab17420a2c5d48a0d2be22e8a200c1c30282524c143cfe304890246046846906b2018c5cf8063187e018c6568cab0f2614b40a08981194e323409d87570802046465181090f761c6439291d9180201c4048849919421db49dc4091895e3e046df8f771cb6024414394d68e4b018c65587930802328c0848141023204ec4c08ca70af226344c7852d0b16327c039849f03124cec0608725194212940698e5b1b7e0224a3286a116ed1c9624f87930d5652ac50a881b158d100689f8757027645941f080631302329c6558575193e147c039849f0802040c3924401aeb659bc38c83c90f6e53ec200476d859a36e2392c75702760504c6883832fa6243c3ab813b0aee12f4296858b028206241c18b7712d63ed438c82f727f62072234c08d00c61c042348ca48e03018c5cf446980c6050406f84690522658c3dd8caa88d3018c3468ca908d2329c9e584a5227e32845068c9e88d315dc29181412b8a11a409d8189267649741c187012e221fe43ea47018aee162c3ad87ab12051a463ad82d727691a360318cac8a7b12ac4b896f887771d2c35583bb07c614f22c3c06326c22e7a1ddc74b0b0e18841dd83e329c111fe0318a7c88db11fc1a6834b22ca0954ad58761270d0236031808d187e11b453896b1172511b6046846c8c8b018cb598c3e88db018c61f846d2d622e22236c063187e290c3948a68881347fc04543998a5204ccb8492a30eb61c4417942c78aea481a046c08d058e0e620ddc30d06fa66442c881ba87332a141ac8395ad622e9a1acc06319490d5646b8f3e858f018c16393a5173e0ddc186836317990d2618a87570f2615d4099852f0b1612f41a4836d0fae2444414924b240e1c644ee898308da1e2a1a4c7570266459425e83150a5e162c17982f705ae47e40338408858f018c53e872914890236163808d15225ac45dc42c7811a018c67541698aea4c2a046c08d01bf018c646408d86c601fc52381c51ff101fe0e18ff880c7018c046839500fd030e3b0934a80c70b1c031933502d1018e1638acb117a21dc03180c3175e037c5c440c380fe0504061838d30a205a217fca1d1c4105a6031816906aa30f2163c0c3174e0d244374063b366018a0e5c36f06e22eba031c2c705fe072c031807f11422eb41a4c0c3071a01fc0a0985085ff072c03f8141011a0c041ac927500c6030c1c69851132d0b1e99a80628397030c439806300fe02341808cd7266a4d1c66c4063858e01fc04681410186018c1c6861d03960d22163c08d00fe0c0443782c7193905a6565807f117a21dc0468301073502064018ed680ff01fc3228169266a020403f8acb116249ac0468baf0e960bfcc578ba885ff02045d7808d0e9602044af895b05fe1e8c0b4807f159622f443b88b124d60e641b8940b01be66245d18b890d4e0d9c34c86bd0d1a1c0217fc169266a02045d6807f011a4fb45d7416980fe2b2c458917733de02045ce407f8732023406182ff192a04cc17d807f120205a41b98081071a0734cbc8cb30d22464c6694691818605a403f8081071a0734bc48355188e0afc7f0468d82661e8c25e852914461a441f685ce85ff24049a9816880ff05a44808081011a030c17f838d039a1a343b6835306aa30244cf899b325a01fcbe791671992334c38c872485ff0bfc604476d871a3f84bf482c48d1b030c496416981862e9c040c0810d1a05a2380c5810d2e2184c04982729a21f32346c701058e0e0c0c4808d159622f443b88b124d61d2c1b880df281662bc8f9942b06a61a34cd98c491e1e310a346d77b189a1a3466e4701959622f443b88b124d602343a5818906e2037ca0598af285630f46488c9719360d9c78743218d723242163c37124e62b2a0b4c08102d20dc41aa808d072e21b493594330a8e14e49e7416981020e64437808d0e96030c031816905f60bfc623899d134230241b8818926760e0c06082c70f460d9c1a6834b049e095416b8ccd19a60afc6ff8321057e0d9c3d187751e1e1d0c8ba98e10c8201841234321825e) (ReplayFast.packedGroup 6 0x1fbe12e8efa8fab58fc830479781962cca3b6cb390e462cd234fd4ad10d9176611690608b474344820995f043258fc74b45878b6e171435245118e961e4cba2447fab2e117422c855b2bc10f760bd8090836b15d4bc741159fea446c7d0407f84b20b2a037c0dd00fe01bc08a876d028209641ee80b71df611fc0da91fe88ff050465980731d2e11b601d92e087bb09641ee80b734963bea08ac0dd00fe01bc0318ca502820964031846d016e3e1c77d8109194615e408a446d84b20f76a22945b08d905de01d94a881bb01fc0a0806f00c60f741b28cad194a037c06e8119194604240bb81c71ec505de3d1857b04b2018c99d847f24aa02dc64f8eb900e627d472e40dd86ca46b40e3825906ca1e8c29180dd0e8e288c25e857b0b16018c4c6898f070604ec0c481772bae0cc4ad580b71db63b943e0924c88ff018c653825926760624060883b19420b2c6dc933687bb01bc1ee807f04b20dac1228109028204647b183ab1eed0f76037825906d601fc1ee847f19b2335c3c98511174e161c293886f18e5161e66b8793174e05ec09283ba8a2326744d084bd04b20dac2c8925d027606241d486910a221d5c29393931a05144612c836b24ba0ea4348818919ae26744d08377097a15f428886c1266e334c19a869f2e2a040c8f1451184b20dac05b933b018249741d481890b220ddc25e8141197e1444292971519660cd41f1849333b2159c47a880a8a231a4499d87d523c511fe0a080b704b20dac8d683ab0aee045477943dd80de01fc1ee8c9488d315f4ad043dd84b20dac8d681c3075655dc1ee879708d2326c0bd8793321625da234c17b19ca27e4413917729fe41bc66343dda35a070c12c814107ba327405b8469288a516c7794469aeb61c641438c9a87bb2eb42348bae87774ebc66a41d7af760f720dad44528b5068609d81a081eb681c0f6804902d901fe03f81d7036a03d41b28375072b66d47fc41c18a52091203fc07f03820e540da41d780fe335c03781c101ea075c0da807f07290d2629492ed1f8208920ebc5d913f1070603f8a84836b01fc1ac41699df606d47c3407f81ea01bc0e0807f02d20d94af6857b02f6096489f8a7f016e3bec08a8245118a15cc5438199093e209c872917726ea12947398a80822b148c08a416980fe05a40e2949f038a14bc2bc925b25b25e9c2d1848d03ae337466d83492dba0a1a0ebc1d7197233141dd8ce08693071429785790b461234bd3925b19ba33043c980b7019621d464b880d1d6a51d20b4c1691516260454381d782f61fda0b4ca8b15121e4c0b4817b0a46496cc858a8680ff075caf68a4506ca01fa0ebc1d7038a14bc2bc949f25b25e9c2d1848d0a2211fcb5883488a2314bc92d96b1175111fe6708cb907cb1c7466243498f26614c48388df2f1a60343558bdb0c422f2a0ebc1d707ca0d24a4f43e5848a0d242b983e525b22a2c5448a8714fe1e4c3a587230a2618849d143e598b60d260e18a4483af15dc0eb9259282e070c24684a5130229545288a4d0f26677a0ebc52324b62a245228a8703864b64bd38a7f0e3a2a020e0c0f500de07041a481d72d7a018c4c084a5194e3284065883a83af0d241f2819d02f6075c5f28573016e17640cc43e5833a0d240eb8063194e32a40318523227e57c464f871d19410d261a4898102f6018c65387f719550d2612c836b00c65c6423f852f248a09641b5874711ee410405b8efb089e02fc87480a130990a1e14389f8838303d40378063069211fc0e0851124a107060318b9f1302070429697a707c911b605b8efa87cb09641b580b700c661e4b5383e4869301bc1a4847e87cb11b41f243498b0e0d221f2c6cf1df10d261f2825900c60daccb1874106923fda288c1c1173d0f968d6834983821c0207ac06f01ea0d2466c436991ee0f921a4c68d151a0714a4f95ed0a5e5acc6728ce32e7e278492d8cde836b55cca6440f580c62a3465696b1175d01be03781b501ea313c62383690692312a1b4c17b015230f40318c3f024a31fc38c82c711fe45dca7f906f18850d260bd8c47277a02a207ac0f506c601bc0da836906921fbc66a83752abe081c288883d048a2464c4e8cd7192a48dc1bb96f119a51fbe03781b501ea0da41a4874b113a335c3d1817b06ea1fbc1038cd3048a15fcabf489d80de06d444e836886930d241b1819d01923d2483780da869322841b1817b0692326464d874b32221fbc64b48a18aea23940818109048a5d6c437c719058e2c9c47f4833a40a504a1b4c0f500de06d466c883319ca0da43b68523033a03247a495f101b520ce41983630ed920ce291857502f60324a0988351052065c081925b23fe337c8bc8cba902b56acad48137328d03d603781b500c61a34652806301ea328c1ba820681eb05040ce80f486930ddc47841b5836a311c1a4806f036a32541bb890119b11446b7e90dc86930d640dac8a100de06d446688330a5e0714288925910de0d2461e4511838a5acc122857306923134620952f0a222054081961d187920ce0da88e7151614b40ce8a7b18e61c64163883311fd24061b188f186ea43720b4c2450e460dd40b448e79512697c54548cd80de06d45468349189d21be18d81330eae51d4cbe8f9a869307141b18ff8836b018c53e8cad10de018c6558c8d069206d4a038ca68693018c6468063131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc47128e272c7e477c1168e971b5a0814033806523d216d42f593db0d9a1d7c2179629228a38fc20584170a6a168c4c84093a14e43ac09e809320c20f361578f492c4e66120f3c5fd1d2e113c22a90e521c263b436d85d52bb2682a049d0a7027a024c4fb8e970506088482a8efb01ce17648724093827a43ac853904101260f3487381e720c21ffc7a4962720fe097477d844f08aa1b8487290e111061b6c1fb88cb2b091ffe0f389008dc3175c227845521ca438401c88b883cf43ac1e690e70bfa41042eb8093027a429c0f3907f04ba3bec227845521ca438436d803907ee0f2c44188cb055218ac7a48b933459079e82081e7027a429cb138f4904fa3bec2ce822b0bb2038c87245d98df20b222cec0e11d2d0f3682081e7027a429c1e69985214e04f482081e7079a41848759627158d0f362f286f721d6477c8008f49301201b444e91e50c1208b40ed85e50dee19a494d96252cba487c4ee4093a08204f41e690e70bae024c83f859d20c208442ec8efb176e555cb1145d9889e115456590e48b3b04f42ce8e9721d6079c853822b17fa086c86882a91e920a9c52b96588b3b00ac423880711062edcd05859c812741041e681e7012604f22ced0e108cf115477d4093a082439c13e814f1df6024c01880b9133620121e6c3cd20fe66148538b2721d50f36853813d21d6589c7a483cd29825e4a1ebc8432aa50f3609e904103ce429c37b866925361604b138f4903ba17948758e271d2e0f34107899720c26024304806d0a86053a1e6cbfd055e17620f3c13d21d6429c12c828904ea1a6c77d907f176e201442182a9330a0a9c7a490dd23be439c2eb96230416086c8e490d0827b43ac85390e903ce096409e83cd20fe097caed9040879b09641e69699231a16d483091d3158d0f36874904104d6246477d413d83ce096487590e9214e04f41e6907f04ca3bec022905921ce17441eb8229041607b21ebd1850442660a1e6ce9721d2429c8c69061079a439c2e8821704520f5c77d859d015a119a2cec445133d119e853918d20c23894713930112d50f368539059046e461422e86fb059104f674b81e704b243ac87490410bba09ac77d813d20c2083c1e690e708a708a41ebd371158d0f36875820f00a643a40f3825f20fe09ac77d8259158e077485391d3015a16f42e285c726e205a412082c9058a1bec56983ad07425bb4cc790dc82d3389c7129371014243440b490e521d243845c783f9110a516c3ff80291f0d05a68e985c70b8a16f42da80ad03ba028437d844d05964c042cd83b3017e001c855413da1d2079c820825f20fe09ac77d85dd1d2e096487590a7027a439cd1685fd0dae05a47a4822908924394c1986fd08cd08a674b8a4f21c105a68738efb0142095c2de85b522ba02b4712806111ae638445d83d704525aac1c1818921a24cdc1a5857d08a61b840b490e121da65741e6413d83ce0964874825f20fe09ac77d80a1214e095c2e385bd0b6a07747128e2723be08b4b2e8f490b3a081409e806723d21bec2f0c0e521c9079e87590e9214e17848738be711a6461c0f388d51d2e2974cc28bcb846a5a4c13785f50bee43b487091152fb63e1a52ec03f046a3894713918d00b641fc1548f4911ae5a8c045964f026614cc8fc48d583ce43ac5f388d5100e234c8c388c91c4a389cd0590e1179641841fe90e5330a0ab421d844514b92f2e8538221231a461483f82811df6025c01380b883cf43ac5f388d5100e234c42190a7208200ac74b81e720fe0aa47a48bb71df62e4ccc14bb7806247125c9c22b00ae5674c04955483cf2f9c4698843208200ac74b90a703ce418410890f5055e3bec7a4827313e9079e820802b1d2e429c11591f513b63bec01881e693b709cca9b45e18bc2429c8758b93046e09bc96545e1a1d6429c5c990a721d643a42f08e9729824184563824300ae029cb9c98e130125954045808f28ca1becb97922b059921fe43f83ca923300ec8af45e1a08243ac2f08efb1232276c8304919a14e0abc1568f49123243724edc9db214d178687590a70bc22e4e83f9985164f477c40645e18bba429c7128e2704e62c9c830820f2c5621243fa85e1055a439486e80ad089a4c02593d0a704e6477c1168f4917fa597410c90d105ca2bd615890dc888346dc2204acba5b64382563c2af1e9129c64fa8f48847b106c11e4a6ba28a1b32527d8ed341660545274a5da60243722e9c165039d08f6377823c806b00d485b85d294af0b9486e4a518b660812527c6d72c7127664ec867e944703847a4402f812e197c7c3867f005e4622510c2112b0a566487a49f78be20a0cb4c49e184de50f24efcbe721d5276e07091df1e9122e61fb83ca847b180c11e88b893b3197c83f446788ce2d3a4ebc74b0ee5267e07390e4933b0a9c83f499b9086079a4cbce97208268b410785e5200241824c8ca2700e62bd24c1c2cd23920e94caf818492ef43845c790e492e30a847a4496b855a43724adc2ab1e9124b65278baa923b11ec6ce4919a61a3fe2486ca3100ea289a483c03b2d450e46361839092075fec59e42cf84b20b3a480d06111eb0abc87548f18af65bea473c6ad0fed239654c807514b9233606480cd178522868758f49113b0aa483f4875af5228ea437cae715d2188456f483ba61a3d22406c2a91e911fde5b686af16a9) (q (ReplayFast.packedGroup 6 0xaac2fd90e71e92194448e85e912ed174e87485d91df6083c30290410006181c4958a710ba600fc868970132b924ae77d8e97000602dc0738bfd21ca09bc37999848c0f018c60f82c12bc91816001806304d62ff41608c00841f4184107899f125618143038e9714ae09bc83f8ff9059a297614f99b4925741844cf86071d2e174ccaf460784264344302cff90a030eb4166420f933e41841078e97059a181428090e7042a1fe2280c5eb0a0229aa302c92b0599083e7138e25041e085c109904121ce434456286070c0a3fe41d6994d039d267e2ec8efb14ba41844cf8e9714e2439c10a85d321a129c637885eb14d75a4ccc2499f842e439c37d899e94bb4184820995f041e3a5c2e9cff9075a174a52bd699275a17d43c3497192e21f2a45dc0ad0d9e47dca1e88ba949f07bc0f685b5190525c62a894828bb325c42ec82730591266e60e806315ed265e697806316c117664b8906120fe0b2414089830bb125c64b89061082e43ac87480a104e6552405f9041008e00ec2ee8e97041e014c11490e70df643940728f49055a05a4c9882c4932b0e84187958092e3661437890e912d70004873492b8f6e657a480c06523d1235620b96f48cdb5164707466b8cda183cb188dad040a0dfc3af80670fc21584335901c8cdb180c36786cb27b619b4a1891a291973da47b2825f1f05232683a90cf04be40d245dc60d090922e694399988fff1ffc86f47dd8fba438a2ebc5ff0bae18a4acc9622915b3d14757826b1e4d227610082030022598a403c4bd31252016aaa84ab31e51ffe81d825f20f11f7683d825f20791f5633794988efb5c3c8d586d28edb0394799462b947e01cc5a5415782ce055c285460b8e6248022cec76d167514062f591a0888b27fc3c3443b8b22675a20ad40303790f2e99a88ac82ef05dc126423d807e59920e8cfc515cd035e73484f52be10136022804d08c1017e06b805f234d06ce02c808682b7022c047853522f9017e02f80d68127388c70c84c71b7500c62ee9183125500be1be83b08007429c0498003005e0a0c4fb8e970dda17c433186a5047a41847138e250b02020483f829f072a0b2a017c093214e000c3768e251c4e4104017820b0b4600c474b963f20c2084487385e50a0246ec8f783f5083a106c20a877d21ca4384285843b0072178c1e5907f110a20240ad8efb04ba2eda0adc03b02b500c682086630dda01ac1079a2d132e418430191df14d500be82080030126429c0178e970366439421d907f088a3bec018825d176e2014421911103a2175c87090e7048610548dd4445ac7e41844b8828913e910ee00190a72c4e09f47a480e31df506ce0018093214e38947138447089e112c8708efb010241fc12e8bb72aae0742040c6630dda09d4cb587a30f524f6c352402fa14e01ac0179061010241fc04ac2a10db63d22040c003214e589c13e8026805f01ac04980030cc6429c376860f2a121b2c217802f2c524cd4104402f8006024c22792ab004f3bec2ce8f488007024c85390e90102439c2e880011df6000c0d9820b004e3a5c04a90e508ba1b742fb91852d265ccc12c802f20fd025604990a7004e3a5cb1f9061000606cc105809487af0a9486e41b38006429c04990e90102439c00085d1004e3a5cb1f8235007e41842ff81b321ca117436e85f7230a5a4c12c907f0cbe0a8433f8f4911a6015c464808b07ea18aa0d9d63f20c208d404ac6f3012a3d2444d826f05910256379847b2626665c1668381030d009e853809321d2020487380011df6267c04090e7012a4184853809321d2000477d8a23214e024c37990e90102439c0008efb004e000c7128e272626665c4f0907f117220148c39a0b053e438486e843b088a06cc3ee8566812b429c04990e90102439c0008efb00060884b188a22800702048738093214e41040019a2d04221f52001d0a7012643a404090e700023bec018826b21ea20fc423884b100e2edc05c907f000602547a482b521ca039c74b963f0b2e418215ac6f326262474ccb860b28ed000600090410502105c83f82b51d2e58fc83082a114e10ad600090410502011411e9061082e41fc15094e31e9108f611096311e92039415a82c88003105c83f865f04be04f474b963f20c20844b1f9061082e41fc12f865f0ba20a847a480572b3a11ec87286dd0cfe233c469884b108626540008596827b174401588471092220c3fa9a0b0cfe438436e844921c902068748093214e1bc4301813d20c21b8477d87ff07ae615411e90a70126082c2f588bb20fe099404b8027010222e21ebc7ff0416429c049813d20c21b8437883d705360b221ebc13d20c21ffc820820f1d2e429c04986e11df600c4874826b0b46082c30186f11b3a22747a49145012a194c05c85e9100a0f5c870489d9b3a10bc8fb8057123a029c16680d508be0eb4a4647ffa14e024c09e90610dc23bec30186f121d21ffc82085eb046e615445d907f113a08f674b823d082a117244ec027113a201445c48bb84de19bcd0248b9812e099405c489d87ea461cc7280e721c2104487247ffa14e024c09e90610dc23bec30186f121d209ac01890f5108e201c5db80b920fe02546ce8f4908f661cc872845d01ce585474b43d780720f5a370c41720fe25c420b907f0db73fe498685d9853e437220bc66f13b504f60498603214e) (ReplayFast.packedGroup 6 0x9a018c001208243a4875865b00620e5411490e70dae04f609e8273007508a6014800121d2389c71291df298259747a48e97045208f42da89db05d108a6160822917fa05ae1358efa806343ac01480012082000c03190e9006205ac36b86ad21ce308499a965c82d743a4875865b0006018c02d8c3f04e604f6a6c8efa80b709641624031805241041fe90d121d6389c7128031345a5944b27861105ce38fc0b582cd0dfa10640474031a3be08bc57a8f488003429c00080310daa41fc8748e271c4a00a4110805b21d658fcb188e9708163d24873825f027a0a345fe8185054a66d2146c21f0ff1097e11082cc80b7088436a8e271c4a1b5c20590e68003429c01886d521d200a402d822d0456439c74b86d70dba43ac87280011df603847a4847b2361016e83f90e92082097c014828d00b62ff40c2829b336a267487582ad12d50e5682085dd00510a3601886d50599016e83f802900b643acb1885a307ae3d2202dd07f21d200c401486d7164e439a018c02900b6180402d90e920fe197c014904104be429c105822b00623a5a02dd0a7051a00a402d860f2c7e58c41028e971e92001c0f6828105d3038477d413d84ca000477d405b805243a483f813d051a0ba487583950c521edc7138e2521a2102c873821f1d2e593c02d9650881717ac11e965c872b43ac874907f04b2099477d804529c62032174c65f0582461463b8453072a43848738e971df662942ed826523510a36853907f21d2410412f813d1c4e3894014865121d6183cb1f9631040a080c032828d0cba168cd16830f05d2102c335465d827a41fc874904104be194487580292c7e3a5c32f8030851b1bc4160828c8ca343a412f80290bba18a65fe81850c0b0a9ccda45dd8ff20ff610c821b0bb904f601483fd027a180611090a6827b0ff4874907f0cbe000c03180292082097c61f829b052a08b411590e7027a3a5a1fec3fd214d1776873964d1d2d0ff62ee907f00521804307963f2c6208141018f4900ce01941fe90d107af39841eb43fd9d2e000c0318e271c4a18a460e83fd0c0918a674b86f30bc11806300907e8c0b087c8734601a1d63fe415382a9107643722eed0e920fe197c00180630052410412f8c3f052a17743078605266a080a2eec00300c641fc874904104be30fc14a829b0bba197c01486010cfd18168208e271c4a183cb1f82031d2e00c4d1686f127b608f2300d0eb21d2097c469884305523d248ef82cd21ce1bf4402802b1d2d17a63028e848baf4cd40cd423d8c12592c033890080b700fc02d823d1db2022a229c2212d3216ccb2843fd8bd647a21cac5d32cbe004452842ad845a477c3788dad267e4f6c3679145234508a6116964b01ab001c80440298052429a02ac25904ad00a6014906121d2035402a90e702d241fc11486d70dba43ac87282b51e920aac1ca422984160af401d8efb058608a482083fd13c243ac156839487fb3d2415585e921b908a613590f5144231f442483f5093a1fd48728ff917ce12dccda90eb08f6256a01dc5d123f6457c8758047007608a20b4d061012b0a7c1ca40558052035415e906121d2082c11b82430482410474b85dd012a41fc02a8efb04d603847a4943d0c0243aa02ac05323f643ac0b48ac68053429c874802921ce41842ff800300c6035410584531df60ff411a823f2082434413590f5187e20fc15f829b1096175c36b86dd21d64394c748f4900aa07e22ebd0f510921fd413585d10bae265c3b594d90d06197491343fd88a63bec8308e9707fa000c031862920fe09bc05b8c3e8c530a847a4829f0ca10ff62298efb0052439c001806320c243a406a820b208209ac87a8c3f10920a6c3fa886b01c20ff47a490e5056a277a229c02921ce43a406a84530076457c000998488a741842298281008a538c3144453a1ce418482084530db63a5c12f865f0279114e2e8820b057e000422990ea8dc3018c65340298052429a1fcc6ef07f100a6830800300c643a406a82370486410474b80291df609ac61f82bf053603847a480e721ca0fe487582ad0ca34374b408ff8805300a436a86510db741fc13982ca8ca3418436d86298c523d22014c0b120c203541218e9700a6000c03186511e9200a44cb856f0dc2669c68a84973012347a014c09d04863a5c12082370006018c874820b057e1bec61f94e328b605a402380288ca34184314c6e111e90bfe022957305fd181e05082792a9118163b6909c8bf70fec40c9a0a8bd30ddc64b45d98f3a561a2e9c2812a910fe6301891c805323243ee87ff11960fe45c796210051035606a90a6860f00fcb80415b8ef61dfc9db815a841f096405f40d58ba6083c2ec8efb20c2000c2f485d301aa1d94107800300c6176477d90e9208209ac87a8bfd108a218c1668185075a0c1c86845d38daa03543b2820f0bb23bec83090e90ba641044958a7121ce17fc2e88629118e22ac43e85d1000602dc5e589d88ba71b543b2800300c609ac2eb8bfd21ce0b0437d86471836439424e8c1881ab083c2ec85d301aa3bec83080030bd35794137907f059a29740c240d5a0c2083c2ec8efb21d241041358bfd053643d441f884b108e220c2e985e91d2e0b344c1818521ba0ab487582ab1e9263a402b80a721560354afb94652d4517a65fe90410bba4184029898321ba0ab48758c2d0b2e))) (q (ReplayFast.packedGroup 6 0xe54248999f0cb5119e001810d14110e4e086913f08ce12341c98a39146228cc43a98988727000c086846b163628241c9446ba27e2c42233c10d000615e489f8467147628e45188a33155221d487e846b091f31c451f4467a48a13dc086913f28ee2c6c588839387260c045a78b550e9622221c9cb19141a2c7a086c00324b6148c2bc8353021a2c3c0f38697321a1e8c61f93590e3229f408490ff114a20c4a4b410d80c62c6c1a9800300c6316c259938924b6143427b869728ee1e8c9ac871914560c0403189d7163d000e2bc800307260432215cd191a42123c5e3432f966228bc59c8b33166e180456e410d8db604340018579227e0d4c99a832f038e46b42d281e709ee51c41b68b210856119c550442b840e1a0c5e3432f80061ea499a86db021a15e489f858b06a651dc0c4832f071613dc27e87490eba159c06085a1123a10ac2468297164256b40f386dd15422a8c54c8aa515365a3444894288dbb33b4341c09d19dd0e4e25295f10726169a315c073093e3a7a12ec49f073622243108bd910e104360318003266a2cac00193350db61a0c086933500c628b41a993350d06018c315825d15cd18ae180933500c615e489f8353065e0e2ca3b84f70e921d742d0891d052e1b74ad6862a8dbb0c0429087230ee51b6e0018c5b24b60e4ec9181c6866f240c59b400380062c3c156c593045f0d4c03740038af244fc00182ad01ae1294af885a7279613c427a81c722c2034c85581b127b6659c7c4822f254e0cdc81742ad800644fc1a982ad091a0e4c248c063169628fc5b88b5516da32c4180936f11190e4e89f806300060e4c1a9849100c644fc36d8a3914621c7451946db8e9644fc1ca830100c6222458844919b9208b2156d13f00064f2c0318491055a1bba248c06307260d4c03582ad169628fc5b88b5f16aa2db424883012eb90ab6031839306a62c6c031874b055a4ec4180862b96b222245a0439396d62dbc5b98b49147a28345a9400386a6316c92d84f50db613c40e3916101a642accb387910de212cca28842f0dba4f2cc7d80630af244fc001895516e22d7cc0f98070e4618ac2f98ea680070d4c62d925b09ea1b6c27881c722c2034c85599670f221bc436e84b3279644fc1b580030d360e4c7c446f180c62dbc5b98d2714791b6e36e84b300c644fc36d86ef969628fc5f08b548db744fc03184b30dba1bbc9e5857906a60dac34d86db0007018c5f483290006297c74946ef969228f45f08b528dbb496c27a84b3279615e489f86dd085e458402b94790dcf5204a2146dd811e0dac34d86db857e494c3d3405d80ba458202cc05900ba4592342c06316291a0e0318b2c8a2b14540848f55032519fe28a81090291124624894228cd737245aa465f80c62c4c9698b1e8cbb5ab40ab465b95da2b842358ade8ca32f040318ade8c5302dc760400380062c6a1ebce9d028a3e3a1eac3d50d560f5a302cf21246d18063108a828bc327e4416980c88cf119c55145dd8c4243020ebc4bd03ad175ea1e95948b4702b42b3453d97ae2cca233ca9917ae2a6a12ec7af04ba018c1c681410602071c086839b25b221c456f8887256a0ba212ec063071a097451d445380c62c3220cc06315b1102e0b78b6c87fb2eac65b848f19850f5ecaa88da87ab1aac24c966c879b1264c7143cb91ba1b9a1cac06316310ba6180862100e6127cc6442e787aa14f2156c0631455039e0738eac85470c0c05b8eca84bf48fc0cd425d80c628f40868a2483cf0a4459a419b8ae25d420b7d6d310da47ca0b4c4931a41027639187ba812b018c5a58b47169225b45a0402b98da309a001c5710e46144cb574001a14e000404082cc8003020474b800300c6000404a802b21ca34540738467084500ae04a90e7214e000474b80810006018c2278efb016e30fc14190410056211c4419a0b088e438204ace97214e02547a480810006018c000824102d2439468a80e71ff23bec0e781cd035a0a2404e945b22a905a674b80951e92477c83080012c4e41fc15190eb08f605a204ac1e70001020674b80010102429c0cd86ed0df20b0c37b82c121d64394873825f17fa05bcb1382ad20fe410412e809484bf429c000819b0dee0b0416195d33459066e853808100020b9cb13907f033643ac3028ff8833700040cd822f04be4cf20f3c0e501c23bec22790e4812b079c77d40818002418404090a70dda0ba2040d0610102025485342e9879a43aa04ac00105d2589c04a907e85d300047a482a120fe09d416441698c065422040c081214e0004b13816920fd02068308f49214e0af404082e905560a8486e907f06f622ea174c8f51e9102067a4906111ea41848538f491c4e3894000844b0102226a173cf491d2e17847a48e970002113c17442ad84420a3614195d284bf198c30786cb06fe066a117c66323d508b669a806316d108ae2c7930081c73b9c79980e3213908a633487a332d5022e3248647011504f627f817280771cbc3cf40318d0a4ae2014c5ed3211009ed008ec4800300a40008027231a429a013d0a72082000401480270076183c01882bd05860f2c8fb4031a1d2000401d84171df600a4307822b1d2e08b4873803123ee175c511403b805208b487390e921d61b5c32d820b027a0002018c20b0006018c15f803b02d630fa013c029000200c4b1f9631082e) (q (ReplayFast.packedGroup 6 0x39ba2f0c3730bc11b861b8954e8dbb253403189e88db733ac355c06316511a7e0bd84668d0702c4cec466b9cfa39e41068e928cbf434c561820d2085196e10184788ca30edc1b698fc8c0340cca9191508bc321b446c917724d614ec29c96908b0b34e429ec06316e5147e38c88028a1b2dc41fe8c8889df3dd485a84c721890c26287964683cb079442083088923077c0ee8296881b15b4206448f897a149c71f44718cfa1b7a1fec57507f9119e2ba8ab3141622ca215c0512021102e33187e6880f14943e243e3893e01cc4548887256a0f8a1feca6d116620a492599f087c7050c55f439f80c632a211fc23f0f190e4e28284f72af90cde246832fa7960912156c17b1065097e0e8890c84bb4cec4b341d1828201c44c8418180c6042453e40038302097c001415582f605520c0c2ad00050556203946f3481000e0018fc304ba5ef412e9335000614bcaf88b2504ba05540e88579000614bc2d0848d24b60d4c453818110da4cd44e78b2a84bb05542bc80030a5e168424695f124b63f0c89f825d16622ccc3cb8b3d066e0f8c2388899107a0dd4239425d82aa15e4001852f2be2496c9888fc306a60974cd9832f07264de45aa439381964b4c06d87f70d9e0b2c79d432f96da2d3c06580db0d9e0b2c8a1425d82aa000c29795f124b60d4c205825d0cd62d4a12ec35308164b4cbca886d0fee65520aac1d1000614bcaf885790b4212349888fc3227e0d4c5748add15c205543a9865107c62b74ce098a706da1a9c06684712ebe22620aacae102aa2bb20e8c1d104ba097e0018fc301bf4cd406f425d855a07460e880031f8614bc89f8b3124b62cdcaf8853c83034fbc0c0995483a315e4001852f0b421234af8925b262244fc0e8822da66a114a0e8c1d10cbe2c620e8c65b15cd069e1488b5a821b2dbc0318d3681bb2d4c0318d22813b2f240318aea812332e40d38cc4802b01cc28f830104b9000e2bc913f000614b44c085a12be2169404e95b303860eac1b2839f01ba0d4c296848d00da0054048859300dd02465128a3f146628c451c8a3d0d561e4c0659801142a024447f87490a7661643c440dd800602742bc852d0b4a0e7cad98981227e57c403683ab002a0ab42bc80030a5a169404e839f2b66260489f95f100da0eac00a836503861684246835301ba043464b8b2500e62cbc5ab8ada821b0d4c06e8c730eae1c643c68617021a0d8c0e88b53160a19f4b5a41d180e6147c541939515da2bac56b88870d562374b36410d969e2a0c57340dd96922cfc5a58adf168a1aacc00809111fe14ec59197c3240d02762bc80030a5a16940e3945500060d4c04e8a7d0a5a57c40318a3302aa28fa04ec2ad161a000c04e85790a5a16940e385790a5a168424695f1227e4cec0608b1f1626638c4058cf7162102764c08b18800715e42c98003013a1294af885a709ee0744086835301ba2c6a0e8c39f28e1043604e8003094a4f2c06b86a706ca09141a982ad163a2c7c3c9825f28990276001810d013a074415687a91fd62a4a0e8c09d021a000c2bc913f03a24f2c8d6852309660ea41d58365073e0ab43d48feb0fc21f8c3ae875905725c447f98f5306c61d1c1268deb20fa29620e8c09d021a000c89f822d07260cbc55492ad071a15e489f83632e3a1aa45438a4503a229fa1c9c36515150cbe62d839f065d027604e8003045a4ab40868579227e0d4c1c993cb235a12341b2839f07fa15d43d48feb0fc21f8c64087590d4e5c440818bbb02f6065c413882b30024ad47e78d3a87fb4f2c259913f1b0235348bc8bf687270274001822d255a043489f824502120ff204ec003013a46b41cf836507560ea49e584b30a4608b42bc913f07261ea43f087e31fd61d743ac82b92e223fcc7a983630e8e09346f5907d18090e4e001809d235a0e7c1b283ab07524f2c259848d0a4608b4956810d0af244fc1a987a90fc21f8c7f5875d0eb20ae4b8881031fe63d4c1b186a70e8e09346f5907d2c3202dc0c98827105660044438b7919622e0204ec003021a08b41b2824506a61ea47f5809d19350cbeb73925a845b0ab408641d18c421782086d13f021a28c451d80031466074451f820717ae28e2103d25b09ee48c20e8c365227e28c42498a3b147a1c7451c925b0966148c12287230e82440a086cb1b000611ac08681d126562c920e8d2ad034e4cfc56d41a787c6124c2c28521024a032c7e28a8328761da4277410d800604342358579034e2c4c58c8621141a2a0c57641a783864b3c2d2410d800644fc92d84b30a462c44589824506ca124c3a093a71639000e2bc913f0b16000c08681d101ae129421795f10b4e4f2c9c484f109ea13dc8b081b103524be43df81a683a3000c89f859303a2018c1168963038e123491a84f7040e2a6454d8a49045e0f8c0bd879d29e9081e0e88063045a071c8d681e7227e042421581d100c608b40e391ad03ce000c0868579227e0d4c37082ad18e2485c1b682072ac22f02116c467055a07460868003227e07445998b31145e2ce459b832f141a2cf49dd8b2083a304340018579227e0e4c0e381d1147228cc512887525a6123c80641d187260434001913f12c612340e381d1168e08b45a88ae900e64b4c39689cb16e1074691a84f706a60c04248921706da1434cf981d1169d14361808adf167e1a7c1cd449186a6) (ReplayFast.packedGroup 6 0x19ec017813b0b22048c20280c3024e095409a824502fe05f209acdab0afe449431e85ce824f19ec0178591024d048e96088b5256a22a43d7851b0ade048c09a814919b65b7ca86817f8e32696a0a4c09b181a25ec4bc861a826b1e8c093c0ad029e095ccdb958f0f8d048e66f8ce328f63042017c13b06fa0c3c3ab987105ee09141b2817d005e1c64a9887c70f0e31cc01485312001018603088d72c9667aa078d49d0c920b0cb6c85f503ea64140038209185503660f585ce813701c47f3406b80d63394035809b06f2062433d92c1117a11dc45a92b5116618bc2b789b7136603646708c9b02764cec0608969198a0344078824502321d040848ba513ba490c1e48c0f080a030c091836310e61a24320876682470b0c62680b71d6e5e149ae95491972192c8d740f1936626dc36040d981e2326a04dc06b0cf64b0445b88df117a11dc2b78cdd136226d425092bd0c2e326c99d80c112d25aa430d8fe7198a32e49928ce080d719ec96088b30c5e01ac04d80d919c64c7412289bb137e0de40c486c1198e20b46278363058232744df89bb03121b04663869b019a22f423b81232e2653bca7386d30bce17d413b829d0d0632ea091ccc7019a22f423b92a10fe632ea06cc0f11939026e03583790cf64b0445a92b50ade337c1fe8c4f06c6026c671947b18221014afd409b937626fc33d809b048a05fc64e409b89424b0445e847702fa1c6464e933b061e1d5c06096a901de32ec03891d7182101ae04d81890cf64b04459862f116249ac09a806b1932218c4c3931d0d4e0c8472a824480d7062433d92c1116249ac2b7933b018225a4035824502461a9cafc80d91caa60244c940d9995e47fc7f9944501b1048ea2689af13561b04661406b8ade25a496088bd08ee22d495a88b30c5e146c084931d02fa2e944d48cc30e4e0f2403581490246049c3bf406b80d601c48b98c0d0c9612ac2114135813619ec96088b124d604d464b86ad10c504d633d92c1116249ac2b7813b24ba4cec0608969026a0ef466d8cc1289a57e43538770877b22f423b88b124d61ab4b54944d28d632dc5078cc2826b4b0445b88df116618bc414824502322104084931d02fa0d8c66d8f8709421ab4901409b86f2062433d92c11166492c414809b01e204d45ff898b130e20cc64886c1048a04640848f631eee0b04420413586320b0ca4e83b10e320d4c16340f186f2164409d88552675026e3b283790cf64b0445b88df117a11dc45a92b51166492c458926b01360ef464b89851312128435692bd28d61b8c2e8874d0e9e19e44008135118e1c6416380f100e201cc31643bd8a4e0de40c48591027623f4187875705ee1a44cc882fc82ff0d8c29384bd06f206242c8813b061e1d5c17b8691091e47e4438409b8cf64b0445b88df048a05f438c809b192e0ff425086ad187a4af437183630c2e1ec42eb8786813719ec96088b30c5e09145d283c9077a05f438f87270e32042408c879306f222dc46f88b5256a20a4458926b0a3615bc09d925d26760c3cca387570182664416a82f712d2018443a89a7134633040688023004a21f42768123024e4bac3e982a70d6e1acc44793e5078205fc059809a90fb05247e7806b00e232d49468c0a90eb128435693d290ab0c3c3ab8ac905ee0914030885502f921c6b5f8872852f0a5cc8d922e90ab1c6442a483f897a628a3fac2b3263119ee53d933514f62a3499d80c10fea19ec544892512421ebc30d9887150d186e45f88b711be22f423b88b124d61284449861a8feb29ec33d818924ba2a245458a8d117e22c4935944d0d4e22cc9258793124e248c4fe86ad15022a1c36084a7301209143a0883f14fe1c8c160849d217919ee33d8a7b06f206241b287a3069a4cec18783b12c4e1604cfe41358a4e15f409a801f2b5104d629384bd031215f44879a3f2b5204d43fa82b28cf729ec3ab837902760c3c17b99910d2206242c88927151619ec122852705f919ee546879326761d5c1bc813b061e0bdc03081f70a1e19ec4388719081a0d4c1ad96f114cd21c61878855a37a592c3c3467ba23e22dc46f88b124d6215c2878a8d0f262494490933b018215bc54384a107fa1ab43e998030dc60adc3a6874f016619ec33c885490db04ec1be85910a4e0c3c3ab959f10d7123c17b461ba57a1ab430d861926be512a431d44d1931212e2008cde9093321c5be4847875a40fa422cf031dea1dac7844843b2ba4342420c063048a1aa4084883a907f018c12286a906b6066a41ec6c1048920ee05b835b032520ce35c85aa905b033424b99ca90570d6c55988b5115222cc92585190ade1c8c3d98be70edd1ede45e8477116a4ad40389373248503c628d84a101e23f9c0c88cf489970e0447996950995175e3db90a6896b12d42eb998c90335f8c67544458c7211123dfc4fd0f7d1af63d686bc901b000c844480580065c5a401c3151581182e3a8860a8fff000c46247f997fa0b0c61f472b83ba1caa3fac58d16ed150e00d85428f8b16cc6b043c18a6e0f02096c4c30259054e01e81528f7f13c4c56426584ca27123ddc49f31311e9e4ff94ee8ee712843b9479792de09123bfd5f90ef73d8407447738dca1b8c30b8677049a379414e476d86b63fe23b4c64d11711cb60be82448df715bc05b84a130051bc621784a3228a517c9e346ef8d72)))) (q (q (ReplayFast.packedGroup 6 0x40c082946909da04ac3b784b918220c14bb7885f19761fa424e99d501661f3a085c50f0b3222c49359177063664fc61e8b9106da5a0c64e4079805e01e436c8bae80f300bc4ac895d048a143c2b78599116a22a4459924b11620fbc3c98b9d327e042c5d54005848a143c2b78599116620a40178005175a05ec05a8cdd094226c44da88b711be22f423b88b107de050406496d32a3255eca068ce5193602cc095812924665dcc3f48ce10d4e1feccbb939d00f10016122850f0ade166445e8477116a22a44598829063e27e420781db24661d040028c491346269c4d28cdb2f420324c488631281a325c08283c909da04aca34977313ba1dbc25c86c50c2e302c0f586a10bf1001691982450a1e15bc2cc88b3105205ec05a89f9116e237c45e8477116a22a4458885707de128406495192af6503405984ed025604a40ea8c9913122e644c28631000a1dbc4429a0a83ab128491997731f3e1a9c0fb82b70dc61b940ea8ed710a6461c3f59a0b0c6226b20edc2450a1e15bc2cc88b310520c7c4fc88bd08ee22d4454924b116249ac0ed84e3094214cc3a083c131221c8ca818c4f06c655ec0c890ec8a6764fc1f744e3ada6337a207c2450a1e15bc2cc88b310520c7c4fc88bd08ee22c49ba917709c648cc3a08533092e604c06594b1081e25f2299c02f01b609146608c4319861284abd83630192624439181911e8d138e9ba91770702125cc098eb310950e06660871b198d0c7e122850f0ade16641f7802f12be2ea425083fd17120d8c18f837b0f5248cc3a08bab17f2624431884e307922e84299838107ce451425193490a8a10821c0c02f0ade2e8c06d80cd14063d1a18fc02f17520914287856f0b3222c493583ef175e1e4c35687d7173a51341b68e6b1755065637186e50ba216c41c0887b063e63940ca4583805e15bc2a4cbbd03371664458818fada63442085c10b3122063c0cd44038942100a271c8b711be22d4454968d296a4e72201c0750c4a0a5cb0b8402899f2efc356944d177512e630f8627043e1dea24dc50f0ade61ec2cc442d821220d441b8829256a31a21f7c48f048a143c88f849b14f60914287848f223e126c45888b309722a2445a88a902f610b41f744b9a4665b4c546449b916a4ad44598829116245dc0bd8109024a504ccba99b8891f164c0178245148a04240d04485863614d41bb875726d204cc44a8bdf326a0af417b86092c96194cca4983482c70ddc0b14437a23e22d445488b3116205ec4c289890216326a216c925151624840854423a4fa338a20ac7d10e96326cc2593fe828f051c12243c18e36338a1cfc8b103b7076c64e4309a82a2a52168d26f0c8e1c120edc71b192d068608c81c91ec5042e3a5924b24d6143c25c856f0b061c8cc48944d0c621e4c903876f020a17f42ea854910561984467885d0b620b4421640dfb3260c1c0b640d98d121af406c402f805e049c06f402f805e049c34640d3a4be6542017c02f0312049c06987a30b020f0499b810b0d2e3c3c1b386f0821766ccc1440d38fa2049c031898d01a500be1e0810b097a00bc0c487d1024e018c217883f0afa5aac3d580d303be076c4e0988f24ba0e0cb4f82ee8217018c09383c103421604ca587a303124cdc27d84c30612690c09380c13366042a184c42f0b02164c246849d1a2a12144f188610d2e524402393c68343049c03187d1005e034c4f7988f0611042e2b78063339230fa069c12700c632b409380631956042c0d081270b260e7ca15836d1e1600bc03183c101a60344646898f020e23dc011440f8ade166445e84771166492cc48819b032203b2085c1a1024e018c2078cab07ea15bc3c9839f0e962acc45888b324d6492ca26838f0c626244391819b02161ecc41585db10fd103e0d0812700c632ac184c56f0b26049c03183090b3222f423b88b5115222cc92588b124d61e4c1cf874b285651341b68f0b01820e3c318989103361c8c41581910ede234c8c39a0b01d10e7e093839e8783049c2b78063064232821dec535025e164499d83150eae0e0c08380d301a20bdc011848f022666b2041c5350c8e2e34041807d0046034421b948a864303344b441a180c600bc0938c8d0a6a1d94097859106420c543ab951d112a0e0c17b85e71cd6123c1188a11316252dc8ac84cf03410e0608297c8864359ec4f642978b2a126c312960484ef2f8c2eb417f9fda3eec6eb8215201a195c3b195d1081d05f6cc9884f009257520a4d7c11ec504d67248ef5043e3c0a093d6b1005d01ae16183b6805f00bc0318c8d005e164cc28402f805e1ea403583812ad21f8c36182b32ca60a5a035c02f00d663d464d806b192e19ec96088b30c5e049c98e8245005e01ac3d483fd03120e0461e8363245e20fc3fa4127805e0e04ce0806b1931048e27b875923c501ae99f802f80d6621c1bc818900d60d943d1834d024e094c33d92c1116e237c45e84772b7e00bc3d78c9d131626144c48c9709421ab495e86e30cee048c2718c992bea186c15e8773018207a420a412386ca627409141278cf64b0445e8477005e0de4035836503121e8c1a58c97187a128444980c1225a0b6c8e8879e82471e5c3e3402f86fa01ac33d802f03120d943d1933b069a029c0938d6f321e1c642bf872c805f0df4035836503121e8c1a582d7069a4cec05380c12b7e) (q (ReplayFast.packedGroup 6 0x40ca329d13f09661a6c2bc87028c97111ccde461982be527c20a45d7963a2c6cce68b1e8ba34c14a38441582be10147e1832486132dd4a038c0a85c716dc16d420186ea342a0bec203040216fc00982da82bf057c2e8841502be0d8c18483792d6210140be925d267604ec1d68cd7150a0bec6048cd5261201c41228e8f011e061cb51803d2df2013c171932082fb10140be8308882b2c5c0afc15f061200bc2eb415f861210140af802f2d620c9492e83ad163a00bc17d856d1456146cbce88b1116a49ac4548aef1636207c6fb874b289a1ddc4fe8b1116321a9c30b953d1625057e184815f005e2c7a183c30720650bc63a5879305e10eee91088be85e31c8c17892388613057c30c8309082a0eec2e8c30f1929105658b83098ba21054187861902be108c67283091779108e64e927d173910562e8861902be1014211861902be0d8c20a463d99ca2eb4a0a8a8a8ba317442ebc30f161917460af86190ba22b642eb8b1e8c330c3464a815f06360c345868b9d193a49f41da8d0c877733645d38a85024a335c0bd87930775108e60688bf24da108a2e8cb6f16e6174457545d7b2862c6a211cb75084630ecb6b8a62884749f46084415882a335417d85d71756108c6c39415159d175e5b78ae90c3228ea20ac415162e14ce5d38cd702f6697466c441585f610542998bad117e22c49358baf0e9650aca358a4505621edc2eb4533917e22c429985f9ada63392299c8bf116a4ad4b6d8532882b2b6420a8b730ba318fc51e44158ada2acc458926b0b1217e451f43b5917e22c4935841519390e065598b2c82bf1014919933502be05f6b58832482bf18f41bd94710eb20d8c919817d05820ed40af81c882fb17449198405181a0d8c202837b2466174499a87a92e9e1f8ca38875d0eb223046ce82550c7a0c940db838102fa0eb44ed8b2b2faa0f220bec17d0649191e59580051a0d18f699a85d124661022318ccd5016a2c6a2efcae90fb62d42204c62d1a0d0f0600e85de836f14a40db417d8a521ea42c7857d107e1024091818b02c205f483e41b7878206da2efc011001200641cf440991ee10242ef907c881323dc29484bd02c245f42044381a466195c29283808c5b02d45954627969e1f6c57345d1a66a174430fcc950c3702d458645d1a46610142e896b123aa0c922e8d3350ba118662b685f980e20c7a2e8c5d106c60decadf92330bf20b046a0927f076a16dc0afc15f317917e61b184050ba214a41c08c9717fe188c80683ad21850e06919837b0ec60e047db911326425f7a2efd701036d174691995e28b330d8cac943c1909e664cb8084d50016474499041b78a52213c11284d92642044c0db911280970d8cadf80b5021614a425e802f0b26041c2cc82d70a8a0f64025849b076616c4b8995b70e7e17cc2f383c104a6276c2be839902260574bb6983c87830d8c08580b52b4e0a6c1cc80b102060f022d8c2d7026656fc24787570e72156417b8a1110e50f669df9094809702d4085852905ae041c2d8825304aa174411292a300960f647c545d18afa02d22d8c0b506c6042c2cc85b1097a14a42a281330a1a0b5c08395a7044a4a8c0258103078202c414d85ef0ba206343478f8a8ba356fc1a688730aae1d848fc82f6878353acb198519104e0f0466d45b1909e09bcad382248b330d8c1d845458266163c3af8e3f1f3d143616b848f0eae152c2ab85590f160bdc1a697df1579042e1b1810b05825ba428683632de2042a16bc2d7238114ce93e8a8c8a1b0db41bb81da89c7149c0ec884f2cfa13642a987392e02002c00791d12eb1042e085836306f6164c01799388973300c6068cdb0c4a32da085c10b0b2600bc0e483633275126e13799948217042c28d8a7a891f1d5c435448586b60a1a21bd27d1a1d103e1ad8bd0880f14346c143818cae3edc2d98380818f05ec2b796431a1e031c55943ef83920ed21e4c1491ff10e7eadf970287033edc8f68406863f146c09288252b350c1630187e483b705ec95d81d5a4fa2a5a0dac45904fa116a0d0c8292fea488a0cac17b0ade1e4cc1d81b5081a23fc48484e122ee4a5cc33819e828f1c641a9840c8253146c092942e818b149c40a40b5800a621c06280b4818f22c48bb8104818b3b8400240b5848a143c2b78599116200bc05a84e3175102d6122850f0ade166445e8477116618bc458937522ee00143d784a10f460d9405a80c5018e0324759957b0df60e040588c4f0eea1a8c2c0842f0e32177a063c2450a1e15bc2cc80050f5e02d4062817b31ba22c2062c50f0ade1664459862f094222dc46f8829116249ac017895d12b22ebc30d874b0d5a4af406380c50fa64e7430c85470f361e640ca40b5848a02d4287856f0b3222c41e080b5005e2eaa05ac0b5310e0012082c0c912e502d608280b5000a3b84122850f0166042e2b7839f0b3104162c9802f034200142c9802f03923c5c0a340b5805e00142478b9d01670c6c1bb93690eae04cc44a82f7090a31aa03cd6050b310016122850f0ade1664458802f000a2eb4b6991db19c90016002807901660dec3d493350fc61a9c3618e6d192102ce122850f0ade1664459882900f227e40bd800507de042c0598c99086e3272059c50f0ade1664459882902f602d445e8477116a22a40a08063093626e44de8ce3019262443918631281a) (ReplayFast.packedGroup 6 0x54c077810b100a000c05d8a2d165a3fec0c2418faa7651320c2cb2f192e1e4cab78adb33c64a220a9c0ef101a042e08581850db1042e07781db0176054c0858b291a1208bc64b8d0b01de501c7fd8bb8821703bc1d783632e2e325c0ea856f005e03bc96088b10a92042c0c74549813603045df88330d5a2ed414b9145176507560178a4703aa2a521d7c0ef03b628b45968b2f0a365e74458926b0f26325c04d80c10d5a4b943eb92d115b5054e919815283b70b040cdc3b906a619420a9c0ef06c63fec0cd815301de0d8c05d865905820ebc1b681db0cf62a4a0edc1db0793342c3168bb883b715bc28c854903b60f2232cc0ef07663fb41b68c970cb20c0c33dc9611a0d196654a8a910aea03bc0858a6d177619ec5234423a56a51ea0a9c0ef06c6422459583b306f2037e0a98ada81770d8c05d81850cb102ee077842300060ecc1bb80bb084603bc8b1854d0b1614d4b9280df0e591626064872688470d8c21180ef3275108e1b184230b1202ec68480ef2e2e049c9198bbd1a225eb4064859f86ea167a211c363084602ec2c4923301de5c5cb5886d3992e342ca038bb88d13334ca038ba6884702ec2c49233024e108a2c4c5891659196607783b881bf14d406f87870f1260bca59464781de0eca2c4c0bb01de0d8cb8b92332d622cbc56d851186ea325c0649237122e4a5c90e8b2909426012283c5190ada16a2237c003077102ee0778363327602ea1c0cae715d611bc57640bb81de5ac40cd80bb100a0e045dd836301de5ac40cd80bb100a0b041c083af06da2ef45dc83c9a8562efa1c0cc9902a63274d2f8c9a82a72ca41c088b124d62cb42c48b2e81775ac40a98bbb2d62066c0a980bb235a0f22237c62308131ab423743c995b6325c5de8bb9177e1ab41dd415381de0d8c0a9817f830a0ee20a9c19b017603bc1b183b902fe054c595417f81de0d8c05d819b077210240a9c529097a37647f697250e0a3eec0bf82810426141c28483c902a639d2204c0ef0176066c29484bd235a2ca46ec83812e4a22c40bf9177165e0484944419b81de0d8c84440bb81de0d8cc9d96b103362eec0cd80bb048a5ac407786d90582191c56d8409177e2ef496c86570cb21d2c2b985130e4614446288e508c8f2034204cadb000a2ee20cdc40901de0d8c40282c12dd20ebc1b68647048a066c0028d0b0c5b697c684419b8a262ca439c819a88135ac407783630d120ee40c284090c5a162c96c852f0cae5e9c06d80c91e3a3c646d482152e4a3c4a204c80d08111a2605d80ef06c60ee40c28689048a1d340028fc307660db41e481030da6342a3a6cfc30a262ca41d9819b06da1ce6a158b2e8d130914077837b101a1a240028c948d132cb42b885131652624408194d30fca325c25086a70d1102ee05d86d905825ac407780bd0e722fc4574800517d64b642978bd30cb25e9c3dd8bda8e730914b5887390ae600143a68bbf0e962ee496c852f0cb25e9ca7281031ca21c8c5f98bd50f762f723a6d6b1101a2ee239cd6b115b502ee36c82c101de02ec2dd85c30b921734ba5973d33ee4482396c0ef0e091c9e7a08f2d041a3caa382cfbb1f5208347f646fb86c60dec3d483c081773f0c05d84088c5b18b45948d771af6501c6be40bb81761b6413982452d6203bc1b186fb07660db438286d3020605b4b9c964f0e3f3eecbec8f228e0b2cbc0028d0a8df71b641408273030a0b04b5880ef06c60dec3d4974f069a062c37d8f99322e1c0eb9591448df701b4c8399171f311b8e27a850702e91b6607798de8da748f42898d09033715ac0cd46bd8e961c8c98f94008d6f146c2908b628d671d2c35946b59476026c5b446b38a32188c9098e1a8d1b1a3464b46a183b2077434d82948d1b1d2c6d746898c4601e233dd2b728f516a625080788b333c1c0c88f94864b195c25c900c83e70524037415f947e2d543fb85aa81df2ab407741398d5a2d8207ec24501fa07cc58f40fd8a261ad2077c0ef02be070c962813909f268dcac492c706f2101439481892d620d8c2cc82c10b4a16a42a893212b4e03f4c7084a9064a1e144ca85b70b7e662a2ccc0ef02be070c2cc441597fe0c3452c41f3a612338a077c15f080a07cc186932b061e03bc20a861916ea303c0bd8c0d34ba304230ccafd15aa2beca8d8af8882b289c5308a651482697c53140ef83e6105430c867b175a07cc20a86190cf601c4187815f26560bec5d78bab261209149e58a17091a203c48980ef28020ac4a26467b80e20c3c0af82fb02f61a2433d8ce08d1305ec038830f26560bec341817b061e0beca039a5d06ea336c72f828b04891a0e671867b8192192e29091368c3310540f9830f02be4cac56c82fb0c3209149e5848d024a01c406480ef1016203c8bb92b525124e0c5b846198bae0dd458f441583e6057c995830d06ee10541d68a8d2f72291220ac15f03e60ddc186932b215e2a341ba8a4483e7057c20282fb0c320eb40e2841503e6296c32589812466592489f906f0d9e19ec5c388ed170119ee092955f106e4ad497b8c128c97101457881f38d0610140af858b0c321054296867b038a0eb41b1913f0af2491404781f3048a0464586810900e2395a0f9c90f03e641f4325878125311a0e0af8619038a29ea33dc2032cba5c942d98755315919e67538e9b098e3972330ce8f31de))) (q (ReplayFast.packedGroup 6 0xc0c869905f0c460aac0c341b79c8a48c43ae96f5148e2a4c64b80c90c46061c0db81bf042608648328ac5203106fe73e8ea1041a2b1473c41b7811e5ce48a386bf1e99061eb7a92311e82435cb9c93130cae0e4c7db40df83860714b7480df00e2070c0e290971d1e0c0c3c1973929da2eea0c2cd0d0d1a2ef20bfcc8132f62eea06fca95148e2a4cd2f8a96811b2a54523808d152d022e07780df01160614045835500f1022e06f80bb039201e40bf808b188a1d5c09980ef06ee5bc417b8cd903ee1a245f68d7902f60dd406486ad10b266aa045c17f01be02ec0e4853500f248cc0458d09058248cc369408b9a1203bc36986330406022c5dc417f81be02ec0e4853500f203bc05a817f02660ddc28688fd0b6105fe05d807901be072405a92330a6a03bc0bf83a5036e197cc258b9c82ff01e405a8535017603bc0bf860b0c66080c32d84e302ba044cb8d86d082ff01e405a84bd246614d40779097192e12845368239116e085446f92bd1939037e03c80df02fe049c66a417f80f2037c0938cd7060e01e406f80bb01de05fc16086a107920df409381bf2b5e4cec66c96ff0e962a149a280711342091474986c1030d0f260bf80df00f2049c05d81bf15220c0c984824506f206fc07780711d26023cd0f92a123fe322c3e1417f860e01e406f8127017606fc0bf813b00f2049c05d81bf01de4cec66c96ff19a61d2c5428e130c46222403885211146435c6598e930d5a32fc20e982f120e436c1f691e082ff45246858a91060614840bf8c9686ab049c64a430781be01e407781270996325206fc30700f20f2416080df06aa037c183853300f1037e99a80de860f02ec0e480df00f202d41da83c905820c1c5d5837701de012c6c38d81079b0324250859e860f0f345d783bb17e6188c356830687770eec3568ba8879b22fc458837701de012c2fc43c981be0ddc07783b0876b14a425e854481bf037c03c83c908060b0406f8079079a22fc28c88b124d6325c2c183b5099d100e06f807908060f261e48d068807100c03c42399c1a08e2201c0bb039202d429484bd01de383484b972520ba11e4d0982151d1e60bc86143cd977610dc68643559afa2fac6bb94071af50c1e2b785190b51037e0ed96f50d4e326464a8c972bea141c64d407981de037c03c82c12a8503f6a2680fd142e244a0dec20d1cf101e605d807901be03bc0de81c50b160e94705909706aa1d5c2968c7f0f1a2f7c11e9a132bbe0c1c7474355821628aa0dec0ef017601e40e2858b01be06f43ab852d18fe0ec43c68bdf316208f417787110e8a126c2bb80a5145601c433541bd838a28ac58d8071038a0c0c7498139a27e023a08ed88d2f3a128428d8a3880f301e405d811d01de037c0e4837d2de2072409c818586fa04ec3ab82f70b22123cca38061267504e609c8a3d16ca2dac5b783030d6504e60c28a3716c204e45b186b70606188ca26874b2a75061699d80c10d6a057e55988b124d651343568b1880f3037c05d811d03920df403c80ef147e2dcc5b3851b0ada5e7445a8887256a5bc451f851b027616445b6815f013651ec0608b71037a1d5c2af856305ee100c71f85311695047606f80bb01de06fc0c2811d05821a841e685350eae5bc4537962d06da18cc30b835515ca2bac56f851700ea1274b0797ed25d50d56064835501150f3605d81bf15b20f344a98b652da622c4b06911f0d362d241b48244879b2c5c1c0c56d06ea587cb69964328562d44458817912a2447c41e411d81de02ec03c80df037e061409983d92a860e941c085350eae2254a8e8bdf05ee4004b258007002660d42d8811c87030f345728ae715d212841c043cd879a0b445b58b6f0d5a1c6c25088db32ed0f365b0813916c60dd431190f331a643c2168c3752da650ac4588b6903671284c46418580f22c7a06fc07901be02ec0e181c501de2cbc4a08943165a2b6c5168793024a13240c28071288e2c94160956d095a3a3c59582d1011d037e05d807901be2ca40d981c901de0de4b7841b3965a15b45978c97145a1ab42d5809b052e2c9406091451645037e05d81bf00f203bc06f853503660b04319820315b6022e064909720ba3cfcd0982152d9a3a3c8618057011506ce5978adb0a222cb206fc0df165501e699a80bb01de01e40ed81c5255a163c1e6852d0ea6078c3c68e6333820e9484b8e0b1bf2684c747803f0366056a1e6d2310e922b6c5958c971b5e28b203cc0792466076c5958b29165a2acc2b688b5192e108c5164079817606fc0ed80791659076e077981c80f348cc5958adb1652325c559856d0a32128431180c9117a01e423b86a70d5e549c59298091645075654394071489063e0388ce306061a0a05dc0bb06ee0d8c323417f8c461ab40c7415394de5cd2090cb6d2da62b9a085c303163502ee077810b000605fc0ea815301de042c40280bb192e076c0018071083618b4d1b92c5018213e4090864b0ca20c0c35683cd0cfe09148bd8577332e39c48ca96a2879b206c1e697a719f519467f28e672d46241c01e8ec303223d62325c071192e344468783030c464bf47338fe9048a5cbc8bd441b8b164fc42968fed1bae39d4b92808f1f76106c10a900c8c5b15247f683031a1a501c5dd454980e22efc68783af82f60324181864a83b7000c54b8c97152a501c7fd8a4683ab) (q (ReplayFast.packedGroup 6 0x1ab406496d30942177c40588b111b61604076960d016250d45a340bb86da0eca025caad00950236c4493bf1a09022e2508793197a4b9202cd05f1cfa086480c404b80b2012c15e808d1935016605d805880cf18e4c34405980ce01644c0806700b2012c0778445057a11bc0e180032dd20f6406980ef0c164f2c15e800307625ba42c5906f121e022c36781d91a0635ac8ac85cf0ac60cfc33a40d381be03bc02582bd00ce016400183b1088a5ba423781c307b214b4922808b03d607648ac906f0d9e15e40e28119048a162c2c980d9053210f46b5868f25c61d4419d80d281b3037c077805900ce14b402582bd00060ec422296e908de070c1ec9245011607ac06381d922b241bc36781c5023209142c982550672238495980d38e2e1c64069806f0b32100406c40df80960af4033800301de01641d884452dd211bc0e183d90a5a491404581eb03b245642bc858b051e41bc3678279184610fc2b3833b018e19d447092b30e2e1c640bc80b1038a09141b680d301b21e4c06f84010fad037e48888293372075206ccbaf29f22a32069cc9711da2c7a063c5410f19022e2bc80030b165b64321808b053a0a4c25f843d2601022e2bc80030b16113c21f829503ba095419f92e280cb390471884c71b890166033805905160164025806700060af407796e90ca501660808067011603bc001804b057a5ba42c580fd018e07a406984bd0a46037ca77972701ee016412595f100ca3ed2069c2450e8204648c886c6818f031c082836d01fa040403381c3011603bc001804b057a5ba412396d902ee184430987a7053a036433b824501a601ec0bf857127ba559207ec105020253c430b8067018e070c04580ef0006012c15e96e90af2034c291815081a70db412280fd0272034c0bfca8919b632dc8bc8baa82af1f0c0da834682a3162c25e95b52eb65f7cba080132a9904e62b88ce313ce5cfcc6a8e50820b012c03380ef000657ea080d13f00cd03f65958b1f15b228acab6967281ef02248b740df8a4612f42c595b52eb6004c07b8f532b4a092a06cd5b52eb603dc8b240d3aae21af2063c04b01de019c0019736811703bc0458066814b0444080408b8006012c15e81c5077101ee58c8b1f1636464c58840678176325406f802f00ce0d8c02582bd00f61a84b4481c901de02d429386490f1a1d240698b9106da00bc2ba808b0f264bac63285171741022e07780b50a4e192406982bd0c665b645c8836d0c1600bc9198baf311604148bb88b1118634f44fd80d880f7019c06f807b246600bc2ba808b0f2631945ce408b805e2efc64b80c91f5d01ee1b1804b057a03bca94406781760d8c03380df00960af407780a5076232541b680c71739019e06f8c9500960af407780b5005e0d8c36c808b06f6072429495bf097a1ea42c780fd03d607a409c817f02a2154c0c5969d073e01ec098824b00ce055c28541398a5212f40c281390c7605420c2d5bf0b1e154c0c5969d073e0fac0abc759260a09544604151869605441a682552b7e163c98287e5030a183c3068157049506161a6834b2b7e21cc6ce82d9073e04c4b94417f8b1e5d043278509060904e61a5813902a300842e582da82730d3412a834b2b7e163c2e7930505b20fac1cf40fd8f52163c2be80fd0272091c1df824c827314a425e94f12fbe5d040a892a281fb0214950824d229a427c1f540df961a02ee02582bd01190296077836325f501e6b06988d09422d12025c0bb00f202940258afb01fa07140e18a63170a037c61a9179227e309207ec07900962bec05280bb01de30c405a802f06ee07241da8c3b17222bec618802f170a0f3461a404b814a012c06fc0ef06ee2e42025c0a5009602ec03c81c301be4cfc1848c1081bf02ec02581c3038a029403c893912762bdc5138ad5024a037cbe3860515f9037e05d804b038601e40e28a27014a4cac30c404b809603f409380791811012e07e80a500f202ec0e4813301be31141bb817f0aea03bc05a804b091e2e1c2c6832116f5037e07e80a500f2037c09c817f96fe30bca038c3282730ddc077804b17060eec5c340fd80f22bba06fd335014b01e45ff408d81de1c92045c36303b501e61b1808d0176022c0e2858b01de0ddc06f813900e201e42968c7f0eae1e345ef83b109360b5c3a298b10aee029411e866a80f303f409c8071011602341bb80df265602ec0e1807901de05fc0c28bf717e61ab41818186830b01e4045813900e206120bfc07117f60ebc6c340fd82fe04e4045808d06ee037c99580bb038601e40c78bab17520c0c35680fc831f05ecd2e940719b505fe09c808b011a4cac05d81c300f22ebc0bd818e8273022c046837701be4cac05d81c3038a01e454681d51515037e07796f0811b02ec04581c3038a01e407780df0a5a48cc0bf82c1011a0b0464b8071074a070c0e2858b01de06145df86ad030e04e46c88e99036e5c9473e41b7841a0a7c73c826f1d01061e0e181c51d26436c04787832e72451c3674185824a0324a09883710724ad4408867f066e54620bfc52d0b16425c7059725342604e474740df8176022c0e181c500f203bc06f82c1030e02340388c970a9206143c9817f0606188c8018e9321ae0914b9793ca830f02ec07780790116037c1d282c10386071437d81b7192e061c5dd9179227e33ca0c3cc971c8a) (ReplayFast.packedGroup 6 0x1ebcadb92a114562c6c0b88aee80ef01ac92e933b03125ac40938377267e00ac02583a907561a4403b818703b65c5419a818e80ef0d4c2b687af0cee56dc09b92a1121206eca0c406b8b2601ac03b81c8826f1ee458f407780d6012c09b92ed06ee01dc1858079058600ac3d781330a520d24a4481be826f164c0eb819306ee01dc185999100f20b0c01584bd0f5e012c0999489018601aca96813703b60354b95857d11ee6884c5e91b702ba1b0412680fd0c8236cc2cd41938b26064c0ebc1c900d504861a395a705aa04820c9c07900ee0b0c185837700561ebc02581330a525224035819306924bb40dfd6e10a96154426c82ed02ba5cb422886410e0e1bfc9899778832701ac1bb8077061604cc061948906b6664403c82c3005612f43d7804b2a5a04dc0ed80b101aa5cac2be88f7344262f48db810302ba1b040c9824d10521904459859b117e0cf46d941378f5e06fa035c37700ee0c2c035807880ef4cfc0158593026e0c340eb81c915de28ac0258203139a681c2928e7500ee2c42101c56d05f62bbc515851b2f3a22d44548fa90a362c6c58f8ad90e960c7c10e877683af0d6c13b4171903e2c4209cc343015a428209bc13706ee664403c933f00562c7c1c08ad8826f0d6c015807906ee66443d785930afa04dc0e48133073252240ae817102720eac0404171b44205c209cc57d06ee0e640818133291223dc06c804b027206fc0ed80b1017e2aec219848d33fe405c22c41bf82665224d108529332227443b081539c1a054a09cc8f70272057eb0491f1203504e6d1085290266664425e89d12b6e1d841f6813905ee3ed422a8d98826f15f4015807906ee1ebc02580f502be13e428489cd026e5c4c16b91e32b6e5114a2d82571f95057e03c87af00560d6c1bb83b301ea06dc1bb94890afa12f4c7e8dd902be5c5417791e323f251ca0afc33106660cd47e8842b107e0a9415386ed01b63d3a07ac57d06ee664425e804b026614a407a96d1344252240af817186d256dc950415f86ee04cca4494df02e26644025996f2dc63b4c281876105de516c4e88fcb068a0d0c2d14079a67e01e4093802b0b2603bc0af8b1a831f20fcb534187a6760df402581db08d2538a0b1c58f03ae5eec2b2840b0d490486b83811dab96136a07dd2ed018a15442a9811d09b2511450e911701f6139208ed7132e0e54fc6418350818b4bb48ee408b80960b22013da012bd2009a03cd33f0056012c03c8aff009606fc5cb83bb173501e6015859300f207242b6804b0116047445888b306ee492c062830b07660d4c090985b163d03160b18657201a3bc4062408b80560ff466d869f175101e699f804b00f23124627808b171103162b68af9168e2da433e96b880f303142948133005612f42b68079030e0dfc3af87a927721f9c35386270bbe128428c82e1116e237cb36418780f203140258163a86e061c58c4079a67e00ac0628079116222dc09088df0942603443782d1163d0316015818f018a5dbc99f8103009650dc1ad93fb116622fc203983b121220bc41d40c5a67e012c062857d06910316025802b0a52063c06287190f5e164c186835b02c608341d5800121a2090ccae8202841b0c341bb8133018614a408394890afa62f415c94630499058e18694df02c6090ccfa820399c6336c0458baa831f00ac3d783b5061a0ddc08381332912012c294818f0e3253bc39f96e12b6e179c2f980c50592058c0ed80d5317a0814a3192f505ed063e950818e83b718041d841d59f5240441358ed0831f0c9432b835b0972439c1d590c282a70bcc196833505da3bba062c0c50a8e1e4c2338406818b0d6c20683fd1a9100ae062886d00561d5c18780c52402012c293959f2bd6164c0c781528377146c28b8a3082a729bc18781c91fda3ea40a98219132106de1bb83b6836765b417a418f8eae0c3c29386332b3e04cc1bb82f7091e235c56c80c91b6500ae025933f005606160df8b8880571d5c18780c524021c6402585272b3e57ac99f859306b606140c78a6f061e07247f68fa902a60864015418f86b629bc3c9983b12124a5c960840d0a2e062e2428a4a830b0c3c1bb87572402012c293959f2bd618cc099880305ee123c1028e271bd203541988df4818b06140dd837d031615f4062418b830a04ec293837d061e1d5c17b9991302e1cc42c8852703120bf20c2cc45009606140d981b7037e063c6228185036e062c0d9cc45030a012c0db81d5036649f464241b38eae49f40d988b3105227e20eac3fd009606fe93e8c4e836f31140c28ba900960ff45c441b382666254c4685171a965be46af419782265dd20c7c17b188a15b41ad818f258222cc66f88292496065c28f82c6831f0d6c1bb8c45159a15f40628719050d062e1ad817b0cfa0ddc2b6857d018a1c643da8909252e20bc9608595032e564453f418595b22c642b6804b03161c6458f8b4d0309062e0c585270eae0c3c3c58617163e48dc356891511be11c20c5c04b01162c2a0bbc177163d061e2b68185112e06ca0c2cb19163e2bfc33e940e82ff00bc31e41779bfa28aa0a8c18d04a6686209bd5a92b5604dc17941398afa0892082c17b2942557a080c75527bd03f606480cd15c103de14587fe81df2c7c0178cd880e301c444040dfa5e256c206cc529109e5724b80822481a72ba45b18b7116d2))))) (q (q (q (ReplayFast.packedGroup 6 0x49e186804b01e6044429484bd02661d8417b91f905920d940934121874a6564a7240f382221d842df8133062207f406182f501e60e94cac932281e703cc2bf99b081e70c4409980c3022214a425e83ed024203cc986925d01b504861888761026607f417a832b018503ce08882cb0c6e0c443b0813303fa0bd40618339041614a425e83ed02421a5c07981278aae4992079c2cb0b82170c079836d0a5212f428583e10c1a15fc29484d5059664043e586fd0f22123422481e10ff2018c58293d91615048608882cb03fa6404188863704921d8409982f501860ce40ae871e823b2ff46378d88822314a425e813307da1d842bf8111023a0c3418a831101b238349e694fd23f2142c306812109ae0894457816120fa620c499899b217e4322090c133097a14a43b08e0d0a1618348fc94fd0afe047418880d9061a04443e086ff2066432482e90c3218e084436b899a823b04443b081330a5215fc25e811d23f2183c0fe860901b23814090878b1c2a390ca6e8e3682431f0437f8c28823b0444099876102270bdc19582f482231d8447b81330a5212f40899901023a048417b82f5024e53f4285961907e20ce42e185c10a5215fc25e95512036115411284d50f7a044496f41278ec204cc25e852902420bd417b83ed0b161c240938bfd2c3218dc31d8c63096e380a093c3391bb9048670691f8823b04cc29484bd023a47e417282df1b6104767068311061a044cc808121023a5824c96411d8f4623dc25e852902661d8428583f10b8617042bf91190239048647b8113062212f4294813329fa1d8428583f10242170c2e0857f0f7a049c22a911926661352093c8f702260c4425e8529026653f43b0850b07e204843de99010b861704294857f097a049c22084d4824f058483e903f17f90486c80857f097a135c112816120fa2ff40af845504526912089c6a30afe044c2ab87ca822723dc25e852902661d8428583f10d46170c2e08113053a0a54050811d820e008a089c57f01b2044c09984bd0a521d8428583f10b8617040839906822714a409984bd23f20c443b082f501861a8c19c829881f7018c57f40f58a5266dc6cd82671bbd03a60748eab04da3ca2074c26904ce3ac2069c0d304d2099c76640d39d7609b47d340b384c23d9c263906a8137099c130902280ef42cc7b984c7218101ae7ce82691fb9018613690c680574cfc015988700ee01ac04d830b0056018458c8a2b02ee447456c88bd267602cc23b80c12a021fcc58840b38f460d941bb804b0b22062499d8691069a474cb1380ad0b6a1f1ccdb874281375ac401580610b262c7c58c8ad90942026c06996d33465026ec4e80b280d701dc185806a80ef01dc030804b0b2603a40e4933b018203d45848a2901362ff207ac02b00960d9416488e9009600ac3d1836506ee164c03b80e92b5e0d340e4933b204a0304030903f016203549e0866115ee3f3451340e980960b24015837725dd01de02582c9061a01ae482802b80c200ac58e406180d6621c030802b02fd018603580b5097a00bc1bb802b00960c340998529332252240308c4d06ca1e8c2bf87cb120a1be4376848310f21d841f682f701b64e7c8fc406180d6621c1bb806b00c254b4015802f06ee0c340999489016a01ac07498bd005e040c03b40e98a5204cc18683770eae18cc24782f711ae36cc03cc0c9175901de5d6983119c101861bb830d0266522405a852900d6012c1a9806100ee0b0c074807925da5b8443484d9016e5c1408198632a662aea03cc2c300c214a41868377009603d409980c32912664408384bd2d3a0e6403c815d049a5f7432081fb22b2173c8db8023087238342b340e9861a0b0c0db4077816a00ac03083530a5201ac02589cd00ee0eac07480f58a96154417680b71de503a6186802f016a0ddc1cc810302ba4f8c5c2835d05f101de030830d01e901ae035807706ee012c074830b059200bc2c983ee81d30ddc035802f0b2601dcc9c406b809600ac1b2806a80f314a40cb4077816a01dc2bf8377061a04cca449991005e01e406199fd07b2449a03cc04b06ca0ddc164830d076101de025802b00d731342b7802f19ba694c5d64061861a0ddc099875705ee14a4025806107562254113815280c314a4099830d097a4c8ca6f8113112a54746ec823102b500ae015807700c2012c1c6925d2d621aa2030d33500f2164c3d780772d6200ac122850f000a15b499d80c1223e22cc45a88bd249622a423b8b1f0f26018403588d130761ecc1368631145603a40a2950c80c30df401582450a1e0c3c030952d028e5272030c13b061e0df43ab82f7328e4cec01587af00c101e63d7802b048a001488f88b711be2c7c58c84a10d5a59b203bc02b048a1ebc002933f223e22c456c96d3163d01ae3918b1a805700ac035804b024e2bfa035c02b00962bfc015804b267e0612015c07900561ebc03596b100ee048418586912dc20c2c02592ed06ee00ac3d780fb2e2a0b542be811c8243012c976933b2d6249741bb89cd03da07bcae992cb000e16cc102846307520eb437f943d024101de1bb807900ee54b403b806b26764974093804b026e0eb481f902713ea40943308aee826f01dc035933b024e01e4b58802b0312164425e804b0d2215f409b817103c2538c06a959d07b644ea0b8c0a7015a45742b341378ada) (q (ReplayFast.packedGroup 6 0x47c2e585b90e7a44340c28259078643ec2ed8137030e42440c782cd050a09fc1058f0920a2025c50c418fa12209641e190fb221a021c2e082cd0416063c1408ac5046a3c248848ea704ca682a0c7c3c321f6021c2e085b9023a41440588999079e0fd424e95210c9e22f488484772da9061e0438005023e172c2dc873d221a061412c83c321f604dc138826f04e643b48288f0908ba61742468569059a082c4cc83cf140a5484459862f099a064449f4185810e047c00285cb0b721cf42e3801d002a0dac876826304ae424209bc6dd000b001409b894c82ff047c0439a271435058e2e580870b72047c39e9969221904de0b18005823e00144d0411f810e047c0c28063026e284c05a89ec826f0614031811f1b6e05fc09b86dd12ca62144f941379b6e05fc025800f0b8e007405f813707b1061608f8db702fe003c010801d002e255c4a48937275225320b1c02b1285047e0bf811f02c505fe0bf893e811b01b42e583c50b7239a4046916082ff3b840318494826f095c09b417786f230e209bc06d078e0f1409b417193e625144f8802f24fa2592043c08702c3058449f40f184d240ca043c04b001e16e40fa80870b8e012c00e82570b7205c435280f082e348cc04381639b6e0f62078c04b001e007405f801501e205c2043c04b001e007405f806d078e171c1e28257010e04de6ea93bf02ee122a043c5c70096007412b800f017e00542dc8379010e05c416181f101e3058c1d58fca810f021c37c86ed0905021e2e3804b003a095c9198137001e17042dc81f5010e0c6432480f12a0252a2043c13700da003c2e08017010e0814743818509561bd40bf4185802e1704102800f026e021c241921b1dbe05fe83e891e82ef1bac37981718096005400785b903ea3b520a3c0b500dd04de0b8814700da23ecb58813682e3051cb58923307b1058e2e3801d04ae04720a3c06d0b1a59ec0078021003a005c0a3416180c6263a0adc53523ce58b20a9d069053200520a8c06d07860f1ccdd414da14e41cc13190c6828f270c0318974826f01b41ec84a71ba9049e22792448243018c1b78ad8823b0a6c0f08014822310c48ce845881eb1e7489440a9a28a602406086a71bda611200ac121188e2bfc0318c3f002a260483780f524b2070c05481111712313c62483dd1885044657f8063187e48cc00a40f595fe018c00a8111293d005657f8063187e048408e8127189a03d46238c4b189e00542628741187a0ddc623801500c61314088872306ea3ff207ac127023a2bfc0318c3f0f5204dc7f580f500c6313408887412a5e405209bc1212709049e09087af0152311a08ec12115fe018c61f8127023a311c3948b88824f2bfc0318c3f0f52049c7f58b8a824f048457f8063187e4ab499f8c58823b018c61f822f188e312c5c496b10239048657f8063187e00ac61e411d80c630fc534811d0e921d2c9188c60823b02a400a931d0c5e23bc03184c50222310461f93452d1a0bec1818c970ff20ee2088d8c5187d041e897847281e7125c1b883210a7214dc9ec84e9289d005600a80f281f75d8cb9889130e324ad4a8b975a802b03ec0838ad70c8a0052083d9e9002b041c61f8063002a31040888a2906022c0c07d80a90f5e148c2bb858b095e0f448ff8b0108fe048408e93030712058a090d39b015104460838015038e3102083c015188203ec0e18a76802b03ec0838015255a4cac5c54015987e018c5148c3f0a4615dc05483010222188424f8015029a1de43d883ca822330fc031828b1611041e07d81071736524c088410781f6041c090828b1729048607d81210152524c61f8301273504865218121292630fa090c0631451041e0548621093e041c2048a78820f03ec0548577020e0f8c4899005023b2e6c0e18111987e018c58541078152148c2bb97a717ae31d43a583e312264a1207dc0fb187e041c9958c4f022205ecd2e80a8822303ec61f80a916161e4c3a596b3288e28a2083c10701522c040bd9a5d18c1041e07d80f58aee30fcc788003097a0dec3d492312dea1d6407a86bb329e230207aca691602325c8bc913f18a503ce1228c3f00c62c1a06cd91301b24134131902281b3096c134908e81872634031893c814b04cc294857f097a044405293cd0aae156406c80c306220b141b380f304ea6432079c34d05ba6862061c0d9014a04440619901058a07f4042863b0491030e47b8111014a12f42948133279a155c08380d9018615641f487610b8216fc2d98367024e0bac61b963b0c2a18ec16640c38ec2170409980c305ee07fc1628367073d036625e8529026602949e685590aae163c2c5859107d204443b085bd0b6623dc025830d2cea00ac1bb836501860d3417b89db2c5e183c08e8da101b206e41588d8881b315642ab855501ea385a052c147026e0294090857f01e6036408887610b86170447b81330a5212f43d1810702a20ce41668699186e0a6c2859119232d05463d187610b820e7c1f8850b186e0b320a3c111024203cc1624137824203cc90a8110814b04840798111058a0d9c09080f302221d842e185c111ee04cc29484bd059a30dc28583f1236e23dc09984bd0a521d84088812101e60b3461b850b07e2170c2e080a502a2008a093c3670e566862090c0f302221d842df88f7026614a41868127074a0484a3a81b329c9) (ReplayFast.packedGroup 6 0xee68f980ee87370e6c20c8b9e8737000c5d3802b17390d8628c876506a61f441dd83b906c25e74a1588bd06e621dc496839a8777012c0158b0d19361a7c5ce43b9973e18fc53e4361975a3394545913119c10d7e1b0806306bd038679b80e11dd50ede2f582f905e6054a1dac5f1054d0bae175998c875f17c41c443aba7b60bca1d3c02f161d0e7e10d8806873b4cec596439986ae2cb21cac063005e34ca1c9da0d08b109662ea83f70bfa606205fc259017d05ae12c816a871309648dc411584b204520c3c259030d007612c801c84a709642d7413984b204e2062c2590189057e12c815e802b094c00a43818ca600521bfc3c10029012e025801486fb0964378436f84b221221b5c25909690da612c846c86cf0964bd8436384b24d721aec259149d0d5612c960285ff096417f40d584b20352114c25904510d4612c889c8693176400a434584b2161a1a1c25908a10cfe12c95e686770964a2d42ed84b20bb219bc2590e8d0cd66b78014829f09640a743339a860052198d58700290cb612c9a2486570964b30432584b25782190c25934350c7e12c944086230964aa4430f84b265aa186c2592ae50c2e12c929a86130964b53430784b22752182c25923850c0e12c97da85fb096476342f984b2656a17ac2592bd50bce12c950e85df09648fe42eb84b2635a056c25901590b9e12c953e85cb0964a0f42e184b25c1216fc2592e590b7612c93ac85af0964a1e42d584b245fa168c25929c50b2e12c95d285930964aa042c784b2474a162c25923f50b0612c9184857f1a3c00a428f851e0052141c283002907a60f4801483eb09640fa427f84fe005215ec367002909e613c801485030a0400a40bd817a005213dc27b0029095612a801483df09640f741f184b207c20f6c25903d90ae612c82c885630afc00a42ab8d36005214ec29d002907ae0f5801485270a4c00a42a784b21a92152c25906d50a7e3ba801485371a8c00a4299b366005214ad3cb00061cdcb0d84470f8d0016002801484eb012c00a84d904e902fe06a80bf03fa02841a642899be637ec12d8dda850f3a5c74082611c910a1672382611cfd09d6122827184e2426a139c04b06ca23a2059d5470166426a138c4ef04da3ada059c0b31d6d05de3d1817684df012c202826e840308045d3426f949e0072135c06b1fa9095e02596f50d76095a06fc66f0365001600280de84cb00141de4253800a641a126c0052921091e00285d081070014041423d800a0b9a018c005006108e60028ce884630014569422f800a150a113c0050f89087600289d0843700149594219800a64aa109c0051cc9084600299d2841b001431a4205800a607a101c00525c507fe00298068083001402041fd800a46da0fdc0050d89078600292f083b7001490f41d7800a4c120dfc005255106f600291588377001421441b9800a456a0dbc005224d06ce00285ce8047001401141ad805e065e0158b0c832715c49ee418f86b601ba075c36d01d5061e2dd97ae82eb13c427f8174830b0d6c6a3417f809654da0a3c04b002a0d6c0a34171809640fc00a416ba2fe04720b1c0050a1610ec0d6914e82c3380498d8db882a342447b584c7210500e62f1803904360fdcac698fe826f0a04110965e80b3016449882130379047e02580eb0029045600297b10d4a17243318ce8820b041412d87ee820b41041308eda8197032c8208edb04da4132065c0cb02d643a2065c269019503aec7e80d39f52096c7e840cb84ce3c12061c0d3022902366f08de30acd021e001928a807b00f4bfe402183ba0764d23401f852a406c00a401b818600142e4801f0042021c1d3800d003616ec2e6839d1f16261a043c04b2c060764025801503ba3bba010d5bf06ee261a00bc021010e2ea400b8cd3038646b47e9801719a6021c5d481c30096005466e808d150e005c669800316320464aa5835b1eb502360438ba91632018cb588ca6810f008400b8cd3010e44fc65a4087811a005c6698b1927961234291804b002a05ec0438a87016e01cc06595f11981032e06580eb2e19023658c804b002a021c54380b7114e337c665954b0ae60dd40824087802e3f0c669406d8b66205a00bc395002e329a010c395194d0076ae981ed008a054a00bc02b192d003e00287c7005215ec2969918800b0584002802b131500160028161002e2682002c005010e0f0c0078021344215f4358401792960016036801d00c6172c04385b9023e1cf42e0801712a2001432795f32211001689f8004803b0014c7d801d023e27c402580050b8e16e4352902c803b0074046806d009600540bf867d0b8e16e408f86a502c5023600e8087343a27b2036d8fb0009007600285cb010e16e408f873d00da00742568483205a1bb4865401d803a001403685c7078a17043658e68803b00142e580870b72047c39e85c70b8202348168151227e4ab4352975313ca061c4f582890bb90016002818700da00741e2951f026e001408f817100c6254c9f68956803b00144c780050b72047c00e8677010e04dc0c285cb0e7a018c00b894f030e01b425097ff2206128c4a34187810e254403189ec830b047c2b5856d140d00760c28017026e001408f808700c60e3c4f8872313d9005e08f8087001e008400e801712a625443918948830b021c08f85cb0b721cf48658087000a))) (q (ReplayFast.packedGroup 6 0x18dc0c4835503fe11541b4827d0162082c36a83212bfe46ac0e580e51d3e395c7448e8d1d1600dc12c40e5841606b407281e903fa42e486582230bf61dac0e841ad9e763ce479b81ad1e6907a607296112175072e8b581cb1e7e039483682a120ad072e7268e7f054239ea038c4b3000600d42bc81e90726057a01ac10718ae15e42598003001201c401a81e903960e3c22f4035800612cc4c080f7020e049462b913f00e2097c03a80e3267602f41058189001a00242bc858b0d261a1c0a780b90086011402384432cde080c31b91ab006a688c73b40b981720a1212fc00906d2519401f814f2aa102f6193808f143e0742038c003055602f403840e381c60da42f442059be637ec1318e0683d310cc05681ca83a33cc474180e5212501d609c8075056206c692d82070a460e0205ec0bd03d106a61b08e9f01ba124c0914075820e315c03a4155872e018c12f41398006041c0aa82d1035206c414585790966168489f94cb0ac21f0c09c834c82ab041c0d481552bdd072e0a98311003d069e1cc859c8317018c1ad8caa82ab12cc9e5810701a215e40aa800d0316011c102418b885e15e42598003278e116c0a783d32322554437680d682ab10bc2bc84b305a244fca6541258386316a083c5790966041c217913f0652012c92d93cb09ea4584b6681248207040c68c412585a2532a02bc42f0af2015a091cb4900c6346a083c0f7024659ac06d8107040e15e425980f71aca4c0c7a584931aa1041e09280f7024659ac06d8579130212cc0aa810709da137c3a592891a6e2dbcc78832f02f63d2c2168ace82ab0494091857901ee2f245ee98f1260629543778bd4820f15e425980f72da6209c0838b5301ba05ec02598f1065e02dccdc8ab6820f0dd435c81070fb1049607b81232cd6081c4c0838d0a7a043406e809d03961d2c35c81072815048e1038579130212cc00193cb0b4244fc29781d102460cf40d3857102aa04945a38bd302120d6c1564125867a036c039818b16a22f6c05b835b024a14520c5c4931e860d6c3778b7082ab2b4455a8aaf14760554529412383a215e425985a10a5e44fc06d82070736048c8a9839d065e1c8c7a583a7092628c40c58ab0874f28cc55c848514990e765538a9b15321e4c3a5980e83a315e425985a10a5e316c02581c682470e6c2bc84b30b4214bc89f93cb1302079c1808723024603f406d96f7011e0744729439b8af212cc2d0852f265a316a1a9c7230245081e92d84f70af212cc103947706010ca692d852f038e316a011c06900450a8e99a8cee821744641884075930203dc001807100ea28ac58e8aef02160a8c1948b0f06ae4342151c0f700ea2c744c08b1b145615e42599303065e4f2c04787230e820744753407580e215e44c084b301ee000c1a98c5b26064f2c0e181190e820a4404782a306b60e6c0848a8914b229fc39180751d290e6e72c836b1f090a8e5d68c0f15160a8c6704353930203dc145835280e3260425980f7009601c21a9c7410232018c148996306a501c619493cb227e0e6c047806314562c6c0388aee87374fe43a0808f32c63a441cbc81d11c90dae391917286cb376c6fd82691c0d06d62bc84b3015a06d41b280a106d50e3e05084b30af202b40da836b808e083a1b2c0ad0af212cc22f814f24b614ac291869486c33a5c75387b11d450d4e19493f91ef6060458743018b42246c2d341e983d20a7207dc30100c62c742eb80fb0d090386031839c806b038407290cb1ee240ac85c8035216103867868f351e7a3c9401a8f388173038405c41ff885e1a4c0ff42bd9d823f541338f9c854b00bc57941fd83fa42c422a8eea83fb113c2238ee8835b00b412c41a183fa0d3a09ecb39005e34c2073c4f10279037e30180de80bb0e1c1b5405780ae1b9c044405780ae0172070c0e501c102e60738f36806700cc0259115098e221440480b900c60e3c69241998b1a5e6a0cac44b24c5040e0318b4681df000c0778353162e040c0374123821243fc8a5883a8207000cbc880ef824603bc1b0812301de2c3c0ce812301de0664655856d054a32a40d68cad00060d4c0ca817b039a1c640d08ca325424a9464f81032432230a0ccc0ef02460a94654800306a60eec15e802f0ade02dc1cd81cd02f606840cc8ca3105261fc45988c3193d0a960778353054a0eec15e802f0ade22fc05b839b116605ec3d242a581de048c1528361874e0e6a152c1230eca03bc6558353035a32b43c9922732c61c6455988b3105206741b08c8d13ba2c3c25d8103317908b6bf78cac835b048c07797ee834300bc1cd817b024603bc1a9911f2492323445981a114f9048e116837b246606b41cd802b06ca0d4c5868c9b193202d455988b3105212ec081857d024651c2116c1ad073600ac1b28b0d193632742b7817b0f26612c89c4121b41a1182077c003045a04840318b1b054a51540778b1d06a6670a152c22d033a04840318b1b0d020a92116c39b00c60d4c1168b1f06e617841cb43bda52e447c58a41218242018c22983bd077f475458f43bd86a61b82090c06306a6114c09093352a9e2c7a152c39b005e0a9458643b9805e2c32152c39b005e2c541cd802f00060d4c88f88bd10ee0a940258b0f266a0ee2152c39b005e0a940158b0e87770d9458742a58736447c45e887700060d4c1c682a5325e) (q (ReplayFast.packedGroup 6 0x12c07783a5023e0b2cd0b411f82120e941b68011023d04ce07780110212040e035804a815308940b5406b8206409a008c06b0152055408480110636045c02580ef026605944ed915f11aa1714005804305b64c8484c970902550596084804b00221014099835d075a02a40ea413381520424008840502aa012c0778133341a0bd419f8303035104ce0358109009602a40aa8123022e03bc01b90290142095c10081170212012c1078b0d11ee02d2035c109009602a400880ef07460e84853826f00d502a60aa8109002210140a084150212012c0088405022e0d44084804b002210141658155015205941d68660815309f40998ed08023048c08b810900960044161835106ba02a4b138bff0b122e72054c011021202a402582c306ba057607780ca81530424025801105860d74077827d02ba0e94054415d82120284025801104ae09f40aa811701de457c005836f0aa667f447b812b82d603ea008c109009605bcd068155022e03bc1ae818f034e0b9c0fa85b30b6a190402a80110142082412581a902ba04aa0d4c04b04e2070413a41a78212012c0b7818f01de0114030418f829e0024c50416f821203bc0c783412dd24994084804b01f60424025815501de069c0b7816a834f04240d2c04b034703bc81f418f8212060e07783b082df09f447b815e82d7045c30d810882ab048c0e4815480c3429c0308ef282ab0424025815504fa028402a85b505e60424025816981de02a20aac1090096045c077812b029e002405382e1057a0b0c376835102663af475482af1d9d04ce08b8109009602dc586412b8096030c1ae82c3024b3f54760826d1fb9034e0698ff88247045c64a81170771007600e8088822f004c084804b00562c5c99f806f06b6621c66b410980f603bc08492671955042603d8013194a2c3c0178b9f24fa08b2083d65328ed040e0a693c3308503ee58b818f19ad03de81382f3308502a67fc901104d23ea2048c0a100a9020e5458bad0122338203dc0632f2e020c03d80f7002e018c58f8ad930da0dcc62f407b81ee005c031808315b22c7c1b98b1700f602a458d80fb145614bc96995f1162502a60318b1701ee005c58f808315b214b40818b0d0eae4b4c58984a9015228ac099999b0a9a1682054c10300c603dc00b8b1f01062b649698b1300f62c743c983730151040e0418063162e03dc00b8b1f15b24b4c5898b11093e040c33b89c701626672081c06301ee005c58f8083180e2b6203dc06301ee005c58f808315b201ec9698b1280f7018c58b810301ee005c031808315b215ec58f8373094a5af458d807b2f9e667cc04837d15de28ac76f924e820703dc00b806301062b643d78b1f06e605bc9a980c90d5a0d7c43388650fda214408192e53312151c3cd8b1b2eca0944b5e8097091a668a081d6d311b61ab40648915122e4d3490e981b057606940d1812b0306094476b85ad0dbe08540fc40f780c603dc0318b1f01062b64064808300c62b641b9801b01de139c458911f02062c5458e8e4b1636559c29d85392ece5efa081d79d299a1384a0d408380c6020c58640f38a5657c2041c0630106005c8ea8b1f01e62c6c3a5810314564e9458b84a108fa630a081c06301e62c6c041801723aa647c58f40f38106005c03191d5163e4cec92e8383027616441c6875701e6073c29686ad06e2040c083849f08d5041e8799997090238a42854103963e005c35686cf21e503ce09d83830eae0c5417b81f700c64e9458b91d5163e4cec0608083002e006c35680f306e22c4c15d8265077a216a041c063077e018c04180f780262c5a041c063010603cc589408380c603dc58f801301062c5a07bc7a90d8651f2041c37101060e0c0318b11093a5f8407784a721dd020e2c9813b0036018c1c6837101ee2c5488f88bd10ee49740e781d315de4d5c58d87573336130c04140f795c612f429296f907da1d6c11e820d2ce103d60fb8f1481cb08542cb40e38ae20bc2070c0ad0095037e19f804a801b16dc00640dd83ba037a05ec57f01e902e602a804a8167077c38881b2812b239c00b400d801a089a044d843052501d60f087ca806f582414e40358aa26852009cc5b00ea00dc89f810701ee081c0928c57002603742c2812301c21bbc55240138026022425993cb00ea00dc89f8107130203dc103812518ae000c0da8035012a0d5c450409583ce02540598aa3153603341ce40b386b602dc039810906a605a49bf4095966628bc3778b3c806b040c01a81e715320d4c598403586ae0252009c08909664f2c03a8013006e44fc083898101ee049462b800305560ac437e808f02aa19541b080dd0246124c01a8e4e811315e425993cb00ea004c01b913f020e260407b8207024a315c00186ed01121df405982b1011e05540d440b3886215e42d093cb0866158427880030b160c3c059889f02d502ce21985d301b10226376845f08b2011ccf283de80e303540dd4037a2c213d492d4035819a0372009c1b1036a01c425980f7020e0494001898118ae01d489f80e3031200dc349933b006a02e4044801301664f2c1ef40b3800655442bc845b0642158408b834f22ea551c0598291034d00de2598981020e049462b8075227e4cec05e80d506d268d42598981020e049407b820718ae01d489f933b017a01c434385790b161a4c01a820f045e) (ReplayFast.packedGroup 6 0x44001834930c20afc2df86cd0471021629680330ea6584c00e829b3161007629687532c2600cc00d80110006163c08a879d0af649449ea94c52d7a1cbc0db81270202183400e8229031e01966cb8dfb04ce376a00ec01d01120c4c18e832d000e002c04b81950a1606ac09f403383c6440400d80030066019411d86390c8608e4042866f0cc6007a042c01b2202019431c8643047200442968d2c80cb44fc88080110a5a1ea4a619229234616d4696403383c6440400882410066154428091628067472490440238a5a000c0258319075a00dc07d82c10151000625e8065048a00040198023046a3b4c2e940238066011408680930046000cae781ce804700cc022810d2b9e019425e803301260a0482c8045016202140868001232207642ad84fd09fe1534278946d015e039c1318df3231a0284011845901824c3424680ed05ee01fc40881390f1a22dc38582d31c2620646b340e7806651b482c808500ca043425e8001232238bc7088e331b1e37041fd8145155502be032810d097a00048c88e191b1a19b470f83fb1555024e0868175006612f426197b5021a00cc1408045010a01940ba84bd03a6457c0b54033800212f48c88033010b12f400091910ab6153404286f908b6021437b84fd09f6156c37c86ed0be212f4000919103b213042a681370c2a08c2042c07f050501960498085021e4ff425e800123220192049cdd7010a0a0c0ec855d015e1bb40498045017e0e9403f4093810a0a0c0c78092815f021414180af001201140a78093821e021414185f1021a12f40009191098213f42788df301261d0c17c878c8127024c1308d9f0226364a057c10d010a27dc08780e7050617c40ec855f0aba13ec27e84f103e208dc11086152cb60d341d2930d015e049c0e7410f821e0212057c55f0ab602ba087c2df0505021625e84c32fca0212057c0af00450216077810f097a00048c880850502046c17980930b6a098c4ed8df2806715340194113898e368a087c10f021a12f400091910982130c27e84ff2b1638e4b5d82db2716044c110973a82370c7c140410f8ab6153425e8001232211840ec855f0aba0114140810f01de0d3c8c680a105a2008a087d9f9050104360868233067e0a02086c55b0a9a12f4000919104660a3423040858a9a12f400091910067156c2304001821a00cc42780850f5e00cc25e85f7098213ec278810f318e08dc11a8427096212bc08d87450002591471d411bb41a09fa087c10f010a1ebc01984bd0bee130427e874523ae01eccb18e08821f00ccd06804a810b03bc25e80330bee1304042810f0e8a15741984085810a0436019884f0466382a042c11b09fa13c43c580850aba15343e68e131c6a39043b58ce0810b00ccd0684fb09e2046c0198447084e13f43c5855d00960a7c13d8123010a00fc0e3810d33ea374a091c84f0065046e019841109e26834025811b007e49140e68dd6823709e413d967e80fb37cc102845500f9043ed068032807f157c2ae84c109860d341a7838305b500ce25e84c309f613c40ea84af006600fc022831f067e0bcc2f5842533f2021408d8161048a073c091403f8066156c27d854d09e21184170803f084a0be470540979be601f66cb82611bf500ceac5855b0a9a01f4230829b097a1304c30810f04f637cc0ea84af097a36546e78dd31b6a025c019410fab16075402584af039e05042ad854d00fa118414184c101de0a6c25e9861021d0646031802f1949043e6dc8e011c1237ec6cb8191021d01f60ec84c309f613fc2788045002a077c03e8425295e571c8aa41df8096075425781cf1bad07562ad84fb0a9a13c422c845b0842107c16e828e83a7091454e80631469061603d8a7c8247048c9e181d4824703bc0c281d3024637320c2c18503ab181c0288dd083a709f46f941d1809602044fb8ef6820703bc08141cb8802279a0e0c3ad075202220b8c171075a06c20ddcda5045106d66f38de90acd06c6421884504ce40e4828876b209506b64238028835303bc81341a78f4602fa0c2cdd11b8e09a46e6417d8942127c0c28b4282df0fecd05802d1d9105ae0288f5e824302b40c7812082cf403c19e8f1e82cb3f1c7f8825b1f45008e27f84fb0986008a099d0cd21aa09a481b412b8fba04ac1318269203d04ae842825b208d048e12d8dc6823f0044045409b80963b8c04d804a822f45043f082d509fa3872084c0030af65a12082c0ad260103d642180f504da098483b40fb80960bd419b955a81eb3b94074c2631e09026e04d81051dc9026e04d804a819b01ec58740b98cd202e2008c013002102a618182748133036c04c80e91159026606480cd174501660778346802304cc0088123022e042402580ef0586047c1a3817d02aa04ac38a834d0ac6063402c97eb0df21bb404c80f51f75016600880ef023e0d1c0958715069a06342ac812302121c4c918871105b216fc0258117058605540be98572b4e006c1d695af0f922ffc06c80fb00b21be437680a902d6059c8ca973909121972095c16f0212012c08b80ef0022047c1a381230036230488981650f521e8c0de83ad0392069cc5e812a834f14d4319416f8212012c08b82c301de004408f834702aa1a4c06c416581de004408f8347022e0b6c084804b05860554186802682ab07b40f7800b05c5047e08482c30022)))) (q (q (ReplayFast.packedGroup 6 0xc3406e400b80963bdc81f80cb058601da003c1c50386008c019804b048a046401d9a0d03ea002c00996cd000e013404187213152026a026d2f3000f008c025803b03de002c00180f704420e9417c82f32ab66834026857b12e21ef40038463335101363a0852d018d002e011804b03ea00240a780550af20132003c0870046012c01d81ef05e6000cd06857b12e21a2c89f955b03ea002c00381c50386006c2c595f100ce043c3a191750b7e1c341f9850b068e0ddc09f406780ce076a041c0330046012c0f7955b05e6000c1c48153076e30543a2813101ea04b201dc04b006607140018023048a0464048803b0022022c04c808322be105c02380d70e42026e7d281470129020e02581c50006008c0e18245023200ec008808b013244fc1b4857901aa03641c4844f08aa035c39094170cf20544b1a808305523d4204cc0cb010b0214153408ba5e600ee04883a50046000c01d8579227e5344045844f282e1d0c388815681170244045857933f9022e0258579074a008c001858b125e1d14c3e98b10e1e0c3c1a34075800615ec03a403b8046000c2bc803b0e82043cac796850f7a15e402580030b160c3c04d403b802615e404883ad074a070c011804b0006162c296906f0076022c31c80bd01320d1c25f814f045202ac18240bd8046006c388987d036e0422045c0130116024201dc01b018e1e3401d8755017902460258003207e024402580032f010246048804b0006057c00f80090af267f406fc92f00a902460e281190122012c001803702be011c36382448123008c00985790096000c813804b0cd24b5415340778cd20a9a011c0330022005c011800300ee17d42f887c70bd6012cd0683370b6a16cc9d5913f0d9245c4122812d0e4632e41f28ce481070dac0414023800601dc2fa85f10bd6012cd0683370b6e16d400d8c7f0a5a08643c380df048a0554181827100460e8499085a480ef162c04885ed0bca15e403b8139022a31fc29680293406505cc2b812701fe10f4a2481c0822b02442f697a3003616cc2db821d0d3a3f0c09c8119048a070c89f8033002e16d402586cb01ae020c08a87231f2e072c887407780ee04e6019801b0b6616dc048821d0af217b42f297a30d3a169c025844f293e44fc001812d0362101425c82b91dd904b66708147163501de04885ed003616cc2db821d0bca1a747e1913f0066005c0258003038601dc22784a5025a06b408ac115010504b60b8804a822b338c66183d5175501de00180910bde16d403b83a5068e15e4025811500a901de04885790bda006c2d985b7043a17942f797a30b4213c4a0b8fc30232091489f804b0006162c8138077025a581a048c5b50096000c09c809101b104e602581378006032a03bc4b900ed04c611b94c6809b10c4026412d820a012a091c7330e7606ca08ecead1e5e0984799411ba39668f208bcec11faa09847de4115814250b2085d0c5206209a485240fb8baa03ea000c0010215044e517802f153d043e25e9838821b004400b41018316033207ec57d018903ee1fd9a1081db21ec2ff82172c79039e29a831d00cd003e03197f2800b15ec296800300ce003c397800481bb472cd2540c38a1213dc1b1833b02e502f60f081b70f9502be3ab852d0f1902a67128de704d238ea04bc1cd01a5024e86c826d1de902163348ef680db07340614069854a306a021da0f109900ce918875f0eb2012c00187a906f65bd4019866f00aa045c00c89d28067000c1bd87a924621d7c3ac88c0803b44343b59104802b48cc29695f1003a006c008852d00060b3400a857b24a2084418e9455038d005600a8753002200cc00e82cd0a5a1ea4a61806d1402024c353800328aa4cd40e3831d32a21e34033823701ba541c08e80b100861234922404381fa03b4405937500862b7c5738bc515c1010ea528b24802b1d4c0088033003a0b34296801b0f52530c0368a01012601fc001858f00c651540e3831d32a21e34033812d046e0374a83811d008604c400a4043800614b400d801d00220b343d494c328aa071c18e80672a0e1d4c3c68237140201b406e811d016261d4466933524124c34353836d010a00cca5b8c8b008606e401a81a102f21684034848d07c203b4baa880b287e2f0a049d1ad0e890216121823e803b15e400e405f80f6300200ec01d0a5a000c2d08e0b00be007c01b858f338210fc980405f91d614b43a9805f0f1a382c2d09163246602140cc8159012d0216019852d0ea6017c3c685f51c16458c00e80852466006c00880030b1e024c0a9866f14021b343a28fb10c1a0c741cf8097b38206bc0e34093806614b42d091630b1e5d2421f831d33821ea42b381ab038d017e01985f51c16458c29685a1003a48cc00d80110ea6000c2c78213012618e411c81bf012e054c88c95f1087e159c0d5805f00f6233479f40978faa11d41154093806617d400d87810a5a168400e808500221d4c0018fb105ea0ccc2df82391ffe1f541fc9146810b000c478401da0de00742968126803b14b42bc85a1010a000c00e8093052610f411599c081271ea42bc80930a5a1d4c3c68011298648a4a8340938066007413d80850a5a48cc00191630b42024c05e87312b923ec489f8447087a0c74d1e81c722c6006c3a9852d0b1e058c3d48ff32e1652fa049c52d006600743a996130036) (q (ReplayFast.packedGroup 6 0x3bc01b40eb81de56fa072c0ef2dd5036607795a6811303bc04440d381de1f22063c0ef0f95007e077801e817b03bc7c240b981de389a05bc0ef1c4902be077834a815703bc1d9406b81de4392030ccd706b62c5a004c0ef009601841708009017201aa053c0ef00d5018607780610095027e077814d00950136077804c80e3012c168813b00e1020607780c7345500e6077804b0102389c71281d106c627dc22a844f08ae027c82090e101ea467413b90d10072439c37b830a813b0eb404bc0ef01a5024e031802f1a3900ee0778581256203bc04982990b021e8c9ad9021012e00ec77b844f0886169cb559388812f024c14c80ef00ba025a049c0ef0532027434b94210f7a05dc00b80071dee113c07a809301aa126424f8cbf0e0632ca049c0ef204e00ac04999a8813b03bc06c829881270e94075407d81de3bda036c0ef331901760c880cc808703bc77b814f015602b42c087a3036a099c6d381ba805b016c025802d231a02f2016c2730096007418183ad029200b457b853f15f500b6016826d1e06392410b8edc805b3a8c882821720cd00760258093003a04d413680af1d4500760258043005a09b417a801c80b7012c1058237044208cc02d8093008600b41368ea321ee4414833805302dd00b677f8f051e06392476e85db07f600b402987fc8087012c02e826d1dfe3c0c7248edd00a6010c072405d9d4600740a282c91f25016e02585f100b6026403b405b81de0a1c841905300a203b4d0540559dfe09848414051a1160984781403181de0202013c0ef214d00860778255245e179c059400181de018c3d4858f00420274013800100620154028803700ca19a42bc830e80a3018c01080270062014400a80ef066e658c3a090a480ab1ea4077808902a6015406d88cd023901562a783af0af229ca028c021031500c6013801300fd0006013801300fe03bc2c787a90042009c00a805d0a5e0bb42bc801317ca0004018805104fa0d92028c0ef0b1e1ea402e8021004e0054018852f05da15e40098be50002018c13e996302165c3c187403181de14bc176857900262f940008127003d0006077835501aa00043038311008a068488c97e72e0e01f40b04027813a1ea4013835500620144349868703ae5ddc68940518062009c04e81cd01de0354031972b3082233478d8f1f00a209a43038f108063027407f4027813a0734010802701de00c403f8116806303bc018910700fe0af2018c0ef00fe0492013c0ef013a073402e80630f52009c02a80a7006201b4092805b313608dc11a823302da1b8ca5982c90fc20e4407788cd02ce3c6c1368ea88063017404e81cd004e015400487a900625ddc17080fa8063073401887590eba0872013c0ef1d7e009c08b86ed13ee016cc5382332965015604e805d0f52015416a87de80ab03bc0e684f70a121d643ae80b700b665c402a814f0b6a0d0c03640b781de0734018821d02490276077805d025e0e1ccc6941105ae4502010c021010e027405b80ff80fe344a05bc5810f52062453a80ff266e0c2204ec0ef05d600840e6808700fe18a2043c0ef2ff100c607781d903ba009a010c0ef00ba1ea4297857b28ba5bec22780870dd61be40108030810f03bc043857b2df617b401d80ef00fe15ecb7d858f0452610a02ec0ef0b1e017404e819d038e02dc2bd8963246a137490b96fb09e20414375807f089e045a05bc05d0af2027402e801500c61ea42c7810909e2148c0f382a301de067405b81c706b627e47628831064a4464107890b0026011c37480170e32103a084c09d033a071c2d2805c81ff03bc1c384ff09fa0bbca08409d81de018c99a82eb1761017607781cf00ba1c04031809d01fe2a7c08480ef09425fe400b410980c603fc54f856f02f602dc5ae40ff82520d6204ec0ef039e017407f876d013903fe0778063039e03fc3b68aa481ff018c0e780ff025234ca07fc0ef0ed903ee07781cd057900ee01d810e811b03bc33386690cca023407d8df1233903ee0778dee81ef03bc0b282371fb103d6077904921ca096c84340cb81de036416280ca81d303bc0a640e781de073413540e381de38f206fc0ef0f8d037607780d881af413c134910a818f02ec05ed08f04da3b9205dc26101d1007675190f7220a419c00e80fa815f087c8824005800a430a04dc00901bd02662c08120812319bc123408b8a0a086c2f98794800b431c36b90c88007000c189808328120012042c2692091020e18980ae8077042401d844f2d7900ee01d86692d7a4944008801b000e000c041873503b610f404280e703de0b3c81f4085831e001c001807500fe0192041c7a3010d01d6b5581c680770044003807f000601aa019c0a106dd008e2f68076800f001ca4f810d000e00cc03a857b27e63154252802316262c6c58f871d1621008e0038075004600ec8d695ed023200cc2c981f28047008c4bf4075800e46b4122810d0066000c096851300ea051c672808307660becaad8c0f0c4615e445184130b4d020e1bb8c9a80eb04340258b1d163e19f4071819305f602ea011c007235a008c00d87410e8616fc03a404d81b2012a01dc44f0af2169a003c1c5000e15dc291801301065174026844709aa511401d804b066e000c0a78ef68107012c00383370046000c01d8085009b001c0258337026e00ee00381c50096) (ReplayFast.packedGroup 6 0x4e740fb8113167214d4097831d0ea6142c4799856806f0e1c8a086a7005a00cc99a8ab3116e237c9ce8c96806b0e1c076838b0d860acc0834033a8aa018c8ea8b2a801b00141c381890f524b9c2178a7509fa130c26087e5049a07ec23d800c805b01ec0164031a796148cb62844701bd00b60028c9e8057001403f4029800a0332013c00500bd009600283951675008e0028cee803b00140804019800a1b6a005c063019900260d180a7001215f40904009814e026404d82e6800f0e2c1c3809100d90016003800b075a001402581a3000e002c1d680050096007413e8008801700440058007000a012c09984050571002e0048005009609f40b44009800a001c025809d0351001e002804b001203740088009000a012c003837b01964502003c00b0032008c0038009000a012c0ae801d0142105c19d8363297a00c406b80d5002e02b4b95848b006a00b2011c0070012001402581c902d10066005800700120014025837903120574050830d06c600c40248032801700243d181248013001c01280050096006405580090076160402180b701720412004c0110032066c0048025000a012c15c807d0016008c2f2802880330094002804b00fa004401280190cd2002401395b9000a012c1858028804f009400c8027074a0024002804b00b219a4008830b05ca00a609a810d163633541fe8ce0804f00140d240198012001434e868b0076160496a801901c2043c01381831c1a4c02013c7a30b0200ec02583a5015e156418740198b024b54004869d0d1602cc002803b00960b1c19c87110e8609740e480a505b600640a74025804e001413e804b0052009402c4029800e001413e803b009600a41bb802b0306018401c4029861a0b6c0088344804f012c002827d012d00961d281a8803b009c07890c680130024002801d00aa0b0c0258067005201dc023803708aa1e1c012805b061a046c497404780ce00240258055003a0b0c0148077000a01f400e8055048600c4012800900960b0c033805b005201dc0028457089e193400b817d011a56bc07b40258012012c02a801d0586019c0148077000a0094121864d0062011c227801702fa03d2023c005006f01f4025402580960b0c1b38187005206f403b80050f7e627c281807d08ae0c9488c836302b500760048055003a1924349868700a23ee410d989e803b066c0048067000a014cad7801d0112115c038401d80ca012a004c005003a007c01b80a10096015406a83630012453200ec00500960094026801d0b220624056815d0152276c2268670803b01540238067009a007402580ad004a0b0c00280cb02ba038c05489db0142113406a8307260216f419d972b04120924055864d039212dca5e94b8804b015402382c300ce0014025802501ba0574050801706c61da40be4047800a012c01880dd12320572012c06b00aa082c3b2804b000a24a409480a102560e341b1915f067600940239045010a411c1eb81e4809b0014026406780aa00143d1812500961a2c01d858103ba4b5403384f109e608a202ac055023e0142038c04b00e209f4227845500b6045c706811080e3022401b8065805201da02dc029054d0156008804b05720044029c0050096040c0298065006e38340c1804b005204142c0807680a7040c29a804b0142030c19d820f126a09f40c1834102fe1e24092892e80a3060c1bc81c903350076024804a80130ddc0c14005800e0074025833f0012181c0288005013d01469e18008800b001c00283a50012012c303805108ae10aa028c00506ee012c0048311031a014405190a101fa187a028c0050012012c0288607074a0b0c3d683b508550146022811d00950026003801c800b012c00282c301f6060c18b82ff00110016003801d002e012c02980510009014e02281d9017e04b43d683b480a3012c82c832b030500163038005009603a4028804b061a011416881d901b202fc0038235046602ac0e48053297213d4a5e80c52991014e3d483ab0095014606c804b061a01140ec80bf0ac201640389a48800b012c0ec80450c0e02fc2b080d900b2001403882b33491001602281d9009602fc09687ad0f521b3c00282330156001c11a803100b2036c02581c900a2014cb839171254200b412297e70e460d6cbb78b2a80a708d40ec813101166542028c4b702fa039201ac35b012900b603c9a4f1e9d0076025800933f200c400e802d006a012c0aa80498056018201ac009009667e40189a0d0586014c02d82df017500b6004804b33f200c417c9a0d009100760168009009667e401882f9341a0074028804b04a60d7401a401d80960b7c00e40538012012ccfc803105f26834028402d8012012ccfc803105f26834016804984e60474024805184660884161820b0096016c1278261021601540288edd1dea3ae4029814502dd00b6025800933f200c403080b5032d0076004804b33f200c417c9a0d01de020405d918d005a0b0c00e40ef8012012c1d0823306ba0162019c0ef0065002e077800a80cb03bc032413781de0d92054c0ef015100fe077803e826b03bc0d8413381de0af2096c0ef034d04ae0778132825303bc095403581de00d2092c0ef26b50476077832c822f03bc144411581de0baa085c0ef050d02fe07780be821303bc1bf40ff81de610a07dc0ef0fe103b6077922e806f))) (q (q (ReplayFast.packedGroup 5 0x8c00e933b009e0344009852d0eae00ac008801b00c64ee4b7c84c3098200fc4e4811904aa01246dc80410079004e00880170d5a00dc031800b0042400c01697690521001e09d8063002a1d7c9dd800700165be42958291008e04643a080130092370a017c02f0276018c03780150ebe4eec003800b2df20a4402381190e82012405e400980c6002401c402780a64e940064009804e0024232925d0019000e00d80028077018c01140278022005c006913f005a2f5c3dd800b0c2e1894041802680674cd4006402b894a00b402b862a803f127c064851d0af2129421784870d4e660446d88e322ee222c409819f2af613ac058952507fd003603180328013014c02140058b02003400280090b02113c22181270b4e0134ca984f100a100160048045000a1e8c022802b0b0204dc00f8e0d00aa19cc01d856680ab0114015801f1c1a04dc2c08054808b011430380098056160400440458056011407f400980121e8c06940558f460c3a022c045023900de0148063006d00ee0c4805480570044015400584fa00ea000c0050001015600280e680a7001402e4051800a01d2007c005001d013e0028184809b0014180404b800a1c02024c0050301011e002908c808700140e6403d800a0b3201cc005194100de0028caa806b00146524033800a3232012c005173d008e0028cac80271d7c09d93b8801700140058012803300f40274013800a32a2006c7a3018d001e0038087000e282400c80130d56003200cd3bb000d004e0098007801a018c003978a80270064016800d0066583445b88df00261a9c9ce88a680270e1c9f3400d800a1244003802d002664940128019325e005c09e800d17ae00140498b32801b6494006401981da0e1c17e93e7066a4cd447c4013800a0064009861c80334cd400c800516410066002802f0046282436d4007a66a0e2c01a8019000e00b40198063324a1a9c01b810d3302238c44582e9145900de41088df3302004c64b4007800e51da010c073093e188437288e311ba208c44588a917ea2afc0f385770285001e002875f002a33b40028509070e50443af80c1324a00540168007004e0e5c1938a1f011e3a0c3c782cd0a9e339a003c005070e03ac003811503d61d7c3ae9925002a00b4010803706465b6201bc38701d6001c1c584fd002a06243d4864132ce570a010c38b022a0e1c28494110eba649400a806d056a0ac49e581e70e46005c24f80370042440a01bc49f2e3d0066a3b875f003100d60028593006a15b40168517005e163c1c3806d01da450453a824f0d4e467c06080371a2e005cadd8297116222f445b806910ae11dc46f82b70fe6) (ReplayFast.packedGroup 3 0xdca03817b001a0014031800b00460e143d48001021203cc0168621003d001e025800580a6003409d859100360024003857b000a12f429196c9001e5d6c0a5812303c210d4cdf400f801a04ec0298009000a5b2429184bd000e15ec013801b0b22003c1f384a92df2134c00c875b0366078407c9720801f003409d805300120014b6484bd000e15ec00d8591001e5a8409184350f4266fa007c4d10061001602980270012004400b80070006002c2bd800505220464024913f005a127c31084a5085e0a6c22c80cf1f19000e002800d052a000c0078119007a3dda003c00d00a6009c00480070022005c017813b00c6)) (q (ReplayFast.packedGroup 1 0x432000c00d266a018c01180070002003400880172da62a3c46d874b0016000cb5e8895091a5512000c009000e043401b8063280e000400a80228003) (ReplayFast.packedGroup 0 0xa40318005004a00040318035000600cc01d4003879a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40594 : (runProg 6 (evenMask 217) (s40594,get4 s40594 0) p40594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  intro h8 h16 h23 h24 h26 h27 h64 h72 h78 h87 h90 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3361,(R Z7379 u16 16),(R u1 Z3 1)⟩,⟨(R Z983 u87 87),Z4681,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,(R (R Z5342 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6466 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z181,Z3637,(R (R Z7611 u64 64) u128 128),Z181⟩,⟨Z1133,(R (R Z4984 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2041,Z5503,Z2041,Z2041⟩,⟨(R Z2759 u38 38),(R (R Z6817 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z455,Z3874,(R (R Z7841 u64 64) u128 128),Z455⟩,⟨Z1432,(R (R Z5090 u27 27) u78 78),Z1432,Z1432⟩,⟨(R u107 Z2235 107),(R Z5695 u27 27),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R (R Z7026 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4317 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,Z5204,Z1608,Z1608⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5869,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3093,Z7259,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,Z7419,(R u65 Z32 65)⟩,⟨Z1016,Z4729,Z1016,Z1016⟩,⟨Z1885,Z5381,Z1885,Z1885⟩,⟨Z2645,Z6592,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R Z7656 u24 24),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z5017,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u8 Z2069 8),(R (R Z5610 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u102 Z2779 102),(R (R Z6877 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z512,(R (R Z4069 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1461 u90 90),(R (R Z5128 u27 27) u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2252 43),Z5771,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2957,(R Z7065 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4452 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1656,(R (R Z5238 u26 26) u90 90),Z1656,Z1656⟩,⟨(R Z2482 u128 128),Z6092,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3139 109),(R Z7298 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R (R Z7460 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1033,Z4921,Z1033,Z1033⟩,⟨(R u102 Z1975 102),(R (R Z5434 u26 26) u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z300,Z3767,(R Z7680 u24 24),Z300⟩,⟨Z1242,Z5045,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5634 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,(R (R Z6920 u16 16) u24 24),Z2819,Z2819⟩⟩,⟨⟨Z565,(R (R Z4142 u27 27) u78 78),Z565,Z565⟩,⟨(R u93 Z1507 93),(R Z5159 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2308 45),Z5804,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2995 u90 90),(R (R Z7136 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z810,(R Z4474 u27 27),Z810,Z810⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5268,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),Z6218,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R Z7322 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R Z7538 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1103,Z4949,Z1103,Z1103⟩,⟨(R u102 Z1994 102),(R Z5453 u27 27),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u49 Z2693 49),(R Z6765 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3830,(R (R Z7781 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1389,(R Z5066 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2214 43),(R (R Z5650 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2863 u24 24),Z6962,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z605,(R Z4206 u27 27),Z605,Z605⟩,⟨(R (R Z1544 u26 26) u29 29),(R Z5183 u78 78),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u109 Z2325 109),Z5850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),(R Z7185 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,(R Z4512 u27 27),Z883,Z883⟩,⟨Z1784,Z5298,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6326,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3260 u128 128),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R Z7388 u16 16),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),Z4689,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1867,(R (R Z5347 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z6486 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3656,Z7623,(R Z189 u72 72)⟩,⟨Z1137,(R (R Z4988 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2047,Z5507,Z2047,Z2047⟩,⟨Z2764,(R Z6822 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z472,Z3878,(R (R Z7848 u64 64) u128 128),Z472⟩,⟨(R Z1439 u26 26),(R Z5098 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2240 107),(R Z5700 u27 27),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4423 u26 26) u27 27) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1617,(R (R Z5209 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5960,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3101 u128 128),Z7269,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z7426 u24 24),(R u1 Z37 1)⟩,⟨Z1020,(R Z4906 u78 78),Z1020,Z1020⟩,⟨Z1889,Z5399,Z1889,Z1889⟩,⟨Z2650,Z6606,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z7661 u24 24),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),Z5022,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2080,(R (R Z5614 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2789,(R Z6885 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u43 Z525 43),(R Z4076 u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1465 u90 90),(R (R Z5133 u27 27) u78 78),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2272 107),Z5776,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2968 u26 26),Z7078,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z752,(R (R Z4457 u26 26) u90 90),Z752,Z752⟩,⟨Z1663,(R (R Z5243 u26 26) u90 90),Z1663,Z1663⟩,⟨(R Z2486 u128 128),(R Z6106 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R (R Z7478 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1039,Z4927,Z1039,Z1039⟩,⟨(R u102 Z1982 102),(R (R Z5439 u26 26) u90 90),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2672,(R (R Z6730 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3795,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u23 (R u8 Z308 8) 23)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5050,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2176,(R (R Z5638 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2834,(R Z6925 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),(R Z4166 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1514 93),(R Z5163 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2312 45),Z5811,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R (R Z7144 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4489 u27 27),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1731,Z5275,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R (R Z6246 u16 16) u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3207 u128 128),(R Z7327 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R Z7569 u24 24),Z139⟩,⟨Z1113,(R Z4954 u27 27),Z1113,Z1113⟩,⟨Z2008,Z5478,Z2008,Z2008⟩,⟨(R u113 Z2714 113),(R Z6770 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3847,(R (R Z7793 u64 64) u128 128),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1395,(R Z5070 u78 78),Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z5666 u27 27),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,(R Z6975 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z610,Z4220,Z610,Z610⟩,⟨Z1560,(R Z5187 u78 78),Z1560,Z1560⟩,⟨Z2329,Z5856,Z2329,Z2329⟩,⟨Z3061,Z7218,Z3061,Z3061⟩⟩,⟨⟨Z921,Z4572,Z921,Z921⟩,⟨(R u107 Z1818 107),Z5302,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,(R Z7357 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z993,Z4696,Z993,Z993⟩,⟨Z1875,(R (R Z5351 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3680,(R (R Z7632 u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1141,(R Z4997 u27 27),Z1141,Z1141⟩,⟨Z2055,(R (R (R Z5591 u26 26) u27 27) u90 90),Z2055,Z2055⟩,⟨Z2771,Z6846,Z2771,Z2771⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨Z1447,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2244 43),(R Z5707 u27 27),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),(R Z7053 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z688,(R (R Z4433 u26 26) u90 90),Z688,Z688⟩,⟨(R (R Z1646 u16 16) u24 24),Z5216,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,Z7285,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z7432 u24 24),(R u1 Z41 1)⟩,⟨Z1025,(R Z4912 u78 78),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5410,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2654,(R (R Z6650 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z247,Z3758,(R Z7667 u24 24),Z247⟩,⟨(R u23 Z1168 23),Z5028,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z2087 102),(R (R Z5619 u26 26) u90 90),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2801,Z6897,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z547 107),Z4108,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1497 93),(R Z5148 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2276 107),Z5780,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2975,(R Z7108 u24 24),Z2975,Z2975⟩⟩,⟨⟨Z758,(R (R Z4461 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1673 u128 128),(R Z5248 u27 27),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R Z7311 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R (R Z7488 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z1067 u29 29),Z4933,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1986 102),(R Z5444 u27 27),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2676,Z6745,Z2676,Z2676⟩⟩,⟨⟨Z341,Z3811,(R (R Z7740 u64 64) u128 128),Z341⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5055,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2201,(R (R Z5642 u26 26) u90 90),Z2201,Z2201⟩,⟨(R Z2838 u87 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z592,(R Z4180 u78 78),Z592,Z592⟩,⟨(R u93 Z1518 93),(R Z5175 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2316 109),Z5816,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R (R Z7172 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4496 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1768 102),Z5281,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2523 49),(R Z6278 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3616,(R Z7576 u24 24),(R u8 Z158 8)⟩,⟨Z1123,Z4961,Z1123,Z1123⟩,⟨Z2021,Z5490,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z6776 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3860,(R (R Z7811 u64 64) u128 128),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1408,(R (R Z5076 u27 27) u78 78),Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R Z5674 u27 27),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R Z6980 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z614,Z4240,Z614,Z614⟩,⟨(R u23 Z1581 23),(R Z5191 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2335 45),Z5860,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3074 u64 64),(R Z7232 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z932,Z4584,Z932,Z932⟩,⟨(R u107 Z1830 107),Z5307,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7364 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7410 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1003,Z4708,Z1003,Z1003⟩,⟨Z1881,Z5373,Z1881,Z1881⟩,⟨Z2633,Z6574,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R Z7652 u24 24),(R u1 Z206 1)⟩,⟨Z1145,Z5012,Z1145,Z1145⟩,⟨(R u8 Z2059 8),(R (R (R Z5595 u26 26) u27 27) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2775,(R (R Z6862 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3886,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1457,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1457,Z1457⟩,⟨(R u43 Z2248 43),Z5758,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R Z7058 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4448 u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5220,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6056 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),(R Z7293 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R Z7452 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1029,(R Z4917 u78 78),Z1029,Z1029⟩,⟨(R u109 Z1936 109),Z5416,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2663,Z6694,Z2663,Z2663⟩⟩,⟨⟨(R Z272 u38 38),Z3762,(R Z7673 u24 24),(R Z272 u38 38)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5041,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5623 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u23 Z2807 23),(R (R Z6916 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4126 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1503 93),(R Z5154 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2300 45),Z5788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,(R Z7113 u24 24),Z2986,Z2986⟩⟩,⟨⟨Z774,(R (R Z4465 u26 26) u90 90),Z774,Z774⟩,⟨(R Z1677 u128 128),(R Z5253 u27 27),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2509 113),(R Z6186 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3182 u64 64),(R Z7318 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7507 u24 24),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4939 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u102 Z1990 102),(R Z5449 u27 27),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2680,Z6755,Z2680,Z2680⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3823,(R (R Z7765 u64 64) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1299 93),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R (R Z5646 u26 26) u90 90),Z2205,Z2205⟩,⟨Z2843,Z6942,Z2843,Z2843⟩⟩,⟨⟨Z597,(R (R Z4201 u26 26) u90 90),Z597,Z597⟩,⟨Z1535,(R Z5179 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2321 109),Z5842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),(R Z7178 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4506 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1774 102),Z5292,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2527 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R (R Z7337 u16 16) u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3620,Z7598,Z165⟩,⟨Z1127,Z4965,Z1127,Z1127⟩,⟨Z2028,Z5496,Z2028,Z2028⟩,⟨Z2736,(R (R Z6792 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R (R Z7831 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1412,(R Z5085 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z5688 u27 27),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,Z7006,Z2882,Z2882⟩⟩,⟨⟨Z618,(R (R Z4261 u26 26) u90 90),Z618,Z618⟩,⟨(R u93 Z1601 93),Z5199,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5864,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3078 u64 64),Z7249,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),Z4616,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1850,Z5311,Z1850,Z1850⟩,⟨Z2574,(R Z6456 u24 24),Z2574,Z2574⟩,⟨Z3339,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z984 u87 87),Z4683,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1862,(R (R Z5343 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z6472 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3639,(R (R Z7617 u64 64) u128 128),Z182⟩,⟨Z1134,(R (R Z4985 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2043,Z5504,Z2043,Z2043⟩,⟨(R Z2760 u38 38),(R Z6819 u24 24),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z459,Z3875,(R (R Z7842 u64 64) u128 128),Z459⟩,⟨Z1433,(R Z5093 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2236 107),(R Z5696 u27 27),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2890 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4318 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1610 93),Z5205,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5870,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3098,Z7261,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R Z7422 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1017,Z4732,Z1017,Z1017⟩,⟨Z1886,Z5384,Z1886,Z1886⟩,⟨Z2646,Z6594,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R Z7657 u24 24),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),Z5018,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2076 102),(R (R Z5611 u26 26) u90 90),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2780 102),(R (R Z6880 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4070 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1462 u90 90),(R (R Z5129 u27 27) u78 78),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2269 107),Z5772,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2958,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4453 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1657,(R (R Z5240 u26 26) u90 90),Z1657,Z1657⟩,⟨Z2483,Z6094,Z2483,Z2483⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7301 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7467 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1034,Z4922,Z1034,Z1034⟩,⟨(R u102 Z1979 102),(R (R Z5436 u26 26) u90 90),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2669,(R (R Z6712 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z302 8),Z3773,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1245,Z5046,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5635 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2821,(R Z6922 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z573,(R (R Z4144 u27 27) u78 78),Z573,Z573⟩,⟨(R u93 Z1509 93),(R Z5160 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2309 45),Z5805,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2996 u90 90),Z7139,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z813,(R Z4476 u27 27),Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),Z6226,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3204,(R Z7323 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R (R Z7545 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1104,Z4950,Z1104,Z1104⟩,⟨(R u102 Z1995 102),Z5474,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2708 113),(R Z6766 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3831,Z7783,(R u8 Z357 8)⟩,⟨Z1390,(R Z5067 u78 78),Z1390,Z1390⟩,⟨(R u43 Z2216 43),(R (R Z5651 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6967,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z606,(R Z4208 u27 27),Z606,Z606⟩,⟨(R u93 Z1547 93),(R Z5184 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2326 109),Z5851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z906,Z4554,Z906,Z906⟩,⟨(R u43 Z1789 43),Z5299,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6328,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3261 u128 128),(R Z7348 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R Z7390 u16 16),(R u65 Z21 65)⟩,⟨Z989,Z4690,Z989,Z989⟩,⟨Z1869,(R (R Z5348 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3658,(R (R Z7626 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1138,(R (R Z4989 u26 26) u90 90),Z1138,Z1138⟩,⟨Z2048,Z5508,Z2048,Z2048⟩,⟨(R u102 Z2768 102),(R Z6824 u24 24),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z477,Z3879,(R (R Z7850 u64 64) u128 128),Z477⟩,⟨Z1444,(R Z5101 u78 78),Z1444,Z1444⟩,⟨(R u107 Z2241 107),(R Z5701 u27 27),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2916,(R Z7037 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4424 u26 26) u27 27) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1623 u87 87),(R Z5210 u27 27),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5982 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3102,Z7276,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7428 u24 24),(R u1 Z38 1)⟩,⟨Z1021,(R (R (R Z4908 u26 26) u78 78) u90 90),Z1021,Z1021⟩,⟨Z1890,Z5402,Z1890,Z1890⟩,⟨Z2651,(R (R Z6626 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R Z7663 u24 24),(R u65 Z237 65)⟩,⟨(R u23 Z1165 23),Z5023,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2081,(R (R Z5615 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2795,Z6886,Z2795,Z2795⟩⟩,⟨⟨(R u43 Z530 43),Z4084,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1493 93),(R (R Z5135 u27 27) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2273 107),Z5777,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2970 u26 26),(R (R Z7081 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z753,(R (R Z4458 u26 26) u90 90),Z753,Z753⟩,⟨Z1665,(R (R Z5244 u26 26) u90 90),Z1665,Z1665⟩,⟨(R u49 Z2490 49),(R Z6108 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7307 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R (R Z7482 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1040,Z4928,Z1040,Z1040⟩,⟨(R u102 Z1983 102),(R (R Z5440 u26 26) u90 90),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2673,(R Z6732 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z309 8),Z3799,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u8 Z309 8)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5052,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2177,(R (R Z5639 u26 26) u90 90),Z2177,Z2177⟩,⟨(R Z2835 u87 87),(R Z6927 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4168 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1515 93),(R Z5164 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3005 43),(R (R Z7162 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4491 u27 27),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1754 u38 38),Z5278,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2518 113),(R (R Z6248 u16 16) u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3208 u128 128),(R Z7328 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7571 u24 24),Z141⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨Z2017,Z5479,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z6773 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3854,(R (R Z7795 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨Z1397,(R Z5071 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z5667 u27 27),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,(R Z6976 u24 24),Z2869,Z2869⟩⟩,⟨⟨Z611,Z4226,Z611,Z611⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5188 u78 78),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2330 45),Z5857,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z7226 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z922,Z4576,Z922,Z922⟩,⟨(R u107 Z1819 107),Z5304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z6356 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,(R Z7358 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z997,Z4700,Z997,Z997⟩,⟨Z1877,(R Z5354 u27 27),Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3683,(R Z7646 u24 24),Z194⟩,⟨Z1142,(R Z4999 u27 27),Z1142,Z1142⟩,⟨(R u8 Z2056 8),(R (R (R Z5592 u26 26) u27 27) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u102 Z2772 102),(R (R Z6847 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨Z1448,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1448,Z1448⟩,⟨(R u43 Z2245 43),Z5755,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),(R Z7054 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4434 u26 26) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5217,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2435,Z6034,Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R (R Z7289 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R (R Z7433 u24 24) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1026,(R Z4914 u78 78),Z1026,Z1026⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5411,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2659,Z6674,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z249 8),Z3759,(R Z7668 u24 24),(R u8 Z249 8)⟩,⟨(R (R u23 Z1169 23) u24 24),Z5038,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R u102 Z2089 102),(R (R Z5620 u26 26) u90 90),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u23 Z2802 23),(R (R Z6900 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z548 107),Z4116,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1498 93),(R Z5150 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2277 107),Z5781,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R Z7109 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z764,(R (R Z4462 u26 26) u90 90),Z764,Z764⟩,⟨(R Z1674 u128 128),(R Z5249 u27 27),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),(R Z7315 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R (R Z7500 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4934,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1987 102),(R Z5445 u27 27),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2677,(R (R Z6747 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z344,Z3813,(R (R Z7747 u64 64) u128 128),Z344⟩,⟨(R (R Z1279 u26 26) u29 29),Z5056,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2202,(R (R Z5643 u26 26) u90 90),Z2202,Z2202⟩,⟨(R Z2839 u87 87),Z6933,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z593,(R Z4184 u78 78),Z593,Z593⟩,⟨Z1519,(R Z5176 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z5839,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R Z7173 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4498 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1770 102),Z5282,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2524 49),(R Z6286 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R (R Z7333 u16 16) u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3617,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u8 Z159 8)⟩,⟨Z1124,Z4962,Z1124,Z1124⟩,⟨Z2022,Z5491,Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z6777 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3861,(R (R Z7816 u64 64) u128 128),Z406⟩,⟨Z1409,(R Z5078 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2227 107),(R Z5677 u27 27),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2876,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z615,Z4246,Z615,Z615⟩,⟨Z1582,(R Z5192 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z5861,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3075 u64 64),(R Z7233 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4588,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1833,Z5308,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R Z7365 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7411 u24 24),(R u65 Z29 65)⟩,⟨Z1004,Z4712,Z1004,Z1004⟩,⟨Z1882,Z5377,Z1882,Z1882⟩,⟨Z2639,Z6578,Z2639,Z2639⟩⟩,⟨⟨Z218,Z3707,(R Z7653 u24 24),Z218⟩,⟨Z1146,Z5014,Z1146,Z1146⟩,⟨Z2066,(R (R (R Z5596 u26 26) u27 27) u90 90),Z2066,Z2066⟩,⟨(R u102 Z2776 102),(R (R Z6868 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z509 u90 90),(R Z3926 u27 27),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1458,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1458,Z1458⟩,⟨(R u43 Z2249 43),Z5759,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2947,(R Z7059 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4449 u26 26) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5221,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6070,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),(R Z7294 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z7454,(R u65 Z62 65)⟩,⟨Z1030,(R Z4918 u78 78),Z1030,Z1030⟩,⟨(R u102 Z1970 102),Z5417,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2664,(R (R Z6698 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u102 Z283 102),Z3763,(R Z7675 u24 24),(R u102 Z283 102)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5042,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2815,(R Z6917 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z557 107),(R Z4128 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1504 93),(R Z5155 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2301 45),Z5799,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,(R Z7115 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z775,(R (R Z4466 u26 26) u90 90),Z775,Z775⟩,⟨Z1678,(R Z5255 u27 27),Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3184 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R Z7510 u24 24),(R u65 Z117 65)⟩,⟨Z1100,(R Z4940 u27 27),Z1100,Z1100⟩,⟨(R u102 Z1991 102),(R Z5450 u27 27),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2682 49),Z6758,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3826,(R (R Z7767 u64 64) u128 128),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1304 u90 90),(R (R Z5061 u27 27) u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2206,(R (R Z5647 u26 26) u90 90),Z2206,Z2206⟩,⟨Z2846,(R (R Z6945 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z599,(R (R Z4202 u26 26) u90 90),Z599,Z599⟩,⟨Z1539,(R Z5180 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2322 109),Z5847,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),(R Z7179 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4507 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1775 102),Z5295,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2528 49),(R Z6302 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,(R (R Z7338 u16 16) u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z175,Z3632,Z7599,Z175⟩,⟨Z1128,(R (R (R Z4979 u26 26) u27 27) u90 90),Z1128,Z1128⟩,⟨Z2032,Z5498,Z2032,Z2032⟩,⟨Z2745,(R Z6794 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R (R Z7832 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1413,(R Z5086 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R Z5690 u27 27),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R (R Z7008 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4263 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1602 93),Z5201,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2358 109),Z5866,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3080,Z7255,Z3080,Z3080⟩⟩,⟨⟨Z970,Z4620,Z970,Z970⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨Z2575,(R Z6458 u24 24),Z2575,Z2575⟩,⟨Z3351,(R Z7372 u16 16),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7383 u16 16),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),Z4684,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1863,(R (R Z5345 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z6476 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z3641,Z7619,Z187⟩,⟨Z1135,(R (R Z4986 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2044,Z5505,Z2044,Z2044⟩,⟨Z2762,(R Z6820 u24 24),Z2762,Z2762⟩⟩,⟨⟨Z466,Z3876,(R (R Z7845 u64 64) u128 128),Z466⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5095 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2238 107),(R Z5697 u27 27),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2891 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4421 u26 26) u27 27) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1611 93),Z5206,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5871,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),Z7263,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z7424 u24 24),Z35⟩,⟨Z1018,(R Z4904 u78 78),Z1018,Z1018⟩,⟨Z1887,Z5388,Z1887,Z1887⟩,⟨Z2647,(R (R Z6598 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z231 65),Z3715,(R Z7658 u24 24),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),Z5019,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u102 Z2077 102),(R (R Z5612 u26 26) u90 90),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2782,(R (R Z6882 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4071 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1463 u90 90),(R (R Z5131 u27 27) u78 78),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2270 107),Z5774,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2960,(R Z7070 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4454 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1659,(R (R Z5241 u26 26) u90 90),Z1659,Z1659⟩,⟨(R Z2484 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3143 109),(R Z7302 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7468,(R u65 Z67 65)⟩,⟨Z1036,(R (R Z4924 u26 26) u90 90),Z1036,Z1036⟩,⟨(R u102 Z1980 102),(R (R Z5437 u26 26) u90 90),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2670,(R Z6715 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3774,(R Z7683 u24 24),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5048,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2155,(R (R Z5636 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2827,(R Z6923 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z579,(R Z4152 u78 78),Z579,Z579⟩,⟨(R u93 Z1510 93),(R Z5161 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2997 u90 90),Z7141,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z822,(R Z4480 u27 27),Z822,Z822⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3205 u128 128),(R Z7325 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R (R Z7560 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1105,Z4951,Z1105,Z1105⟩,⟨Z1996,Z5476,Z1996,Z1996⟩,⟨(R u113 Z2712 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3835,(R (R Z7786 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1391,(R Z5068 u78 78),Z1391,Z1391⟩,⟨(R u43 Z2218 43),(R (R Z5652 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z608,Z4216,Z608,Z608⟩,⟨(R u93 Z1549 93),(R Z5185 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2327 109),Z5852,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,Z7193,Z3052,Z3052⟩⟩,⟨⟨(R Z907 u26 26),Z4556,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1801 43),Z5300,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),Z6340,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3262 u128 128),(R Z7353 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z991,Z4691,Z991,Z991⟩,⟨Z1870,(R (R Z5349 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z3660,Z7628,Z191⟩,⟨Z1139,(R (R Z4990 u26 26) u90 90),Z1139,Z1139⟩,⟨Z2049,(R (R (R Z5588 u26 26) u27 27) u90 90),Z2049,Z2049⟩,⟨Z2769,(R Z6826 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R Z484 u26 26),Z3880,(R (R Z7851 u64 64) u128 128),(R Z484 u26 26)⟩,⟨Z1445,(R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90),Z1445,Z1445⟩,⟨Z2242,(R Z5705 u27 27),Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z7041 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4430 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1625,Z5213,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5994,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3103 u128 128),Z7278,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R Z7429 u24 24),(R u1 Z39 1)⟩,⟨Z1022,(R (R Z4909 u27 27) u78 78),Z1022,Z1022⟩,⟨(R Z1913 u38 38),Z5406,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2652,(R (R Z6628 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7664 u24 24),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),Z5025,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2083,(R (R Z5616 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u23 Z2796 23),(R Z6889 u24 24),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1494 93),(R (R Z5136 u27 27) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2274 107),Z5778,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2972 u26 26),(R (R Z7094 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z755,(R (R Z4459 u26 26) u90 90),Z755,Z755⟩,⟨Z1668,(R (R Z5245 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u49 Z2495 49),Z6112,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7308 u16 16) u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R (R Z7485 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1041,Z4930,Z1041,Z1041⟩,⟨(R u102 Z1984 102),(R (R Z5441 u26 26) u90 90),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2674,(R Z6736 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3800,Z7735,(R u23 (R u8 Z310 8) 23)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5053,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,(R (R Z5640 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z2836 u87 87),(R Z6928 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4172 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1516 93),(R Z5172 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2314 109),Z5814,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R (R Z7166 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4492 u27 27),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6258 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,(R Z7329 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3614,(R Z7572 u24 24),(R u8 Z146 8)⟩,⟨Z1115,Z4959,Z1115,Z1115⟩,⟨Z2018,Z5480,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z6774 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3858,(R (R Z7796 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1401,(R Z5072 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R Z5669 u27 27),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R Z6977 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z612,Z4232,Z612,Z612⟩,⟨Z1572,(R Z5189 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z5858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3068,(R Z7229 u24 24),Z3068,Z3068⟩⟩,⟨⟨(R Z930 u90 90),Z4580,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),Z5305,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z6404 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z998,Z4704,Z998,Z998⟩,⟨Z1879,(R Z5358 u27 27),Z1879,Z1879⟩,⟨Z2626,(R (R Z6568 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R Z7647 u24 24),(R u1 Z195 1)⟩,⟨Z1143,(R Z5000 u27 27),Z1143,Z1143⟩,⟨Z2057,(R (R (R Z5593 u26 26) u27 27) u90 90),Z2057,Z2057⟩,⟨Z2773,Z6854,Z2773,Z2773⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3884,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1449,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1449,Z1449⟩,⟨(R u43 Z2246 43),Z5756,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2937 113),(R Z7055 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4444 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5218,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6038 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3111 45),(R (R Z7291 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7444,(R u1 Z43 1)⟩,⟨Z1027,(R Z4915 u78 78),Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z5413,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,(R (R Z6686 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z258 8),Z3760,(R Z7669 u24 24),(R u8 Z258 8)⟩,⟨(R (R u23 Z1170 23) u24 24),Z5039,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2092,(R (R Z5621 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2804,(R Z6901 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z551 107),Z4120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1499 93),(R Z5151 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2278 107),Z5783,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2983,(R Z7111 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z772,(R (R Z4463 u26 26) u90 90),Z772,Z772⟩,⟨(R Z1675 u128 128),(R Z5251 u27 27),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2507 113),(R Z6170 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3180 u64 64),(R Z7316 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R Z7502 u24 24),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4935,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1988 102),(R Z5447 u27 27),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2678,(R Z6748 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3816,Z7755,(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1292 93),(R Z5057 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R (R Z5644 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2840,(R Z6934 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z594,(R Z4186 u78 78),Z594,Z594⟩,⟨Z1533,(R Z5177 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2319 109),Z5840,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R Z7175 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4500 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z5283,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R (R Z7334 u16 16) u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3618,Z7588,(R u8 Z160 8)⟩,⟨Z1125,Z4963,Z1125,Z1125⟩,⟨Z2025,Z5493,Z2025,Z2025⟩,⟨Z2731,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3862,Z7819,(R u1 Z414 1)⟩,⟨Z1410,(R Z5079 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R Z5679 u27 27),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,(R (R Z7000 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z616,Z4248,Z616,Z616⟩,⟨(R u23 Z1592 23),(R (R Z5195 u26 26) u90 90),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2339 45),Z5862,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3076,(R Z7234 u24 24),Z3076,Z3076⟩⟩,⟨⟨(R Z934 u90 90),Z4600,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,Z5309,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R Z7366 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,Z7414,(R u65 Z30 65)⟩,⟨Z1005,Z4716,Z1005,Z1005⟩,⟨Z1883,Z5378,Z1883,Z1883⟩,⟨Z2640,Z6580,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R Z7654 u24 24),(R u65 Z221 65)⟩,⟨Z1147,Z5015,Z1147,Z1147⟩,⟨(R u8 Z2067 8),(R (R (R Z5597 u26 26) u27 27) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u102 Z2777 102),Z6870,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3970,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1459,(R (R (R Z5125 u26 26) u78 78) u90 90),Z1459,Z1459⟩,⟨(R u43 Z2250 43),Z5769,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R Z7063 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z724,(R (R Z4450 u26 26) u90 90),Z724,Z724⟩,⟨Z1653,(R (R (R Z5235 u26 26) u27 27) u90 90),Z1653,Z1653⟩,⟨(R (R Z2460 u16 16) u64 64),Z6072,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),(R (R Z7295 u16 16) u24 24),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7455,(R u65 Z63 65)⟩,⟨Z1031,(R Z4919 u78 78),Z1031,Z1031⟩,⟨(R u102 Z1972 102),(R (R (R Z5431 u26 26) u27 27) u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2665,(R (R Z6700 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R Z7676 u24 24),(R u102 Z292 102)⟩,⟨Z1238,Z5043,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5632 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2816,(R Z6918 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4138 u26 26) u78 78) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1505 93),(R Z5156 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2306 45),Z5801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2993,(R Z7116 u24 24),Z2993,Z2993⟩⟩,⟨⟨Z776,(R (R Z4467 u26 26) u90 90),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5256 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6202,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3189,(R (R Z7320 u16 16) u24 24),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1101,Z4942,Z1101,Z1101⟩,⟨(R u102 Z1992 102),(R Z5451 u27 27),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u49 Z2686 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3828,(R (R Z7775 u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨Z1387,(R Z5063 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2212 43),(R (R Z5648 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,(R (R Z6958 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z602,(R (R Z4203 u26 26) u90 90),Z602,Z602⟩,⟨(R (R Z1540 u26 26) u29 29),(R Z5181 u78 78),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u109 Z2323 109),Z5848,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R Z7183 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4508 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1776 102),Z5296,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2529 49),(R Z6304 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3252,(R (R Z7339 u16 16) u24 24),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z176,Z3633,Z7601,Z176⟩,⟨Z1131,(R (R Z4981 u26 26) u90 90),Z1131,Z1131⟩,⟨Z2034,Z5499,Z2034,Z2034⟩,⟨Z2749,(R (R Z6805 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R (R Z7836 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1430,(R Z5087 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R Z5692 u27 27),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2887 u128 128),Z7013,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4280,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1604,Z5202,Z1604,Z1604⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5867,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3087,(R (R Z7256 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z971,Z4676,Z971,Z971⟩,⟨Z1856,(R (R Z5314 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6460 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R Z7375 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z986,Z4688,Z986,Z986⟩,⟨Z1866,(R (R Z5346 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6478 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3654,(R (R Z7622 u64 64) u128 128),(R Z188 u72 72)⟩,⟨Z1136,(R (R Z4987 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2046,Z5506,Z2046,Z2046⟩,⟨(R u102 Z2763 102),(R Z6821 u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z470,Z3877,(R (R Z7847 u64 64) u128 128),Z470⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5096 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u107 Z2239 107),(R Z5699 u27 27),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2892 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4422 u26 26) u27 27) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1614 93),Z5207,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5872,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z7425 u24 24),(R u1 Z36 1)⟩,⟨Z1019,(R Z4905 u78 78),Z1019,Z1019⟩,⟨Z1888,Z5389,Z1888,Z1888⟩,⟨Z2648,(R (R Z6600 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),Z5020,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z2078 102),(R (R Z5613 u26 26) u90 90),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2787,(R (R Z6883 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4072 u26 26) u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1464,(R (R Z5132 u27 27) u78 78),Z1464,Z1464⟩,⟨(R u107 Z2271 107),Z5775,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2963,Z7073,Z2963,Z2963⟩⟩,⟨⟨Z750,(R (R Z4456 u26 26) u90 90),Z750,Z750⟩,⟨Z1662,(R (R Z5242 u26 26) u90 90),Z1662,Z1662⟩,⟨(R Z2485 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3145 109),(R Z7303 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7475,(R u65 Z68 65)⟩,⟨Z1037,(R Z4925 u27 27),Z1037,Z1037⟩,⟨(R u102 Z1981 102),(R (R Z5438 u26 26) u90 90),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2671,(R Z6719 u24 24),Z2671,Z2671⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3794,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u23 (R u8 Z306 8) 23)⟩,⟨(R Z1249 u87 87),Z5049,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2175,(R (R Z5637 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2830,(R Z6924 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z586 u16 16),(R Z4156 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1513 93),(R Z5162 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2311 45),Z5809,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2998 u90 90),Z7143,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4486 u27 27),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5274,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6234 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3206 u128 128),(R Z7326 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,(R (R Z7563 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1112,(R (R Z4953 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2006,Z5477,Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R Z6769 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3842,(R (R Z7790 u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1394,(R Z5069 u78 78),Z1394,Z1394⟩,⟨(R u43 Z2221 43),(R Z5665 u27 27),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6973 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z609,Z4218,Z609,Z609⟩,⟨(R u93 Z1554 93),(R Z5186 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2328 109),Z5854,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R Z7215 u24 24),Z3056,Z3056⟩⟩,⟨⟨(R Z908 u26 26),Z4568,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1815 107),Z5301,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,(R Z7354 u16 16),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z7393 u16 16),(R u65 Z23 65)⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨Z1873,(R (R Z5350 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3668,(R (R Z7629 u64 64) u128 128),(R Z192 u72 72)⟩,⟨Z1140,(R Z4996 u27 27),Z1140,Z1140⟩,⟨Z2054,(R (R (R Z5589 u26 26) u27 27) u90 90),Z2054,Z2054⟩,⟨(R u102 Z2770 102),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z485 u26 26),Z3881,(R (R Z7852 u64 64) u128 128),(R Z485 u26 26)⟩,⟨Z1446,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1446,Z1446⟩,⟨(R u43 Z2243 43),(R Z5706 u27 27),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2924 113),Z7050,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z677,(R (R Z4432 u26 26) u90 90),Z677,Z677⟩,⟨Z1626,Z5215,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6014,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3104 u128 128),Z7279,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7430 u24 24),(R u1 Z40 1)⟩,⟨Z1024,(R Z4911 u78 78),Z1024,Z1024⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5408,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2653,Z6638,Z2653,Z2653⟩⟩,⟨⟨Z244,Z3756,(R (R (R Z7666 u24 24) u64 64) u128 128),Z244⟩,⟨(R u23 Z1167 23),Z5026,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2086 102),(R (R Z5618 u26 26) u90 90),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u23 Z2797 23),Z6892,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u107 Z545 107),Z4100,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1495 93),(R (R Z5137 u27 27) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2275 107),Z5779,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2973,(R Z7095 u24 24),Z2973,Z2973⟩⟩,⟨⟨Z756,(R (R Z4460 u26 26) u90 90),Z756,Z756⟩,⟨Z1672,(R (R Z5246 u26 26) u90 90),Z1672,Z1672⟩,⟨(R u49 Z2496 49),Z6132,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,(R Z7310 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3501,(R (R Z7487 u64 64) u128 128),Z87⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨(R u102 Z1985 102),(R (R Z5442 u26 26) u90 90),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2675,Z6742,Z2675,Z2675⟩⟩,⟨⟨(R u23 Z320 23),Z3810,Z7737,(R u23 Z320 23)⟩,⟨(R Z1253 u72 72),Z5054,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2200,(R (R Z5641 u26 26) u90 90),Z2200,Z2200⟩,⟨(R Z2837 u87 87),(R Z6929 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4176 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1517 93),(R Z5174 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2315 109),Z5815,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4494 u27 27),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1756 u38 38),Z5280,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2521 113),(R Z6266 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R Z7330 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3615,(R Z7574 u24 24),(R u8 Z152 8)⟩,⟨Z1122,Z4960,Z1122,Z1122⟩,⟨Z2020,Z5489,Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z6775 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3859,(R (R Z7807 u64 64) u128 128),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1407,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z5670 u27 27),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z6978 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z613,Z4234,Z613,Z613⟩,⟨(R u23 Z1580 23),(R Z5190 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2333 45),Z5859,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3073 u64 64),(R Z7230 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4582,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),Z5306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R Z7363 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R Z7399 u24 24),(R u65 Z27 65)⟩,⟨Z999,Z4706,Z999,Z999⟩,⟨Z1880,(R Z5362 u27 27),Z1880,Z1880⟩,⟨Z2628,Z6572,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1144,(R Z5001 u27 27),Z1144,Z1144⟩,⟨(R u8 Z2058 8),(R (R (R Z5594 u26 26) u27 27) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u102 Z2774 102),(R (R Z6855 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z507 u78 78),Z3885,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1456,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2247 43),Z5757,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R (R Z7056 u16 16) u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4445 u26 26) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5219,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6054 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3113 45),(R (R Z7292 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7447,(R u1 Z44 1)⟩,⟨Z1028,(R Z4916 u78 78),Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z5414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,(R (R Z6688 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z261 8),Z3761,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u8 Z261 8)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5040,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R Z2100 u72 72),(R (R Z5622 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u23 Z2805 23),(R Z6905 u24 24),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4124 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1501 93),(R Z5153 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2299 45),Z5786,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R Z7112 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z773,(R (R Z4464 u26 26) u90 90),Z773,Z773⟩,⟨(R Z1676 u128 128),(R Z5252 u27 27),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2508 113),(R Z6172 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3181 u64 64),(R Z7317 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R Z7506 u24 24),(R u65 Z115 65)⟩,⟨(R Z1091 u87 87),Z4936,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1989 102),(R Z5448 u27 27),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2679,(R Z6752 u24 24),Z2679,Z2679⟩⟩,⟨⟨(R Z348 u72 72),Z3817,(R (R Z7762 u64 64) u128 128),(R Z348 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5058 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,(R (R Z5645 u26 26) u90 90),Z2204,Z2204⟩,⟨Z2841,Z6937,Z2841,Z2841⟩⟩,⟨⟨Z596,(R Z4188 u78 78),Z596,Z596⟩,⟨Z1534,(R Z5178 u78 78),Z1534,Z1534⟩,⟨(R u109 Z2320 109),Z5841,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3035 107),(R (R Z7176 u16 16) u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4505 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5284,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R (R Z7336 u16 16) u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3619,Z7593,Z161⟩,⟨Z1126,Z4964,Z1126,Z1126⟩,⟨Z2026,Z5494,Z2026,Z2026⟩,⟨Z2734,(R Z6781 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R (R Z7829 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1411,(R Z5084 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z5687 u27 27),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,Z7005,Z2879,Z2879⟩⟩,⟨⟨Z617,Z4252,Z617,Z617⟩,⟨(R u93 Z1599 93),(R Z5196 u27 27),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2356 109),Z5863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1849,Z5310,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6454 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z7368 u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,Z7417,(R u65 Z31 65)⟩,⟨Z1009,Z4720,Z1009,Z1009⟩,⟨Z1884,Z5379,Z1884,Z1884⟩,⟨Z2643,Z6582,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R Z7655 u24 24),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),Z5016,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2068 8),(R (R Z5608 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2778,(R (R Z6873 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4060,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1460 u90 90),(R (R (R Z5126 u26 26) u78 78) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2251 43),Z5770,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2952,(R Z7064 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4451 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,(R (R Z5237 u26 26) u90 90),Z1654,Z1654⟩,⟨Z2479,Z6074,Z2479,Z2479⟩,⟨(R u109 Z3137 109),(R Z7297 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7457,(R u65 Z64 65)⟩,⟨Z1032,(R Z4920 u78 78),Z1032,Z1032⟩,⟨(R u102 Z1973 102),(R (R Z5433 u26 26) u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2666,(R (R Z6708 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3765,(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1240,Z5044,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5633 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,(R Z6919 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z559,(R (R (R Z4140 u26 26) u78 78) u90 90),Z559,Z559⟩,⟨(R u93 Z1506 93),(R Z5158 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2307 45),Z5803,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2994 u90 90),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z809,(R (R Z4468 u26 26) u90 90),Z809,Z809⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5257 u27 27),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),Z6210,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,(R Z7321 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R (R Z7530 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1102,Z4946,Z1102,Z1102⟩,⟨(R u102 Z1993 102),(R Z5452 u27 27),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u49 Z2688 49),(R Z6764 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3829,Z7778,(R Z352 u87 87)⟩,⟨Z1388,(R Z5064 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2213 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6959 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4204 u26 26) u90 90),Z603,Z603⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z5182 u78 78),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2324 109),Z5849,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3044 107),(R Z7184 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4510 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5297,Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R (R Z7341 u16 16) u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3635,(R (R Z7604 u64 64) u128 128),Z177⟩,⟨Z1132,(R (R Z4982 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2035,Z5502,Z2035,Z2035⟩,⟨(R Z2757 u38 38),(R Z6806 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R (R Z7839 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1431,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1431,Z1431⟩,⟨(R u107 Z2234 107),(R Z5693 u27 27),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2888 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4312,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1605,Z5203,Z1605,Z1605⟩,⟨(R u109 Z2361 109),Z5868,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3092,Z7257,Z3092,Z3092⟩⟩,⟨⟨Z982,Z4680,Z982,Z982⟩,⟨Z1858,(R (R (R Z5340 u26 26) u27 27) u90 90),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6462 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3359,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40594 ok40594)
