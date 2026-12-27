import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s42360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 105559559241786) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 93469628776486) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111941) (lf 3490121) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 112162400469046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960662733) (lf 14161510460) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 130854635290686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 783713203023888414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679955) (lf 9127264264) (lf 679955) (lf 679955)) (node (lf 139104664330421) (lf 7674728343549600366652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 999903581552459918) (lf 109964249792584) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956063) (lf 9371765740242601426990) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 130851816718356) (lf 2056413) (lf 2056413)) (lf 139105067245757))) (node (node (node (lf 872488965) (lf 3424553) (lf 872488965) (lf 872488965)) (node (lf 129204227498123) (lf 105564391079976) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 9150539929242110165056) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9002857875967457067046) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 133053122240658) (lf 109964048269376) (lf 133053122240658) (lf 133053122240658)) (node (lf 100949364644900102929465414) (lf 2097363) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 17181769832) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 79724190736521) (lf 13087801408) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136297) (lf 900806793335734302) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406084) (lf 8560145008904202862600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 1153035866567475262) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348927598900822020) (lf 86871082516496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140200686117023) (lf 9371864819434403758126) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 9002857866071852417044) (lf 6241820749) (lf 6241820749)) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 13825835086) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 1099000914021089292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425576) (lf 1153025969620500522) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 950363987596787772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 8781496953679609561138) (lf 1990771) (lf 1990771))) (node (node (lf 945853788618653843) (lf 107214062059566) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 94905178124558541550665770) (lf 1134999473396072488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827033) (lf 1153035863212032012) (lf 1827033) (lf 1827033)) (node (lf 141303956283625) (lf 1153055660595642472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744829) (lf 1135006070465839156) (lf 141300197744829) (lf 141300197744829)) (node (lf 843877) (lf 134151425392676) (lf 843877) (lf 843877)) (lf 9445881518900173848766))) (node (node (node (lf 40134926016521) (lf 3309885) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 138550143057966) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 1004407181514620964) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 15570108472) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431691) (lf 3506553) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460773) (lf 17046683744) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448785) (lf 140753461993582) (lf 5436448785) (lf 5436448785)) (node (lf 112434676557187077582389300) (lf 1044939574134423608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14496727176) (lf 878301994975412276) (lf 14496727176) (lf 14496727176)) (node (lf 139100905971885) (lf 109962706288712) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564368585) (lf 1153049057485979662) (lf 14564368585) (lf 14564368585)) (lf 16980599027)) (node (node (lf 1035927981531652230) (lf 7379562399781945344016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713432342661) (lf 864791188308705334) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1098968476816965668) (lf 7315726437) (lf 7315726437)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 112160789856286) (lf 127554691580068) (lf 127554691580068)) (node (lf 8486430125394151096454) (lf 138546787385402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 104464745218086) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490266249) (lf 3408207) (lf 13490266249) (lf 13490266249)) (node (lf 32439284441139) (lf 136351656640566) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 14161576004) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 127556503011396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1187857) (lf 878307490117713936) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728659) (lf 114358336749576) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618382004) (lf 8707800054874742849596) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 6509813777) (lf 954875284275494988) (lf 6509813777) (lf 6509813777)) (node (lf 34638576082975) (lf 927837185984905262) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 6936777493816350752788) (lf 1826971) (lf 1826971)) (lf 141304224522429))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 128654404575370) (lf 116559507521576) (lf 128654404575370) (lf 128654404575370)) (node (lf 128106595147913) (lf 927851480844189768) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 8781695105466144456742) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 12885688384) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858300615) (lf 950362887414054962) (lf 114912858300615) (lf 114912858300615)) (node (lf 1076488969238724782) (lf 17181818990) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 79724123619464) (lf 14228676692) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023593) (lf 1144001175227203614) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002017000365523092) (lf 1153049057083326472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517145063557) (lf 98965710602256) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200551768223) (lf 954858784957300782) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353237) (lf 1153049057888632852) (lf 16980353237) (lf 16980353237)) (lf 141304358985967))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 16912842876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 950349691261059092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020815994978472) (lf 103366038880306) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 918828891447050372) (lf 3441009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325524299797) (lf 139651667968076) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465229) (lf 140751649865788) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 1153025970157371442) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 136352529481848) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 900812290893873192) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 9529917454) (lf 2023635) (lf 2023635)) (lf 9445854497302812360920)) (node (node (lf 127005338443943) (lf 900814493138354192) (lf 127005338443943) (lf 127005338443943)) (node (lf 17181450430) (lf 900818887963639860) (lf 17181450430) (lf 17181450430)) (node (lf 106994141370981130044981282) (lf 7010564478907416199204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358969537))) (node (node (node (lf 9740205152083120300038) (lf 3440961) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015105904807) (lf 105565196386356) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344237589254090412032012) (lf 140752454975524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501035) (lf 2097208) (lf 8389501035) (lf 8389501035))) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675319574692) (lf 6420223629252828135454) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510223377) (lf 76974940848136) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320629) (lf 1071971067906097208) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 900827140072210486) (lf 1269787) (lf 1269787)) (node (lf 138551150149804) (lf 139649520484448) (lf 138551150149804) (lf 138551150149804)) (node (lf 1777865) (lf 7010501419716539875348) (lf 1777865) (lf 1777865)) (lf 1144052860663513322)) (node (node (lf 57727112241189) (lf 9298023783451228373008) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 8560136017098110894116) (lf 7315693605) (lf 7315693605)) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7600959383852160712768) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 134151559610406) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 13422362682) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 15570985064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 127557308317776) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973577) (lf 13087604776) (lf 1140973577) (lf 1140973577)) (node (lf 135252212596902) (lf 9371765731446508404766) (lf 135252212596902) (lf 135252212596902)) (node (lf 102762089264516544363790356) (lf 17180983304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 8707908141265799938108) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 113262784675918) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 1144009971319914542) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 846758097833099284) (lf 2056395) (lf 2056395)) (lf 9445872513900345131196))) (node (node (node (lf 4630814725) (lf 3359023) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 139649252048936) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1135043453861691488) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 114360618450986) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1207006482449645572) (lf 3473761) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64325524299827) (lf 112163608428616) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717255) (lf 1098994319501459506) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976937) (lf 936846584397103154) (lf 7449976937) (lf 7449976937))) (node (node (lf 114358941237384) (lf 17047249022) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638710399019) (lf 783718700582027304) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 9395699724) (lf 729111) (lf 729111)) (node (lf 13872496543863466164312) (lf 1153051260133146692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810742502202318980) (lf 109960827043856) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1144019871287591070) (lf 9372062977818008420398) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778319) (lf 6936723459416915230756) (lf 778319) (lf 778319)) (lf 141304358887615))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743823) (lf 11677417518) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893214411) (lf 950362885400789012) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 129754318340146) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 3228021) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 138552290541646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523123217) (lf 140752455188542) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 1153055656971763762) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 878301994572759086) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311925) (lf 9372080988917983051816) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108007568621060294) (lf 127552879132686) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1153058410315186392)) (node (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 9371864822732938641460) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 9002812838871671652388) (lf 1876163) (lf 1876163)) (lf 1157564759124410560))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458746027) (lf 116560312827956) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323595) (lf 140748629106726) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501005) (lf 127555966140476) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 756691605259616286) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 90169080578056) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028069) (lf 140753058463800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671579275) (lf 1135014320695902262) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244527) (lf 7600869301964008489006) (lf 35738356244527) (lf 35738356244527)) (node (lf 761883) (lf 91269397528596) (lf 761883) (lf 761883)) (lf 14020088513050675347516)) (node (node (lf 31338833158153) (lf 7600977371862391160848) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 918834385984782390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 9002866882067200196644) (lf 15906709733) (lf 15906709733)) (lf 3244301)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 95668786282536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754491495030974873608) (lf 9298059838636526469184) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911015) (lf 846767993437749286) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3490133) (lf 11476770955) (lf 11476770955)) (node (lf 100067639189650) (lf 786490) (lf 100067639189650) (lf 100067639189650)) (node (lf 8707854109071898083468) (lf 15973638254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 17181573200) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 1144001175226892318) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771093) (lf 7231970428395444469768) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 1153052359107919932) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351717) (lf 138551552344160) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 7822320302841473335342) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 1098959680723943444) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884))) (node (node (node (lf 13221568645) (lf 3227955) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1409082) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 14161117196) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899561) (lf 17181261866) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835723) (lf 3162467) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297862) (lf 127550328823864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657385143260479568) (lf 1098976173398360114) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 82814444134824463330082835) (lf 107212987695134) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064422427) (lf 819747495050919976) (lf 33539064422427) (lf 33539064422427)) (node (lf 581655) (lf 134149814779916) (lf 581655) (lf 581655)) (node (lf 13872496542763149099064) (lf 1153052360450097232) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1368103) (lf 9664462864) (lf 1368103) (lf 1368103)) (node (lf 4362592317) (lf 9297978767246163886132) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 103365099356196) (lf 2089183) (lf 2089183)) (lf 140204310388927))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585063) (lf 113261375242286) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893197963) (lf 116009483042852) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 12616958008) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 1071979320820219984) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 1071960072789655608) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691175955) (lf 927848737299611694) (lf 3691175955) (lf 3691175955)) (node (lf 1423205656265465908) (lf 1116988376643207214) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 8120901717) (lf 1044913185855307790) (lf 8120901717) (lf 8120901717)) (lf 8389615675)) (node (node (lf 819750800968704134) (lf 783705506442493968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 97926681079912863791333380) (lf 9371900851529957670964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 936838887815708708) (lf 1990891) (lf 1990891)) (lf 3162371))) (node (node (node (lf 9731907717) (lf 3375433) (lf 9731907717) (lf 9731907717)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 14161428530) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 107764890763326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 65424767508531) (lf 1144008873956327454) (lf 65424767508531) (lf 65424767508531)) (node (lf 114912791199888) (lf 8560027915313891016712) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905641205941) (lf 7674701321951836094524) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86441664369572064459407374) (lf 107215269396544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7379517380278345973806) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 103364025614356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224768245)) (node (node (lf 10920940888539839889416) (lf 92369580261406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302198343) (lf 1116992771199860790) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 9002947946860493013028) (lf 16443613413) (lf 16443613413)) (lf 3293455))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 10603675678) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503843527) (lf 1116998268757737530) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 97867675353126) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342585993) (lf 3391821) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260750) (lf 113261912113206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301325) (lf 14966816828) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598604) (lf 134153170223166) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7600842271574581174410) (lf 3539327) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93696104730989123407757334) (lf 9371729702649489375262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 103363220307976) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 8560172059089269456956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 122058542669966) (lf 1117002671837872200) (lf 122058542669966) (lf 122058542669966)) (node (lf 34638576148527) (lf 864786790262194222) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 134150351650836) (lf 1810587) (lf 1810587)) (lf 141304224719085))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742090) (lf 109962437656616) (lf 95669055742090) (lf 95669055742090)) (node (lf 110514274869385) (lf 7600977402648716738632) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032807) (lf 1153024869840420902) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 2097375) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 130857722298476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 13423370312) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542185) (lf 927828391100006430) (lf 35737953542185) (lf 35737953542185)) (node (lf 8117540287063797563540) (lf 1153025967338799112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 9003056047545201262654) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517413531813) (lf 92368640737296) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015642808479) (lf 7822347324439237607470) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 1153024868632461332) (lf 8389369941) (lf 8389369941)) (lf 14093884494345342271550))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 14228488276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 14161133582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 8781587021274110623786) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 13690994764) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 950373883201585212) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 9002857882564526833714) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 109964250415176) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1144006672785031208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 1153052355886694412) (lf 1777863) (lf 1777863)) (node (lf 141303956283609) (lf 1153055660998295662) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811120682653817520134) (lf 9371657637358869921808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953567420) (lf 7527172400960118521908) (lf 12953567420) (lf 12953567420)) (node (lf 876645) (lf 17181212708) (lf 876645) (lf 876645)) (lf 9408965512754617893054))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328842320922066958) (lf 139649654702126) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 1071979317867429924) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 15838576696) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 3539321) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460757) (lf 138555109113976) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 140753462091886) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187076642734132) (lf 1062953972912341048) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1769620) (lf 107214464090164) (lf 1769620) (lf 1769620)) (node (lf 105565801316524) (lf 1117002670294368328) (lf 105565801316524) (lf 105565801316524)) (node (lf 16711885013) (lf 6567779561946705330196) (lf 16711885013) (lf 16711885013)) (lf 16980599019)) (node (node (lf 1384489) (lf 7527136352371890192400) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 100062001053750) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 140748494667812) (lf 7047258181) (lf 7047258181)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 113260301500446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 139646433230906) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 114360350015526) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32439284424723) (lf 138550679928886) (lf 32439284424723) (lf 32439284424723)) (node (lf 130305886822541) (lf 14966882372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 129755526299716) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9346855575561) (lf 10603487262) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 7600878300367170224158) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 8781587031169715273788) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6510092319) (lf 112163273048140) (lf 6510092319) (lf 6510092319)) (node (lf 69823216705583) (lf 954858784151781422) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 7010564470111323176980) (lf 1728715) (lf 1728715)) (lf 139104664527037))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 11275075624) (lf 128654538793098) (lf 128654538793098)) (node (lf 119311039013061) (lf 954873078608461896) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032745) (lf 11408965674) (lf 8121032745) (lf 8121032745))) (node (node (lf 1206973497100812292) (lf 3375457) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864371) (lf 136352327729216) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967751) (lf 950363986925699122) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696787118) (lf 17181868148) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 936828446616682632) (lf 1597536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511056563710617616424) (lf 1116987276863143976) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 729171) (lf 1153055654153191432) (lf 729171) (lf 729171)) (node (lf 9372063017957968363702) (lf 8707800059272789360708) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229469349) (lf 100065222246416) (lf 125906229469349) (lf 125906229469349)) (node (lf 864796144030826654) (lf 1116988373153349678) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353229) (lf 1153052356423565332) (lf 16980353229) (lf 16980353229)) (lf 141304358985919))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 17047060606) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 14161182740) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 104465550524466) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987297813) (lf 116562057658446) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523155985) (lf 950373883335802942) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846348531) (lf 9003056040948131495986) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295408787) (lf 138551552737404) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026805) (lf 9298086847040151207976) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 103363622961166) (lf 1827015) (lf 1827015)) (lf 1153058410315284712)) (node (node (lf 100616656707719) (lf 918828891647868944) (lf 100616656707719) (lf 100616656707719)) (node (lf 17181450428) (lf 9371846808334429126708) (lf 17181450428) (lf 17181450428)) (node (lf 1892581) (lf 7674647265562168016932) (lf 1892581) (lf 1892581)) (lf 141304224751809))) (node (node (node (lf 9740205152083120300036) (lf 3506497) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 96218744414351) (lf 109963242962996) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 11140751398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 104466221613116) (lf 7315742797) (lf 7315742797))) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319574676) (lf 756691602709479454) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912858317001) (lf 6936606350433440595976) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576213) (lf 1098992666072973368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959676955) (lf 918841538581725238) (lf 3959676955) (lf 3959676955)) (node (lf 1135012671898681516) (lf 810743594331045934) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2040025) (lf 7674584206371291693076) (lf 2040025) (lf 2040025)) (lf 2072701)) (node (node (lf 31338833174537) (lf 9371810759746200797200) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 864791190456238134) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 8781496945983028166692) (lf 7852564549) (lf 7852564549)) (lf 3293449)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 138549069316126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 7822320312737077985344) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 17181229094) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 133602945179827) (lf 13690830906) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707800064226900869260) (lf 15571083368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 129756331606096) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 1597612) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682399910) (lf 864777994169171998) (lf 135252682399910) (lf 135252682399910)) (node (lf 102762974726248130400632852) (lf 846751500763332616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 8781695117560772362300) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 116561319559252) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 864786792409727022) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 855765297222058004) (lf 1663131) (lf 1663131)) (lf 9445872513900345000124))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 11678351406) (lf 103915460059277) (lf 103915460059277)) (node (lf 119310502109321) (lf 14161084424) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915945) (lf 127554758180906) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1207006482650996740) (lf 3490145) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 29140480991253) (lf 113263120072776) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 1099000916571226162) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976913) (lf 1044932977064607794) (lf 7449976913) (lf 7449976913))) (node (node (lf 114358941221000) (lf 878301993499017246) (lf 114358941221000) (lf 114358941221000)) (node (lf 33539064487979) (lf 9371729708147047514152) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 103363488743436) (lf 680007) (lf 680007)) (node (lf 13872496543863466164280) (lf 8781695128555888640080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026915284316102788) (lf 112159850332176) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1144019320927797406) (lf 9372080992216517935150) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1040479) (lf 8560036937906308562980) (lf 1040479) (lf 1040479)) (lf 140204578889967))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585067) (lf 105564793733166) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772262603) (lf 14966620196) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 130853829984306) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3277173) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995749) (lf 139651802185806) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223439) (lf 1071979320014913604) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 855787287454646328) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 107214061125678) (lf 14295670933) (lf 14295670933)) (node (lf 1423172670715281460) (lf 95669054816302) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (lf 1153058410180968664)) (node (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 7822347327737772490804) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1153019372147982372) (lf 1925351) (lf 1925351)) (lf 141304291885248))) (node (node (node (lf 11342520455) (lf 3227973) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 12080382004) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 14161362986) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590604) (lf 129754989428796) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113811198697611) (lf 3506557) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930803) (lf 9297915704756752678942) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912791199944) (lf 738665109437841416) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104933028053) (lf 140753461166136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86871821664394) (lf 1144021519950659638) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244511) (lf 7822230230848925761582) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 6936723450620822208532) (lf 1007691) (lf 1007691)) (lf 14020088513050675216444)) (node (node (lf 57728185999397) (lf 918813495263854608) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 927841585239539766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 7674728330355460833316) (lf 16443580645) (lf 16443580645)) (lf 3293453)))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 98967321215016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 9371846814931498893376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 855775192826708006) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 133053122248883) (lf 16643981370) (lf 133053122248883) (lf 133053122248883)) (node (lf 1695823) (lf 15973736558) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 129757942218856) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 5435957261) (lf 1597498) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 864777996316704798) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206597) (lf 7674692286165279014920) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114800375) (lf 1153055657642852412) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773132748219717271556) (lf 139651063988320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200686117047) (lf 900815589428756526) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 140747420925972) (lf 6510321749) (lf 6510321749)) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3277107) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 12886310976) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 14966423564) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1153019372550635562) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 3195235) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538930286613) (lf 138551887888456) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191291231262545068174) (lf 134154579509304) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 202317522370640) (lf 140749434191922) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10403094675) (lf 900827139132686376) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232299) (lf 7822239234749645635624) (lf 67624059232299) (lf 67624059232299)) (node (lf 974871) (lf 17181016076) (lf 974871) (lf 974871)) (node (lf 141303956300021) (lf 1153055658985029712) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 30239724216359) (lf 136349106503696) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592313) (lf 900818886352912436) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 107763145932836) (lf 1826975) (lf 1826975)) (lf 9445881521099734106334))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 116559910174766) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 122606552809508) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 12751192120) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044590043146) (lf 3424633) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 134702322573477) (lf 139652204838996) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 140751650029648) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 1098981670956531768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691241495) (lf 954870335063883822) (lf 3691241495) (lf 3691241495)) (node (lf 106115557138605) (lf 1144013272942362676) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510288969) (lf 1098956382189060110) (lf 6510288969) (lf 6510288969)) (lf 8523833459)) (node (node (lf 1035927981531660455) (lf 810727104206766096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 97926681115941660810297348) (lf 1116991671688233012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1044925280483213348) (lf 1925315) (lf 1925315)) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 3408201) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458745999) (lf 12214288438) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 14966734898) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 114361960628286) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930791) (lf 6715398556030482104350) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791167120) (lf 91268592222216) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905641074869) (lf 8560145037491505184828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014032031887) (lf 918844288233209928) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 7600878309163263246382) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 114359142055956) (lf 1827037) (lf 1827037)) (lf 141304224768237)) (node (node (lf 10920940896786378440712) (lf 11544018974) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302181895) (lf 1135007169977778230) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 1153035864822644772) (lf 15906676933) (lf 15906676933)) (lf 3457297))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 1135012667535654970) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 11140530214) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490069641) (lf 3457357) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664227982) (lf 116560447045686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 14161526846) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598572) (lf 17181425726) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7600842271574581174406) (lf 13087408144) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730988573316399126) (lf 810734798238023710) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728707) (lf 104462731952136) (lf 1728707) (lf 1728707)) (node (lf 9298276040563618513108) (lf 1153029269363392572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 999903581552459918) (lf 1144024269602144328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576148511) (lf 900815587818029102) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 17181081620) (lf 1827019) (lf 1827019)) (lf 141304224719037))) (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 128654538801323) (lf 112161460944936) (lf 128654538801323) (lf 128654538801323)) (node (lf 128107132035271) (lf 918844281589432392) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 8560145025396877279270) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 113262583201856) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929465358) (lf 116010422566962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 17181802604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059465) (lf 13691805772) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023605) (lf 9371873817837565493278) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406036) (lf 8560226073697495678984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 1153049060707205182) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552453) (lf 11543904272) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551833775) (lf 927837187193028654) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369933) (lf 9002947938064399990804) (lf 8389369933) (lf 8389369933)) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1409120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 14966439950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 1153049059365027882) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661720085) (lf 136353133035596) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523156041) (lf 1044951124644003900) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 1153024870645727282) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243022085866012676) (lf 112163273670732) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178124558541550600218) (lf 7379562412976084877352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 1153055654421626892) (lf 2023641) (lf 2023641)) (lf 136905641238745)) (node (node (lf 100617059377319) (lf 6420223621556246741008) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922748) (lf 7600959377255090946100) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 801730897383931940) (lf 876647) (lf 876647)) (lf 141304359002361))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 1098994318561935396) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 15972810808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 139654620758136) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 140753864646772) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 1098982770468175928) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14496727176) (lf 1144021519816441908) (lf 14496727176) (lf 14496727176)) (node (lf 138551351550132) (lf 1144024268058640456) (lf 138551351550132) (lf 138551351550132)) (node (lf 1777877) (lf 738671706507608084) (lf 1777877) (lf 1777877)) (lf 17114816755)) (node (node (lf 31338833174565) (lf 864770299735310352) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 1135007169977466934) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 7010609514903689986084) (lf 7852630117) (lf 7852630117)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 116558836432926) (lf 127554691580040) (lf 127554691580040)) (node (lf 57729796874309) (lf 1144050653250650170) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 92484965266054652776169490) (lf 139650191573046) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306960629901) (lf 14161674320) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 10603749406) (lf 1140973581) (lf 1140973581)) (node (lf 104465887019174) (lf 819742000042917918) (lf 104465887019174) (lf 104465887019174)) (node (lf 64327135043605) (lf 129751499767816) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 9002947960054632546364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6510092305) (lf 1117004870861127756) (lf 6510092305) (lf 6510092305)) (node (lf 69823216705567) (lf 95663954542638) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 9002812830075578630164) (lf 2056403) (lf 2056403)) (lf 139104664395965))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 136350717116456) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 927853679867445324) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 103365502009386) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858267791) (lf 1004407182454145074) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712428351662) (lf 846774590507515954) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936828446616682632) (lf 16644595832) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511308769138242388008) (lf 783718698031890472) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 729159) (lf 78074720927756) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 1153035866970128452) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 9664151568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019871287656622) (lf 1135002771931267118) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 138553297895628) (lf 1153055654958497812) (lf 138553297895628) (lf 138553297895628)) (lf 141304358953199))) (node (node (node (lf 2617319431) (lf 3211577) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 14966489108) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 114361155321906) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 13825212494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 1044951124778221630) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1153049059901898802) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 139651064365182) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723839311931) (lf 9371873823335123632168) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023647) (lf 104463134605326) (lf 2023647) (lf 2023647)) (lf 1153058410315284696)) (node (node (lf 127005875314855) (lf 927836090902626320) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 7600977391653600460852) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8707664933691781955620) (lf 1925349) (lf 1925349)) (lf 141304291885304))) (node (node (node (lf 9731907719) (lf 3522881) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 112162266251316) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 14161330214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501029) (lf 107764756545596) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857884217955877012) (lf 7084306415907579953182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858316945) (lf 78074452492296) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576181) (lf 140751447654456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644179) (lf 954870335600754742) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 7379508373079091216430) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 9002749779680795328532) (lf 761931) (lf 761931)) (lf 68727329366077)) (node (node (lf 57728185999399) (lf 7527172381168909221904) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 9002857874867945439268) (lf 7852564517) (lf 7852564517)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 10994736881380318601250) (lf 139648580960286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527527676485877828) (lf 900825485033406528) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 801731996895559718) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 133602810945683) (lf 13825065018) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898132620) (lf 15839420524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 130855843250256) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435957263) (lf 13087653934) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974220161190) (lf 927828389891883038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771141) (lf 1044909887320424456) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 1153049060572987452) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 1144030866671910996) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 9371810776238875213870) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 936830091722686484) (lf 2056347) (lf 2056347)) (lf 9445872513899808129212))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 12081004596) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595131529) (lf 14966390792) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 130853293113386) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 116561655005256) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717199) (lf 116011227922488) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 1062947375842525234) (lf 7449944145) (lf 7449944145))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 33539064487963) (lf 7379508369780556333096) (lf 33539064487963) (lf 33539064487963)) (node (lf 974931) (lf 104463000387596) (lf 974931) (lf 974931)) (node (lf 13872496543863466033208) (lf 1153049061915164752) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026919682362613892) (lf 113259361976336) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1581121) (lf 7822239241346715402292) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 97867541135396) (lf 778271) (lf 778271)) (lf 140204578889919))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 109962840309806) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 950357388916310052) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 134152364916786) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 14227865684) (lf 103915996995733) (lf 103915996995733)) (node (lf 53331750412305) (lf 1062965524495695952) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306159669) (lf 936852081955274808) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136283269) (lf 900827139535339566) (lf 117110136283269) (lf 117110136283269)) (node (lf 11658900736126696767540) (lf 900815594529030190) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510288981) (lf 846754799298215950) (lf 6510288981) (lf 6510288981)) (lf 2056315)) (node (node (lf 127005338427527) (lf 7527055287578597376016) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 927840485727911988) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 846766893926121508) (lf 1990887) (lf 1990887)) (lf 141304291852480))) (node (node (node (lf 13490004103) (lf 3260741) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 136351522422836) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 14966669354) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 130854501072956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 9371702681051725103134) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 6936714436824497684488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028021) (lf 140753863868472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 13087014970) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 819750793585803310) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 97866467393556) (lf 614427) (lf 614427)) (lf 14020088513050138345532)) (node (node (lf 57727112224777) (lf 927820694518611984) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9371873831031705026614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8560226089090658467876) (lf 15638241477) (lf 15638241477)) (lf 3162383)))) (node (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 100066832859176) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485861384) (lf 927847082797678656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044926379994841126) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177462849682) (lf 16912449594) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61028331806735) (lf 16376291444) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 130857453863016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 12885426211) (lf 5435957257) (lf 5435957257)) (node (lf 35737953558569) (lf 9371810767442782191646) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 8560136001704948105224) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8560226103384309628990) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348927599102173218) (lf 1135043458626453624) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115691307167) (lf 9150485876150976970798) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321741) (lf 7010609506107596963860) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 13423181896) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1004406080392364044) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 7674692304856976687146) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787525) (lf 3228003) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524332597) (lf 139651399532616) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092566125297806) (lf 134155384815672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 202317522337872) (lf 7010609522600271380530) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12013707411) (lf 918841537642201128) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 819747497601056808) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 936825693676175372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905775554793) (lf 1153051262549065832) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88858040197222780681601030) (lf 138548129792016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575929) (lf 918833285130829876) (lf 4362575929) (lf 4362575929)) (node (lf 6510321745) (lf 114360215797796) (lf 6510321745) (lf 6510321745)) (lf 9445881521099733975230))) (node (node (node (lf 891803995215036551) (lf 3244349) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 61027123585039) (lf 11677728814) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634004080183119200394) (lf 950362886474530852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 13153894456) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 16643981408) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 1071986468652433516) (lf 6510223437) (lf 6510223437)) (node (lf 66528305913909) (lf 140750105313336) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563844233) (lf 107214061436974) (lf 14563844233) (lf 14563844233)) (node (lf 139101174472885) (lf 139649520484410) (lf 139101174472885) (lf 139101174472885)) (node (lf 8120967257) (lf 8781587005880947834894) (lf 8120967257) (lf 8120967257)) (lf 8523833403)) (node (node (lf 1035923583082487942) (lf 9150404794865009737744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115943859833552900) (lf 1135006070466150452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1062939679261130788) (lf 1990851) (lf 1990851)) (lf 3252619))) (node (node (node (lf 11342520453) (lf 3424585) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 105565330604086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 1728568) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 127556100358206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 783713200473751582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912656949392) (lf 6936723444023752441864) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461525) (lf 9002866895261339729980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 122056462254222) (lf 927851487487967304) (lf 122056462254222) (lf 122056462254222)) (node (lf 35738356146207) (lf 819750796135940142) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810643) (lf 127553281785876) (lf 1810643) (lf 1810643)) (lf 141304224768189)) (node (node (lf 10920940896786378424328) (lf 95668115193886) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13893181639) (lf 1144014369366736950) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 1153049058962374692) (lf 15906676901) (lf 15906676901)) (lf 3522833))))) (node (node (node (node (node (lf 155659) (lf 3359007) (lf 155659) (lf 155659)) (node (lf 92919873962120) (lf 109961766567966) (lf 92919873962120) (lf 92919873962120)) (node (lf 15503777927) (lf 1144019866924613690) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 103365233573926) (lf 1892455) (lf 1892455))) (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 12214599734) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 14966833214) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 114362363281476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600842271574514024582) (lf 878301992559493136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015642841255) (lf 819741997492781086) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 107761266884616) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513076) (lf 8560226102284798001212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 4362330129) (lf 927853686511222860) (lf 4362330129) (lf 4362330129)) (node (lf 69823216705591) (lf 918829986595946542) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 801722101290909716) (lf 2056415) (lf 2056415)) (lf 141304224653501))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 113260972589096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614601) (lf 7822347338732888768584) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258153) (lf 8781587019075087368230) (lf 7047258153) (lf 7047258153))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 116561118134336) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 122607492333618) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983726) (lf 134156391448686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697043081) (lf 13826023502) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119913) (lf 1134993975838244894) (lf 66524279119913) (lf 66524279119913)) (node (lf 9002984002601856041108) (lf 1153035862943596552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 1153052359242137662) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 95667175669776) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833759) (lf 9150512897748741242926) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 9003056024455457079316) (lf 14832804045) (lf 14832804045)) (lf 141304358985975))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 16644407416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 1062972117136277518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129196200) (lf 11945836594) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401546) (lf 3408241) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325524299813) (lf 138552156323916) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412365) (lf 1071979319478042684) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 9002866889763781591090) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 13087637600) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124557991190806554) (lf 864783493874843688) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 6936714440123032567822) (lf 1728711) (lf 1728711)) (lf 141303956185305)) (node (node (lf 96218610196615) (lf 9371702673355143708688) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 7822320306140008218676) (lf 140750441922748) (lf 140750441922748)) (node (lf 942187) (lf 6936777502612443775012) (lf 942187) (lf 942187)) (lf 141304359002305))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594819598) (lf 12080070708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 1099000915631702052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 16375513144) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 846776247694688404) (lf 139654889193596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5436416017) (lf 140753864745076) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 1044949469739221048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1769608) (lf 878307492667850806) (lf 1769608) (lf 1769608)) (node (lf 138551351550124) (lf 113261241172046) (lf 138551351550124) (lf 138551351550124)) (node (lf 16711885001) (lf 6936714443421567451156) (lf 16711885001) (lf 16711885001)) (lf 17114816747)) (node (node (lf 22542605918217) (lf 9150449830861283524624) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 1144014369366425654) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 7674692301558441803812) (lf 7315693637) (lf 7315693637)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 10603986974) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535120437257) (lf 7527172407557188288576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 130853024677926) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319406406334308386) (lf 12885426234) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132676) (lf 14966980688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 17181474884) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 13087522846) (lf 44531361898509) (lf 44531361898509)) (node (lf 135252682399922) (lf 9150404802561591132190) (lf 135252682399922) (lf 135252682399922)) (node (lf 102762974726248130400632900) (lf 134149546344456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040562678857908) (lf 1153035866433257532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 158333969612816) (lf 1144026468625399884) (lf 158333969612816) (lf 158333969612816)) (node (lf 34638307647519) (lf 1116988373153038382) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 1153019371074240532) (lf 1728667) (lf 1728667)) (lf 9445872513900345131228))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 138549740404776) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1135023662652194900) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 104465013653546) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1207006482650996746) (lf 3440993) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 33538661834773) (lf 139650862661696) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967695) (lf 1071979318806954034) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 855781789896474674) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114358941237388) (lf 16913031292) (lf 114358941237388) (lf 114358941237388)) (node (lf 34638710399027) (lf 7600842277067709333544) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 6936615359831718608908) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 1153049061109858372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656606) (lf 1144009971320225838) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 91270471270436) (lf 794719) (lf 794719)) (lf 141304358953151))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302214667) (lf 950357387842568212) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 127555295051826) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603766799) (lf 3506545) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 136353267253326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465225) (lf 1099000917376532542) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 1153052358436831282) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925125) (lf 878300895061114926) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 1134999473396383784) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023623) (lf 114358739402766) (lf 2023623) (lf 2023623)) (lf 1121531563521933528)) (node (node (lf 127004935774343) (lf 94567664451600) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8781451909986754379812) (lf 1990885) (lf 1990885)) (lf 1157564759124410560))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015105904783) (lf 113261777895476) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 14966636582) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 114361826410556) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 7600815249972386922526) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912858284177) (lf 6936615357632695353352) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706483601589) (lf 1099005860212703288) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579283) (lf 107214598307894) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 7527082325669036064814) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 1153011674492731412) (lf 1007709) (lf 1007709)) (lf 14020088513050675347548)) (node (node (lf 57727112241161) (lf 900799096754339856) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 900819987475267638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 8560145024297365651492) (lf 6778560549) (lf 6778560549)) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 11544100904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135164195684672269221896) (lf 9150485886046581620800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 6936777503711955402790) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 14227767354) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854107422429315212) (lf 15839518828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485263) (lf 134154378182736) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 13087703092) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 86867861520414) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307415701) (lf 7010609499510527197192) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 8781713131959281877052) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 136352529055840) (lf 417827) (lf 417827)) (node (lf 106115691372719) (lf 7600959373956556062766) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956932425629850) (lf 1044916484390191124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 12215222326) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 1004396184787566604) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 134151828045866) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 13422559304) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532684431) (lf 122608297689144) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726417) (lf 1071954575231483954) (lf 7315726417) (lf 7315726417))) (node (node (lf 3422724115) (lf 900827138461597726) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 810740298346299432) (lf 67624059232307) (lf 67624059232307)) (node (lf 974919) (lf 114358605185036) (lf 974919) (lf 974919)) (node (lf 13872496543862660726840) (lf 1153051260938453072) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026919682631049348) (lf 116557896908816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35738356260921) (lf 819754094670823476) (lf 35738356260921) (lf 35738356260921)) (node (lf 1827023) (lf 11006312484) (lf 1827023) (lf 1827023)) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 1004400584444756004) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 17181327410) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 3375481) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460787) (lf 136353669906516) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465169) (lf 1062972121565462608) (lf 5436465169) (lf 5436465169)) (node (lf 68727329415253) (lf 1044938474622779448) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 918841538044854318) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1423205656064114740) (lf 95669055127598) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 5973385289) (lf 936826793187803150) (lf 5973385289) (lf 5973385289)) (lf 8523849851)) (node (node (lf 127005875298439) (lf 7822203192758487072784) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 954862083492184116) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 855774093315080228) (lf 1892547) (lf 1892547)) (lf 141304157634752))) (node (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 138550545711156) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1071979318270083114) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 17181409340) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796951) (lf 94568603664414) (lf 31339772796951) (lf 31339772796951)) (node (lf 941365585509941392) (lf 7010501413119470108680) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641205973) (lf 7231979464182001549372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 4228112399) (lf 105559559241763) (lf 4228112399) (lf 4228112399)) (node (lf 35738356211759) (lf 7084369475098456277038) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007643) (lf 9932570644) (lf 1007643) (lf 1007643)) (lf 14020088509751603462204)) (node (node (lf 57728185999369) (lf 1134986279256850448) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 9298113876334496874550) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8707800041680603316260) (lf 15638241445) (lf 15638241445)) (lf 3211535)))) (node (node (node (node (lf 873778601320824964) (lf 3227943) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 129204361732267) (lf 11274764328) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 954868680561950784) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 140748628885542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 133052988022930) (lf 17046683706) (lf 133052988022930) (lf 133052988022930)) (node (lf 61028197556239) (lf 16376389748) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 134155988795496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10035389073414974177288) (lf 12885450816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 7600959365160463040542) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 1153024867827154952) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 8781587032269226901566) (lf 16712130743) (lf 16712130743))) (node (node (lf 10773348921001831055364) (lf 1144052856904466556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200686117039) (lf 9371846805035894243374) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389402717) (lf 7674692292762348781588) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 13691617356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769540) (lf 1062972117002059788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 1153024870108856362) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 113263388508236) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 17181696056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 202317388120144) (lf 7674692309255023198258) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12013756563) (lf 1144021519011135528) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 92365419659304) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777875) (lf 7674692288364302270476) (lf 1777875) (lf 1777875)) (node (lf 141303956300009) (lf 1153052362060709992) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811120685952419553314) (lf 139647641436176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 954862082686664756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 127554355527716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 136351119769646) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 950363985986175012) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 13959299128) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 3473785) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 16912449632) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 140753327775852) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 936853181466918968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1212552) (lf 1144021519413788718) (lf 1212552) (lf 1212552)) (node (lf 139101174472877) (lf 927851485944463432) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120901705) (lf 9003056021156922195982) (lf 8120901705) (lf 8120901705)) (lf 17114833147)) (node (node (lf 1035927981128999046) (lf 9371765723749927010320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 1144013269855109172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1089999768121016514) (lf 1071946878650089508) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3285391))) (node (node (node (lf 13490004101) (lf 3457353) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260774) (lf 109963377180726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 1826872) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 129755123646526) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 7084333437505344225310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 8560036922513145774088) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 1153025970828460092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122058542669978) (lf 954873085252239432) (lf 122058542669978) (lf 122058542669978)) (node (lf 69823350956079) (lf 9150404811357684154414) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810635) (lf 129752305074196) (lf 1810635) (lf 1810635)) (lf 139105067245805)) (node (node (lf 92919941079177) (lf 98966650126366) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 954868679756480570) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1153055656032239652) (lf 16443547845) (lf 16443547845)) (lf 3424531))))))
set_option maxRecDepth 524288 in
private def p42360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406443350b186a23962381d0910e691bbe0aa82eb0dde1c0c2ef415582aa053400f50af8b521e5a856c4510b2d42ae2c98496a153052c00f50a78cce1e5a852c8ed11b1428e3ac86db21430d3c3b9509fa0ba1cc2839c72720e542762b28162a0e716e43e39072a13713fc36c8512a133114427e50978aca410284ac5830af605fa849c0851ed542467b388d8a11f01e4036801ea11b0c9436e8734a117059c0b1803520b14226389900ea10f05ac84150858ad2058a841c30121030d0c422885391da214a83fc4ff07ae143a83ec757203d210e47c8842a0f71a6483b4fc99f92210a83cd02311ad226e47c889b0a7941de39087250bbd14962b2852490db21bc436507591fe2236466888ca0e71d7c3de50718e0216a43c9506f8db61cd27a5c71506363d2a836c35d079541ae0a98524a0d3157c833c6290e6d40ae2d98395205541962ad84e30b7d418e0758f60a0c3184c321505f8ec21e4a82ec5370835416e38f874ca0b316ec1cc905700a2060a82bc5bb073240a47fd816f003d124e27f85550b7e144426183d5092541562d48524a0a716543c950518602211e46e8846a09f1c7438c85dea09b23b44758774a00b401447b48d191aa2342825c5b907421ef42ca817ea0931d9c3b285dea08f141c3b286d0a08b095473a504381d612ea820c5030b4e149281fc5030a4940f61ef8520a077112c24b50398a061482459c8b5116540de09e8298a06b18342f88642a0671a6434f85dea0631ba437c85dea05f1d641a68772878b1f241d083c4a05b0a2475e502b8d221e82814c5bb073205fa813c17101ba05f2425c86f1095403645988b510d5224e8068892844f196411350259156408e47c88f6a04316cc38b837b0f3d407e2d9871707261e7a80ec71706f6403a80dc3fd088d406647688ea912b22543b988dd11dd405e20e887b912623b443d501585120d0a809c56b02c5404646e8894a01f16cc3ab90010f3e23ac806c8ed11f5402e30687ba9ecb3d9447550098dca1bc42ef480d916a2032803c8b3116a2382802c8f910c9400e393830ea0031d5c3b94fff8e361bec7fec5630e993fee0b8817e833f00c40cf4ff98b4e0f7c291461b8c3a186c2a84ff78cbe1a9a7fac7270f793f2e30e8fca9fe7176409f829e9fe3174c7f7c05303b93fb62ff851f0e1d3fae2f886409fd317cc3204fe78bea3de432242298cb2026411b82289fb3184c7ec40cb8c321a9a063c0c7001a032a7f2c56b02c93f6602b81e0905315ac38d874e903717fc38342478ca6091a2e1c65104aa024c10b45c1809e09340c885c3038217042e2819d1fb23f822e1c1911036207447288e7102220a40ce85c31fc1217e461885e9fc7183435342dd827a0b747c84fe18126093410b4fdf900a230c40a4fdd8ace18f43a74fdb879a11941ee4fd99f3a20427ebcfb3102111e623c848d0b2d3f5630785de9fa7100400f43db879a14341ed4f498ca23d222f6c1910bda0b1c0ce4fd18ac215427e7c5f30c853f36021851f02ad3f2e02d81de9ee3010c7b847538d920a6a3a5c74b0a8a1d4a7a9c61900ae3d4a3f7c8e70fdd3f2647c88d69f1f20ac3ee8f8e8fb3176435340098fb200227e0c60d1f813f1e2fe8684906f19842cb43f5879e122c1fa4803900623543f84827890e11d42cb47db91ca20da3ccc59109291e463c885810f310d4e41387db10b60d4a7e2c3cf07e93f0e02d85509f831ec43534fbf8c1a190a7dec60d0c81234e43a88c311a53eee02b81dc9f73027c3564fb783b2076c0098fb58ba608aa460c5c9103a239c45d47e18fc223027d9c8e51035207e022860303691f763ee881e9f6301047d7c601036d3eb61e88059096e185c2044fab8caa195c2cb4fa98ca61a9a7d3c6c90e0d3e963c287410e0d20ee40e88e710511f7e3ef883a9f470f3c022860307e13e863d887d49f3f0f3c022860307e53e7647288269f3715940b34499893215fc2494f9988aa125245fc673016222fc3f9c8a90fe53e5e01383cf0122065419981370432209c3ed87ed100202c40a3845f0a160fd27cac7f110e723544394f93808a180c0d94f918d920a7a45ec7dd117a1722345c2990536003c2e781b68d131a242e6868a9f1f0654027824d0381201e47c88069f1b17d431f41058bf61e3a081c103002604127c5c6c905b61c2a7c4c04d0c120702595cb2b0c5a2d8a7c3c20d040e17dc31f4f85814a165a7c1c6c90be61c127c0c09f1eff19641154f7d8c32194c357487f91b623744344649919a21fa323c6490b96191a7afc5b71ebd3dee1368f769ef310c421085509eef197c3544c8b991632242a84f759cc21adc7314f738cba1a920c2cf55030a11260b8801e888711242a184429ee30f3c28f85ff07e93dbe3d787d48cbb197432d85969edb15a40b24f6b8ad2059a7b4c8ad1ecf23b44494f6591da22b2447c45909811e9e2dc85510f4e165a3dac5b90aa21ed42cb47e38fc6223a7b1c15302c93d862db83fd08a213ac25d4f5f87fa12fa7aec6cf053d3d6e67d8d0103da342a356c65f04551aae35685d30d553d662b581669eaf1ca42ef4f5582de06127a9c27903c13d462f9863e8ceb19d433d85de9e9f19dc33e85de9e9b0c5c1b78f4b85120c02168c28906960b42788c6b50d663c4204dc0970136165a7a4c19504a60cc410a4f47827a0a727a2c03b0189) (q (ReplayFast.packedGroup 6 0x405e1eb85a1202e1442381c7030a25469e01f83f0a34b44743b75185a30a23fa8d1c4a120ea1e728d0c8af21fe10728cfd0ff0835467639383a7061d466e2c88496a3331c9c1d387c2a31f1c4c8c7480b911a202a8cbd1030b2d435636990d4a32b1a443d051938a761cd28c8c63d0e95463e347879ca31b00e40198498a3170e8c8a1518988a6123a149c72305261b428c3c5730f39461644684a4a3071c4c3ce51818baa1c128bfc6670d7545f63ae917b8e261e7a25ac65d096a11726aec0d31ab945e622a8490a2ef0fe425151758db218a484f51738bf21a128b8cf690a1d22164428896a2df210c7a5514f8b361b748a7516d894e41d43d0516b875243028b4c5111ece22b42df487b8b420f5c43d8510a2cf128435c87e38fc6233a8b2c71322c71d5c3cf51618b2613028afc6710d75457629e88fd0f49456e310874ea2b30a440a051578bfe0fc28aac4510971454e1fc84a68e1f1a4c25347098e1e173c38451518b361b648a7c5bf1ed2144a8a6c61903c1452e06684a2866f0cdc43b51498e4e1ef28a3c5f507e1451630687c2a2870714189514183960c4a891d1230e6144fe33886b8a27b18a420e41b7808a180c0db51238a6e1052890c6290e7143463af87baa07711342504fe18e9e0f5431084149fb740e47cbc04307e13e2622884ba9ec71a441c887a291f30714186447188e2165a476c68f0941239e3ab902a91cb1c7c3a748dd8da61dba46dc0350072148a46ac0550aa123361f49038918716c481d44938b5e124a45dc2af1f2d22e62b29120830b16ec0c248b58e2e4342168c31705a122a61649122833f17bc0cf48a783263f82452c5e71fb521be0f78f88851f15947b141bd832606f20cbc197051d0a360cb828c8383064c0e041bf832606fa10bc195042d084e0ca82128433065410c4215832a085210dc19504350f661e683d887bb0f341ee419d832206720d0c1910341128e2d884a28a2713fc289450f89fe143a2dfc5af0b7d1e7e2d9879e82f316d40bc47a18b661e823cec5b30f391e962d987a4894f16c425344a18b621282252c5b10949066e0c8819a90b321bc42c482590de2092420c86f1081228645a88a08fff22d43ff4881916a22023f4c8d50fd1228e47388a290e3239c438481391ce204a442c8cd11091fee46687fa90472334411453d91ba14f209cc8dd0271208646e8820913f237446d489d91da2272441c8ed110520f6476883c90ef23e444f485191f22142418c8f91061218e43188768ff322a43fc47eb91521faa427c8c3109d201646188048b9323942e4400991ca00223fac8e50fe9172645c85c8914722ec2e44579914a15e2450c8a70af1227e4508578913b228c2bc453d913a14f23ffc89f0a7904e63ff81388387064c0e150658b5e41927d2c5f31f4940f62b085a720791e8e2d987a28a4316a4290500b8b72402a877c56b21dd43f62b490fc9ff716ec7fd45c3832a170a7c5c6011f153dee30c8f7a911f16dc44743ed879e0fb21f9c3cf07e51b4628386d0828314240a045298a0614a2291c5030a45149e281852688bb0f4c22e43ef879e0fba89dc0971e890fc61e783f0897716dc25d440987a2102225ec5b7097912e62db84b8897f16dc25f44c18b6e13023e1c5b90f851eee2dc87ba8f7f16e43df41838b76060a0bec5bb02f905fe2dd817e8f7b16e43de47c18b721f02860c75f218141ce1cd9072a08f1c848234f558b763d5289cc3a3030144de1ff8550882f0f5c20b4f3789ba19c479b513587fa13bc2234467889a119a899c451092944c6813801e830316ec0c0512fa0f21cd2896c3a7212944ae2f987052253175432051138b3e1d5c38991128a43140c37e8520a0171c9480551278b6e0ff42a8512580be1d3c310841ca2470b0c1658dd4a243058c0b3814b211d409e2dd9026a23f10a42a850df8a1a327243ed0df10f9447644c88f2a23717dc32151198376388a43dc87b0829445e06e80e3003d445622184410be6184432051138aba42943b9511182a64272887c4cd21c9443643f83bea217138c35e51098376381a883c86d077d441680283bea2071d8c3b085dea203160c2ca8796a1ff237443e50fd810a058287dc73711ae23de47c85b311ee1e7a41cc8d5107143e638f90f78dea1d3287ac2891c9143ce3ae85b3070e1c5c3cf50f180be3d62877c71f0ea143b637a874aa0771ae425086672075410e2dd83fd09de410a875c3210e2a1cda835c56520d53fd62dd83a71fe943a605e801e8a2313fc28850e78c563a82872c3f90835438e35f90e191b6437e46e88c8a0ab158c82a50dd8ea218442a850db8f8a436638d874ca1af0f5c20a506b8e0241aa292c5030b52149286ac4ff0286144a862d0c511bd226645a88988ffb21bc3fe488791f2221a869c60d0d49433e2d98713219d43461c890b8a19f1a4435e87a320462312866c84310c941562819054a19714c42978302a07b140c81e4ff98a063fe2864c62f0abe01841fc84d10835431e476883d0599431635e88cb919a232a861c5ab0f1d14861f18520a18316e43e2871b0f7941563799054a17f06ec704506b8a0616a483550bb8b7605f40b3816301ba42ea7adce0d03ee3d6a85ec5ab0f2942ee0a4908e906b21bc41a50b983760c0a85bc26711fe20ce4668832a16b140c83550a58e6a23ae85288eaa167) (ReplayFast.packedGroup 6 0x3a9a17fc2ff03e607c46904af787160e5457b42ff9bde07dc67b42fd85fe14ec17e535383ea3402056c02b07b23e5405652218ca6186425792209b0f4d4c6c382c51b894d4e15782ad1ac94d463e590f6a69f1a543d0534d87f21334251534b8d264d2626984a49313262400f53478d920a72975c03302424baa611c4dd18454d1626484cf1849308e26984e318454d0e3298682a683158c2d486f32071465e2d59196a67f10d42fa803907e54c962b5815320824c94293446d8aae11b299ec55b099a16fa99dc13b013a007a99cc55b266f167c2df51958eba465296fc05725bd2e265bd90f317114cd61cc8182a667157c31491eaa663134c347932f0f3a14bc29b85bf23661282997c8ff1202223445984a1265b14b42df532b8aca01e40a88160a653156c27188f6844b0894115809904914c9e31c874ea64b1c7c991c74f02ca376e01c85f5086a0fc25a4c62b0c522d226d9c22f007a032267fc629124533e667f8ddb1b6607ac67c4cffa64607940f88cfea64734540f38e1ca643232c458531f8b5216ac7e2531d881618fa98dc5fb0bfe1e42982c62b14452cd63148b3499f74c140fa81e919f54c169828cf0a633003c0624b2b942e18ac595531785de4c5609e82a0a627157426e9258a623265c3148980a61f17f40d9530d9322138c26e897a932326042678990a61706244fd41058b521bf40829038a4af495c39b5309935a0624501530780fa01cc00f530583de36ba981ca8915360a2453a53018032055a97fc7c707914bf681c8156a5f74bec97e8dd10586358a97ec2c1057e363297dceb91b0e0b2c6e252f9a53a03ac35452f78076055a97ac7bf0f821c9482452f38b3a16fa978c3a1222d4bbe2ce84dd0b7d4bb607b80f1003d4bae04a80c4a5d31b4c81e52e781320312972c041008a148a971c5d70bb61aa2970c5cd0d514b7e0f087250c321f0a96ec57309414b6e7a78794a5b3440c8fe52d7830206142c9840509754b5622c801e9ff315847fc52d38ac2111a968c5d30c7d4b3e01d803f0a45445e95b911703054b3683b87c0a597037c072801ea59301ec037801ea58f1d643b952c5812a040283dc7bd20f61efa961c5cf05354b060438130a57f1d7447b52bd8b22123a95dc4f108854ae620280e7097549462ec870a909743cc4259250a56f05bc0bf52b585620c02959c86307b14ac60b78140a55f05ac1a78759210121261c2815b1e9605ac424880d02f14ab62d592ab8d021e52954c16f0b2d4a9e25784f8a54b00cc06252a3898e4a8622684a491db136c22683f911d94206144838521023d2a94fc7150e262a3294ec39d253703a40c15207a40e1cda94cc2491f0208fa94bc39d03054a563ac86710ee93d2e0ad8f4aa52711742cb529185120e141a78ebc9017202c0bc446d8b420f5c2364f4b870a3d2a947c59f2499228645088f2a51b1c54929528b8ece1f0a926c6db24994a261a7911297af1b6c36c8bd6a50f17543855285a4fe4a069409283872a0e2c583528195f60e345ba527fa4f60e1c1c98afca4fb18a4867527b871e0e0c1c88b18a4f303b4098515d87f2457293bd0790e6d49d63d190250b7d49ce21b84250aa149c6308860f0aa149ae93584baa4df166c289526d89b6405a935c27b097149a68488512a47317cc91c52678e2e23de47b85bea4cb03ac0be52638b7616e41d949df8e261c544ef52618b361c0a92fc3d70a21447688e9000a4bb1b6c897c757225e1e7a92dc8b30b7d496639a9257a00e16fa92ac6c91e8d089e11b82269097212c48152538ab21b642d18702908321044715251870e3d2a927d07921e5493685290a2a0a3414447e524b81123daa924cf9d042d23de47b88aaa48f46cc25352458db21cd2921c61303c1490680c8772a47f1a443d1523d8d221af291dc09f003d48e62f8879096cb138c5b24fc78cb23f1a405c80b094d48de3ae838b0f3d48d60dc820ca4670f4c2cb52318c021c12917c6df214148b62288496a4571c7c3e490d907361d443de87c10df248a63069048a32b0e2c8ca52278e261cd231dc6350c76177a912c1c7040d488e32985dea1b31f2486c50a18eb24282910c2790d51487e3ab87130ede1cc4358879ca43b18f43a841a18342218e4318818a4371a7434b85dea43340fc81c878f02a2485e2fd83f0a42b007c909c17101e205f2908c4090aa1221634986ba88db143c442846ca41f4244398520d8eb221da905d0ff241347dc20d52078ffe2382902c15b20fa1c5c29e88fca407175438352018686216447a51ff88aa125a8fec6c70e0d47ee04a80c2a3f30c6c39a51f780be059a8fac3fd097147ce81388b8a3e319d4881878ea3df01cc0b051ed8c560c9c39c51eb913e43fc89151e984e63dda8f3c08902bd47960398fe4a3c7113443b51e18a8a05928efc593092947761fc903aa2d3166c2aa84d907ae45a28edc0e7003d47661f985fb0929475e0c091d581de03d400f51d38c5e43aa8e8d19b0f2d427e030862f213d473e38d8750a39b03347c451cb8106057a8e4c7c50ebe471e38d87baa38b45d48e1c1432383017c0af51bf8106059a8dec54302c146ee38b9162a37318e42ef5175a1fe227c8ba51b788a213028dac6031f893e0e1738f8305dd46ce44688b0a3631c6414d51af8d3e1a6480451ad87aa1b4c81c51ab874e05fa8d4c5910f2d))) (q (ReplayFast.packedGroup 6 0x6f4577802d06a6268c2db85b90a821aac9b28c3f122205240b3809f211d2cbe2db85b9165e2d345994c3fa6ca0b6450f8f4914321a4c63b8cc7066632ba1a9c5b70b7604241a9810318890d4e1a98c3e805b06f4002802d0152092411f8f8119152d362db85b9165e1a4c5a64c8b95de06f457ac5b70b722bd43558c9a95eb311457a85b7165d2bd62db85b90b762bd45a680d516652cbe348868f165d2bbe0de8005005a02a415181a3047e2bbc622808f18a64d5c40b87f3005204340554aef8b8a027c585820686a716dc2dd80d3019e2bba0dec02d000a06f4054823f0346322a109c33306a6084a645cc751906287c1999362837b00b41518c8b037a068c7d941bd991600b415181bd1f67314c643935704de09a41388811188a31bc64d8fb3065506f600281bd078609a41cb936505b249ea942c911211e268a93dcc7f18de31ec17a8a1c9faf0db41e14f498b6e289a645c36d000a0f0c0de4c3d8e821c1212ec40b09e506f60028c3d189a0974002802d01520a8c11f8c8718a606f47eb9356989b320c1db8c7e846b326c11a8c86866f07140e393150bba007a19ac335066d30f62a08a21187a2aa40c491bf135d30f62dd8a04986f2d442dd8bf5941e06344d04b51830e062c4dc4b1587020dec1ba8b0695d316e42dd83ae8c1707742e0c0170bbd09760d18a210b76068c4fc81a304b3062c51541bf87260e1c589404b8b7216ec5c18aff071a2e52002c00518a6150416f8162800b0014016835b05464d5c40b87f310223e747d9802918ea17040df80910155001600282a3005a4d5c40887f51f6606641ad825904ba326c0de8c8709ea31bc0258c450b8b09ac9aa404b811e012c085817701ad13d6026936c837b16e42dd83b1075e09a417881bd18dd09762dc85bb04ba321c13883b084bb096402f85b904ba09cc1368c4518de023c025810b01ae06f41c9837908c70e14603425d95d24c949ad820a84b316dc2dc85bb04960ec4643927b046a326c32f86af26b6181c58a8c6e846b092c12e8259188a4d546374005805a00a41519357102e1fcc11a85c510223ecc2db854b0a9a150461a8c75000a02c422f846308ca323c645842f09ea04240554005811a00140478c451616092c139826b0c16326a2e2c667033202a41088242867b0e241c58b1c85f718640ee42f3867a0bcc0cb4235805a08d4048821105464d5c40b87f310223e747d9802906b6170405581bf81223e747d985b70b7604240868c450206092c10b85c50ca2326c13c8c6f18fe0bec0df4235992e08d463a45c198ea1704643402d805a2d2e1b0835b169517062dc85bb0b820ec25a5c5b90fa6328a59cc5b90b762c961bf837d06e22c6258ac04d03852bae2db85bb012a2baa585c5b70b7601440834aed817e13ea575c1211879271e0288100927f0424062432b809e096c9b641c18b7216ec1d8402d83824d7c61b82a30b6e16ec61d8c83190e0cac1208c75005a20447d98f9d0b824dac64d85c3188a02540838057009231bc127936c8b8324fc64d827704f631bc2e08c44927f092c32885c3042e311400282750c174db4637432b8382321c61d935f054608dc64b85e9033a20447d9832b049609bc1348271188a31bc64d804f26d90cae6418215190e0a8c64b85e9033a2054427926305e20cac63f4215877a31fa0e0c21526be0a8c61d8c83046e325c2f4819d102220547d9884f038224fc63781bd05f631fa0dec24b037e06f4305804f193609cc622493f99060a8c11b8c970bd206744088fb3102a213c0e080990b6e16e42dd826d04d6326c6228b39127e07144e38aeb15da2c941c38b0a95db16dc2dc838d070a2fd2575c17706da16e42dd868f16220dbc1e18b1c938f16dc2dc85bb02ee2c643478b14927f16ec5a5893f02ee2baa49fcc8306da16dc2dc832f18f60a4463f83b715da0e345a6893f01a2007c05d89c695db16ec1e18aec9697077c30986b119252ce664b8c830b6e161c2dc857b002a07440e38b39065e31ec15086c9193e1e5c3b68b510d1e2d2a59cc5b90b762bac59c8b42838302642dc822b0d5a174c2ec8c9b038231bc9aa8c4504ba2ba4626801503960a849428c7b065e2e42626c2a303c20bc463f83b7065507062db85bb0c1609640e08049009e041c6224215a6be30dc15185b70b7230ec641824118ea0cc401688111f663e747a48c9b0d56092c10a82130b8a001404981c1188a09e4637402d8322152c2a68541033e066c2f68c8b005a327c2458f7118992ba62dc85bb165a2ccc1c68ae8a6df18342db85b90ca61a929b6c60b03814dae2db85b90d554a162dc85bb25094d9e33c85dea6bf30dc629535b8b6e16e432f86190d5d4c962db85b90cbe18343574b3987262ce2620c6fb264930fe2db85bb15d203445974c3d80a203fa61bd35f0346161c2bd8541187a0d240b182e526ce30dc6208231187e1e5c9ad536998ea08bc61d4c3d8a8230f29afc54126be30f60b182df187a4d9e0d185bb0a8228ac4fc89110312268c0b38149016a423a9b2c54102c54d8e2a09362a6bf15049af833326c731ec9b0c2d902c54d7e0d18a1ea6bb06244fc535b8eda28ba9acc6191f754d5e014819aa6ab16dc2dd809f1d4f015c0834cf799ee31fa71bc62b064239826f7c56b0ea1348615d82bf1bd933de64981f318a5094e7418e3704a6) (q (ReplayFast.packedGroup 6 0x744898c971f36055a8a8ccff125943e62cd88f69f67005c2eb8ec11f6645440ef85d10c823df44888011139e06d483687c721f2265c4c0896f133625d4988855f249e43aa87cc0170bae3b047d9915103be174432090f912594546008801d072e057c0b383c30aca0d740ab50f99efa248c271855d122200442e8891306be273c0da906d20d61f1c1e1892912620db42cd871311ee3f7e3ae891a9f67175c2e886411efa175c00b81dd0ba21904488892d19fe398468581eb1c193df61e783d10ad21112760c7cb1d820f2a7a4c92b03122412760c56b079e4d04008801d06ba055c0b14eb786be0f2a6efc2250481373e2dc850507a2261e393855092fb261c26384d912f9261e4c384cd12f533ee1e783d1010a15a42204cf98ad643e2663c5630a45327e2b5850507a21c7c2a84c9b8736400a64bc1a3041d321e2b3921c932b1bd42b590da931f263c4ca8ddf055a3b624cac2a7054a37aa4c7cdcf1d6e0ae47604985931e26141eb89949907068c1744c7f81c2116425d4c7ba6861a0c32a87ba98eb15542df4c458b4646942894b6789c2457a5b0cdbf1cc20ae473849cf99f633e21a0c51f07e50cfe1a08577067d1dde31991b88cb7183432d85de8ee31dc42b78776939b15748a8486f800a311450b886f134a29142dd930a939316dc4e489cd16ce13445b049cd89aa13945af49c98b6e273c4e684cd139131be2df90250f4131161ac8c53180e2bbc67b87d106790fd601f85fb07e9301e0028c0714752be61c48af890df15048df42278132089a0c9c19310dd30ee0e3805c986b00f49874c07800a16ec4fd8b4b83162912468c61303b5205e2dc87d28fe717dc10287eb806e06ca19ec20306791b860a28fdf26ad1b063f588168d0f174c34345e583122aa22e0c13101890d5610f821d180e17040ef4213950a2a5c1c38ada809718640ef40058a9a15041098c87000a1d3c1729012800b31bc00281e300960d5466383970c26077c029801704ea09dc1348b4b1906321c0d78213186a31d464d8c450126170c415882f11a21fcc2f2823d1876042c01080aa8bcb1cb415185870b0a325c33290310bbe327c360876d0bca1b82637c355198e3d241098741193e31bc63f8b4b00960e5c6418c870a9a15049a88f7d05ea31ec16c90129efb16dc2dc8a8b15062a343b6868f192e4dbc64d4f4996960f2c1aa4cc796960f0c1aa4c8786aa2d2c025800503c6321a109c3551696012c00281e30426321e67b83590c26314c02987d103bd314e63f8c5303e230d2626c43b011530fe3098fea842730fc11e82311696320c0258355076a092c1518c75187602449b282d9042631ea61fc541187e0b940b14c3f8b0e15ec5a5879706aa16e4585c7cd07951f461cb83c286ab2d2c02580050fa2321c5858355187e0b949b24c3f86aa16ec2dc83af03c633dc1ac85f303a61902585c5bb0b721f4464383af169600145858cf706b20c1c174874119452c2e5a582150a9a150461f8b0b26c20c3a61fc0050a8230fc0b14b0b835e012c2c3854d0a82074c0e8826904ea09dc585874d052624842c385850b72177c3328f4f0fa52c2e0d685890b0e16141729159124240c400f8665047a029a1aacb0b06a930fe2a6835905b20c42603c5d703aa007a5a6c61303bd085610a8c829673014c02882808fa32d2c62687d09617161c2dc857b10c31f543c947d18b7628143e885b9155d217e55787d1871a2a3a231c463163917161c68be086b331fc62981e518dd0d562dc87d119450cf6309825780a6077a128c64f042d012e2dc85bb00960d6c1d8825104ae321a128c5bb0b72012c1ad83b114a6094464342578b76094412b839507162c4a12bc5b90b762c741c48c06811b43fc872404b811a07040468c870b7216ec1288b39067a012a11ac61903b50236641808d076a08d400281e30546095c6228aef18fe4dac64d8359192607dc61a805303b20d5463a82310d62325a1acd36b19360014577808d188a095c1da823503c60a8c30981db03ba014c61a835526d2023c010810b06b202ac3f9886086ab170c416885f06aa0cc41998c87060e31ea12bc08d000a311463f8c6f03da324c12b825b049a326c9928c7484af30fc9b58c9a811b0ed411a8005054603346418c7f0b8a31bc0f58c351616023404f8c7526d60d6464d885b0ca2093c9244235800a16dc2dc823519061aac6228257193617146378c7f03d630d4585809f18ea093c5a64caf80ae07622e2c1e30b6e16e462285c500ae3eec63a81d90c32326c1e1830718f60ccc54a8a510d2a2a7a12bc2570382001465785c5013e31bc5858c3503d631fa657cc8718ea0cc459cccaf04a32ce41284caf8b7216ec0258b1319170e546034af598de30d40f38c5284af08d462242518b7216ec1288b9107022bf2128c5b90b760dcc1ba8b02846b2bd411a825104ae31341e1804a84af2bd43b585b919a20f0c3e94251990e094463a423595ea322c11a935b18de095c6434c8b95ea29741e18a530b76062c4fe4c77806a022a305c6130c1530fe2db85b9169b29643478a6295eb001457785b70a9a16e4641936505b20b9463d8c9f0eda325c9318af506223df464d4af5990608c463a825506662942577cc5318fe07940f881e319ee31bc0de8c3486a7014c0ec41bd80a600b630981dc800b06f45778af5000a) (ReplayFast.packedGroup 6 0x523e2fd824090f71684314925f10f63d9c29b88d920d151a68819468a35b1fbc3f34739913e43fc39c91ad0829523639383a50f85522e0e28206a913502c12454878e4e1eeaa42c715063e1cd2a41c5f10c7d4e562269394a90307149de547f8db21dcaa37d46f003d51f639287c2a8f71bfc3769032a8f31f5c3de54778dfa40faa3ac6fd0cfa1e5aa39c62909b61af2a38c4c901aa4f0aa37c1cb00de51b6073946b880a0172a34c7950f261bac7a75467826612bc094546587122e4aa31c1c50455518601e93fea407172c901545f9db60b146f04d879b0e375475682b31b21517690090a0a8b7078420186190981516630d81dea8af175c2ee872b2775493e2ee85db07a6493aa2ac5d10bae18faa29d2710c7d3f661038fd9041d3f7e2eb83d10bb60f4c7ef5451819e21225dbc321176d513e04a805101f95136189830d0e460a7aa25d0230f4546d602291b48af314f42bc43eda6360fb2a24c7130eba0e3487d54478b9a174c3205445808206d2a21c43b0c8d51062779278a87f09bc7c0543d83460bba98bd31705d150ee04a80fca87304f414f52778e2645ec3159276a86f186c0ed5435814a08aa7e8c4011fa1357e79181771abd338e5978ce2a86701bc912543180de072c103542fa04645eaa16c1a3047d4fe63e393f8a85718a479a54299cb20abc7234f51841e081c3098f50a84f05ac3ac8346a84b4ddc478542383460922a10c3cb07860e6c3e64b358c562cd28a3c42d228d426e2ac909aa83f17f40da53d18b2e19749e8541d8cb21a0a79ec76d1e79506e2a2830ea7e715149f98310a83321441a153578eae4d5aa0bc39b22912d0e3ac87571685505601f8fc4a8270c242a854118e4e1f029abd35722c9503e2a08596a7b71b249ed540d8bf217ec294540b8b9e1764341540987360f0a906c5b52419501e2ac855f18552cfe9578b3ea80b11342638695265e1e8aa01c4c725e5500607091daa7ff18040da53fda7fa0e341ca8b8ca7fb302c1c48baea4bb1c4c92e53fb880a13029fcc75f0f294fde120876304494fd62db83fd1fa111b6333846ca7e7072c00f53f181f2007a9f7c55d0b3a1b748b853d3a7a623a25dac6d90db62ed29f6c38b11ed4fae0d68248a7d3151418953e78db245c29f2c38d22f94f8e3899236a7c3033426053df8eae23da8fcc71523f145c626c83d722e216fa9eec39f07854f6e3008706a7b312f426083fd09f94f5e2fc93d5a6864a2c34153d3a04645929e8c6a308b949462e69250a79f1b7428953cd873e4bfa92dc4c324b54f2e1c692bea793236c0b04be791d61cca58ac37906e62f9a588cb1516222c629e3c3510db61dca9e2c4e10d264f0c3f18b66a7871a4c95050e3a1c61cda451c6710ee119be337866b11454f0622693bf87f2468a9dec1a3040d4eee1e885050aa14ee6482818d12554ede2ce9064a76b16e428185a90ebe026a9d9c90f031624aa9d8c0b50176007a9d7c565029605829d6cb5117e94eae29f8160a75314fc0b153a78a8a058a9d2c40118754e8e73483bd1ced4e7e9cf93a1877a0eec735539f9cb60ee472c539d880201729b0c08526c23df2588c37316214e6e2fa8fc4a7330144019808a93eb138426e84c913e94e5e47d885306854e5627f85a111394e4e494801ea723246400f53058c524c129c7d2a100d71f8c35e406982a6472a000c069000201aa399c7330a5e1ce29c6c8d720464df28f6c7a320ea4a82862c6dd0ab218ac86291eca41b05ac9064c458ab231128a1c3a50e4e450a9c5c2ef05ce1b24150538981e6223a499c933003d4e1e03a8160a70b1d7c1d487bca3471c4c3ae868f23454e0e1ba836f15194e061d18182a6a703b435184bea68b168492f4b1186de0dd45884f759eea397a94ac5a5252942060b59080a4db155c93650678ab6419a8a7c55d229d405e2ab901690f7155c43d51218ab644820dfc37b037d4a062699344878f0d6c1e3527f83e64d4a7b1c7171ec534861618d208a034a043cd927e8273140409c536f8b724dba9b1c35d26c531d62cd8c74868317fc1a04db38eae40820cfc0991b6506460c8819e914b00ac452537f8d9a17642ea86a90d9e1f0a7d8c2e51f6114862b08520a6fb1d741ba917aa6f71a3c96e87a0a5ab12fc25e840525a94de683284e311624dde46586be9fa3140c7e85375899a0fe425044b58b2e028425a50a58e264294800537380aa108c204537182ce409c847536f8a0a0f442b5936d8e3615429b4c75d26614d961a69294a6c71f2c4a5c6f50f2125164a2894aa6c3175c2e88640a6bf020c32148958dbe22529adc5550b461b6444ac8950a2525163388944a6af23ec80c876ea6ab1b647a0532586b60f2a989c36d07914c3e38d87c91bdd49ee1e785dd0ba21594291903902a61c1a927c7690b2d311636c8c44a49315ac86c521d8eae167c2ae871311ed46e6115823ea34b1c4c95f5151a5f636641538d6c9fbf1a9c2604fb38b2a1e52760c6930d1e257a64bc92b1d823d2464b80851f6645443e380831222017c496892312621c4c8d28327122e0d7483583c312520db42cd8fdf2651469638984e30aba41a446b88df11c2408c32488b321ca16fc493856f0b3a1e7c815892502ee245427680ed1aad3ece1e5835f1225325e64b8fb31d82175c2e8924b0c7d457e2ce9312992f3ecc7a491cb0022)))) (q (q (ReplayFast.packedGroup 6 0x22bc44f8a7d0e2a0c6c833553784b254dc53454f7aa7229f2904c2591546167412c952f0aca46fca9b92092a7e2abc38984d929ee0c9c51054f78aba16fc457889f29ee1cdaa9fc25914d148262b285030b721c9c2a883f70c522a8c2ae84d90b3a16fc45790ff0aca4822a9ed2710c8150162ce9404a4d315742cd86dd24d230baa9bc259155254bc12c8aa3238a54dc12c855f0b3a13642df88af21fe020c02f906b154e0f5ca7b841caa771d7487d5537a38a41ac12c953702bd54e68088a20aa6f050c5519169154d54d631590eaaa6705240b055318d1e2a92a97c25921262a82a90c681017e0d84a11551586c250f2a5cc0872971540622892b8981f138c26e8c0ea9af214c1a2525f8bf63f128edc56523de148c1f5801e931704f40208156911f0f5c4c5487b8bd2067212cc2592a2a47140c5887b23b60c9444751dbaa2a471412c818b10f629cc8358ad523b653748e58149063e2a1c8df85432a5e050c570892b0c52157c54c937d11f623fc7b388cb268a2b0ca6b8acd0d1e1af28edc25903164714a8a887b111f18a42af952090f718a443d8a73064a223c543871520d2235c4218f4b1531223e5398325237e450c2b28a5d15aa0df436e911506962a6243dc6291256157c2da906b239653740a48ad5028613fc4478a8702b61c5418f920710f60fdc1fc8ac3159a13b42288c7f112f476c25d488f8c5224ac2af91bf2286150c52e952f2a022b34a3794d701c22b0c44785a124be1a3444b88cb28e5535ea6b946eaa5f24ac26184cf159a31fca37552da76204a2a95cf4b1f9241a21a0c043068153360e5805c86f30de4a665529950a0f5c54055278a8a059a885c629221554962919157207d547e0a193a684b3547c12c552386e60e0454f552195c2512454c50fb8e2643eaa8fc3292a2a18bc205872d0c8e3982a8ec5ab017e1a0446d551b86c22912a8cc6750f2d50be46b856f285d545e18f832514c9011e2b48151008d54568499512866b0cd41804b1587022c52a89c18b156d544699086bcaa1f18ac88a5509819a3d82a7ec62b0d794d4e1fe9352a9a71baca6554b989e252f2857c701215d4f9e32488b0a38b534c55693e70ab2168ca6994fd21262a842719065139a471445753e7a9a62a9c39693e729a653f42ae859f297222bc44f8565222246fc5348a210db630baa5cc5bf20ca130c5508ff902a2054c2b285a70a063fe41ef80852972052c220854b1fa6026c22a94eaa7cf53f4a698aa32a12534c55393e7010a13744e6950d8286057a9f3c59f0aba2a9c9f38aa0aa135424a7e550b80ae077aa84d11129a615742cf8aa314d21b6c26e85bf115a40648508a8eaa0f4ebc00f50b982b60e3c85c55058db647e2a81c4cf2a030fe406a94b38d2652ca405c4cf07f2035440554ff817e28eaa7ed4d315513e262768f88972b0e245ca54fb81da12eaa7cd3b1047d53de3178a20984f138c2698c26a9eb23f4a79c89f0e6153c638a925891274594449909aa9df168c44a480b87121a4c40554ed8d260992387c3f90e1d53ae27883df092153a61a483c2a9cf01642a854e591e622cc83254a7a94e144243dc4db10f5538e028801ea9c30a1c0dc8310a9a72d24a5552458ab249128e9c34d153140462af91d296932d24888818b02ea40440b18569275a2b5455b91cb0db228ac54c83290c5e0dcc1a69114a023534c56a90110b461b64477902f1531086e12a821aa9bf007c9d880df025147668ec8490a9bb01f4a6dc14f02bd53660418130a9af13b463f54d580da4ec409754d38286426c56a54d18db240baa67c5d1003d53361be8b7491b71144276849488bb026c22e43e5a59e0312023c3e511b64b3c9728046a3bb13148ee54cba0665232a64c3a5062552b60a1909b8b46426a95dc3df010a4aea5a4d4ad03162d2456f54c7899e1af2a62c5470b2d52fe9578a86a9531c2477a5115a21a1cca5a4c3510db60ed439687d716921c24a5f4b49a9520ed4a62835103162d442b2872d237e2d2481e83df010a13c488a4b498e5a1f5c3238b4906ca3c52a62c18b1585530e477889f185d53062d1902ea97f0d9478d54bd817e04caa5dc565237d52e62c88581207a0f7c8fe85f9091d52de2cf92598aba4962a5ac6dd0e6552ce35e87e3094d52c62558550a95f1a8ca4654a9a95a2d440c594a915322b7c3ac85a50db615949e388ef237e227c61782589037148c40d903ea95b062c53948f1919623c28c9c531232552ae0c58ade8e7318a42af889f0e7214dc83454a9a95a52ac3968709076a0d9453883250db652a2a56cad92957062c539872d0e12062c56f86d9076a0d9419294a986a23b6a5eec4db17b9529e1ea8442a94b157c891c629292d30be19394948b8b0e4c2e24be986960efa5a2cbe906422d125eec5a107ae18a48914bd7985e2f5c5ee54a38e5244daa50c5070e461542672c7d719c94836403815b02d60e14906817908964f82891c55f224542ce85983bea93f423c0af4c2f85462f5c36e8c2ea93b1bfc37685dea937157c2d083d70a1e1cbc20a5499a01618faa4bc71302d60e343ae944922f623ec47e8853113e1cc415e82ab0685435e26d90d6a91f3e8ca4783f0a247143c44b8f670c92236489154958c561ccaa49c66308b946b687f8414a327227c8c940ab815646b40315491835e09027e9c3d11fa5) (q (ReplayFast.packedGroup 6 0x4adc2dd8565279215447e98fac97971f2438d904a9793412c5e3c54517852f162b58bc382ce058c028803526752efea6781b4977b00dc5ddc5f703692dce284850302ad2dbe3ae90f8966b3a8435a8e9893b70e641e48a7320520e640b8816f0306513402b90572b2a007c4ed80352a4e059c2a980430076050c82c85950b2605a42c18b350f8e2dcc5b784970f0e0f0a5b7cbcf17862ef45e8859b0e261d749949065071622ac5b7902301f6460c3478bcc96e716745dd8bbf178e2f6426c87130eba4ca49e0838b17a603ec5b94bbb8b3a13fc8b48bbb17961c4c3ae84dd0b7e23dc455838b23c62db407d8bc4966b2cd45368a6b22d229c259ac491092e48843e187cc93b740a40b8816f0732060ca26805720ae565400f9059019a16549d3815f061e01e403e829f0b9e17543228fbb01f609e43e183c907862cd45ea8bc913b62cdc5ef84d1219221e43478e10966b1f343c384fb231a308c59a8e90ab2b1774008829f02ae4e9c18750578732060c814816f289a015c2c193c9122e415a9e4c56502a24f22a22d02702fa04c40b7908e90e305ac0ad838502f1207617294448327178c0c983d910e22072ac9d593049250fc11f55938082507c0da82450b9a027c137822aa16b00340804edb8aca42d275ccedb1ba23b0c15c8eb89db7564c6f682a71db5564e15282ad1bc1564618c81bb05123852708c88720463842ac7c1bb04cd563625c84bd080a03f2ac5c56b0e9935966b282b71bc1562630d9210a3c716c42ce91e2ab0f36b477a82bf1bfd49561bf923ea1731c5419090b8a30f1c9c3e14e11894e129429b91869ae30b1416382ad1ae2384492a8e02ab0b0a6414d80150baa07826ccc10913c2139c60a4d919b2236641638d64a17742ec0b79370a51f15749475583831628ea918d23105d541667b5807f20b153ce2cf855d0e26459447b935711fa1adca7955818dd2486aa65c0f92ab54f0e82494ca919b18dc31890488def1bdc2b188cca74b01dc9d24b1589924f0a588cb15162149be2aa926e8a1f155428754078aba501a9a2c55726894e660909398a70f15a49c3557f82de05f2a1ac6632869482e2af920aaafb135c35e44938b36124a84fc55f213d45d62ab9174a43316a490c4337827a0cda930c55924c147ae2af91eaa40b16cc90253658b4a4d92abdc4530cc9343e3b68d0eaaf30b6c364870caaef1a8426055758da6456aab9c68d2a1955c6300870caadf18b49bc556d848a507c11f556b8e3a1d42694c0610c5a34a2ab4c59f0aaa2252ab3c3d3079e125aab2c76f057a1dd2ab1c7570ee95586351950caabf1e8c29b937aaabb100c25d555b88a24fea608c4e3182155662b19040aaaf1a3444b51a98aba46a2a25c8ab0d22512a9a9c4ef26a555561948c7caaa71854395513d87ae44f2aa8c0cd25452f861c48be0aa9f0e548b2554d8b3e428aaa5c455014d275e27489d6a467141491955498b3e1dd2aa3c329292948c691882e693c3138c27489e0aa8b18a435c5543892e126422884faaa8317442ee870aaa7f167c800552f8a0e1c2aa86c0ed29f713b4a7bc451097953c63408796a79f1b748fc51a98b364f3a5fbc499092a147c8d44bb99eca1dd25dacbb517ee1b745dc450f8b36143aa62c5090a0e0a829f8c451298a1302837c32520dd42b62db90ac87d70fac29152798d1a0fdc8db4265819e0e543488264a41307241045207834609028e2c0f327e13bc6346917e9dcf01846854d59866238c2692c6d90e6132e6030841a912f114427591f484b309645548d250106225ca97920904b216d46ac8a7d02b632e26acc89704b229a412c952f1a4a020c314840b0e5a191c9048a21064e138c7788ee70faa13b40928aa51ab205dc06a8ee1074a294a692c2591a4a2aa2890c4ed2a0137d62cd86dd29e1349669288972a5e09648df91cb0aca050c5348aa709c6453a65cc72d0c52102c323855f14fa53dc5348715063623842718ee719721ffc27683f91549349612c952f112e28847cd8a69154e138c63fc3270dba31d48039120912f54bc2af920904b247142da906b1a4a31fc041889717d6307c5a3815b0e2a13fc317832121d6481c46b83f707f2210c60e90b909da1144a7d8b9298ff34948e2920920d6096444b8beb183e13fc63f952f0c521c540ad855f241209642da83212a6a481c46b83f91086307485c84ed24f22e4a63fcdf5168d225e69291c5241241aca97855f04b216d44908a7d154e056c38a84ff0b36419445588af1136227c1fb83f929ee2a948e594dd09da114463f8149112d349612c8aa91a4a020c03c805f238a4824835952f0abe102c2d58259154e28842cd862f09c6419445790ff21ca106c55283f709da5432a9cd2cb025153fe3149378a9af535c47d4d2582be050c8e2920920d654bc2af85ab04b21cb45548aa70b3618a42719065115622b445888871ece232c288851307aa1b4c6fa8d2509da2a941fc94ff11861a343478693155e294c853c75f291937d6a908a3a9a4b2aa4271840b0c8e288479a8ee71a4a1f540f8875f1bea4de416f90a6a41f483c2894c1189a63042a86c45123b2048425d47038dba0c6c38a85590b3654343814bdd8dba2f72904d20904b22aa2a9bc4030aa1482612c8aa32a6e4824a97825927de2a9a904c259154615742ce952f09b216fca9b82592412) (ReplayFast.packedGroup 6 0xc440dc8266837b080c0de565985ba0c42b2bc3971fdd595672f8dbd03ca382a5a9c391070e2d4ab29c399079159462ea8729053e0c3ab27c0951e8959360c489a4ac974724372921aac93133472f56478e420a6ab22c3a10791590e2b18750ac831c6c2b388cd0ea133f66c88cfc9c2b0bc40dd8319051235cc70a563f85120c6475855f989e21252914c71b0dc648a43de4e218e3657e2126ce071a9609347164d738b7208d4a1b858d238d1a2e144834f1c2e0a6c81b868b0d9235cc6d882cb1c4138067008e070666380ab1ec277046958ee23e921683b7076c11a872521a158e66578182a467006c00e8173246519162ea8644a05b0dbc81650878512421ab1bc47f228d58d60ab96338aca40e20e1c04d0c1207bc0e156318b721f52b17c039242d1d262a78748ac5b26a436d89bcac57020c7ac5629a3aa0612b13d4dd003d13dea6e924b02ce058c27b8073029248528e7c7c5239d218e431819098ef235463b5625a35616548cc562381d24e02b10c71f0ad643bc7e7874cac3f1c9c189561d810604a2b0dc3f909a2129a8b6c69522d958663ae87a0ab5f56bc63a56178aaa166c93356158aaa166cb09c75d24cd4d3626a8695230a1e8c2b7932ea20f441c45b517b8aba1334b08934d110e223445588ff0b7e15bc8bd56118aba1c4c2b9856d11ed583e41a8890ac1b211c865512f8db21c4c89742f598fa31e417a8c6cac1732043b68c9cac131d8414955598df65562b03c5a90b2d4fc62d593f0a133426426056058ad642eab01c07d02c9580637d8edaabff15ac9b855fd806e057aafdd2710c855676813959d211d57e61cf856b2b8146be8d791c8a80b0dfca0255f787ae3a1a44ac5a30aae225213dc89704f63d82afac567224d0f862c9858309e20f8405e8490a3a316ac34091d0abe712bc355481d8c022072af8c2d9206d390e2a8842902cd389e721824d1c4d51f60ed823528f957be2f88682abdb169c1ef848e9c7f3c6471f824f1c4557ae1d480fb2b561f0a844c5a30db24222af4c7d31ff92d263b58b48abcf1a4c13355e58292404aaf1d1d504de4adaa59c35d249b1f2c1e55193812e0312453c64f114d45be189816702c6014c63b508381a652ca42ac7590db60d4419282890e2a21542b893c7249a23a4298916e90ab1c541a19083232621524eec325062e2772583c0a102010de61bc95e3160e0dc457d55e386de0ddc57e4e7f9cfa3a043588e7e9f2b3e5405855e18222043467449878b72261a1bcc37306f1117622e8596abbf1ebc2a855dd884e015420453d199da045c6964b7797062bfc1c28b769e2f16e43d493d09e27139c3148e909e23183c9388f7907e6158c3234f099e263c4478386b11e113c4e7858f130d6e3c5aaedc0eb2669517e0b8817c9e831c4ca7a93e49e7b3cf47a04d9183e207ac6d841a1806206841ec48a99b2222a4a2f4dc5858e3712aecc2b11d713cae79582ab0582371a795cdd5056a3ab26fbcdef0be649226f9cf2b1bee179c6f94f2b8bde17a479551858d2a034c8c2879cabaf221c811903b0a6e1e72aeac71317a1574e38f830eaba301cc0e3805d050a185c7c355cfa0263d6401a8156ab9b172c309870d0e9d572e1ad83c297930e840bf8bc9030557261c48342ab8f0e741e155c59eca4bcaae1c39907852f165e28182ab831f243e090d90f7a1d4434f85f3209156fe1cb83c8ab7b1d741c3939785124e5c87955bb9cd20f0472d55b99fea56de2ca91aa85bf091416f8242979b2f340c155b580b60772ad9c715251d48063ac92010ee551763ac8289069e51727f8cf59202615ac38d875f0f8a430486d91c721de0e9437286f105ba18342ef831104063fc2ad8c84305f956be70888aaab530d4418b83beaa771e4c3a5874d0c1e440aa17c0751ed550562ae87130c522f44a178730a81b40148794f8f8df217c43a54ec38172030400f4ded871654ea469d1870e4e4d6418a48a79f1e229a371c71b0f8114a6a068529207e122c2b091a688b7116c3328595014d0f6e2f583da8a1b23343e143db8a1a0f6c46986e29b1b17d4a0a482f9f9615423fcc4352b5117963fc8b510bca26ba3fcd3ad1409170e41785c30ff20b1c1568d8c9ba326a4539818913fd20be4178dd11bda0adc6e34dd1855e0b246e8482f9ac6359c1588d6c8ff3170c6c482b51b41170e16582c505663b0a06cc0930b8603643fc882eab5b461cad5c595030156a62fa8644ab4f0e8497f55a59156568e811919482ef408c443868f1c2205dcaaf52c580a24b12ad0c75d06ea1e82acfc16726e25676092957eab3703ec9c0517981c605f2023c0850ad2169c1ef8ff909e2011c220814b1fa602dc8bc5599ab320afc1598ebaab33366c1538d8e828b04dc0a24f0583ce384a68fcd1f08223c12acbc4570981565600a80190201533e81b8160a4af04ec0b951e38b3616745604975869e55a249cc97512de265c4cc8963255e24e28c6c2410f2e1d8c11550578aba495a825c09f04552f7e36d94b697b3083c1048bd580a607825e9d41f048a06c24edc9db0a8a2f2c1d0817f0b064adc97f8bc3274e004493d8156979b2f0c0bf49db979629d44ed83a102fe4bfc5e6891714ee29cc5328a710b3e1c5436c8bd114d615a45e14bd18aba18a483290070e612f3e47988b318e92f361d0817f0b2a1f0c2c785831ff6))) (q (ReplayFast.packedGroup 6 0x3e44189801d1ead0c062cf8bcf245d03261ce8a5d073a0e84531839d0192269c4a1836d073a0e6452887590b3e251c2748a4f14be271438b90f311ee4ca447e853114aa211c80981532496293450c828906320c024a3c94301920e641ce83a106da29745288a630eb2167c2ae872d0ed61c4c99494f312b223dc36c84e909ba275c4e989d502a63fe24a1c94712ba27441cc839d07420db48358a5d14a215745318a4f149a1d7418d90fb128618a49258a5493a30e74530495d928e0e74530839d14be4d041e786f30f9616a47fe874b2a4e1c6438e85f523e2376a4a3c39d0742298c4a3839d0192269c4ae875d073a0e641b684e9138b296cb0b8a4e928f27141ce8bad17561f2c4a383ca938b0e744e889c514a127462ae8559175127161ce8a5b06da45f447e889f0eba1c4c0648399073a2cc44ec89d10b364ca4a9a89d324962712598c36d22fa240445988fd113e0e641ce8b3118ea2972598c4e909ce2df45cd953524962cc2596c5570c5234924afc157001642d24aec39d14a1256652790f311f6406452f8a612a9a29324a9c6df24dd251e1af8b569287298c50c875d24ed03261cc839d07420db44ae894716aa03245ba8b8116fe1d74389855921f22df2064cb5516a6251c849895d204e0e641ce83a106da25642cd855516b2032438b961312a62e3c63a88af113e40444a18b2d2cfa038ca2240c986da0e841ce8b532126251c5aa895912ba166c2aa8b59204e257c5d88c75115e227c8088b33239653740a18149139a45a400f8bb31742038c836952101912d665cf961317092d565a9839d122a58125a9c95d0a160e641ce8b532c5615ac809894702ce40dc03c8b5516b2567c5278a4d2c7e28625acc01d02ad2d565ba895316d62cb4acf83191cbd2d4e1ce8a5107320e74527895d073a0e841b68b5317621c5c3ae8b590b3615545aa4b59873a2eaa5a9cb53073a29325aac94711ed2d4e1ce83a114c625742ac90f320f24f3a4aec39d14b6409c1ce8915117125661ce8a5c928f2574813839d21262d544ac84c3073251140718b532126256445c812102be059c0a1803b0ad6007c4a3814916b213345bc8b9924c22db25accb7b174649845b84b55898603ac0be859302de12ec2a183d126e12576261839d16aa03ac4ae944496ab424c1ce8b9b099e2e925a9c4c3025e0e740758a5d2126134c2718b9696574b0c0da495992aa13344ac494d8642293a4a3cb9d099a2e9a4a1c39d1286424c81384c307320db447b85bf0eba22ac4a98b852046567445c87a302be2e2c347814322d22e242768b869287424c2a9855b02ce2554ace47f38376386a0d8d2430ed64a748138223142e06c4849864716561fcc5ab8b5916aa167c27189418e2a0c8482b47f3942e0bc43f99639195e08d41d087cd1c8a3cfc12a8d608fe706ec70641b1a4861dac81385bb0ad606c42e585d50bae1c7485d95ff1172142438692710e9d06c694e82f10ad6059c1a990931796490c50b81b10fe6190c2e8894283634a74178856b02ce0d4c03c9243142e25040d88b529287567cb2a894716ca2da24a0d093179615ac94e894d2176176c4a089430d4e1a440dd862d1c5125364a690ba96a7424c5e590130ad64a741789037128e2da44a68b5d16ca2d6cacf963e928f424c38b8b530eae2d7c4a3968112852d7e84987172b3e3ec4b2a80eb148a1d5c2cf932916bd5a062cf9328a4872924ad387dc96bf134c5af4fb1ab3e51127a8c2072486083a064c7cb0106424c8e5961d204e05f40c181310076032424285830b2a0f043cb8fb11ea159f60419093239653740a4801f0bae07847c355af81d61aaa996c5ab2159448699e83f9248d1f765258a492b5e28ec52291210fba5a041c58a38a2434a745198a390d22465447f8901111a22cc8908a37266a576c0668a4109a64d2c253856d265944868ca8901116623f444f87172cfa28d4890901321fa291c51e831b20d144868ca8901116659f451a902711f63d9c48981432242003c99595ff148646a452351218e2e465448088b311fe22343ae869122425a168498a3ca243244c2719329276e31d42b68a3f14864dd40a58a412242007ab41c4e318e956bead7837b06fe5a0651b9623146556be5248a452b5e588c5198a39232a240448188b310da59f451a834b077e0c94191967f948e58ac50b567da0d6290c849859b2cf7419451e55af946e28e48798901116623f444f871712260ed4ad780e902fa05a4b3d8a352c0a41ac5238a430aba0c7ca9a906918ea285c51e84c3258159ee3ae834b272d56be4898a33075a1a440c19117019a03ac9958a411486134cad7480f89a61a3cad747dd870e28e2195d0f31471063e2ce828921e6240445988ff111a23f442383870e2e131c2269403265e14c42968f4d06020c14251818f06320cac3ee880eacf305f42c99042a5bb18a487d518387f2133c34792dd230559de0f28e60ac131bb4b04567589ce59c2b39c6ab1d5159c61bf927cacdf063451d566d9c861d3a293c1530a4d498636e871506364982a39c3a925351f8e1fc84c50d2651cc3f1903aaab3054caac555fa046221c34784d72abd59ae0448f589143228494a566982fe05f407483acaccf1c7c8c55665874e50427d7d2e51f5d56267e19588acc70c7470256618a124aa2b2fd0371c8d59762298496acb7) (q (ReplayFast.packedGroup 6 0x9642f24981911623f48c1497f8b361b7492c497d8d1e1e8a4bdd00d25dd25b6263859d0a5e14dc2df91b3207525ae042844492d307cc678496580be188487249638b3a113499795d70f3a22ac29785be92c3159c22249458b3a11343ab93308187030c48d49278c5a43920c7c5a7198d030e0c7892d1256249c0c780c3128a24bc269855d0b3e16fc45690192a9a245c489835b115e227c00885dd003a006c2e8801712c24e44a9a891103464c5c9c581530e0925864958927031e030c4a2892f09a615742cf85bf115a4064aa689171226256e1ad9420928b134c2ae895b115616fc63a85990ade15b464b8929128a243c49885bb0d1e463c8d188ff07f2223449184a50ac203340c1839928ad256e811895b1262569c64b890e928b16e44a2495b8eba463a4a2d5a71289255e38989558aba1d749f64949874205fa49ec71311ee58442cd934d136d24de49b94d08187030c0c7888f0ad246fc9b0493791d64912447d3b912410b462b489868187063c49689211292030c2d483cf0aca41ac291903902861b4c447855d05a233fca4287330e620c94389896512a22582168c011003a006c00b88d711b2408c41e937d1262245c4a882d12721223e4a480c30b520f3c2b290390da6148c0a1906b031e2484a2a931112c6260c19289510e6625bc46c883d05a1030e061930d09e624844a4897d280e063ca2a8927130a1d7c49b868d0d26248c1e786291e52223c4aa92ef07ae22bc4ad889f291a24f44b649558022007400d80171312255c63a948d115e25ac44f893d8e2a0c7c8334937831e263498684f3280e515449383cf0022007400d8017126e18a47948f330f624b8c78e836f111e24ec4c4896b18ea22c4465914329fa24f249dd2ef23664772447c88f132524de4c6930d09e626044bf897b18ea22ac443893b124e4a842ed801b0bae005c11589550d520dc4a388e271e3e24dc1d381e0927726044bf8c751162232ca7e893b1d2a1ec473d836f228625a24c6d30d09e63a624c2d30d09e6249c1e785db0bae1a943ea8f391e5a1a3c4c240c39252248c4a4897d1256166c06185ab079e0f4c314898d092e02fc489498d8cce4de2061c5ab079e00441e9801b09f6030a4c1c5db0bae249c4cd86a50faa1a3c79f497d831e24b24a4c18f125a17742e8818f12421f5c4a4870528aa25f4988899926aa264a4bec92f124e063c49087d71292134ca038011003a006c00b859f0b7e22b480c902f0db24e4a4a4c18f124e0f3c1e9897d132e260c4ce84d326721d641a6859f115a40649b28775131a199c4a485a72ace2bb4247497d831e51544c885a7125633fc4be84f31e6926460c7927a91431d642d8844d114125e6074817c92cf21fc80849518a0a0f442b28986928b1d7c919480b82d6202a49ac3a72b59030e248848f0d02030a499c6292af924261d38182920f0e9cad58ff48d5f15548b844a793b24bec15582b51ac906ce73a83331ca5063e4a88905031e1abc0d9892712562f2c49883870eba13542b585bb27761c445b4868f16b223dc47f852d111a129c06680d3252e2452357c9511e92243a342c3b30785127675c849d1b8a3caa24eceb9057a3caa0c7c18f124106ce4a8856b031e06cc4bc890912ce27540c48934836725442b589270bb614141e885d7036612743428987193e0e5c357893309f6241c26989909267022431e8f7c920f3b0466c4685924e00442ed801d0036175c00b896f120e13540c4893317960e7406486a5249604047608b5a893b25440d989190ad6249c1e7801107a6176c2ee8505003a0f4400d85d70ba2005c4c38c9f0e3e275418783130af603fc14f81c526a2001435780c30d0a125c27c894519ba311c24e8cd68367004400e801b002e2dc40d9939090df1f2437141b38022177400e85d1193e1c7c187829f000a06cc43782d520252dc6008801d0036005c9c885dd003a175c00b8c9f0e3e404c1cb81dd06220a7c16a82d910dd2db6321874e96d32da4495495192a222ac493892b09a631d45b690652126248a5b6c59f16ad25464958927031e2484269895116d92da62cf8b6892a3408c2ee801d0eba43cc5ac868f232a0db41c68e110f3a0334388895120260c3c14f82d507852546008801d0036005c4a8929712652db69b7893096d73c146f181eb1c252d960b5890e96bf16543c7418f831e24aa4b8c31d077d063e0c78970933f409463a497386ea2d624b8c18b121d063e9b7892712e21d642dd856b2776063c455902312e643cc498418f8b3e4cf40c78c750986248c67d93b8831f167c99e85bb193e05d40c74527831a26da0c7c59f069a0f3c008801d0036005c49889292722248c80e86d30a4e40f448b8925031a063a4b8c5bb16be267c64f897121e624044598b6496d3166c5ab4b65924e134c63a8b5696bf249c2dd8c9f0022007400d801727220f3c9a08011003a006c00b939306de15542cd93b912621d7493384c3099a33ec4914b5b89f635725acc75d0d1e1e824b9c7110e3e25cc1ba879e96af0f3c008801d0036005c9c99341125d2d561d390c096a70a241b78eae96671bec2934b318aca148a293c5650a4d276697d915105520acc6f049d7840a2ef24eac71f0b764eea4e9c58d0b0e15424e8c55b221d27162c18fb292bb16a481c49598e3e1c9c3ea49478c0255e24a1c6c90ea6) (ReplayFast.packedGroup 6 0x31c4455920d14dd21261a38b5d0b2a2a3c5348f651556406c3d5920f14fa4abc424520fa036483c3d59002a41f2d747b28aab0eca165414d91ab22a3260c502501b96ba29a41a38f6515561b6c547834f0ebe0d943b28581203650e440d9150a0371d7c5ae834706ca29a4547834f1eca406c5348aab0db615948a8c7091e35406e5ae8a69151e1d7c1a3901b051229f42c689870e4e16e48018311074a0e9c30d805b03ba42068df85e4a03729a4547834f06ca3b127b2cb5d12423d94840876520360a6a840cf6516ba29a41a38a8f069e24843af83652036483c53e4f6596ba29a41a38a8f0ebe0d942ca87ab1eca1d94894829a9ecb400c53e9291109305fc50248459eca1dba1a3c75f125e2a745ae8aad22a21d943b385950eaa2524509924f06da1eac1cd87b7073e0a6c5458a61068e2b8c987856b0eee38545174347851205ac4248f4b210221141a48853068e09540d9524f96ba1d7c556924f07911b8e3b286e3261e358432d524f8ebe2d7455694e9249d49de144831b1d5d493e3af8b5d155a2b7c3e48ae30aba16544a48a13153a45443b287550b02420454590032872206c56c859b0dba058c0af856900be2aec31484e317a24194921c537233f467c457522f86363aea8b9c5f50be640e242cc8590685458615f8dc897472e8caf6903d017e45ca8a8c75f14ed40b6007808a96bb1d7c5ae8a770ebe0ed41b28b5d1faa45443d58e769f67062c4ff4e3f8db229c20f0c61b03c1368e1548da296bb45845ae83510ebe0ed41b28e3f064a48bc7694e3f8ebe0ed41b28b5d1c7e40b43b2859523560a6c54d8fb3151148be3d58edca05b38fc5ae83510ebe0ed41b2902d0f5648bc0c58a11064a3b72816ce3f22c22d743af83b506ca40b4917cadd24332d24507502d86a2062c50883251da538fe5ae83510ebe0ed41b287651c7e476c90c9129053640b4543818b140148669d983b516ba0d443af83650eca1eac80d829b2432062c7628289140148661a88a87241f0a2476251db940642d60c58a989c7f2d741a8875f076a0d942ca858d0b7246ac71f8a7b153206344d6817f0ad658ac3d583a9143e50dc88c8a509c7f1d942ca91ab053645845ae83510ebe0ed41b291db031a42d40bf859523561d9c2c685b90f560ea47628289149e38fc4d551db8eca16548d5829b16ba1d7c1da83651f662a1a8d1c5b9193e406a71fd62b0ad650dc813822b1c7d463e8478160a30728e41b88a329037159440d5171903e40e28b0c36d22a31d7c1da8365273d44f60208bbaa2531d942b5910fa00643e6a1c8162a16b1edc3d48efea0ff381c12d8e7490b3216445b4b5d8ebe3f7c1da83650eca2a7483f829b15160c5c5ae50b190a2219283fd5b70ebe52ac509501b8eca1d9c2c685b90ad643bcb20877724e25882806c18d13793f7e1a58a9c9fab0d345334fc7864642c27dcc671284a4d927d9c317069a2d761448eac95f3052451a4af795ee2be45ae4c3d8a0e140c61e4fb18b3649627c1ca3714960e4c4fd4f7d8b16140c2be91b51f3e10b424a4f5b8c3209b47f74f57841207a450b4f4984063fba79fc1ff1fdd3cce61d801e9e57102c3214f298a0e142414f4f1f8a7e059a782c5030a8e14fc222844708fe46d2760c03924bd3ae609382428a0b183428241938822064a282c5070a0a17c49114e458ca61aa2714c03b16e5389e24284fc9c2300cc2828509012a538a6d0c53f281d1a9e2e585cd0d4d35b62ab835129dd348600b801b01f930962ab907e915315a4044901a907720ec27084dd13dd20ee4f684e918491b062db85470966165a033c8a900ce34846b382c11b41127624e8f2b1d7113d600a801901f91276aec849c848f1a9c7fb82468337550c27e40679152348415c82bd1ad9008e011819b0d82019a127c7e10ce5085e328824f012213d441d82169bef1f543e987410f2d37863918fd49b8b167c5dc43db805e0f6a06cc25501b12dde1bc8b76832700940c94cd98eae53ca5c7c4db19b100c60188b8e987701cc61d4d65876a09626b0c71b1bed357618d95b28d5f167435743dd8bde0f72692c2311f8d33fe090944e99f709c43564cf19fbe030a61ac23d1869029605294928def169c37b4cdd8b4e476a5fbc5a917ed33662ac913c99af15649074cc78652543a623c4c927812f3e06993c4977b13249c74bb38aca48625d8c505249d2eae2ac93ce9753168c9174ba38b4e53aa2e2c3810b890f7601883dc8f3b1e7483a961a929f2e8c4a74ba78d7a4c8463a494f8f921c6c6fb930f0ad61b8c4a786a3018657024a7c94f24512e96a7292c697470e7c52641e1a4c63f0c0f04ba18c26080cb2b833c973f1c743098dee973b172c2ea871d0c66590c3864b9b834a083a5ccc1d306252e5e9959116971f17bc9598190971715ac3eb4b89875a03241d94b87807e0fd424592d3242d2e1613c935897030b5c5bfc13f1f212dee7f9865c87d7169c1f54b7996f23d6c7028b7996f234040f78e6096f307b40f58d0a96eb1d040f4cb7503d236dc0f68dbe96eb36bc70281f31c1907a60f4967696e30e1c5adc71726512d662b48aed80fe05824ecc2731f71275650d81bb14c9267620584089337173c89449998d4657aa4cbc14321f9264e1d480fb0301264635183a901f657ac0c0898d8a9e45824c4c8b902ad26160d18f829307))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac3c94b01aa864ff4580838b165116c62d89394a85318040da82012a8249447c58de1062135e6a148d791aed50a6a148d799af20aec1548e489af335e41528d74ab3f140cb0355998e46007c14b86d097432e84188559582ba2dcc2a85587802a002c0ab557d8ad6416c80982dd2ba555e62719056aa874ff458b550fa3aa060aa79d5db0186445aa78c565036d23e647c81c5289a0c4c09e93a6a9df4c0492b54eb8f960f22a74c0a302f9538e2ae85be960b0e1c1c98b04836f16a40db8faf12b9530e2e794389fc704fc0b94d6f8ca63f8a42bd59910ae35ba917c289245d52fe044863d041d52ae1ca8a50a927186c93881e8a6030034980547785563152a38d58728e20b041618d6ea8e3366c1658de2a2c33b946c982cb1bad362e1c5838d13f935a66b491611b1535a615382a91ad1515e96694558ad6416aa27cadd150e29745079667145546062e59180a88b17dc32043c78f920f1c9a654258c263fbc9f6540f8736587a9f6cf59279f3dac32353c58e4e4eec18953c18b1a461a9ddd625170a060a9dcc4e90d7d4e3e30d8fee933f267c8ca531980324c629b0c0412bf94aae2ca858325554cc640e89d70e951f662ea87d895e316aca7849c1a6622bc44e0535d808250e42e781b4a6b31b6c27494b69b3b3b4c6f2935905820afc77e82dd1b394d667698de5054e3af29aacb37145d3eee95b8183289a59447dd47bd8e361ef29a6c71b068e1ef2578d35d15e14cc64d18189145540e62d3856320714cbe278868109314c4634085ab2a854c1e73081f11b7d4bee069916c978b2f140bf4b3793f228ac50e876b02ea4bec2cf8a2d166e1c548888a290db24d745e89306a61b424c51152fb943a05d459f8a1f1456167c1c2875925f628c438b932926ba4c1e511909313454bee2cf8a17070a05ac92487c90da651749928a1a967f28ac0c58a20966f2cdc59eca1b143e28746ae8a2e966f2cdc59e8b4f167e2bc2971c5a723fd4b4e2b49134a59b0a6c3a986cd2b15257eaca895ea587164c2c180bd09da03ac2488039025544fe26e913ea5671d7c3e28794a5434c1c0af526786f6499a948c6d32a7d493e064817e971f470c5c75241ab120c42914c62909ce1af2907ca7506962a6a5a9c31716a52f8615382ab1bfd25ae2f2854f0a8a25aa5bbcd65141d0de61bc8b7717c20e0c1c78b1297c32f84584520d943a0ca45445131831a26926dad1311b6a39541538dc09b6b0b041558db4a263399c6db82b51c8d44a62d49476a21f0c8c1df50f78a921974827509b8ad643da80dc2db27fd3f262f3802b07b11a1e2e586869ecb1b943684f5d8b56125270fc56307e50a5614a86d09c2b169c8564d418ac61542693cd41022e349a6adc56708812e8e13581288ecf1d943b3903325992d961c18b0096bb019ca1c849c91df02fc24a486f8286057cacc89d710af378c1548dd290931374ae2929490370a6c76246e3839a0c4a305d17922610d1e1a388490dc6299c54c860b1036215c53d481b90de1b8c533834710922a643058a9b0db616544a48a030eca1d7c3aa858d0b021c9c1cd90031eba50e400a801910361c244778a910ad2424c89391e7135a2a5407f8a1f01a20c9c6ad48ef8db6167c31490651dde369c45682bb248121be3718a67068e212454c860b0eca215c53d839b2c3e400ca1c8b5d02be15a4101864690af2a6c36d859f0e2a0c6c5e89259152213a484989ac8c17246c3b28767261e1f246b08e210eee48a45288a1f0c160e6c53d81bb0632387a3dbc18913591b8e2ca884912921d94477829b0dc60d1c3b3875f0b221d543db885724924c3c2b587c910de1b4c1b6839f16ca24ac5438a5d0eee38545154b65869e167c96388f3116641945b2945d1232590453f4b6582d62d94b208a0690af0d3c7e4859f17460a246ae8a1102d60e140c483431376215c459906521262ae25d1cfc90b3e28045448f6503121574aa689ab11e6472c45988990286419497785bf213629fc54084c317462a127e4cadd297e283a7b2ca89143a38fe36d94c32a992cb60c489aa8f6f1ea43db83c9109123be424839b0e4e1b8c1a387650b220f245ae91290f520c3c2a185530ad21594a1c815f00be2cb456e8ad5156e2ea447791750986133c25c8acc965b167c59683010b7e2b5c45690192a992cb626184e309a612e4559494f977216fa371c595109225243718a6b21263742371c849129e29cc1a386e314ea16544a489ff0b3e245c83288ab115e201c428889f146a38fc532871510e22cb46e880cd14e2472cb0e814b02a202d44c44e3f909216544a489ff02d61d541cd900322860f0c1438a4d069257224a7ca73068e1b8c53a855d0b3e21243aa8a1b129e29341cf8f6514d6419445688af2032227ca9a8a6507862d741a485651c7e1dca7b2c62b14e60d1c2cf8595109225242b48b5d14ca1c5419090571ba2134c9a98a6e929f1b8c53a8a1b0c5629cc2ae8595109225244ff8389129e29ac2b48b5d14ca43ac638cfc921712d763b2839b221d253e50d8a750c5629cc1a38595109225244ff859f0816138c83293790c8e22ac45886671086232c85c86bd14ca1a341cd8e7e8dc71654424894913fe0d1c539859f122e1d943b39249261e1f244a78e21119a18842f987770dc629ac824865b0c160e6c2ad84e30c2229944ea85bf2a06) (q (ReplayFast.packedGroup 6 0x327c5e2553b8b9e18faa6dc07929b553e63158dd2a9cb0214a205433a9ca4a52615c4dd09b630aaa0bd3d909f14fe60d1943329f14efe3e49564a72f0d1ca0b534981922f1233dc35d0b561bd49b1867b2a7549f635a8e70a4570e5cae94ba188be05de0bb8ad496771f241e5495b89ce49f24a7cadb27ca2b5a2dec59f0eb20d3c4a743e18ad63d6438f90130f9637bc3a682dd174255f20bbcac1152e05dc1f08a8524562a9c1b78b3b15ae157418f8715031a26dc0c58a0d28e6296c9238ad92692256c2b8856f0b7a42c45388a432a3a54845658a290d2654d487094fca1630dbc1a5828921620efa4add06512b616fa9a4c715063e22bc44f93bea48f15742cf8759069a0efc433886910d6406444f88b30eea1cdc35b85be967706344db9657150a0dbc49494732c0a58ac9a48a5b14e228a459d8865051206ecad8522b82ee491c91552f1a0da29c2923c3e1150a05dc8968a0d248e2b5c2ae8189136e24a42cf8d5d14e24bc483285bf156a134c2b4808521fa2b2ca99814f28023d82978c8ab115e201c44f88712a6a03345218a29017e5872923c17707c22a148968a0d0f924924369920724572b649fc8a42a40f0e140b5859f28ba290c9928a70a25b24a4ad383a102fe2f2c0c18ad90b2a2b5c2cf87151aba29c45e185450ad21f0c55a868d13b2138c99c86291162415c46583212a8a28a4521866706b6481a1f0c3e1154e595c89683e102ee5a4482d8a42a25b26dc1f0818d154d256e26995eb15690f860bb892920e62b641f089b72456424c56b8ab509c64ce445690192a9a290c4ad8a70984f0e6c1e343e1ad2a05dc8398ad9125244b497891ab253a4cd4aed83e114b603345658c27156a1a4c1fc9247267144b60bb839b0e4e24a40bf961f2c4a44b49dd92b703063fec2c9914322824a849c981012c4e4bdc02184af092124f65c2818082ef2b6c0bb9397150a084c38b90f311fa240c44f886d127a2a9c0c689b726922b5c2ae831f277f54d48348a29156a52e4521534992525814b158a7114520d2c4b8493d95b64e5c54290f311fa227c1098177127a43dc56b855d2a6a4efc51480cd01d6492cb4c50f7a53a296c542892920263d64b02962b14e240dc51483532b2124f656d9397150a43cc47f88cb111a084c0bb875d136e13a49a48a5b247a43dc56b893d2d022b2a87bcadb272e2a1487988ff119613a40bb8213111a4d2452d923d0c421a4448088b3106616ec3ae892920263d6401a957315b216ac3e594b31bde1d2c53892cd02ae1bc4144816f21ee3b3aab9c7170b3e4ce447b8ab50a5a492c97d8a2915965424ac7534992524a5c1ce80cd01f62f145658ad72c224d229cbc17715b64e5c55383752ae6296c8ca890310da06344db969715ae59c4b4dd093156959c62719670ad2f5a4cb158a7114520d2c88756778a5a4beaab9c177272e2a9c1d1929b0a4d4e5e0bb8adb12520e6482c8bc5156a2b5c271967d19f2296c1c5927c99f31f441af8a4282ef2b6c5069397031226dcb3b838d0eba424c55a855b09c633e456c93391156408c0bb91950f422b2cab98a5a99f3424c55a838d19f22b5c8be862911fe525c4468a7106ba5a5c3e88a5aad2f590cb4b539795b628341c6875d150a1c5c87989010312062c40689b7154e21c406693bf15ae4e5c56c859f2652290cb098ab4a77f43cc47e889f0aba54d451480830262130c27884ed2c222ad49df8acaa72f283456d8a85071a05ac3ae87cb20da0f2c5388349272d5a6655a917b15955a5e565951d14855a560c48a0ca16342c41a15691874e5a440c180eb01855a4e2dd8c9f2c09416e340875f23320e9c2d580bf204e51ccab391ab0d5a445c2c9905a837b15ac3a78165037a0c4ab48c3a7222e46ac03c85951eb21f5c7fa505b892e0f8482d568f843e55eab46d2b72a1d5a2e2c0859109215a1e0b792c3003d416e7cf824299f31f2c2b58cf920b655f437283972d0d5a2697b8132a6bf02149af4dcf8ad6373c91556878e3e43bc2b591bf20265094a1c8310a7f316ac1af868127f15a0631086290c562ad4b0b8a28acfb1f341e4567783162a9ab2bc18b1419589e7fd9626aa8355040f4564381aa1c3a915c39b0ad61f24915934ca7d703049f5564180fa081a59dc323062e2ceab1fc5f70c021d3ab1cc4c10185585e27588a8a923177c33f9490ac2713c404294bcac0f19e410f8244abfb1c6c3e150e9816e43a2af6c47f049157ae8318acaa6931a3c9a4556587424d3249ec55d127953ae1cc94eaa5a740ac8129064a56b0e340b5875d069e4e5a80fc08525a52c1e261905690c71d5c38b815b0726407c47d88fd2032211c3b787752aca4ad202cc0590a8e165c3608b0687bb218c1ee55d99faa29a2aebc1e916f200dca0f55c9807a2eea7efc3511fbd3f567ea8a76ab8b40243c855c1826200cc0974d939b26375c1598eae9da335dc7338ecb856e391a6d3ceef1d960aa46d34dd38e2a415a5f0cbe11d76374c1608ed0ab6f0cf409446458b9e19126d1d541142d363e6c782a51b45363e76282bb1b1d2f865f08de3056a3bd2ad9ccaf06a604a2053c57f0b06029aad6c2010c26542aaa0cdc32a820cf473481e51c25550e6e195419a2207c473453fd87a20f4c25c80c2a72b297450780d515991d262a18748984b0d7451a45a18b423092594c5a90ec2) (ReplayFast.packedGroup 6 0x4d128d6d44d2ca207724c1c17513050f9628183e49303260431491ac981b1d5c3ac8c0cae1b1f2c75b565b850e596a615c3211855206e594881aa3db1a5426580d323d9482e314898107f2482aab2c24b2026493c94b8f5901f603d401a80c3267549ee1cc85bb2ac9458e2b2927b178514be297916311d15a96066811e8dc71ca437154d38dfa534aa8ac715063e1cda9fcc07302bd41e6389923f20f254d2641c36101064ef464196a52a2a0cdc0a4821d27f15c2e0a191bcae13030c0758cf0ad1f052414892b09e6725e40b780e9204e46fca6e85431e65541eb47949ca6574caca835217a42e0922b83c62f00c207ea76dc5a71db545ce8b98640ae0b06ec17e570389ce1ce2b80d2730c7d5bfe14c8b5288db1b4c23654d5a9aa04c2b7ec329077d21fea9a887f12e15bee18f910d29095be627391748f4b135c31487a4ad7b112cb5e5255a4aa0dfc88256f78c523a82b7ac4512a6e465a9fed1432789258e2638962926f168c49b52d5a7fa4b52993c6f9264d3f567ef8fd4a78b0e9c9e2532f817e4cbaa68c5a329a144be2ac912eade70b5481b4c2586be30929aec2d926b93f262328fc89ecb1c647b24c3d8be630f29edc2db27b535863e48d60ade3084c55343eb8aca0faab1bc03f2c6d13de8df84f6a10f0e148434e438ad2390aae6c5d52b995bbe1c191049e23172c788450d8e3614326b8c2a31ae124ee2ad893aa7e316dc9f8485586de2152b76c55f0e610f9604d83e4add73fe4171903cadd3449c35456e787521d9a127c24f10315b968b9863e91db1c9c4cc406b8d1e01ac47641738812004c0b956e387465a3267cc69519f15b86958918eaa6f16dc3949536a5cb12b42a852cfa59e4b9412156d9889a5b628c7d027231d58e61e883d32c7141ee3af85a92252534c81f47678ece41eab6fc3611e9e42bab6ed6cf270140161bb90051b6553863ae8375077e2194434885110420d0ca7081faada315ac37d81532ab22ccc0af93a72da15b6e332957b0afe3f6e7ed903eadb313148bb54c7a11e54e21f5c15107d53ebe2d3957b26ce3eba826c693298d231e35c9167118e15cc82656d7a0665232b6ac6210f49572634a95c8ada7411c81953238ac61bec0a9932316655b466ed874ea647556499156cf829605448ea55e98e3e57a2a02c69512da5012b66c6310e9d5b2e64f88b8ad93052c0a056c78976030a841c67121055b162b186f321b546e633c91b8a2c7408c8b156c381864b2a430c5830b2a218286ad0d505d15b063168ea0ad7f56d418956bd819a12f2b5dc5bb24264bb4b51801ead7315f42c58496ad6f163c0c056b583765ace63e94371c095ac61bf96b0a48316ec2b59371248205bc93256b19ec60c5c88256afab6a0c428f8c5ab23e15ab605f91d0ad57185c7b956a987460c3c189829103a258a2b52c14f2d495a9e0368166ad4b0d840d682ee99070d8464156a3a8662352b50d45f003d435686a82e6ab6b154430d95b4ad3f456c35f569d81f653daa06d40d12e15a4e1b78970a48315ac38f96932026573c8498509027a4902b4cc3a302fd3f3e3a68fcf0ea14016802910ea23b190c0f44513a23a144ab4bc1cd04115a56813817d02de423c0944955874e587c0c193bb01d6030c4aa568186c24ab29b3c67f26cd076e0ed8e22ac07053cb015643899e590ab38cf672689587e39383a70625543e1d48991256e030ca87561b8f0e1f5aaf5c727074e25163e089450f8541166a590451c5941fe83f8d4aa9d31ab44ec94e8ab93034cac755b188e6120c2cb557d848257241225211802a4842ab9c24128c20912978c5d525e140ce35180c32065468e8d191c6a9f741248e3546787525a32a19c58f02f94fcea1283109c370c740dd8cb5286e386a9b1cd8526a340dc72b50b1862e42c25a7cb37169d2bce59b8af2a5e3176435450c38d02430a921c0eb29f5481e38d86f90dd240cc3e18285039241227c4c0eb1f1144b631686bca1ef1d1cac450ed8d264dd2865d467020d420e26e86ba9e971a4c67cc0d32c3530ae0dd90cb2a692e86389925492ab46fc2a191cb0106409ca6e8149222e4fcc00f830701c601724a2c75f0fad24a607d8f608f4b0fe48414213842625145068a9712522f141cc90f7136e2f2c56d8a850e2e1d74064836d17422b0434887a511fa23fc4808847119622cc5b38ad915aa4edc97794b3156a14c4538966b051228a40dd830484272b5c4a28a0d152e2e845608c2b15b2569c56a8adb0b3a157426e875d0e2623dc4aa821319f2296a615c945141a2a5c5d08ac10b4a1d646158a850e2a2b54896855d09ba2b6c10988f698572e8456085a5128a283454b892920b22b5455a94330692570a4a7c4570cc9251654b894f128a1f2c75b8a42929f251456a8ba1158213742ce8ad70aba16fc45588432046253c83987c7150a3d2c9784945a6a22b6454b875921da2e8456085a502ea30ac5428385240e2b6c83e871711f6406494a834907860ecc56a894526522b2ca728ab4a40f15ac3e490d915aa1b4c9034c2b952e43b42b58ba115822b642d290931eb2373c8df8ad5156a30ac02f8adb1452156c9db93cb0c5a490a876d0ed26a326dc0c48ad4a1db2b5c56c8ba1158219c42d28ad5212653fc55a4f8f8c56433a343c56b0f964d8c9a8932521da1a1c7c7935f2a4d4b9e9738240aacb))) (q (ReplayFast.packedGroup 6 0x23d65e3834911ea29249ad8a9d14c20dc40c5818d142626f44aa911121262a2c56c8abb0e2a0c7c2cd8b0712ce28ba583c1a30106083c7ec8621160e04c29adc72d11ea5e3455648f5978e1cb4bc6834928f25dd42f2898313fa280c3ac837122222834a68935b11ea050c43691cb2dfa27e2bbad4790aba2f1c396978d031a5e643ac979d2eea26ac4829796aeeb0d244aa972922222a14bba935b11ea050c43691cb2dfa2872bcec31f0e2a24dc8888a5b2f370c7c38a8371248d5e661a489ad2222255454b8a7b2e521b64b7d54798e5a5e348a8872d2f1a2a3c490947914fa5e5e1d3961f2d1e4f140e59626a8f31d641a4871528f226bc88896f118364d6c47588f302860c84459815f144231d404484e5154151e638a875906924444b78935b11d6050c19091cb1441486642188d72a692f9e3d88182978f1cb45e38be72f1a260c5094bc78e5a5e341d48991018648640bf8595178e51e290cc3a903052f9ebcc978d2f2e48642ae834914061d642f28be714020c7c38a836f11d62834034887f166d2f9e1a4872722860e94888975521fa27e45068a07065218bc5f35799af2e062c90c5797af1a4542bcac18b14255e4e5558add2f23062c508489d89fe168c44e496792ce5bf2bc7d21915515e361a4835b14922914523978714715e2eb2689faaf0f1d64bc3855d0b3e212451f9783258e23cc0af88b320ca16fc51e84e9010a2692bc1c6d30db25e0abc4c8d11c091ede50187b715315e1e0a1815326b6084abc2d06514fd31160a18153188a084abc1cedb04255e06504956114155dfe2d288a0aefb03ac0c1577b8d465042bbcd2510d524a1e2e59286aeef1b74b7857739a765dcc752520da41a0c7418f8a2c95db053c576577594f65344542577388ca3a3abb8c7570eba2a72bb7c71f06215db60b58a8eaed70e943b352458c1a5c02475c6d90b46491447592c696232c440df54e18c5a53825f2c7a10f461d5c3ae871717c95da6546908915095d9e0a48140aecb18a453f570fae1e007abb1d2cb29a91126039844891d31c7c4745761864e27e2474d75502c51dc64748770aebf05acade57538c425d4aa6bca7729ae2b8aaf0c9ff06362802a6bc31b15154f464d489bf135a268495a89aaa5a32b9454d838d14212f9e5f38c1a9d4f57849e84aff871a0e2c57f4bed8b9a4b422e2c09f04d63a9a231c75d29ad06fe0df846317d906fe2e281beaebb28849258aa0aeb70e341c98a7aaeb3157c96e4b0984b228120dfc1bf16115d5e562929515355d5616a830eaea71b4c472510da21a5452ab1c6712ac55d4647d90192ac54f1e0748128a0df1d5c38993c720dd5cbe2ac86d90a27168c2894d2d823234b24f4d72f13d142961c089fc9837168ca3f4c1994be2b9434a8ace9827304c60d8c1718323e4e2d186d90ab2429268cc2311f25308e68c8c228197194c06540c79e9e031aba1c2bf1da94b1609092c49a371a8c061974298473c1c68d84111e011b4688186d11e9d302e6118c0aad8f0f441e996c6ae9f003c14c574d9a6639bc08c8d02818f19d4063574b846a41127fbc61904da3fdaba4ce711cb207dc6815747ab0e47927dfc6a70d563d847df4f8d87be3e32ba2cd030222352a8efc75f255934be20584fc99df00dc9ff4ceb99de34bc0888ceaa33700dc4f6843b09f6022c88d955a9e1b371c3ca4dd58ac6159c7cf47998b021e626e3c581233536463068f769a3b160c8ef47b38cba18543d986a49a2713ecaad84fc99fb17dc7df4cf585823c3241dc4e71075079e98b829a83cb079467e8e1883cb07940f38d911ba9079667a81e51a25346668e8f030826346268ec40d081e34726b3cd891b8e0aa46b34d89854e0afc6c44de9ae8a37a467a81f71ba95d16ba281f103e63472ba2ced703ea344a677c10d022e33ba6a0c5031a815d0e1388766ae8328bc53081bb15155cfe3738ffcae7b5c5c556573b8c1a18543a857398b761542059c6c70cc102be01e8045092d000e05780030165421e0ad9086a8230e94a085737811615ac46a573588160fc207ec10901f902c604880b0a237014488d5061887641824f6c43b13d9200e02982031899051e4018146ae6722c446586b8ae6306344d14f95a6424bba626c033024e3132230c4e908c10f660158f9507b1446e092808a93db1834102911a88c313744f640ad881a11842f180ac93db138c4f651a78bf6469a5f5cbeb172606ec5a353c791d64f1ab97d089136d47a625791e8aa6354c4557572dae5a4e0c54f837b14f55cb65478aaf070e29f2b95c0d315495ca6b95972914a20dbc527572b951e294c1c18a7cae3b5c74b95837106fe2a7ab95ca5106ea298a68fcd1f1e295ca61b8837714f54a06b90868f0d222962614d40d150d302e9408c2909b630b25fec4db13e52ebe6058bfd07062ebab93c25915555c961c48a6281ab5c944da80d5134d5c9606780d114b15c8e5088629140d5c86531869315a55c7e56483d71579548e7f9859690bf548c42f571d94a62a3c1c58aaeae37260c507571993062b72b8bcaab0db25bc25f3c6d917cd558e2d29562ae2b26fc601c691134d20dea1a88368cc319843b44bff97fe300c36c8c04ae271834106571195de56d2b10cb9f2c412e663948b98a8af04f497b41b78f9615ac37981b728ae2f82b87c21d0506012c13e4b8f971e) (q (ReplayFast.packedGroup 6 0x492c4d84699ac56409c942436786ea0d241b38a8922225da21b3c3750b3e06343ac871726520b4c18f924685a72ae484989ba837f06fc1698931031a58144df41bf837e0b4e0c58a14837f0d249c18ae5151a24c40c6855d10fe5e6c4df8a311e66298a0dec1bd05a62a3c0dec1bd037e0d9c34c835b06925b441098a370aaa21243ac859f0e2e43cc1c3932911ee240426184d3101a27ec51f8a3d148221c41fe91cc8d330d6cb688213146e15543ac859f0e2e0e1c47b84e9134a244cb02436786b6029c52541bf814e0d9c0df8aaf14fa1d642cf871726522a8484985e486cf029c1a48aaf0eb2167cb968a7d23761c5c47d8901265240644598aa1252a2a8cb7596f118ea13a4a3c41bd86ce0b4c0de4367814e06f41ad82d5148e0d6c51b855d0e261d642cf90f3070e23f466c88f7113e1b64a9a8213142e01a40a9978323ce118216ac35b149506f60de8293a2a22aaa0dec1bd05260b4e1ad8a3885272a3c0dec1bd014e0a4c1ad87590b3e0d2452583870e2e43cc99488fb2032400494a82d3148e157447b84e92f06272a169c35b06920b4ca3f911104250b4e8498b6285270a4c3ac80a70b3e0d2455783870e2e43cc99488fb12024064459929505aa0b4c8498c17168a4444609429386ce1d6405387cd06922abc1c390f311f6240480c88b3252a0b54169829305c30eb474242d58b3e16fc63a855d22223082169c34909d227844f389e32dd627a2149c0e90526154c8df42938e2e167c47b84c3258204bc05f8c0e837b29f41ad8a36814f0a4c56f8293153206f4170871b05260b4c1da8367141e15ac47180a70d32061c16a89b8814f28ac50783730ad624ac3ac83b506922a1cb49831d10ca219c5a8880720325b44af2887126ca2b540668ac30b4653043ba86d30cce1d3c05383ab14ba23443f940a7817e029c09448e3941e1436b158b50837b0b8438d829305a60d242b581bd26462a1c56a836f11c628ac18e969310ce4064a6086d30e9e14347f08a5c8a1b24acb0289b90e3626641d4850d159a135c76f48e3925658144dc856b0e36580c80995e502ce59aca8782e32d762adc52e874f159a139cb6a42e18526238c56e429385a60ed41b382d305260b84bca856b0e360ed45a386990bca46fc16ad0131eb20b8c16a806d0e9e00b41884b478ad60ed42dc818b276617945008a0306de2d1c1d591bf13fa386c59b4b478692280cb688a0d0aaa212450480bf0eb228041b795e50b3e15ac38d978109a616fc45688b7203221b4963877512e21b4c3338b370e9e029ca6e953885270b84169871b26464dbc2b5818d2bca404c0b3814f05c61d3c3109605136e519cb5d89a7174e26d20ded36f0ad61c6c2dc83a72c3e400cbaa82d71fca06f43a780531332074c14984092b12274c2c7919904f206024b3c5710ade5062170c2d311c60b84476c18d13750b8616988e315c6291c17097910b3e0d244aa90931572419445688b7203221b45448a9b14be0dc44b89757145a02fc0d180832e350b8647182d328e65e42169c2d306b62914169835b2f1a0b845e5978a9143284c0c489bc85c30b4c1ad978d24920b843e482e31b9e4c3c8e58da285a70b4c39388ed12ce15ac2f2901311d246fc16a83a527e60b4c2b58727068a1d3a34cc56b074a23a2169c2d31551029e05f933f00f2423c9658455043a029c24b42d3955a23b4490836712ce2d1c59b871b0ad60b4cbcb837907562cdc4688a7d217e294a169c2d3068b0b8c80942d38bca167caf296d10e3615ac1a4874f17262fac30686990d460b4c5028a7d151e5bc4552875902d613fc26988a118ea2a8c45588ad017e201c428901910e20d143ba80cd0422199c0948eb929a92fae5c9856b0e361d3c2f296d10692281453e8a8f2de21d640b5855510922a8c05f9561154a134c63a88ab100e21444388345019a0844adb82809727281453e8385151d0b4e0d782d3208e177a5a3c8ed12ce24f62b5908091db16e45a38727074e587c8ce975505ae2e4cb32976b171606f464f88e511da07440e98293081256244e9858f127a46625c9cb47233a0b5c1d387272eaa238c8a181bd15552d1e4b3936f0e3615ac2dc93872ef62e4cb029789168e2facbcc88d118da390c8098c7702cd5e662b597978e9e0b8c1708fe506a607a2bc4d36f2c0a279438d856b2c06579480981672cd60b8cb5d8c151b321d3cb6a8c1caef74e1c4b3936f0e364c8cb78856b2bca404c0b3814f05c61d3c3108a532d762e9c552538792ce1c6c2b585b90752404c0bf818305c6163c2ca874f0aa21f0c7218fac8a1b51cc4c883a926de1c6c2b584fb0a1a1d3c17182d71fca4ac49c3807f2c51143638d85b924e6143431b850720655c6e7ec8128919b0e0cadd42938c6e23341495665ac3e5c6cb32429385265b5abbac5030ac656d2bb5c7d72bd65c6e5c28906a8f326bc269906315492e9e2698693174d4d6e87f88f49fc306ecbc44bc7aed65dec06142938dd20a4a4b3c8e3155523d62b18fe12071238e4b388e311ea2f1c1a48a5d15be28ac54c832906e20efc433901929a22c1a4b3c72d2f1a23d4471935b125651e44dc818712ce283aa3cc9552e354d6e56f8a8715321c5418f8937160f444456a49678e4e0e9cb4791412c4d238e396978d11ea2aa2412c82511c507ee19090110c5e018446f882303f5) (ReplayFast.packedGroup 6 0x271c0c1534da69a057a9f5c35d27d54be697c918ea8f310142a887b90981519e1b287d71ced50f64ab8914a867409cb11968f2e12527aa16c7250e423d3c3af835d2d022bc43d69506a8474dbc2b583a71799506e28186f326823de43a7511f8e7e447a973d2e70491506683284e30c5a54427e7d62b0e3615ac849875120163f3a793c1832b5e3c9aa06c0eb2cf14fde81385bb2d96327c9205331a66255029f9d32122154e2e63a8f6924dd2efe849864727162efc0f45383830603ac06180832706472a3f5c14f2222057c9a6801521aa1fac2e782a118ed4eee1ce968ca75b130ca6a4bbf806e2efa9c5d0272126057c3238b7903b24e1e005801513114e0e0c1911700823f629a6c1630ad2022c007803721a94c8e3588e94a62f17346ef53138b7632bca199436a5fb207440f804125f94be62dd816f256205f414d80eb0baa1b347a452d786d20f2a960c5d523024372942c5070e324a14b9b51378e3a44da942c56b0dd21c64b3647f38732060c81487f31fe64be2923c39903064adca268057212a40a484e93c926760f0c1e796330f0a0f220dfc399256e49ec94e90930fe606fc6078fbb2ca2059c0af80412836083ca9d829ea4633d5414f4e158a063852295d77f0a56212290bc7c9269948462d58f890a8e42b287bd0f7041d47ee1cc91d586d20f0a8e6c01f234f1424b9c519186ba508a8aecfa3242d414e2c19052a21b5d2c1264809837620220d4c1a905dd41861019060a1af155c86b4b7b86ba2dea86ec35d262d43561ae938a82db5b1c96b413982da04e241dc1091075362615c8d88a1770f0472c50af86ba50f2855c35d285942061d393baa0f341aca7850718e325cfa817c35d215d40761ae90709f4b0d747d242ed86ba0bb2175c35d05d50bbe1ae82ee85d30d7417442e786ba0b9a1b4c35d06d10dae1ae836a86c70d741b1436586ba0d92806c48b234d3d963b08f649c530d747144faf8ba63eba377c35d0ddd40162e696da8cf71f2c33d5001a56e589a0f0d26303c121be151886e930b0d744c2468b85461a2a053c0a7284101ae264806a9fc30dd4a064f9386ba43527a4c50924213b6e01a95949c371c7486e4da38e3a573263bc0a7246130a61a8900498433ca45bd4c17872257222eec5dd2b3101662a580589827078caeb4c0f873253ca5cecb9d24052fae07d80c323a92f961ae868127ee5a025dcc3212e092e4e1c8907896c713a44ab4b47977241925a2c69117c92cde1ae83c2960f570c1aec0a706ba546a57fc45109da4ae485681712d0d23a622884eb1ec244cc474848e93cf191c71b49e38a8a153cb0191d5187658a21b0c0d329d90d76053836106ba062c4fd835d031a029c1b089a5014e278c4ca906b06c2424c4aa8a47146e290c4f38a3c95db166c56dc6292af127a618f910c93cf166c31484e3063e374a4f1c0a706c2269405383610ed61f724e5c71326510d76053835d06c228ea474c03f23f5238eaf296a085c70e343ab85a302b61c5c27f85b305c6457243fc18b13f520261c88e088af3062c501453da5da3d82286d54104ae550a24fca15089306244df435ba1e645f454442d789864b2c098428b93fa06244d341bd86ea2bfa053c1bd15be029c0de82d715c104e6145813885af06f454c81bd05ae0d6c5079719037a0d6c55482d7141e0e341a4850d10fe30a459b42e382b613fc0b5855707f214f42bc8809093e21c216bc1bd15320b5c1ad81bd06922aa41ba8add21122c1a16bc1bd15320d6c2b582d7037a0d2443f95e52026059c0a78aa906ea24ac54391d5281a05f42248a2a85c3160c85542d7837a0b5c54c8a5d232a23ec80c91110eae0d2456a8c1b15b90b5e0de8a99014e0d6c3e982d7037a29741c582e085af5154877871f05c60b5c7f28311173e3d22468d29701f6030c5e2435b86b629140dec8e311a206f4509818b1559238e05381bd15ce06f454e88d1037a238c5568ae326fa2404459900d2222424c56c96831575238e2b58aad125e42ec80648d1837a0d6c52441bfa04e5c2484741bd837a06fc43fc56b014e404c47482e328aa0f043e94699901e290216ac2d5134d0b4ead29064837f06fc0de834905a61a640c5818d22222a6c43f837f07763e4c50689b72c46296a169c1bf037a167c1a4869903160dd40c6911110fe0b4c508487f8b3e06343ab871321124ca4b4d89b685a70b4c4dd90652c4622acad18a5e8d33029c3e681bf0d320d6c8888213148e1b649898cd88fe70e64a6d94f28d3306fc0de80a7052644442cf8aab12425c5caea8cd915425c741b3c56915da5b8a1a2c7cd2ca50b5607d89b4837f06f405381bf076a1f4c54f82d5068a515216ac59f06922b942ae884915920b54817818d11e626fc459906521262af216ac6d30db23b6c56d41bf814e0b5455741bd837a06fc1b387f314f61d5c1a4902106f6240c0c6887f10da25c42b595e502ce1a644d6487f8eae167c1a4871720424ca447d8903203221b4ab1897103164eb450489f913f652e450347f394f61d5c2cf83490e2e40841bd93291206063443682d3063e0efa1b3c0a7153e06fe0de80a7037e0ed43e980a706ce06340c587f314022464b0289aa8fe70d243ac83750b3e062c38b901d281a1fcc99486d3166e464450347f386ea0d242cf818d0eb21c5ca0693290ad657940b386991346)))) (q (q (ReplayFast.packedGroup 6 0x35266a48b011cb62cdcae64d49966e0624666c9a713520c9caa742ff85fe2ed64508ade85ff23aca0787b705fe572c1a391870d462e145da8a0f1c7e27fa5dacbb5031229cc566832701a235225dac9b91c7e26a217fc727281e326c2dc9425176a45bc982856505fe084c2d18ee10712283c4d08a0700c233348324ee185162972666d6f9115d2ed6a07942f0ad20bec9e095b685ff333477095b5064e15946e882130db23c8c8c082db1fde0bfa579d13b25d605f2475d0b911d62bcc5168a2b145e268c50e8a1f1aba167c50d9111166e084c1b680c9074228c44ab889309ca050c511942f269923ae85c88eb14f62a1c48c8a8b135628045da924f0192293c2c195cb2d1a4f24532821309d20c025daca8b0b3e2a244d58919176a2f341d08b6315192ed62cf855d0aca15a41098a7f00c213942df9175115d23ae85c88eb14222b744dd892d12824a5c1ce8b3701f62f3453a8acf0aca0c6426a8bb492832a6c52f8383037625041d08ae521e623f4423926322224c0c53a831905f9498e57290f311fe20cc60b8acf120222cc1c1821318ea137c08a84e5158a563caab8ab892832a6cb6a8a5e91d742e493188eb14262b7c49789bd252e0e7407d95cb179a2b4453b85650ad213541098c7f157523ae19092830e2a1d64475836d073a0e7c4d08a0f142a15746ae859f21f644bc47b89ff0c5e084c26f8a0702a63fe450448eb86424a0c38a83c3069223ac109824b12824a5c92793598b06458a941ca03073a572c9ac5263864242e49318a13137a5d042dd81fb25062aea931d0b928920c84b5a96db06da498cb9f8b8903765acc0fd85650ad2084c8978abcae7f0e844a056db966e5b6c6ae8a4d2dab0e0cb6a56b58e2a26844d3974b13520e0c59b911107425cfc1095449864226b45288a03037616ec0fd8a91250715a4b5950b9a17205d49aa50b9af2e42e40ba92832d06572c992839f0f994a0e2ae818902ea26b44d5862b06425b1ca2495cb073e26fa85cd79702ea42e41d98b3725060c9c1908a64976f0c9c5db55cd864e374285cc5b92172084c2b295cd150e297419096b4ab9b06240ba95cca17305d4ae6855902ea062485c5171aa2245c24a0ca13141e167c4a05799ab0e057a4a0c9a11402283c31584e912815e5e4dd818915b95e56b1e84c0af1b50bca1d8f60ab9b26acae689b8af13150c0b354f58e261b64a7a9164af03395c1998e38aeff167492c577b837607ea87ac34f21e95dae144834f1d895a1e0dd9686aed340cc3e15757925624b448d89191aba24baba7cab71572357453f52d195322a6c53d8a91153a1c542cf8adaa0a34c0c5088ae525a2056c38b905106b535c65438a9914e60a246b852198e2a2b6a6b8cd711c062caeba78b2aa10f297c55c81bb1c1b18b47064b658eba421a586cb65161a0e245be4b65870a2d9285cca87243242e2843c717210d5d566ae8ae4a6b34d6454c574b937a26e494789ac9c833b241998e40adab078cb6a573fa25e26fab8dc38d070e2802b75c1e3151a5bac5315719870e212c298925cae0f269c1c589beae0b5a84527838b15195baeb5096d4a51326fc4dd89ad2c5a4a244d45359935a2a6c54e8a7b14ce1c549ac554f937e0e2caa756db83c62a1c52e969b2dab06ec12a5687ad0e384a717c391175d09567048fb7046a32bc7178e8104aa3532b65ca8b14f60d3c53256879f6e08d465796871c715b1e4de89a1137626b495789a8aa9f26f44df89bb2a9e26a2b50d6a107060e4454f56a194a20e1c531569b950e29741c18a98ad272b7c54c834f14e55a1e75482551aa55a0e5078adf150e2a6453992af15b92ed6109859b2d021b745da568195c60c0454d56798b26160c248823d091d2ed692c8715176959b67619298accb1374504515d80864572b29c69114b957b624f8ae0abab561c0b050e1a1c21cda929c71324a52dae5b58d10a00f11f4af64daf959219c45734d719ae236ba5dac55d176a18ac2df90070e650e4e1ca8393149d553e2ae925ca5074a0c5078a5d15be42e4570884711fa553a941d5d50aba127c14588a125064972b28d65115b94a0e1c89282ab93284454495c914bd59464dd8189142152f626194bd1815589e5968a00a1732a1c50790b914b9575e0c48a12abab27fc0c489a8aba3134c27489b4965b2cb454355cd8aba0a2c638cc712a6957261c790be9a4316943b74cf19a4233c2adbc5b90e4e56d4a074cff99fe049cb6393b0ab130e6c1a39589230d56be8e58083019a5a9c0a5952cab13503c39385b9212646fcac486a32b6915ee2b18167213a1c7c2818397173248ac47c82dd28721d3c2e78ddb0c86390c2bd9632ab470e6c90b549389c61ce25b6c5630e3e46fcae9909d027a0b74b288b6ca24b0f5438f912502cd4476577971129264472816c015205952461ae9490ab330c840dd970695f71e848dd869115f554662d59518ab2b1a44a0c53a5a74a5742abcc14f2a36057aa9dc0cd101d530607c94c0aa3700dc01a82ee8cf715ac33d5511903a33bc0af51c3a38645d2a83c7c707951a1e85d8edc8cf719ec3434da38ad65a9c8df95cf0e3e404c09e922b0622368c0ee54f389ba4afa0d4c14f0351249e0308926a9e31f143af8fcea9db1f5479c54c1880a30eaa4fc69124e951fe2ad88f69667054c37d8b332ab23e8c17749c79ff6) (q (ReplayFast.packedGroup 6 0x2cb40c48dd1153221bc1449362871f1b4c48289b91356269c4d689b129f6167c0ad838f02d6202ca2e89b52b0226a2488c0d511d6283c5008a1114061c546ae891113fd23aebcb80d511d6062454396830e2a2446888889d8426168c44e48eb81aa26e44d5859f2d8e1c54888889d8346084c96086d917b2188444e898491a32ea410948cd8ace44da44ec14319ad226e5868b17161a2e341c78be28af70e34a55453da83229fa249ca5d2ca60e2c85b919485ff0c840dd8f6307222e4cb0688fc85f32ebc7178387171909961cf95ca81ab0bfc06a826524f62702132c0d505fe099417bc35d26aa404c0a18a1d1222287c50d8bc505120f049b1426581aa0bfc1e183cb06da1f249aa90131eb2032401a9355145628bc4d18a1d1222287c5188b430b3e1c5c8dd84e90d224ca495f88ff144614b42aa88cb25f6084c8418a27029614f4512425f962a583caf340d585fe097c38f9013184e49ec2b580d506ba09941cb922b22de04f416e95cf207a15ea132c34904ca29744dc8adf141e2b8454c8b01019e239c348875702d623ec47f88531066596c1a1426591420d742cf8265031227f44ff8a03142a0e2c27486910eb2465418094191202084c50388b327ea16fcb3b8a0a84cb0d741a489ad1342269c4df970713521d640b591952b7623ec42990190686040e155953e81ab0bfc12f871f2026309c93d87d101aa2a645808a5d13722b7c5078ae10eb205ac8ca8691019e23ec47f885310660994133821103720c44143935d06862bbc12081e92d260bdc6b78c9881ab0bfc12f8c2724f61f448098f59006a1c7c2b580d52222084c145849f05f2040c45042f98312280c274899e85ef404c7ac80350e3e15acada96af2e6e390c16c81e88207166caf285af19e2404c7ac8035028615ac4d689a1134e26fcb8a875902d64654a0c88fb11fe24044d88f67113a232c459942f24de112c8418c75003e1b4c4d984c32ba202e447291f51ade124a06acb7311424c2406a818913fa27fc50a919509d20d3c47d88ff2032232ca9f9575247903563ac859f1342269c4df970713525c540b588e7069e506447d89b110a6406489383432a7e040c06a82ab1aa9097e17f825f15be24bc17b824b2692228217bca8b14c20bdc1ae8a77153a0c6446642f794c25d0454582ff137a13a41e183cb06da1f245738f630d2223fc41988cb182e563c130923d0d76062456880cd042218b43338a13157609148098f591ec22bca12fc2ff11d6097c17b82f88d3714341b0c56b2a221d2c3a689d72a4d0bde1ae82f7150e2b8454c8a7306320e1cadd42f786ba092c17b836d0192374434d962685ef23441b0835d2612127c17b8387031227fc34dc3192b750be612f824b11d60bfc1e183cb01920be45438a0f125626e45708a990b6a05ac95a907d2ee229cc47d89012da220341098871113a0334068844b159a1a6c7e597948d375794002856b2026059c01a928505420bd444d81af103a2cec3a7854f209e1a6c2604b3ba23e57ea44dcb7505d10be612580c905f25b4410983610a0315542cf836d26121d6424f8717237623dc48088b309d209ee1b6932925de57444d8827b13650be698482f906c326ac0c48a0085f30bdc0c489ff069e0c6485d42f7934226fc95a89a884bf23ac17f825f06ba15ac28090131eb24c4c45a82f707824cc217bc03526264adc0c18ffb138e03dc9c896a1217d097e17f88eb07860db428088b50ad64c4c12f8a8715c2594c54c81bb1c0e383c6b894e90fb257941508e0084bf22d47ac9013006a15ac989825f13562a343488b4509d223fc48088cb11662d9c35e8c751502188410986f72ab206d40f4425f8b3e22d47ac9013006a15ac2dd81bb2d660c6457d8759167615ac9898e0718d616ecb5985af116a3d64809803509d23524af296d1250a084c150855518ea380c70088ab05f20bdc199943529d220c444d88f706c2097c1fb93e115a5352681b8a791c021a44a748e0e967715ac98985bb137e26a434895e5250a383c15094e91c012bee54f89ad14ce1c5c34884e92da249d42aa8212916b24549a44501abda140445a48eb85fe15ac86c83c70f920e7c6b988eb06ba5444aa048eb96760bfa45ac75715f623ac4fe8a0f116a280257dc757134226ac4d389b90e2e41f42cf8691265223fc4d888331196563c84180cd01aa3d844d948b58b3e13a457d871711ee23f42988555108e22d410983192da227fa475c3931dc2033c34888e711fe20ccac78b2c85ff0bfc51682ff11d635241cc89c09a932cdc5158a2f1346244450f8a1b0aba167caa689c111e641644598a2309ca16fa17fc8eb05fe35241cc96509a930bfc4758add137624b40c48a11212a40a40c1905922c62ae4583821309ca3336b408a7485ff23ac17f93c506890bfe47582ff176a0db41cd87b7072e333450789b915c229740b59165019e240440681790a62352453991110426224ca7a81430c5e058c2b48ab69a930c9c92e4ccd872e0e6c2cf8ccd031227f45b18a14999b15741cb839b06da26fc66691110426224ca7a81430c5e058c2b489b085ff1edc47582ff176a35243e895cb1c7e283c50a89ff0e260c9c9474e3f9c7e2b84539838d064e56ea71fc18913520c9c9444d499a92283c4d089fd142a167c1c5895709be1354272811b1412282c503978d1a69) (ReplayFast.packedGroup 6 0x5e5c59681890f6e1c540ad8ae121e6212c47e88ff1202374444f88cb101a41ac4388213019a034408a84ff0ab22b343ff953507ee270461d81a329ba0b4c00f821d27123bc4120427b9292033c1af8685078605d40679797165a277c0ad89bf135a26e4879875d109615744808dd1116641ac109859b04f631d2342c0cf129205d41af86849293033c3e38eb68a5f558c297884891f313a4a4f48a1a1ba17545ec4845a5822bca27ac671108a4bba06acbb717b60c645fc40cf9142033c4de80d513ee2b7a06ac0cf15be228427a80d51516068ca5f8b331576084c2cd932511d72a743e48ae72ee22dc2450c8eb019e2b7c27a8b07114123ae27a9325019e26f406a8adf0f9a13a40c488eb142513d64a480cf01aa13d456f89bd11f227de93d95d691f32a7457389bd125e2b8c2ae871311420e64845905911f2159455d8a61042613941c58b6e89eb252406780d51b9e13d45da494993ee25240678a8b14ee2a741449351202527de5868949019e03545718a7729ae27dc10987090dba3bd2586c949019e59145da49f78aca24bc4de8a8b15ce2a745da90f302ce23fc4788bcd2496058c03e888d019227dc55d4949961a25242b187c9019e035456f892f137a2a2c5738a9d031243cc50988ff2cd62f1480980c9111a23c455d815113ef052c67c801f24262b424a4c7cd161a033c4fb83c1176a25249ac818293ef2c5c06783c307420e7c4508b27175a2fec4fb8c3128a2302258bc0cf14ed2c3610980cf161a1f2406789bd15162b9c56f8a9d09d20e1cb0a4b0d94ee084c4de8a8b15be2b8ca6b84e91be920de41b822a96031adc7384afb893a40dc0334af397b218fca41931695df18ccab54a25857636b24edc6d926ad23c60398166912b5c1c4d643c795ba0c6cb8c8a98860b4f4caa64265951a2a7cbaa8a78819f09940678305073a5594b3e4265819e03548a180cf04ca0f1a280c2ef027a0ba21e3c0d5019e0c141a3839d252e264495b80f5018658a45e6807d034a15141038f530f850c1606780d5078e0c140e28397071f1c7c1894305878e0e3c06780d5060a00140d183050ad652fc599821309fe168c2808a87141e2b8455b907d0aae23ec9028f672bca0fdc7c982a1298a1b342a84501912a062459b8501140122564d58501166d0c161828511950e283c5708a99256a29ca182d3d109d2167c24f8dd103121d5c5018a0121e65c6c38b828911fa4afc99488470a62281c18280890c7a48d21e3c38f0f9a033cadf83c689272a7c53386db243d0f1e1c787cd264a040a1c7c0d5019e0e7c1e39143166e040a169c149215e479c3698ab70c525bb2081d683020606246e88a03142235745004103ad8e26aa067c10301aa0e3c067927b0689033e288871f112a0b4c5078a5d15c22a6406788e7092623fc0dc88cb2026492c2b58ab70622139c16e915b24790b4e169818913f90b4e2cf924b0312285450182d3140d22564d089b9137e269c2cf88e71202492c459886fa0ca26c2288d6510a2221bc52e8ae11602276a437c59f0aba13a42df88ab204606244fe8a1527c6280a288d651134226e44df89a7072a3364053962c871f040c06a839b078e0e3c27ac39b0dc64674393914112922c1c1e192b724963fec2ca8b81053e173c2ee863f00fa2e6a1c7c38f01aa040c1cd83c70e4e45048018511141e297456e8a99019e0e246a684f5287621bc1ae81a3253121be5398f910db63a0a288c10307360e3c06a83c70a220e6c1e380a68a230e6c1a391870d1a492c274859f0312374450897231406428c47886bc871f26844dc859f02060e6c1e389bb134e400c14389ad02d60e2405389a92c5a0d3c900410381aa040c1c7886f0a222a1c52e8ae11ec623fc4468a250eae24ac8098f592cd6050c03e8073156e33e45669213003e05240a5969314e622541094a2595c20e4456e89db92b624469258ab68a2321bc1c7810301aa167c4888511151a293c53d9195120259ac45997848a23144445a499f89ca4ce2288c4e92d42167c8098f592cd6050c01a8073133e0a8c1ae81a32222579457d82130aaa31d445588ad20463d9c8ca851112625c7cb3688e2933f404c2b5859f206e276c3ab87172652248c5488a6b133e2f324edc931153e29e45e2899f851243d41e08e569223167c437838f0f9a244453d8a8d149e2d8c544491181aa13a42cf93252d42492c734891115ca303455c871728fd24462cf929f063629e45358757265121be1c780d5137226fc4d589a70b3e1d5c38b8391265226c4b3589bf0f9a21bc4dd438f82060e841e3838f150e2b74b4d8e5b06362cdc539438f871e13a406a810307420f1c475c3a112922cdc95b81831ff6160c4ed91632eae084c95096810286453a1c7c10307420f1c4dd89b913560e8459b89ad1aba26a2081c0d5071e57b43ab8103141e28044fe859f0e2e0e449948393a496281a081c38f2bda03541c988eb020606245438a5d2376033c480880d10e22a62081d5ed07261d5c4dc89ab0b3e056c38b91bb265223ec47e89b12032211c04494bf0c7a068c10689a903720c0c18282a5020521be4dc8cd9264a58b21c7c0d512221f2438d8c87071e283c48789a1140e167c27490651162232c3e4930f1ac2188431986bd0d1a53ea1c7c91101aa1f2438d8c8724924c3c6b08633071e4c3c3e49325259a))) (q (q (ReplayFast.packedGroup 6 0x2034b0e8129156e0b8c5a7805f0c5a49b4561408d9256283c57080cf29b60db48df9653212628ac3d08ab711fe18b446588450d7a50049d64005913a084c053856b10e2033c2cd85572ee200148df80d9212628bc530959515750016067889d29b6029caf280050ad65a9c43883c306da0f2c3e487d10426033c40688eb011a02fc05a93b10b5a495c5d848eb81da5b0a046c0cf2c3a04a49aa805f01192036a7280850186537a06cc0cf29b6579400282130ad65a9c1e1836d07961f241d991bf0e3e059c64f909300be33fc00f80d90986535494c940126ba5abc0508c0b0afa476206cc005193e1c7c2b591bf0aaa166cb53814318ea23dc45588ad115e14dc4288f6721fe49bc369874f0c42509420d83111522281c16c80d88aaf166c06794db014e57942b596a707860db41e587c912624ec440687d125965874094935500be0214046c08d0aad203649880cf29b646fc8498a31157a203448a94d5283213b4b90489d842621c40a180cf07860db405383cb0f92368c849889d0a222b7a44ec7c9019e166c44e977112822a2c4758aba9283166c44a897514ca2d6c535489d913a2b9a48ac0cd1262298c5738abd2802167c83284e315a622ac443870e9223138c53f489d8aaa166c53c89531ece22b497790651592584c55e4557819e166c2aa889d0aaa166c55e971f0c5a419427191a085c72b8456f8a0f12562a1c54c8ab72ec6155c17184ed15990236067859b0aaa023444ed771113a14dc38b8a7f0c5a4194271919e913b23dc99484c312465d8a44aca7b16b62a42046c931157a5d8c316906509c613b4457808d15a521c680980a690b355b410e826f04e258e4847480d9b5e2032422cacd156e540c52e480d957a55bc51840a79616029c1e547ff945a51f4ae440d98a020ba49d88287047e0844a1340a78ffe033c084909307864f7405387b1108a4d54323880d0b6a284455c8a5f1f6e0764657862d1c6601246a88e9d2a060362406c0a710b2203471b8a8690b338dc5454845834601a4422480da222084c2cf80cf014e424c4068a7f20ca138c45791c31399203638a889d10b11ffe1e587cd2812203449c87ff122d2036406883b2d0521664f393549077033c53b8a7513fe2994533859f02b605ac38a8385212629ac8328bd115b622ac36c8321100e084c9aa81790aca56ba406d6830fff033c84983c306da1edc5718a1126062a6c55c834f0b3e05ac3ac885920c91ede3db8a8b2d9629ec53f859f0db62e923dbc31b0e2a4b446ae8a132a562aea39ac83b08c22ff44f746878ea6417c14d46859b0e362415d82a51ac516d68438a888aa716a4a34449f8b1a161c93891028893465454d438b8d220e2c74042ffa2064b6a17cca4d232a299a169c56522e103461938e60819f033c1af924d01a10a2e5468a9f2b2229e2068c0d105162b72068c0cf06be0344ae395c301a2033c1af82d30516569c22482f9078603241b6895b122228aa17cc62b05fe24545c48b7d171a2f3417c83210eba154c87d42ff85fe25bc5f1838b12b63e3c5f784d709c23dac2b4942f17e62fc403f889707fa484c3ec955323991126ad38ae081a30a2c0688a0e87271c4c2ae90570ade43ea1adc2a51c990a2e16980d1019e0d7c14593cd0fa20f0c1ce83c306da127c50887130aba13a4501835b257e23f42cc859d0b36227c504821320d61594af097030e6a4ba4503428b8516033c1af95c305a60a2c2248a5f125a13a41c980cf15123d8c48088b318ea084c2b285a920d64c0c0b193c9206e052c2da8a2d1c9a492c478921509f516d64a08a8888930a2c067835f2b860e4c389855d05a60a2c067835f08920f0c1b680c9247e256c2da88fd0426227c888856502c640dc3438685143a492c53f46879436492c5354685863647e434382b11c8d11262ae835f0892084c3428a4f2a6a235c81190f314a11a16389855d09d21a445c9868520d62992224c62b0e2613a42cd85b5129a415a1c9c28b019e0d7cae1828b019e569c572839304262a7c54691110aca29e40b1831b0512597a1c9c28b019e569c5468ae50aba0b4c274835f0b3631d4457889f2a6a2eac5188a790346492c55e8af30c524de42e986671bbd0a2e22482d301a2284406880cf051613a41af87b7078627e41b6895b07251ede7c7838b14051a1631594fd064e43822dac7130aba166c7eb88f889ff0e4447c4449819e0d7ca83849e85a70b4c4dc43958da64372169c0d1019e0d7c16983c3073a2682169c0d1019e0d7c16995c313410b4e169894901a226844dd89a7112a26ac94f89ad0aba45f45c988fd1346227c1ca8213222226a4925831b20d226c21cac0cf0aba26b48be890111664bbc4d9868111fa227c4d38b9313461d741af859b175631d499489a92ba226c40d1889729d20902169c949137d0346067970d01a109ee928822a81a35e5c169827b019e0d7c06887d114ba033c1af87d112922b842bd817512b62adc1ca924b13810e56315817514ba2b841ca90cf12b6130c26b84e1156e2b34561978d0d0211447ae42d3937209ee0c480d1019e25241af87d108921c4c2ae8175051626b42bd923f11fe240446588b325de26cc2d5868104f6270492589b109c618a463a9497042641ac6e8427b8d223e3c88584c32ba226c4bc6913281a31a1413d89490b6a05d4067835f192e) (ReplayFast.packedGroup 6 0x43da12ac253000a0d74067909304aa09e68098da32c5609941e095d329862db2132c71f2c425964a2a4255819e00141a4835d0096094c12a82650eb2424c2cf87cd07920db41cb830514be28449698ab884cb094c06790930b3e012c4988abd0ab6138c83283dd060216f445688af017e084c333901921fe159445c90a121464b8c369912515c90956849859f153e280c54887570ab6419445588ad115e408c80c889f20561dccab1849314a21b7c5498a9b072e084c37b8b6c84a7095456f825504a6012c002835d019e2b845438a9914e624ac87983c711f6203480c88d084ab012c002835d0692033c12a8ae715162a7453b9771070e56f438b90930ae24ca455d4255800a012c067835d0b3e095453c8a6714ca1d5c1c38557212629aa12ac59f000a012c067825306ba4a7484982552e0a09948098f592c5622d481b835305ee0a2cac886910a7909963ac859f04ca5d3c182827884ab167c54f8a7b15221d5c38b96a12651094e1298adf04a6012c002835d0a21094e025800506ba0d241298ae714262a2c54e975f14ed094e002804b06ba0d24067859f04a6299c5328a7913fe2c143ac907d0aae23ec53590192c264a545364253800a0d7406785b504aa0f04b15935506c2094c5cf954084ab033c2da962b000a012c067869b070a1d642da856b2d4e167c9aa82550a5615d40b58a1514021c5c9b4932914165394503452b8eb2033c2cf800500960d741a487b7151a14ac4888a7f0602156c99c93290426212445688af0e2214dc540901921fe4a4447a452b810a584ca208a810a562a0a3dbc2890632517475786d3206e2cac8b04385ae362a341c28a1484ab167c06781d92e0a1edcadd96eb04aa202434881eb283234140428a7e8f6f298c4fe92b5149d1a6e2cf8a9f140629ec3ab88632eb619c444a9613152516d606780050096167c1ae87cd04ca424c1e487570f6e2ae41b6827996b62a22025c04b15be00141ae827900960e6c90b8ae314ee033c8498c9b15763ca427195890aca084c8a78c7f0286472c5174279809600141ae82790742485c06792b705322a2c54e8a7715c649dc1c1929d14c109e60258adf0b6a012c13c962b019d09e6002835d14ee09e406745b5a6aa012c002835d14262a2c54e8a7706320e14add427995c6424c3db404b800a0d741a380cf00961f248e3856b1ac24c3cb9d935f02cd094e34d9354809700141ae83470b72033c025839b272e326ca0791871e521864ac487f30aca094c05d80bf016a16b49198b7b04f2074478b813f003d09e630c80cf06ba1aa413c91cb027a51ba13cc61905f63fbcbcc4253800a0d74067804b19363ca4ac485650e12084c1a3839b230e503c30c87f30e4e424c1a48253228609e409784c30b6a2b74323835d0e122f5c50793051abd16d63238c75115a4064666930518361b643ac8d5f1405094e067835d01aa472c04191412c3a4c0486540d58c322e147f781288097033c849800506ba0d1c0258253073e035404195270f861a8c34f84f31f0e3d4c09840d5819e012c129929d000a0d7484985b512720e7c1a3935501aa1ffc0a18859042615940a5815111391ffe9d387c30d46302c2798e5e8b6b00141ae83490ffe2a6c5628ab905c7156c4244253819e00141ae82532396020c2da8239016a3d4400b938684a7033c849800506ba094c1e083a126aa0b8c06a8e6885c700141ae82e30fff1edc48b883a85c72a241718a5e84a7033c002835d068e51f4422800506ba0d1ca3e80cf2126191c9aa81e916f201e40da85d104a6035444d8e5a84a700141ae834710761edc3ff404b819e424c002835d068e02fc129839f0096020cb0e95270f861a7c13c8f868097033c129956101860e7c94e9093000a0d741a3864726aa012c0a18859042615941f5814b113b5a9c965970e90b300141ae9683000a0d741a4883b0f6e55a43ac8a9a809702fc1ae815f274e01b43e1804b03d2304c116881f04fa049424c4253819e02fc002835d0b6a56cc12983a1108b3fec95b977d0306030c0718bbf145a2cf451545b5819e424c1ae834701065874a9385b507821eec7a98f87201608322dac7c325be5c4c7c34253819e02fc849800506ba0d1c9aa95b30c8e07a46098b79045a544440f8079093206d426184ed0b96173435483cb0426094c1e087bb274e050cb4189cd0b69094e002835d068e1f0ca8f82528797169cb19425384260f2c1299683139a297a1e5c3470db21ffa002c00507960f0c1d087cd10b22112438c4dd1525211606783c3073a0e84b848f59108a57fc975957e90b3033c00283cb07860e843e680bf108b033c1e1839d07425c2480995ff2c0a58acac9957e901b404c0a595fe8aaf2d6c53243dd9b5e2b2454f84dd0b790b8eb43935481b31bec81c40a7827a0c42046d1b90491001643880a7000a142c0a9814b02a2023406787d10ad65a9c1e587c911d6036405a93b127222d5c498891b121e4ad448b40d9819e0f0cb0e88590251023643880050296054c281850b014e15ac06796a707961f241e183b30e3e059c84991bf19fe564c097808d08be169c37b84ed25fa1aac88e900720720b74b578b2f19a60f74631408d89e616dcb57943926ba5222002c213014e15ac06796a710e2050c1e587c907862274af294db000a2a6456f892b0eb24ec404687d12596)) (q (ReplayFast.packedGroup 6 0x29434087290bae09542b285a90a061e0c3bf8ca30136528c2a89525080e052c9d88f44814b1a0411f80a505171a0400287290aca16a428185252c66457413cd4a30b0e1e4cb669630814b09542d487830efe328c2b285032a6e029439485d7294615442cb9525080e028c85442558b524f220a0d50d15a1040e12a8141020641cc002827914662bdc5258a3913f61d740c483e1249626945238a3d29761c4c145427982820e5c0e293e9237e0014bc582558282492c0819073037e095427484e3136109560818279060a095410994eb18ea22ac81183450892297a1a2c10304f20c1412a82130b360d14a1e891a868b040c12a821318ea22ac8118279060a0e6495b8ffb02824a845838143229e0be213cc10320e609e20a0c10320e6050413cc005149505060a0839904f205040818305800a4a5c12a80cd01f61a641094279966e3eea12ad111248d05060a0810320e6001450b8a4b147227ec1c6818907c2269452390930fa228f412a8a328283040c6129073000a0f8413c9093149628e44fd8a47294a28f2081c103000a2922081c005068a28d4081839b166d040e0028141060a084c52581032bb64cd4a9d8a40868b05040028a39060a084c18084e32d090c163b5800523f609e6002978a819f033c50a9725153d05060a0876b000a0da4a10425394d6442c53a4141a4f63104ad18103800a27ec081859f000a28cc52588e7031224044d288b3212659ea081c76b000a0da43e840d18ed6001406883a123a903463b58102819f362c2bd8a0280975c14b508a7a800b001406894b30096001454c8141150e41cc5708add019e0d7cae18a0f27ca23fc44688fd21fe23ec7b380d120d6424c3e88213156e29745c79643158654745664141800a012c56e8a9901a20d7c0678eb720d6424c1e187c70426501c55b836d15c245f43ae88fb11fa4b747b390ff06422e3c515952115850346002970d009600141af80cf1d6e424c53983c30f8e2b7455b836d15c2157c3148a990eba529487d8a0f06360e64543404b81a2012ca59800481a30504025825301a200141af80cf212641ac3e88ab90426297c271830518e9094e0a0804b01a200141af80cf20d60f0ca59821306da2a6c8498a890b361d745ad8ab88097034402580051d6e1f2c53a4141828203440028eb729661f1c57241418096001475b87c714f10346067800506be0504ae1907321260f0c3e8836d01a241ac10983450e26166c2ae82791406094c5034279a0d615741e09521017e1a0413c930504923d047cf86d32d590d162cd8a15157a298c83288ab115a22bc4438f6721fe590c5c78ad32a3a2b22068c00506be033c1e1836d02821f448499073009629e417b859d0b3629b4068821282830d4c2ae800506be033c75b909320d60f0c3e3821306da4a7c2cd81412b8e03241b0834528960e121a2c72d2a420d121b0c59b253e2a3455e906515b622b445783211ece43fc5188b8f2a422b220a0c00506a641ac109859b019e3adc3e3929f06be0f0c1b694db212615741d9836102820f0450194f31411050605f85ab0d02559c0a043c18b3615741c288ab115a22bc8118f6721fe4f945488b8f15250e1683292ef1561050683580bf0b561a0412482451f3e0874b568497298e0b6c172859302810d86002835320d6084c2cd80cf1d6e1f1c94f909312622a3455e8bd115b61b4c1908c8314610d4e002835300960d7c0678eb7212615941e187c706da299c53c8a6b0eba138c2ab920b0b3a29bca8e8a6c86a7012c002835f019e3adc84983c30f8e299c1098a7914d60db43ae859b0aad0d162ae87130c8e0d1434892751222138c71b8a22868b293c71b8a1885ef15743898a4d14d61a44271927484a7138c95f40d1819e0d7c2b285a9017e1a0412491bf05a5012e02580cf01a2409c0028eb70f8e0d7cae39709078603241cc87cb21260db41a282532396020c0a188b905ee084a1a2c0cf21262a2454d8ab90e2e1d7445c828ba652166c10942538aba094c9828ded06360c9c50e40d1819e00141af80d10fa2012c75b87cb21260f0c1b6828b2396020c8df81430aca084c2cd82f71572297c8328305a04a112217bc6dd229e5054a5e84dd2a3a2ac2145c28b1572297c51684e308921a4447f88cb22590a2e2ae930504f21d74a4b976121f509e65288a91143e09562718f8e81a300140678eb70f8e0d7c1e183b300961f2c849836d01a2472c041825515122a6c4968ab90e2e1d74994859d0b362b1410980bf07d6052ca9c4255819e472c0a1909304aa52ec1094255a4c224448a740d1854603442ae930504a61d74a4b95e121f5094e9828a7b1522287c18c84e3072503461518a89153628b418c90508097033c0028eb70f96424c3e38ae5157a138c02591cb237e050c2b2914f0425012e55e8ae50c5228c432380d0800b0954002835d14e60954145804b019e424c1298a0f15c22a6455b94a515b9094e12980cf212600141ae827884ab00141ae825514ee2a741458a1300962b9c12980cf21262aec2ad912304f22b8a12ac00500960a2c129835d0692033c2cf825514ce29e44ff875902d60e348498a6b20ca4ca4455871310a2408c53a834305f20a1c915428b84a6012c002835d019e16ec1cc8c0f2052588caed92b71ff651341e48011068a574c2c78b811f764b2438f8fdd034a) (ReplayFast.packedGroup 6 0x154401a85092d7504760698a330192291c52280d1134a244c38c871f0e3a28dc0c489fb24263d648098bd5006a28e498a811d147a59ac03a8a17003e564457c411d81a628cc0648a470e36292c38889a5148a063451d8a39246e2404459871d0e32244c2ad84e5267231d49798a49148628fc3e586f70de647c2069ca45134a4c2c06880fb07324a5c51d40c9948a269448980c901a6292c08e89fb031a2f2451d411dac9a2912069ca45134a4c2c52280d3146e040c8988a3a81a7032408e8a33147243cc1c38901116629144d2818d01a60e7451d411d948a157406889a5072228e487988fd11fe240444f88cb116613a49779535247a256c51f8a170c42585c51e40d3948a26940688913256e05fc0c1858325da4f241098c7509ca047451e807f1a450326522855d134a032451f84df25e622ac81183991476040c51b80d30656292a069ca45134a4c2c52283991476040c51b855d134a032451f84df25e61f1c52486710d1222c446588ad2032167406883a1132228cc51c93b90eb20e0c3b7872f1dc503265229131019228f452280d31492034444b868d09d628ec0818a370aba26942749337115e22c444f88cb2a6a1af450b86211151034e5228a3b020628dc38a855d01a226943e385ab149623a40c4878313f640f449482131466166c27f40c9948a28ec0818a37134a13940698a490f8e292c0c4862913f628e41c3839312b60c6c0648b371469034e51d8103146e1c542ae859f266e22bc44f9505146a5e0c5e840d1934a29149858a45073228ec08180d31466244c064839714964f34524950f0016388406890010fd50e5e4d280d3148229141cc8a3b1466040c51b8913277628e434784d50eba0e1c4b1955f147e22ac63a83eb1485034e52089a5049629140c489fb01a6291c898839681a72694069839914762f2c93d8a39149628dc3ae86950e2e43cc3ce88ff147a20ccb358c17142d0e668988a44872f26945208a33147628e4522855d09aa040c51b871507060e5c52595a7074229244e38d5d266e28d445691111ece084ca56815e872f13543ae96112309084e1098a3a846f1c548334223884610cc2a84105814a16a42818565130e1c9c11193f5046e0e9c1cc810524ae0e5a095c3051435041611b83a720e617942818565130e088c2d48951014a04141cc80a3046e1ec404e93b5078658cc20f872727ea4dcc0954399820a08dc3d883a50e4e088c9fa856512a202943af82550b52140c4c385b92b3e50d41cc8fd3276a02841e1963326e6059a1cdc39b15861324566439b89a6137455f4399814a16a42b2814b072f148c9b98164846f1d7c8c387270b72088c7e893f50a4215944a880a520e609542d48503130e08dc83d94d320665b74b19903d0bba4dcc20f93b5072e12d41cc439784aa1c9c2dc82231fa21d7c4a880a527ea08dca698521230e40cc2ee93b50a0615944c385a92c66107c9b9907b2dba41cc99d8398846f1d7c8c380a520d616a42dc86a91842400a111c1050f8a15944a880a50ebe41cc12a906b0b52140c4c385b92dca0e5c20283c104461ec425584b10b2e400c11b813f073508de2dc85030ebe16a42cb87c520d6052c92b93b51f2250e4b1985cf1f2e41ac2d4849507d21e1c11b8a3b07ba0f8452284e314790f867838a3d0c52291a1eed20f148a0f24271862907723c721e4ca91069629aa1e3cc0128ca2c6a111c105072e25442818565130e095483980a50f8a10141e082230ebe16a42dc909d0296007c96a93b508b2165c05183c32c6658ec2d48951014a04141cb85030aca261c12a90730f8a10141e08223213a052c00f93b50b721d7c22c859701460f0cb1992d5078e173c7cb84ed0bc90f1e83982550a0615944c38397080a254405281050f8a0f04111909d0296007c9da85b90ebe16a422c859701460f0c3cb8363200a58cc2ef860304850f0e37e86eb0f06116c2ef422384aa140c2b28987080a1d7c05285a912a212dc25684b30d824cec04e948d2b1a149489495250dd61e0ca8e85df044619921e0d5eb074e3eb40c2439b9f2214921ccc12b0bc90e5e2818565130e029420485b90e4e05ce46a8166820b2544052875f20e616a42818565130e1c9c2dc81051fea43445e383970cba1a5c1cc8f4902e50e663af85a90e4e43444a885030aca261c0529073020a2f1c1cb85b907322dec92596ae872f1aa41fe8396873316a43ca8b2924450e5e2b281050bbe2ca4375836321862eca1b0c5a928e90d7e0c58a6886a716ec2f242378b521e0c34083f12c65075e59a8ea8814b02942b2906b0b52140c11b861b0c32074c0eb81cd0c2616ec2dc82d319ee0d4c292814b06be0ec48d6435f800a285a1a9c78519c508de39485d520d60c44a1c909c814b159428180a520f208dc1a992711ead0d4e2818565046e54dc1ac8a171eae081c31a8083139213ec64742378e52074c0e69711142d029639485d50aca41ac2d48503014a08dc29287972872161c145c61b062108de14585b90b7600143948237061e0c440e983b0868b020c2f2430594420d2c50f428b8aca140c30d872906220b740b1427984f23a4474d86b31d3909e613c86b70d6a3a8a13cd3231d250296394906b0b520294169823d039a0a2c188823785ba4272052c681000a1ca412a85650b52140c0528237060a58cc13c948e860b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1600887768cf700449b846758022465a332c011267518ee00892d88bbf004488b45db802218ea2ebc011235d1746008921a8b6b004445c45818022440a2bdc011206115de008908e8aaf004480441558022055229ec0110ddd14ae00890768a430044824418580220612288c0110ce913fe0088f4e89eb00442ef401f8022007a26fc5a313b513262fa839c8493092402544b5896a33d46f344b585720af46fc44ad85462bea255c1bd172a2c72069cd9d01a60af415c8df08927304460a84cf18390016002836487d70fac65f43198926288418c8a7c89270c8c18b8a1c88c727846cc89e488b7370c73482a71cad116659f89f88893112462c8cbb056a3292224c44928ee3192224c2a7058232c21f5cc690582339a1f4cdc31cd20b0475543e18ad61d3a1eecc8921be312a1e9cf292a450f464fa83d109a6135c4f943d193ea27c42748c2c879f31d47b48952878b167c2ae906e878705a4ade43c1a556012a1d9c34b064a44149be43a18b76165a1b4c6851acd0906120804a800b00141b441738e7605ca1cbc5cb25c10766539872d0aba0e8450d83290c56076453c87130e6e235c811937d14cd0766a399093070a4f1432381d9072e38721d0cd6513fd0e7e12c8a07141a2f74504439d8b024af21ccc01124750d7e1af89fe870b01b41c2815e872f2754526438d85ba50e43678796870b004400993868707150c8df40c394ca299c535875d070e155a00ec0111799005e5448a9b21e62b92008c36b0022030c1e88921121e223c7c489251256167400b40118022096448281871241006e7ca9082802300444964017802224b42ae80c307a60f440c689051f1203ac82184c1070a248c34693f280230dac4908383018600441e88f89276500461c180c3079e24ac00b876b124224945ab84dd00221f147478e9907ae13bc491401189ba1dac5ab8c751156408c1c18931071a030c00883d3003a0f4447584c10d1a568448d401792424dbc3e985d10bb61a0c4958b690706030c1e78011003a006c00b8925126224bc26e86711e6e1d5c79884ef1246156c83283d724ce22b49c9891920322374af443938f6213021c6d70927650e0e447836b800a012a122c24500950d8e2298fab091d0cae1958afd17220e045c1432b86560df4645432b96320dfc58942d7869606fe36e96fa836f15748d241b1a1120ef4897415b8e26423208ec5550b3613d2069cdd7058e3b92064c38d08c645f2025c0d3019204740ad8a3b009606c47c1404b86da4a6c0df804a82b7047452580d306ea28e208ec15b13f604745a58a3a8363040c522411d823a034c1b691d482b7047406980c928e628e41b48a3307060dc451b95c314750476069836d01924bfc51d811d13f651cc8c1411d948a034c1b692ff2b05034e48980d3036229140818a37023a28e47108bcb249235840db8a3313f628f40ad880b1482592c3e492d6823b047451e81b7a126032208ec0d3148a040c51b8a4b0e2e06c406489130ab6138c08e80d113f6292433d8a35036e290c2cd93cb147106c65228a4701a6040c2ae8a37036227ec0ad832b14960b5c50b83210c5654d487d839311ae15dc26984dd09c6201c0bc8a41147e542451e42d7948e06c44fd832b1496034c0818a3702b61c542ae82d7146a212c51c42d78192020c06991cb149627ec0818913166e536c03481491486166c51c93cb05ae0eca195c0d3020628dc2ae80c906560e7c51c8a3318e2285c8e5814306d629243ac92af06c628d40348c4514861adc4e6436b9472034c0818a370f8e41b451a9037245d0d8e06980c90aba040c51b832b073e28cc6388a172396050c51c87150b3e1d649578a3500d25e1c6228a430eda335a195c0d3020628dc59b8a350636396a0d8ca4701a6040c51b87150aba032494e81b1023a0e849c1411d823a032452580d10fb9034e52280d3147621fc08ec0c909a613742718a41147e418c51e40d38656292451d80d31496047451a818b13f628e41b1834b06d6291c2ae8325072e28dc1d38ed2872f0d2c14483bf10ca21ac42888b30b7e15c42b7834287235bf48668bb886d70324a398a330ad62d54b1587c5146e285c9899118865728ec0698a4b023a28d42dc80c912261dac1b5818b13f651cc5198a390602290c5cb83a7146e3574523871b2c565dd450b81bb0d15047608e887e84271b4c3b6969e823b0324489960512aa424c5238a39146e28f438a831f023a29248358aed148504762cf893720ae290c3178069142d034e06489130f36034cac189fb0fba581490e8a4681a728ec08e8a3301a61c5c51b80c90316588c4fd40d394760324069855b2d09034e3cd80d101a6032208ec11d146e21fc06482130e260caa109c0c9042603442ae832ba7ee291a109c79b0fba032208eca350f36032438b8317031627ec3ee8c2917be59fa069c7dd10fd03462cf93de81930cac51a80d31466047451b821314960e4438b89a5148a034451e855b0192291c47c91310b36167c51d8a43036e2922195c0d31466047451b821314960e4438b8a4501a228f42ad80c9148e269447c85990b3658045214213934a29140648a47031227ec1099131277e28ea109ca45134a06244fd835d2262032452383c5147504764d28a45020659ba068c0c9148e159c06883fd023a29142db89a5122606244fd8f592026) (q (ReplayFast.packedGroup 6 0x1142ef40db809e036c0ee87b10d0202f40c142518d5a004c0068184817b276405e41dd809e27dc06d414195be474c55440db81b6050205ec0bd0489036e02787a90f62094406d92f10fd6069400781ad053e234c0ee47eb8f62177a128cbe7009d077656f8aa915325ca41a68e6a81b7013c27680eb08a24ae409b81410f521ec40c0858301b5050656f8aa90fda2a6209bc45109da4ae402785ab0ebe484406dc1710fd5013e06d81dd06d604dc027868d24864a04a9888cd0b3e05042788a4b20ca22ac81182510d1e0d9454f87ed869a39da128c0e915a636cc9c08a828283013c3469243250202fc128404f83ba0dac09b814101d2092c084817508be02fc027836513c10946074812e828307740a08ae12ce613b42289043157a138c74c414181b607741b587ed0fea2aa412886ab154a134c0a08f390ab613c4550425189da03aca7b80bf04a105062cf875709a605042df47f581b607741b581370fda0d943fa8a99069a02fc1288f188feb1d5cb8e87a1120222cc1b2859f20ca39dc1a6909315211fb62c18ea924ca1aaa3ecc0bf142d050645590232e3a1e8206dc13715be2b9c06d85830b4e2b640be80cd01d6203c56840db826e0dac57387d906ca036c346868f0281036e3ec80bf01d2092c0ee810902ea117c4f0804f9a763aa46a98003011e1fb43fa80db01ae126c02786a50c32384a3ecc0bf03ba04dc1288ae714c21a4475442518d561f647c488db0806202a09bc1dd026e276c05f86810212117c71c8d3b1d4a000c04887ed1f3a094412586ab0eff4a04754414786ba1a0405f89e30f2216442d5877f0e02125cafc8f9e826f04dc0ee8681045a27144bc41378b560774084845f0d0202fc4ed822d0f221aac4f194350ec2371c3b195f9068208ac7cf80190a161c0414f92811a863c647678dab000604dc01382af028d07761b581dd0082003c3ea856b1129293e535862d1435292e55e868f15652756832856d26e923be4778acd099e2ada477c4e309a62aca466cae10d1e2b320eec7d303ba1f5427885ab0b761a044ea89db11de180c2c584530fa223347bc86a504f1077652585ab149e1f5434080bf13b62a3424b84990b16164c3ea85bb03ba1d1c39f92710aa245e420441ddac5606d42e5817d019a038c074911b03ba2de45188a271456203c5144a8d8b560d7437a879722020e746e3812302f929de29f85071271293e9a087d494973e7c3ea87d314961a0405f962b0f3240bc40f4a4b8de637542d3860308fa58ac40f835d205e1c74008874e9493174c2298674816f02dc0b8954a807b00f401b812c948f187c27a44df95562ab426f8aae948b05248e547eb8b76598400f87eb008a1242521ca091586062c5514a4183d6381a38ec7190e3a160427f8796947f1c7c7b2831103a613d21b0c56b07c223948d8404b86c2012a477c8ef0095154e2a9804a947b584c025408d811a012a51dd679009528e694c804a9237246c0254a37a7d6012a48bc917009528d6973804a9467401c025490f921e012a50bd191009527ee5f2804a8da31b4402549f7a3be012a4fad0af0095226e44d804a93e74b3c025488f911e012a4f8d0ab0095202e405804a93df55f402549e7aae6012a4f2d0c30095278e956804a93c3581c02549dfa0b6012a4edd51d00952756997804a939b4c440254247848e012a4e4ceb9009526164c2804a938f474402542df85be012a4e0d18d00952696a5c804a931354840254975a902012a4b7d3bd00951a26344804a86ab0d5402544ff89fe012a33cc679009519de33b804a847708ec025423d847a012a0d2c1a5009506b60d6804a847308e4025422f845e012a119c23300950306060804a846308c4025422d845a012a10fc21f0095087610e804a8443088402540b98172012a0d1c1a30095090e121804a8cff19fc025467d8cfa012a0d3c1a7009506be0d7804a847f08fc02540b5816a012a05dc0bb0095256e578804a8d031a0402542ff85fe012a05fc0bf009511b64e2846d20a509962b59013237e424c1324953874a45224a8d199074e588c95b818301d64bc414f9002929b156416b44cb899647b429b92fa9293580c0b188f102922fac4a0d45f003d24e634289318fa21d3a497cad70c522ad2496ca9905122a1a495c613288924a64d58289135902f605e85de924b025c0be449f827e435414c40c982d60322008c011093d154e008855285ff004417f492380224712490c0112dc1182e008860a9237004476149198022546248bc0112921245600892ec922700449e1491180224be2487c01128590d9e008836691c70044471490580222bfa47cc01113c523a6008968c8da3004436840c78022031a473c01125e9234600894fa9173004499548b580223cca454c0112dcd22760088fae91370044b6f48958022463a447c0112a5921fe00896f490c70044b71485980225b72425c01123e5211600896ba90770044b674833802258a2406c0112d29202e008936690130044b5447ff802249023f9c011240d1fae00890e88fbb0044ae247d18022413a3e6c01123ad1d9e00887668f9700445cb47c9802237823e3c01113111ede00892c889ef004427b479d802252723bbc0112b391bde00895e28ddf0044b0246c180223fc234dc01117851a66008947a8d17004466e468980224ec232dc0110cb5) (ReplayFast.packedGroup 6 0x240444688b313a90be653c8b071156408c17c4b07a42606349db89a914da03ac276845102fa55fc95c92c3003d137e28084de949317345244b058ebe2542581c2a316b9249e267892695ff0dacb344afd86d65a4257dcbd3047d08961128240929f0c944a74af98c665a5a1d9c37507651c3e267870e95d32554a194a6386d6096251fc36b15d10566036946c8273056409c49c98d9213d243fc5b710fd14360f1850c8da319f43684893840a466a430c36b10c113161eb84c4876f224cb9783b724a525aeb958a52821f030408747db80ba007a08dcd3902363a5a2e3c051073112ae59290a514c5043e0d28248817b02f4684810f19d902f605e84aa89bf2d7457d829709390a3626f96f084371a0424c40079f3a1f6c1468197000e171c10c40938ca2024c10d4057812a015c00f494f862e2a2249ecc911926165a262c4c51e59175e38f856b2d7d12c638f83e089270c9418dc31b14f9115e22b82c1054e32ca22bcc670556315a13bccbd056a316a132cd57021a34f2016c02d1eb209dc19e826484ef3d6449e835d2a220dac1b286f10f021e143c686f3005a15ac11d8def239e15242a693a70fa20ebc58894ef1492165c7b885e50cc6115c4b589c909263c82132cf59127a0d74a88836b06ca1e043c2878d0de600b43a9856b047604dc39e826507560de451f8af329de179484984b111aa09da258cc61195a0a9c65b42778ad63b6c70d85970812155ca1a84b1129d099649e835d2a220dac1b286f10f0a1e3437986e5005a1d4c2b581370bae0ebc5888a3f15e653bc132821f04ed2bdea1a824284cb175c1d78b1104ca09fa579cd691b2528fe6558cb5054e317a13bc4f519a249c2132c60d0aae334432e402d8ad624f41ae836b15e60d9437286f30f0a1e0437890ef06d60d9438f823b06ba404ca1c958726020c44187802d04d228fc13b957b048609947a24af3903a33bc0b2493d86d624f2578caf11cc639441548d7e95e32bc457982a91b021ac46be4af39cc21ac47324af19ca61ac47274ad38aca3f6a546c5210f8529d60c68a2a82273a3c2068e98821f043c67440bd822602f2255cd2d1a9d0cae1b585e4837b0cac25581bd06e20bdc5814a4b868e3fd211dc23b000927fe26d8c1483eb4c1c0fa8db687d33ca4224423b847604dc3c3878b07d1277e2db94b088e3120423849c586ba04fc14c42cb859635ac6fc82c31bb10b2e1658da505823652165c2bf05963baa4d2c283060e0a02469caa505ee282a44ac9a105ee26ba3ffc2f71551124e24982f7112a1ffc2678b20912b138c2698b1e8fff2c8c17b8c1c8feb0bdcb9347b7862e0c9458742f783160bdc85a816b06e61edc0ba83b506922a1c3fa8a5d0ffe2b841d8875d2ba60a1c1a1885311f646523ffc2f7076a0d943db86c1150d1fd617b83b50f6e2a1c38f90b506ca05ac09b83490ad609445708b511eb2424c8df805f156e28ac19194e085ef0bdc56e47b783161edc09b831706922b845b28a988fdb052c00f47b782ea0ed40c582f715ba1edc1b247eb8376579a3dcc68904851ede2b582f1076a430412883aa85ef35945a842518bae436a09bc35d14e604dc1ae81dd86d629a209bc3b5026e0d920ecc9730d1e23fc4469374826f07641ae8a75026e077453c8a67031a26a41ae834927ee58ac5328fe11435077609b817503b20d7453a96c504a1076609b835d05ee29e438981dd069206344d481d924aa020c52680e92afe04c4094888f017e53040e3939d09e50bde09b835d068e06344d4947314ce29341b8895114ca1c540ee855d06ba0d241df886910d6227c459906725de29ac51e8a6c83bb0d740ee832906ba286ca8b8137076a588c84991cb14ce0d94526884b14d6050c1b88a7122d2166c53689df05ee29e209bc18b026d094609b835d06d629a412887b70ffe26a23dbc35d031a29a2128c35d04a229e40ee83b506ca0d748b58a4d0f8a2994b159687143509461ae8a6514ce0ed4538859b0aaa1e6c3ae9267031a130c4d496690ad6409c0b788950aee5a220eec18d1351051e2cf8713201e0eec889413786ba27fa06ad75121e502f66a7810b1a6d02de0ee804f017a068c05b80d50f620e9c1b2813709364bc414d81471cee0d947ea96cb155a5dac547414786ca576473b4137816e013c06a8365074e1ec405e81a303ba04dc07592f115a229bc54a8a8305365daa09bc0bd017e587206ac0bd034a177a05bc0bd034a177c0ee813725e2013c05e81a3068e069c0d287b90f620e9c4f2829b016e038c06e801f134a14249588fad2e721464b15870a816f013c05e81a3068e1ec44f289f7045a02fc05b40bd809e03543af80bd0f6227940a39510817b03540ee86810b5602fc05e835d103e1faa05ec681017e091405e825081ab02fc0ee836501aa091406dc65f204e08aa06ac0db017e0774346804f0cce5a4451e80d519fa1edc5108a2f143e288c2cf8759069a2d1a3dbc7ed155a167c3db47ed86ca1fb42cf941914aa2a4453f834d22111fb655d97411c191edeab78aa083bb51cc02740db809e51cc06d836503ba013c06d835d068e3f3c0ee813725e2013c06d835d068e16ec81380bf13ca28f4300870b0f6e3eb428185650f961ee42a840b7816e1edeabf81290f6e33ba0eec5ab01b6013c3d88787017e07743f5c4970b2605fa0eec04f0f62))) (q (ReplayFast.packedGroup 6 0x43ccade838711fa05a42b8836b108e26bc7a683172dde14c44d388f702fa03ecae8402f935a009c09b834902d656f44d54027935a00bc01389af004e0bdc4d085bb0e3e0d9408189b71a820fdc9a086f30b52158c82a89b910b2506c47289a7232a26c42fa88fd0ab6138c9ad8ad282070bdc4d083750eba26e409b83490b36040c60187a11202240c459886d221e268cb35886e820715ac049c3a3003901969c6815a805f009c09b89af076626ea013c1031371001e003876b004e152429f806506d6065c21a802f103a024a017c027032e10d428191b500ca141c0ca880b008a34641fa881f06d6001c3b586030a9214fc0178619033e29ac0a28c72805f009c032881f032a29ac68c8c730a9207ac188802e83d715240138065032e10d440f836b000e1dac29f819f85b6024a0cbc065004e065468c8c730a0646d4283880b08fa0fd42a3853f088e14143098c7d186631b461c8c9903d6085a0cac0270a06065499f8f1e832b009c0ca8503236a142448d80751e0906560138065103e0d741b580070ed6140c8da86030b1615242be853f1efa125421793ab103a1d3c3eb8197032a39da0cbc5070a061c14672406580ca009c28191b51e3e162c284857d085e01dc48d849480cb01940138503236a141c33c85db011208320cac76d19bd019601381ff008a4eac0d18b72800f1424281800706ba009c0228157236a08e42c5857d0476065424a40078a06009c3018507000e019499f81970e1a1c141728fe4832f009c281933f236a180c2c6850713c61d040cf870a80cb009c28191b50b1614242a3853f032e111c032868104323d72032c0270a06151c29f8197088e46d42848065043301d448d4065800e009c30185070a061c348da8197128e162c2be849514d608c4639806518f1065e0038027085e065c0cfc2e51ed9065e01385091f9a009c0cac42f1ed9051663c8c4b1872326432888ba800f140c01391b50b1a256c1b5853f000e1524049c74f14d9001e013853f000e141c281933f0fb60592003c0270126140c8da858d06d6256c64e8c7d190231e464a82bd046231cc1998bc1180a0d5c0d1885b16820c7400340938cce0dac2c6857d0f2e009c2a4853f190231e465080931efa1d3c3eb4093845e31cc032c3331539009e4498a6905460d7401382e505b20dac0d1809300ca31f46448c8118f2582c5638465187208bc6398333180a2d041ab831d000e216a049cc7d14d2009c172858d0afa0d743cb823118e6065428384ff0c0e1dac0d182d9054632746448c8118f21b0c1e685eb06660d5c42e885b107222f400382f30ca20bc417a8c852c7a3262032c065012631ca032ca69004e0b6403282f1035e0b941ae82a3112632746408c79192a1b0c199823d032e30e43ef8091105a0864325868280cb024c6398065047a3252049c2311929019663e8a69004e0b640d1814504220b7c1ae840b1912320463c8c3900560ccc0cf85052b5a2d3419e8c9918860124619810b012620ac3f48064833f29a41ae8c81004e0b6463c833305ca32740d1836b0a06152429f874f241a2ffa0a2c35d190200be63c833305ea29ea013ca6907b60b6c1ae82a3004e31f46258c89190231e401781a304622004639402794d20f6c16d82a3081629bc639819f1896322463c8c951872009c7e48875100a0512537ca6906ba0f6c0d18c8105b60a8c63e8c4b191229bc63c480186662002537c333005e20061b58a8f143e0c740a2800710010f761b58a8e833f224c0cf43db94d2102c1ee8a6b0546140cb788a97069a068c5148c9d18963224aaa83da94d70d746404a6994ca4ea2449c89314ca162c2be8a6b092e224c29f816116b20224a0f48938b1615f453584970d020dac53484f11126404c53648938a9214fc172816711260f84536c7d7194129ae284942f123529a62c5857d091e08f42484a6580822dca527c4dd09d226ca397cde31bfe1cbc6fe45c3949a140409e849d03b90bb617685c303b925a60a98b3083ef07dc4b44a4d85de019c0ee49a9827a007a4b1d2b7122a060a34ac6952ba222e626b8acc8fb70b64a1c43d189860f447af873481f3101407c84ba8d2b57444dc468f8a8e14243ed4533818629a2233c0330076057a0eec0c303b9094e263846683b31f144fb40c394e63ecc53986951352030c26e84e309a629b4535906314dd030e0618a79068e1a544d4902703b229bc34780eb281a22b4458817d2afe29ac7b388cb0b06163c2c9857704a624143468a6d098246f4202814311724d1453841d98d2a26a40ec8a4d2126258a19ac44d115622dc421888710da40ec1df85390a660cd24eac5550b3631d45d388ad0c423d9ca5349638d2629ac12982f9918a233c44388b321da15b483242538d7a094cb158a4e81871a544d481d9149a0be45328f63120222cc34780c314dd25463e291c921b65cec34b855683b30be45328a6713aa29e487989011166076453789510d1f50345398b0714d5076617c89d514f21a544d48a7301871a3c5338a6521e62404459875d09a6258c63a8a6d14e2011c0618a6b0ada07624ead47312a10be617c895193521a560c68a7285f30be434a8a7914ce0dd4b118183149a03ac34886ab1d011a561a3895085f30be45358a73031a424c4d442f9874e29e4533875d074629341b68a7305f229bc34a934f11fe) (q (ReplayFast.packedGroup 6 0x4c042ec85cf07d6090c115948b07090b0e1618a2085a35db450242cb82a21fb2155c021026e51c415585f306ba1b2484e870a8557008442b8136853f020c952429b93ba26ba10cc5e7103d03265578aab151e032450240aba07a0862010c2cb00421b247d2402186d600841b2405981d255fa010c2cb00420d7402c82ab206e0a6c2ea90850c7d0086168924b05a200841f4836b01560d4c3be87890f0e0b2c14f85d9052e0d8c04dc09b09510d8e2ee836304aa007a2eec1cb00e6081a1b1c30708ce5904a318242860f0d740ab93f9003d0a7e01083e906d602ac3be87890f0e0b2c02c82ab06ba50e414f85250032003c09f83f302c615046d085e5060e17741b184f48bbb1834af587d486c70d8c33180c504850b46055878905960164168813d0bba40b40af45dd859601643c482d1027a4212168c35d053e1754322856902c63dac01a87f92c6902ae055802107d201641b582ab0faa1904323861105a112a63ab8242860f16ec3ea8959248a4662055c36b00420fa43be87890596016415587d50e4e16e41ae80832286081c30983070c7e02ac2b48b7b2dd1112609d88f11235102609d92f6870b1904323856908910b2e09b80050f0a00846da42778a561f0a0dec3850d1101661b583650fbe09dc39f87470e8200841b582ab06ba1e1c3c4877d0f8a0164809813d206e06f492b80970146090a0dec3e90c6617949af948b286206f43448af70b2d01661f4863d0c660d742dd8551059650e481b966727ee102402c817c8813190c0b884050bba01f40b342cb87d216ec2a8863d0c6647940b2962b081201f4165813f02e2007a165c1370b2e4cb4254873505951f7e3a080210fbd190e478840885830a646da427780421d041f490130e8e0aac09b82c104ee112459d8f6b0c850b0643180210e820fa480980050efa1e241b5823b05560d74a1c85d5105611642f2935f18a506f609b83b1037a318465b82c1199d20aea1c85d50c86176439f87471676506c7bc9273260253bca2b882a90c700843a083e920260aac3a3873f0b761124721864287d304dc1ae83e8889304dc1ae85d524e250e4224485dacca283a010c35d13ae008442dcbbb0082057a415c4991ab6152c1fe929280430d744eb8f5900411f6e27d932d09f900861b580210fa90aa65558aa12de22f74551402180420d744eb82a90fb6057a154c02106ba0aac4eb80050f8a0aa40d2829702be04140ab42a986ba5bcc14d85d51eda18fa055c7c3230e591a010c35d13ae0084026c74702cd00861ae82a900822eec10081e3028608e411689d703320dac310882b108204dc18d8e47125a06346988d011c0a38ac0488021009a02aa420c13706360d245558aa9151e29f42ae871505121cdc42082cc8637253c18d8aaa9057256418845e78c7a3e7a232c02b0bce119445f47e986d61f522edc20112550aa600287850bb635dc15481368bb704dc1548e671d9604da22bc2a91da109de22b827685570dac2f985f7055620ac80942ab8bb6216c15582f714222b741ae87d50fd21f5a42dc5db055617cc42cc137064a149c41cc6dd1ccd20b6a5a9091235120ae2e7835d28721f7e6da81368bb72aac15585cf0b9a04dc31087d50fae0414b78882b0bb6288419387de90572aa408296f10b362aac09b86dd0be617dc3108aa120ca138c457914f113e52d415f8dc0900b2b74400ca110fd3063458289ba8fbf04dc5108aab1552156493494b50b36050c47088b30b7e13a487e89ae8a4f0d743ea87d7020a5bc429382f7160a28323b4ca7d1556486455042ab826e17cc2fb835d0b9e0aac7a38db484ef09dc65342ab8be617dc2e782aa894f0dac3eb42c394fa06ec52942ab826e0d7414d84a685530aac16182a91ca90aae6c182ab1ae9149e56a85272de11d5e0518f848e1b09bc13989448e0b23b456e46c3826e29f45558aa924c25bc217ac8731149009e0948ea7004e0bdc17a465f8ad62bba328c9e30d02371a31dc63b1be20ac46e4463b858e0ab4763460788fe08622f5c92327f6007a2b1c5592a6914c6b0484fe8a271d047c6434f831a0d3a282c2df07cb0b9c0ee43db8d8e18ec1dcc0a50e150ed63bc876886af0d5c51040ef82e203bc0be43878a561eea1b4c40700b902860c680a086af29d44d1434f937a02844df433d864229f2199c2e903b9009e01389ea85eb009c4e142f3804e26fa16fc3691b0d065e0cb82df189e0b1462a42df855e0ab462442b393ae1d4210cc5b9068e0f9210bcd03148239620f5c2250363197c3298240833f38c41998e4c832f32a462e82b318a106564d6834d02b70dac4d74147869e2a3a0a2c1b10db20ee40a3410380a2007a050c18b134230dc0508103018626ac6d9890310da0decad44103820644444db4103935636cc48088b306f6167c08189bb063e44ba081cc7509860ed43cd856b2026579400e814f020605f447183ad0b2650bc07c89b1267a26d2081c9150d2902863b583b50f3626b41a68375014244444db8555211226ec80981430a261b4c3e99454814326b41ba834d0eae030c1e289bb0ad6404c7ac871f02863b6c01a956907ee151c02a8863136e269c0a58845003e26d40b89405269e05f44d988fb019a025405085a7203245b42cb95490986199c3cc402f8fa20f82013c9ad0eba009c4dc8137069200bc4d089ab0e2e) (ReplayFast.packedGroup 6 0xc6c38a84e9059a58cc29285650c0e40dc72642cd95525bc43118fb0837b29f45478aa9026e0d24557972d2b7a43cc38b81690ae215d447f817f02fa22341d680cd01f62a9426a84a30a5a4afa06bc36b01562a3c0cd8137069202ec2ef85e7155e035c53e83c315fd035e1b5819b0176177c2f383188157066c1b581bd0f8a06fc05585e701ae0ade05d85de81571f1409b894f06d61e243c2835d06920d0c3828a99150e1c541b783bf10d2227c5d5906915aa2adc2b280aa837f1f1417b878506ba149a0dec19b06d61e1401081bd05fa0bdc15b8a14837b06fc17b819b06ba0b345018469031a0bcc57f816f037911a61b583198f0a008417e42cd83360dac3c28021059a0bf625887d4859b0dd40df82f704720dac0108137056e280418b828921e6179447e8901017e211c4598a4305fa4edc0dc84a1010a11a2154c137069256f40c682a8856f06fc11c8785026e06341798aff138a36d20dfc785004204dc1a48a9915c20dd40df8add09622a1c18b910521e506fe5708a99076604da0cdc7870f0a008409b82430332066c18c81bf056e2a6457082cd09620ecc56e42cd953204dc1a4892d150e0c5c32290f2856f06fc18c878704860dac3c280210fd212c4167818d05e60b3415b42cfae5a0bdc09b83af14020c5c72d42cd81d2203215bc0210f0a12c41b583ad056e177c0209012856f0bdc09b8349142a27f4b588a00837f0c6417b819b0f0e090c3c2835d0f8a0b340df82b7059e20020dfc7c5037e063422b41bf86d604dc1a181bf26c2177a22bc7c506d6035c44a42cd8f8a066409b834915322b741928457125a2a1c166836f107a219c1df44578f8a2b741b5878510b10c660cd8787048606641b58785004204dc1a48aa9151e115c557875d0cde12c4b968a7d2b7a1c5c14490f30ae223ec994883d15420b34b3583188cdf0dac0cc84570fa9191686388fa88af0dac5478aa90f121e1409b83490f8a2aac2ae84572c66041418d8a7d10820a2431482cd154220fc1ef88b325de2a8a22bcaab155204dcb78914f24d2138cbae419b8f0e090c22b819a85530bcc0b48afe83371e140a1836b06ba1f540cd82a905ee149e15b8805059f04dc1928838856f0dac29342a986d61e142928aab0faa1e1c3c48021026e188c73383271442069c8f391431f3e2a841548629092e273446d84531b4e06fc9bf86e309e9066e3c281430a4a06641b581370692191418d819b15562a3c3118a7d17560a2446c883d059d066e09b836b0faa0bdc33782b71532066c501466f85ee04dc1b587d5150e28040cdc34328e65ca40cd42b785ee0dac3ea836f0336035c5fa419b86d6050c3ea87850a4a1e1c3c48021210a3e7c15b8fa10bce066c13c42b7826e05fc4e282b68c8b0dac3ea87850a4a1df409b8ad7150a5bc456a8a9706de595c1a190fd28e60e1455a44578f0a008409b835d02860d8422b4643a74e0f8215bce83056e392a311c1372eee2aaa2f3c36b0f8a06fa2eec0b7230e013a254c4dd13fd035e09b82f71402035c50844a5941a0bdc55344a1940e0bdc5504469939e082c22c425984b2281a1fdd14d074e06121f5c18d151d0e1638a831720ce2b6c46b85990ae215bc2b6859d0b362144443825314a22a4c54b90ed0a06241454a42538696405206bc7150e5a0c5c1f58b770aba062c06b8a072e46138c8338adb11ae237c2b6859d0b36221c3248a09141a159412989fd2ac2282c8fb90e484a743b44ed8a0a81af0fac5bb818b0aba1c5439682a3068e0c5c0428569011e27f41bb80d7141a16a4023838510ba28242ce92ef22be374c45686d30c42220c4ae8797226a0f5433382531415035e0428702811f2434485871504964d4c50584d3011e25fc506408f89a615a42ae81090e2a011c504859d25de457c2268dd3115622b436986d50c46221c441895d07aa094c23486b10cde128425287f707f6023c06b43eb87d6298c50943eb90aa2d245014343929e06344dd89ab0e2a0fac25489b120ce2b6c46b85710ade21444d6892906960d0a254c7d7031a26ac1f589bb0aba15a42549085135a050c1a59261136e25742d7c6d32df512a62ae894f13560fac84289ad02860d2c93089b707be0efc4bd89b287d70dbc4d641bf837e212c0df836d070a2c2455543858fae1e243ea81050aca008409b834905ee1edc5088a0f0aba0cd450392bb1412441c97743358692524c43483be837f0db43eb8785004204dc1a481bf066a0bdc5088a0d064a1b7466389f924965c8c7774335955645440dfc7d5026e0e9c18d81bf15525bc4361859b028642143b441bf8faa0e9c7d0836d2c3604dc1a48385066a29ec54c8a970aba06fa1c2c137063600841a48add15ae166c2aa83bf10d6496c13c4335826e1f541d3831b07523e841b6961b00420d241c283eb150a1b7488a827909860cd21f5c13705120db43ea83a9074e0e142ae831b1f42586c010834904f2130c19a95151ba6259c46b4385826e2a1c4a68ad4866b18a409b8335150a29fc4cb914e866b157409b833505ae24ba19ac7150aba16bc09b831b0042407c87e8a3d0286478c93085bf14b62b04565869306690d96281952e86a74bdc09d8f45265a257a155c2ab06a60b74010845b026d0d8e11d824286a70aac010813717c204f41ae8005047650e4367878f0b52055c01a903728ae)))) (q (q (ReplayFast.packedGroup 6 0x20da122c005048108ee2058340847317cc4e44003800a39ca000c0010fce1fbc00141f59b7a0ab472640c98a9203220ded5d91faa051a09bc0052745035e46a816481630014526408f800a1274199402d800a0922015c0050489009e0fa82cc8043209c92f4005805a0014010835d011e292c11d80b1005604dc849884b02be009c09e957f08b603ac11c804f09e604ca047c36b026e0c6c1f44027804e0d7497b80d702ad001601680b106d65e4c15582bf000a15942d48021011e02948df917321ce27e2047c02b057e159400285a901620dacbc982ab140604dc5028325037a00841ae8a01299e0a241b78ec9066a0ebc1d5808f140d0afe1b59793026e0aac502832500420d7450686dd29520aac1b581372f2606f42ae8a0d140a280c15f8a0106de0b5a15fc35d05560dac09b9793037a15745068a051406019450a83470dba166c192802112a6521c34682bf11a60bcc521977913c90bce263896d24b10afe1558a0d06d628140de9793026e15745018065142a008439380b113b628241cf84dd0ad213bc66d912685570dac4c1979285370dac5554233a3664eda0aec3cb02ad02c60ae80b1046600ac010813706d61794179802d2b720a6c494815f2be23aea119c02b004208cc08b8d108467057411942a987d62a620aec02b02be0dac2f2823b000a08e4010813706ba0574183817d2c9e27943b0943917c1057611c8021026e0b7422d402b868a0dac01582bf04760bd4010813702ba2f842f2813d000a040c183817c82bb0d141b585e50056057404a892482bb0dac01582bf02ba0bd401682ab068a00cc7a282a902de112400f805303d20d5a154c36b00560afc1ae815d003a0bd401682ab068a38a40be805105961c243c0835307525a6413a82a8868b0dac01582bf05ea00cc010813706ba048405f80b50f8e04ec09e957f17c2290c369802d010a5b243fa8a07094a1abc50742bf804239a415f82f50042370a15fc021026e0afc6c242f5847200ae0158233804234ea081c033012a040a015c02b015202c60138362805708ec0108ea5068a02441ae8233103e00dc9ff80a90476008409b864f1d565dcc747802b08ca0bd40584345804e008471c42f58fe21b7c17a4233804e008471c81ff0042384c1ae89d71d42182404881e304763a940cd85e1114e1adc6a98e99024a12bc95384fb08be102c21783d91d1d08b6478801e804f009c2588526804f08b41a2823306d612c422b89d9004d08b625184a1005a08b415581e91eb6115a251c02d045a0aac251852787f6115a251c02d045a08cc1b585e5010604a44ec82ab08ad12861b5802d068a04dc5168a2114620ecc50f434589460d141fdc9d9030609c4a744345868a12c411683fb03d213521fdc345096208b41b584a0868b12c425189d904da1ab4009800d05f60fec1a244d586d611621a2c22d06d60d1410744b1805a08b415544a3804200b4116823b0556066a22bc23b0042066e22b8ea08147028c0cd44a18bca020c10544698ba23dea22bcea50d623aa21f4c0211cd1051e0a38aac87a717542e7858112b50f0e737927d1ce90e8631c860486932bbc2ab433d941a2b540c596f085fb3bd41648d9a85670cf4510402d86ba0bf4016856b0d9243e2016c02d05660d7401083471f9d00b6159856b069200b457f867b02764ac21a4c2b327ee00b2159cf5905fa00143c5802d0566404a016c02d05f90ace2dd82fd0f021e34379835d056633bc2b58021006a2dcc0ab8e1b027655fc2ab85971492198cb2782428633114c05743078b062d7a17ec2b3004251541ae81372b161d2c38c93a7227a3d1c5f042b3a0260acca93800505661c641ae871f1e8e008432f81370106022403e82fd0e9608146da42fd8a9a15241ae873d0de61e342ab878b02ae04ec32e8a4909fa09e2159c0050042321c2b5874d0682197c1ae93410f1a155c3c5878126020acc97b8e2902763d64041829f215a114c27d848e856715ac010874d0f021e2c32f835d0aae1e34643834126823d64041807d05662dcc0ab824306d604ec33183a10bc90bde2f9865a85b339f42068e7885a31bac37e84f4859f2c0473742c185b2262a149c2cb0aca23c211ac5b725c906fe11586ad251506f63ff8a0e81af010412140c98a8e141c52340ab8f6208d471240218042001204dca9906e22972010c36b013600843e282930042026c17b8a0f031a06fc22b4021813602ac108836b0f0a008409b834901ae2a3c55782d1019256f42588a7c81af0dac3ea809b06d61e1401084b1059d026e055822d06d61df43c48785004204dc1ae809b01ae0bf415481bd05810bf6010836b015608b404d80d7075a09a4154c1e9041228745108a2b14620aa450f42cd9a2a49fc67941bd8b7614240b78f550b2e09aca1a419b9fe608aa06bc469013702ac3be80d7026e16ec055822d0f0a0d7404d83a9256e0b0204dc0ab045a1e243c3877d0f0a0fa404d813706ba08aca1a83d31b69035e1d3919913b2060a055c36b01562a3c3c28021026e0d2406b82d1140a17943fa87c509622abcade8a7c81af0dac055819b0f0a008406b81bd09621f541b580210f0a12c455589af155204dc08283a72de2188c7fd92b709d231d4457889f185e28842338306837b02ac1b580d7135e2a3c554819b0f121e141ae813714fa0a240de87c51556) (q (ReplayFast.packedGroup 6 0xa1c1c844d5874e1f2c22cc18d13610c165488ab70aba534447988b311de4cda166c62d09ce32e2095c36b08b20dac1668a1913de04ac5188a2b031a268c26a93f70dde287450d83052d61135651684d511fe232c51589ef031a268c1668a19025628c4348910b261913564f7812b14620b345d08a18859b0dac1668a1d13de28ac22c818d2c46268a166c36b13de28ac50f812b146243cc0c589f911fa227c47d88530e2e0bc41ba875d031a268c4bc80ef0b061654516920d0aba5214369884b059a1f543c9412b945627bc0958a19031627e4a39973082570dac0958458870b1c6c3d886970d3a25ea095c9ef09aa28741bb83851456287c0958a2f0eb206344d186ef143656a4858886502d215d4443817d019a03ac9a58a2682570dac1c287c5132a04ac22444d5870a27bc12585b909aa0e9c5aa8a1f0f9e0dc438185d6870b0dac22c89ef145a092c51593c5143a483438a8377031a268c50f979b145e1d7c4fb8a1b070a4c324fbca2b20d6424c5148aed144527be1b58a208f9f0dac50f8a21069a28ba113c36b0f9e112411389ef090a13cc4c8804d0fa927be11389ef01d204c24f7c36b13dd089e1b5822713df389c4a7c4630cb5089e05f82268953196c2f3840f0fbd089e1b587cf13d6112411389c30952196a113c227024622f43298fc1056d1f3e80689e1129e257c2428e27138613cc09187cf132227ac1138be711791f3e1b5894f0fa61f549a096f107ae1f3c316962b144127ae1b58a5293cf343c2f349e5806600dc01649e386d62ab24f0c36b1541187e1b587810b7650dc1618662880f0dac26b8aa483ab101c0ea861e93bb0dac0de49db9d9a0abc6d449c7843a0e7a17ec2fd057a28924e2c26d0489270e1b58aa29383062c56e499784823ea4a7b43c786d6026c1e3498f89ba138c558425386960c8c258409384a6024c515425386d6094c1d48ae115522a641d18a8721e6240c436836d131e265c5f48532932f0dac1298aa90752252409b856b0fa9263e1b58aa9062e0c7c0618add0ad62522049c25307522b8404989b88ac70dacb7f853284a70dac4028aa881df0dac4bc86ef02d2094c299409386d62aa454c83750eba024c74283a3150e3f848108141069623f4061889f20d603bc56a856315b9024e1b5875d0f362aa43ea87d30ad603bc299834b1fc2024c54340ef86d615ac0778aa90dea57947ac801d2af20e8c00f8beb150e01d40be9021156e224c47f84e70c5a199c9bb498386d6260a4c5ce7d1a0a104473c497f8b021e4a4bdc57b2b1525b67bb824286d34a1c1b482ca87a709e48fa8646805f1a140174005800a0f4a4b3c00520fd0f0e00283c292bf0014611495b800a3c32167c005059d252e002894a832f00140cb45c3800a170a282c0050a0907ae00281ea8ca3001432842ed800a0bb20d8c0050361043e002810e83b300140ec44df800a137a236c00508d90f0600283c092a700144f1494f800a347a38ec0050e39253600289c6926f00144ad438d800a0e32069c00501a512d600284b4809700140254687800a1a1a497c0051605154e002855285ff001417f408d800a0232256c0050959206e002881a925b001451c4919800a2462495c005146924960028a3291ef001488648db800a414a0f3c00503cd234e0029748917f00146f448bd800a411245dc0052e99229e0029744914b00146754895800a27da449c00522012186002886083b700140ed4875800a27ba439c00513cd21be00289e08fbb00143ee4867800a35e2431c0051b1d21760028d9c90b300149594855800a2bea123c005048d211e0028fc6908300146fb41b3800a06ca126c005049920fe002960a907b00147844839800a2702415c00517ed0b7e00282de87db00141f6480d800a4e82402c005273d2006002898e8fff00145b04215800a08523fcc0052635089600282248fef001491c47f5800a36c23f8c00519891e4e00287928fdf001477d47ed800a3bf23f3c0051ded1f7e0028e6c8f9f001478147c7800a3c023cbc0050f2d1e4600287908f2b00143ca47b7800a3c2a3c7c0051ce91e360028f188f17001476c4789800a37aa3c3c0051bc91e160028ebe8f030014640477d800a39aa3b4c00519851d360028ef88e6b00147564719800a3af2382c0051b3d1c0e0028cc08dbf001466446dd800a392236ac0051a2d1b0e0028f068d6f0014738466f800a3b5a331c0051c0d19760028db88cb70014737464f800a34fa322c0051bcd188e0028e168c13001470c4607800a3b52302c0051a65179e0028d028bcb00146a345df800a38f2293c0051c5914460028d54898f001472c44b1800a3b4a252c0051a95128e0028f0e8943001478a449d800a388a232c0051db9116e0028f1a88af00147624449800a39da1f5c0051dfd0fa600285ab0b020f2c3768792879700142c0851121790ee6555862915410d06819834084831144aae4067800a019c24e813d2b9d08fe002823f090a09021cfc005047d0d8e002875f12b61bb437f890f2ed10d76002806686af172c2ea83b886a70aa44d643458c9a093a15dc005068a376415d8de6868b00141629742868314ac4a24335a7165bc2183c0bf06550bd63408244842f001410b42f3a41a0acc55541e5800a0792166ca29145a287c49b8a2e857f0dac3e742ab881613ea124c09f02f6) (ReplayFast.packedGroup 6 0x254c03483ed13863cbc26ac3d72de113163af87f7293112761b5875f0ed6096455591c70d1a076424e86970d3a155c46d9264893b0dac171806907da270c279893b098a307a1bbc2892ec90d4e1a580c282b30dac1a983dd007a01a40ac8a9d153251cc1e28a5114f60c7c1bb846d952a11a631482f920990dde1e28a7b0e2a1d7c075817d15b6160c2c7859d120a2a4a171c36b154905660ac8a98856f139ca1541fb86d604ac16181fa855306b4016415986d601a42ad859f151e00f483286290e5a22bc458889f1196545453d95eb0d1a442a05bc36b0b3e419445888cb09c61a342ad801b0d76270c33380bf016e00b201ec2a928e60ddc01e88ef0552096403482b714b20fe41b58a51069a29742cf87590ab64cdc45690190eea199c0ac82e3016e07aa171c36b14a20d3452e859f0eb2156c99b88ad20321dd496386d3115e43fc0ac878f0d6210541ea903914b60c043778532856f0ddc01e88ef055209643b58069056e156c99b88b111960b8c234834d1faa2a541c88693127622140958a930cce1f62234c55b266e22dc436878f0d262a541b89625150658ac4b8812a85c70ddc12c8069056e167c154868d2832036a15bc36b04b21dac0a0809b007a2b3434983c90f1d05665288a5d14ae0d3417140dbac5604aa01ec2a901d60ddc38d8999007a24d423480eb0ad658ac3bb93132afe04a40ac8688807b0dac01e83770e362664154849d2e52036c74c87b11cf5036e1bb871b133209643b582a901b613b434b82b70f6204da15bc4d508da0adc1cf44d5856e00aa24ec0eb121111b62fe8682807b0aa407583770e362664261846d074e24d40c0816d0d2e05c401e822b01760e7a236c36b00d209641bb845909860aa438d89992e520f24234c0eb2b8255fc96a445986d61dac271814087931df43d88448872f0dac1cf802b034e02dc34142a986ee508c1b58259072e06541a682a8872f0f244d589ad06d60ddc12c89b90b3e01a483288b1119622dc43688ad2032138c2b5871b06de4b1c1cb86d3134e0f84ad486210a663d64abc904d2bca21144da43c986ee0634543806915320dbc27383970792196c27d83770ad61c6c27e846908b21e0411a44698e361ec436f89de88b3114452e955b28b6259a1e4c56b0e361c0c3a684fb13be08d4ad595fc872f1c6c1d4899909f61d321bbc25906ee0dac3b5946686ef0d3454d433b8d261eda12cc25915ba01a438d8adf0f8a472454c833b137215ac4ca80c309ce0d2c25186df13be13ea19dca9916aa2a1c8b58a5d22d62d543e2856b132a58ac061812b26260d2c19d425986d601a40c68377072e26f42b5962b0dde2bf4a398a9d12225d0498980c3037a0964545439786d6063403496c516aa45acb9494f1135a26dc4d589950b36030c83283170696441a1bbcae3137651cc54d8a5f06ee2b3c1e28a89072e15c42ba9065236643b21e2c95516090e5e1b5869312762b14266839711564cf463a856f15ae42c48358532872f0dac1c8812b110e43b42b990b1131214ca1c8c693099a44b4a0c88c50ada221c8764377a04e1d7c075817d2afe060c27185830b1e15dc4828ac50b26163c2dc888f025251e420280a90aca130456b87b108d90c16af2891484c3101403994cc83b709cc6ac865a80d301a44d8830513c101a60ed80691572278455d8a91069a0e4455e8ab70316281cb1586ef28e62bf42b5812b2626030c52a8a7f122206ec12cc289206e188a0edc9e107222af40348ab90e361f1412c8a07270a2d5452a8a7f213658ac1e4812b0376076a12cd51313c101a61b5825907222af4034947314a901a60348ab70aba27841cb80c3078a037407180eb04c229fc1bb8a9107920b5cb7d8ab50da60b2c29243c587222af448489e100d20e5c061832514fe2a441e4957f05120a6439a406986d605d4396839113c22af455d806901d62adc3eb83c5120e2954548979b14fd0f164cc89930d4626321cbcab707222af43af839711de263c2d58f890a8e24121cbc36b13c22adc1c88abd0ebe0e5c333902f156a31d4457889f1156210c2ae947312aa5ca452a8a7f1856521409586d329ba2914449860a872f2adc4f08391157a0e5c55980eb2afe41ac4aa8ab5204e29fc2cd8577063e1c5482b862106f64c121cbcab707222af48359473156a295463a932111090e4655b8397140e27841c88ab90f3611642b593f70cf605bc57f43b7869a128a1cbc18b13c10e4655b818d13620dac55b818b0e5a1e6c50390270faa2a441c88abb069a0a1a1c8c5bb0aba1e6c9be890111664bbc55885ab009e0bd44a983c10b1a25e441b437b8346083a19dc1bb09390ce61a690b326c90986548836b15660edc4558391157a0e9c45888cb116e21b4456883111de0dec55d8b55157257ac34694fd0256098419c914314a90ce61b8880d077d0986346875f074e1c9c55983c92c12450c0d18a55072e0c4c3718371037211a444d826105ea2ad419d83390b622ac21dbcab711de31d455a818d109626c21c8d02312e62a421bdc17500d22ae49fb89b1060b063455b428786d6519a034ca07156e01a41438a7f157a0f14061876b069e44445748ab502860eda143c069157a2adc3b5831f06f644bc1a7884b156901a655b8305156a159426a8a7f031a26c45489473069a35741b78a550186054c03489210256))) (q (q (ReplayFast.packedGroup 6 0x270c84f8a371556579400f40ab80d204ac3168009050e112435b8747278a187a031c36b00d200244f181590eb2009407589af00c6199c23180ab018a04e66e2899e81570dac05589e280c70dac01280eb135e118c0ac800913c61d640348063000602ae0a0859f133e53fc45688b115564064465871b0ede15ac1094063804a018c05580c586d62aa2055c36b0012278c33889c301d6118c0ac80c5050e02ac2998347060257f4b78817b1c2903161b5800913c6167c03481bd0eda02ac55595eb17a21c5453e40ab8ad6580c182406386d6009407589af08c6033400489e300d21a344ec8063028206f44cf81a3116e22c412187fd119602a4885811f21e22aaa031c36b004a12bc075894e804b0dac066800913c601a447782e30e1e221c4559339155100261b5806904b21f1404d8aab037206ac4f580ab001221e4324888711be018c06680250e1e03ac171406382fa0dac12c87c501362aac0dc8a7d0e2a01a42af86290012192446f87310da602ac83484930a6606a487f88c9035627ac2c9816f02e2224c00f866700e6060cbc4839311de0b8c34986b880130dac04d81ab13d601a412c87c51556157c3148009135e118c3d282e300c60314a1a813902de05c435684bd09824f6468983f7123610541ea89cc82731d7c0c087b127e24f62062c0c500c605f2062c36b00c6026c0d589eb04b21f145558069001226bc3d282e308c602ac0dc8a7d0e2a157c314859302de05c406286670f06438c24985330352007c20284bb0d0213f2062c5930b0601a42af862911261b4c39888df11961af434684bd27b2344c17a80af003d018e1b5875f04b21f1404d8aab00d218a40d581b92e5202ac00489eb135e1e941718463004a237c46586bd0d1a1afc333806320962fb464882791cfe05ec3ed406381e2091401581a5018a24542d5850902de42b2012c36b13d601a44d787a505c629f438a855f0c5241a439884930da614cc0d4891503461402004c36b0156026c0d589eb04b21f1455581b914fa1c54034855f0c5205640fd88ef05c60fe4872841500be00941e683d500120334387888b113e41a42498fd9034614ca004c36b00d22aac34983f90c5205f42c1800911ae237c44388cb23ba0eec4e1400986d601a45558a7d0d2655fc0be902707f204240f187150abe18a4834873109261b4c8e585330352224c0a1801f0cce0124aa2916700c6232417c844f0fca04e44bb800883f702ac12c80eb02fa060c2c987b107061302055c36b013606ac4f581b902b25ca412c87c5155629f438a80690abe18a409582c30c8e07ec19090eb015626bc46b88df11c2210c32488cb11662ee4181904d051214e41718533248641ac4e193b721ae307a0d5c36b04b21f1404d8aab037229f4034855f0c52264417183f9035604ac87588df0c9251cc16689ae83570dac04d899105c609643e28aab037229f438a806928e626bc16b868d035614cc249906911be232c49941ab84b21f140dc82d70f5a0ea43af8699035206ac14a883317d64e920d5d0330356437216bc75f07521f0c390899128e613ec04d88ef0372056495b836b030603d453e82a111f214cc41982890f0a06940fa41b986d609643e2809b155601a4af5868d0372264447782d72286288216bc36b13220b8cb1189af29fa21f486441b986d6026c4f582590f8a57ac1d38069155618a40ac83c5135e118c3d282e30372191c7488263895e060a0dcc36b0d1a0f144d79229118a20c43d282e3074e587c0dc868d0306258c06684af00fa119c1338263066222ea04dc36b04b21f140ac8069007a0ddc24e8ad505ae0fb454395eb0d1a0f144dc84e72452233c44084c5013629743d28acd030612bc73d44c59322450c56690c902550fb617892b70ac60fb452e947301250fb6314855f2a2a237c465864911b23d9c8268b8f159a2b0c4b18681146d0b5e01e8069093a18a41bb8ad50abe09643e2815906da0e9c1d487b1150e2974a8a82d711b2237c0618f6710461924465904d159a2e3c56192430d0226e4acc83ed025512761bb803d04b21f143af8805074e0ea43d88069098a22bc44f849c898b138c0c693b718ea26dc5608a5b248611a4565449d80d2138c314855f2a2a2a1463a88af21fe1314542859b00d253fc33383ed093913161b585332a2e52d224eca850b36138c314855f02564834aa38adb0da614dc49b952908290fb60d182250ba62fb45ec43bb817e230a1bbc36b00d200f41bb83ed093a135427185a90a0609643e2875f0b7213cc1dd910b0d7e1a3433395eb0f861e5c81785450dfa545ca29866e8777138c46483bb098913ce034803d06ee0fb424e84d504b21f143af87ef17da012c29591450c7d13562d4836d074e1354835951689ab138c1df8869098b159439c449d87da0ddc034803d0abe127404d84c5074e27a454344c587da127404d877c893b0ea43e5809287db05641a5906b01850dde01e862900d109661b5875f02b201a47fa82592d8a16a480e84c50a661a1c1f6803d069612841bb881a87db0dac53e8aab051218a4766425986d61dac2798259155612741f681d913850fb61b5846300d2117c1f684fd09aa3cb2279c75f1fea01a427986290e5a1314034855f112a0fb479795292a2a238445985751586478c832457587ae4edc56a44f38e5a13143af80690c52) (ReplayFast.packedGroup 6 0xfec17a80070d3642b20cac009092659ac249815b137a0654004812b093a0ea424f8367108e030a24fc9ab06de0c74258449d8e36269c1b883c90f021e3cafa86931369124e4de8195050d119e26184db0155118e139839e889f00dc79f938f0b960c140da436b86d65ca20e0c36b03810d061b5834085e70dac179428d86d60a320a3c36b028d0b0e1b582c286870dac1a1431b86d60c6a159c36b056510561b58a4287db0dac38643eb86d625aa1e6c36b2e7905061b5814086bf0dac1af43c586d65e3a1ddc36b2a610ee61b58b1087630dacb8b43af86d65cb21d6c36b10bd0eae1b5971c872f0dac4a2439386d657aa1c1c36b1f410de61b5837886ef0dac5c5433f86d6210219dc36b12b10c861b59630860b0dac603430386d6205a180c36b1edd0be61b58a7c85af0dac3e9429b86d60ec2144c36b0759096e1b583aa84b30dac1d7420b939e082c095424d8296169c165891b1f31090e2b38e1e844f140c0038f9e84230dac50241fb86d62aba0f3c08500d106f684980088373110c03441ab865206a6925812a833b15fc2c8879482d3155c3c941598e4e449a04dc08900d1005e04d8acf002e0a6c52f8add031a062c4dd8a1101d605f4a068a9b0b06163c2ca8069001224145728ac52b4a4eda052c36b020a02943ea855281370a6c4e0809a81431334890409b802e026c508849b18322b74050800882730dac35594ec8137284404d8add014304e414d409b95ba005c14d8a5f00d20024266855b15ca0dfc04d93750ae615b4637409b910e223445588ff267a15bc9a740179536026c571829b069a0674508815915120dbc0508169002e240c43681a9116a48341df41a9869e2b720b4c29b15360564544836f033a284404d8ae3069a0ea43be40a186d60a6c54d815915120dbc0ce8a1101362b8c1a68add0a66028457283a90fae0faa050c34d2b7a02840b4897882b30a6c56e819d02b228420cec9c105350566b1188ec81370dac04d8aab15ba04e684988ec81370dac5558add01361f54572818b142205642cd859d15ae2b1434087910e0204e20acc36b153601a42718aab031628441ba875d0ab6499c95f8a890e220e8c8c5812b0c8e18b4792409b86d62aac04d979082730dac54d8aab15ca483c1ba83eb07461d4c9818456816f1144055d1f500d100f60f4812a804b5b04095400986d600240ac8069004a00f439687d701560d340a080b72b722a2a05bc62909c60c7c0c68dd3137a166c4258ad881570024012803d0e5a0a1a031d3e713a100961b5815900d200244f1802513d6264447780ab00c602dc554836b0e36264417183f90eb2156c2cf8849266e247c48e89c3115a22bc80c90ff2a921dcc333866d0cd21b4c47a96f117521b5c29981390836017c0ce8a21034648940168501123504e61b585330c4a18b42e48a211022068c43d865c816f0dac4c882e30752278c3ac8141037a156c2cf9337115622b44438f67203202dc09c86210c5a28840d18209041e071c0d4951b0a0220ca0d4c6d30fe61dbc06686b122a504e61b5855b266e22bc87f899105c60fe41d4841b00be067451081a3041e1d0409c419d86d62644171892728e626ba09cc3f90ab64cdc45790ff082a0f5445888cb1156221c38d90dd05de1d940a187c30d1a1ae48ee876d138640e419a40b79ffe1ef43b396f10eca1be40d781e71f2502ae1b5806314fa00944f583a90012278c03487d715561c541438141037a167c5e887670da6173c051c1af21b9018e01293fd13d50096031824b0b7201a4012812b0c5a1adc3c084490c8e1d1c39f861f2b6a587a012c0ab0146199c00489e30ce2270c0878063004a0564143871b016e0e9c8a08184816f0dac299824b14fa5ca414483c90dba56144b340a386d6018c0018025014626bc23184a50cb6389c086860481470dac125806302b2000c29980250012278c0518a7d2e520a2405b82111a4a0cfc25688510da61dc205bc24b117a23dc1268653072e18645ea822681470dac1a383a7233a060491880a3281602fc2ee839e81570dac03181590012278c3ac8069015626bc14380b702722aa205bc1a30cce092c39681eb0012278c33889c3034619b405582a303c6018c012824b126a02dc228955b28b606a40d5819d102a213c196851104b618220d5c5e504b61fd20d4c78b0f12067440a884f065902de1b5846305c613ec19d40ab8012018cb15828680c70dac0048159037a278c03480250282018c0d184e30ab64cdc45888cb115a40642cf824b0eb202ac4d780b7126a06a435f876f0c421b4c45041a98cce19c450b80bf138502ae1b580690012278c012814100c6138c2ad93371162232c45588870b3e06f40848f4b05c606a40d585430a9e02ac3b694ff04262aaa0d5d099097d06a61b584e30d1a1a5c34e910b0d7a2aac310857b17ce1d2a055c36b00d2138c00489e30ab64cdc45588871e960b8c0d188af21fe22b47b3859f0a86153c1fb80ab083618841dc93270e9e1bec37496f1066a3e4c0a185d1034624d424f817c8157150c02f828f02ca050c19a406386d6138c2ad93371162232c45790ff0b3e04acab7912d072219c434682e31386490c8db89af07ee0b32012c36b049600244f18069004a03ac07b80f1135e118c031812b0c5a02ac0a081bd0b3e267c9bc88af0cce19c43b6889f21fe)) (q (ReplayFast.packedGroup 6 0x3c8201dc2450bb2174c01d85090276077c0a68fab09fe0c1424f835e829b176412285d3073e00ec24684ff03be0d7c2d6814d093d077e2e985d9048a0e7c01d813b0a1219542dc847909fe195c2cb81df05d20f420efc245073e00ec09d86550a12195c2dc8597018e174c2ec847909fe01340d8828103be049c1e8cf590b5a053424f828683bf00542e994d903bd00ee2e985d90362091432a804d073e00ec06388eb05020f443448b3900b6071c09584b11fd6009a258c5b90e3635048e392f7004e1d0486e43d1848a17642e984ff07a1129605f839e87a30e7c01d804d018e06c447582810ba60b5c34481c70a1a04aa185c74103ed031e1228679018d0a761d495fc818f09141cf85d90ba6031c32a81b1053a0b5c25395fd07520caa14ec2450cae06c414e941707a23a6214ec04d053a06c42e6827511ce0ebc742429d873e4c6402681b10bb20a04185964f053a215c0ee430b848a0e7c0d8828105d22dac4b7812a809b17642e985cd1226091402681b1073e0ba41408283038a13fc18584a50ad612c416b8750898b127c01944b18ba6176412284ff10160e7c17486570362200c25e82d707363a62252c245002e04ac2ec85d309fe3fac15f90e685d319e4975404d8ba607dca45804d094a3fa2026c1b1073e091402682e90a020bbc4d2803b0bb2174c04a88eb10163d12026d48b0256013424f8244894b07dc09587412a85127e2ec85d309fe277224ec21f048907de107812b004f009c0fb93071a15124e3a08500807b082401e44618e82129a22bc983002d111612d87c0887b15742ac8ad487fb258403441f183e2000a1bace8708223a421b3c99b0fd2511c1a0435f85ae11221a9c44500d10d3e2c085ab0f2d0c063d482d685ab1d7c3cb41f185aa1e3a08bc1170c09042e6828d35021635320b9c02d287e0e7a094c2bf026d0486afe82d6822b04a408a411f974609ac08acea7000d024e32d86b30f1d019e29582be809b131c2f381f10cb900ce033804d022a0cac9f68033012605f412985830b2a01d4004833e812716ec0818e1127324adc214843d223e0c04b9c4067809a0cac0268007023e063461b8115000604ac03380330256024c16787810d6e18ac31686b1002e01a43c7856b00ea109c2a882530e3657ca08fc115000604ac026800700ce00cc09082110b760314274811f00d2022c00493990c5a1fa416b817d0fe215ac0b98892823f00cc02f80a900ea094c066809525d6047c3fd88b118ea5bc41658ff8824301340ba832a80cf001c45386b70d6204845c2878e809b013403341218bce07bc3314067822a000c09588d3024e0b3a026c04d1eb24f3c026c121009a1d0403680b50d1216d4af289d700ce0d7c5394121810a191a026c04d0c8e0d3c09080712afe1a221a7c04d02560d3c2ed8216869f013409581150fd20a1c0f2861321023fa4a85889302f9013639f8747009a0484abf85bb2d461a2208ac115069e30d409581e5009a30fa1a7c353022b04ac019834f186a0454093808500d240341a185f126be40d430886132caa12fc4774115869e30d4003832b02fa12948c98115045208fc32d434f986a0dd4095836727324bac2b486790cfe1a042538781069e1f448938694869f0d3c32d436786ce22fa1a7c65d00a231341a786b686eb048461a835302560d9e0f28f59187d0d4e61a88bf02550d3e0f984c68687196c35b840d0fbd0b5635886b68517110c4af806884a755fc4a0422185c6134c06241ab98e6332c1988768835315ac2a84195805a50741cf407780ee01a20adc3fd00d1030e0df8221209501969258068800f001c0ad89b9069e001c0ad89bf137226b41ba8065136616741a189ad032a01944d9800702b6030c4df89b9031626841a581ab134e50148ca96b1136a24044d588b30e3e404c7ac93b7006a2dccafa806880cb056c4dc806503162682032c15b135a06540328017018606a40d5c00702b60d2c4df875d06ea26e40d589ab0e2e3f84ade812b0ae259ac99480688357599c1d18253025506a62dd800702b626fc4d6819500ca005c2d580c30696269cb8a96b1135615ac38f90131eb200d45b98681071a5dbc1458f3f03d62002032c00702b6065406189bf135a1d741ba89b90aba01949be8325136e23f444f92270da640f4bac8068832b001c0ad89bf135a1d741ba89b920d626dc2cd8195035201a40d589cb002d06ae0d48069000e056c4dc906b136e15542cd832b137e1d741ba86f509c641949949267115614dc4d5888720464decb0487a1232a5c5416a83a322722e642ca8918835306ac83589b703520caa0d5c00702b626e483589b70aaa26fc3ae8375002e06ac87d924b0c5604aa0cac00702b626e44d6906b136e166c19589bf06ea06540d48343802e293c0db41a9800e26fc4dc86f52bca55e4a1788e3003e0334078880f13690656003815b136626e42cd89bf06ea01a42309169036e050c8098016800f001c1954159864a52d2003c9ad137200240ca856906a6005c1a18105072626dc34681a90d2a293c0ac8f61000e276417a41a998ea22c446594fd03510d0e1a98195137200241b3834286a706540ad87c5132a0d4c224434382b626ac4dc8017063e124c0619085069624a41a1903708ad124e835924b136e04ac2cd94f886cf00242b4875f0d2a293c44b8f610b56) (ReplayFast.packedGroup 6 0x15948358a6727920b4c00b855d0e2a0efc369948511c222cc0b1814b1f9a11b4549977f28064edc2618a9503ce056c220446d8d0202fc8ff8497003e164c071817c88cb070423684ee877f16a49e4906b0aca140c2929633206e0efc3af82d5208e012cb9a84f9059d0efe430857285a716a483586f30ab20b4c25641718066054688889dc8067476c54c85670066005c2ae831f050e11243f483bf2df621ac36988b305aa4bbc5494033a3b62a64019818d0ace15942dd85030ab204ac4b8886510d6408c45981710012167c6d99065153e079c38d81610aa20544200825301ba0b2a0b8d6d114ce156417885a92d8a415437993c905a62a7c2b9814b206e0ad438b897d0f46164c0b88289152a1a342f54033953215e454c818d0ae20bc4019856b0ac615645289313025606ec18e8608806715c454b8567153215541788a9f0e2e15ac2b9855902560c742ba800901a2130c232869b006604ba2bac5711532156409582f10ae6165454b85670b3615544b8886b116615d42df893710e115d637a8a67062e131a2b8c571002d15ce0bf817d01d20a222b8ca99152e0c7c0c687150b362b6c2b7c04d0ad3079c0b345638752158a2b3c2f106d60db454c818d0ac703a40c145618106057a18ac727074a5b5c0e286c9062915662b5808302cd14ee0ad84be8a7312940ad80688a6b03ec89c453389620f7c291451180d24e6c22044f987fe07ca084c15b0975022e084808a89e3042469742ab82120aaa099c10909f103fe08480fe8203042408040078266001a097c12f000d04c6098800689df13c400344ed89de001a043c087000d01c6038800683cf079c00340bf817e001a0e0c4ed000d048e0918006824b04940034127824e001a03dc07b000d03b6076800681d303a4003406f80de001a071c0e3000d0396072800681cf039c00340eb81d6001a06ec0dd000d02d605a8006817702ec003406d80da001a03cc079000d0386070800681bf037c00341a9838206a219cc371067109261378248889f152cb5541ff83fe113a0fac1f50cb50f6e1ed91fc8a1b5e0422444fd8e3e20221a7c681069d0d5e1ab920289f716ac4ad43b58d8e0ed2279c681105505e62be8178828f3f7c0a342f78d8e0bda205c6811eb9022e205808a87e7102c1f943ef88160fba223c40b0c8d01a62238068887f10fc0344441888201a2275c4eb00d110b62168068885f10bc03443df87be01a2278c4f100d113be2778068886310c40344427884e01a2211c42300d110862108068883f107c0344087810e01a2040c08100d1135631a806887c70f8c03443e787ce01a2266c63100d110a62148068898b18dc0344437886e01a2212c42500d110d621a8068887710ec034442b885601a221cc43900d110ce219806880e301c4034407580ea01a203fc07f00d112c62b080688803100403443ff87fe01a2252c56700d1127e2ec889c891b100cabb44439bb20a946e5441baa66007a209c41b00be5e221f8c63d00d1020e041800687a339144b642d58b561a0416a43b98ad62542167c58109fe1e5a15dc2cf00050ade3598e64817b02f4096c12d000d07ce2dc87250aa1045e08b85e683bf0c84acf40899f463dac027c039009e180c8da8fa3263e41ac04482d2810b0aec0428d6b05721c12027c039009e3dc48ab843302c5021615d8d94809f00e4027906b07de3b041e8404f9bb60ee433b867d1d8258bc2818565010a0224217812b056e005c02781df0e5e3bb40f98f3483bf0c840ef87e8877300e41dc83d1810a24aa1dcc03907e2173c49781dc86eb36d40ee42b78de624c20dec77b0f3105e62c58227091d03be221806901de05e41ba8d0882f310342098d0681df110c0348e911a16103c74440db856e005a027c00709c2293c5614047900e408c3d0879f0d1a14ec29a81792d7a21da004cadf008e29840048ac709ba16744f1818d000e062c5098a9d06e206f457382d70d22255c793801727ee0a22023c009158e13742ce89e3031a001c0c58a132c4651cc5458ae7153a0ebcbb890f3036e23ec00b885301dd00264f1818b142606340039027001203a4abf8577017e4f1a004c9e30316284c0c68007008e2b44004924301d613b4a80804f07f655fc4cb87b8808f278c530818d000e011c03484690722036c00b404789a6278c530818d000e021487e804709e2050c4ea8ad886bf57947ac9013006a2452004d40d00110cae7ac801685d3068c4ee42b58c761fb43c382b50e3100ee10f803a853f27940928205048a09bc474832a84471c8c14b831083bf14ac111414d872e1fa40eb40d395e63dc406941118222354a063c17500b30424195404d8ad201a201dc39f018e00ec026812702bd01360d880590502031c2e985d9048a0e7c05a880b009a053414f8256829b031c09880598ba6176412284ff00b219540d8839f05d2077c10582750299077e2e685d300b20e7c06380bb11d6091417485d909fe202c01d86550362053413a81df23c231ea0efc5d9048a174c27f839f094e124c10384c4829b1efcafe84a680b3016401d804d0bb20a842824059848a0e7c2e985d909fe031c02681b103be123402c825907720a0c09180ed0299077e284804d048a195432b81df04b216ec95441df848a0e7c2e985d909fe031c02681b10506048c07680e9077212940a6c2d70736))))) (q (q (q (ReplayFast.packedGroup 6 0xbd40ef84eb006606cc300881d0692254c2d58681067e1fa41da85572af6175c23f92f714ca04ec04d844f06a50ed616082f503be13ac01981b30c0220741a489530b561a0419f83ff005611fc04d835286931d8c3b0875f076a0d2438541b385ea1a0400282d5126e1e442bf87e90ec606cc3b181a7127107c60d3802e836707742d5868105ea02bc0da8bbb0b961a940f8834b077606cc71a42c183be219c0ee41df8b561a0431f838d0a66191c0ef89530ec63ca42d586870c7e13ac36486810582162438f87dd0cd30ffc4e9458992a6161c44a8681078216ac38592870be63dcc0cd42c18c7e01320efc63f009a191c3bc863f058211cc2c481df28ae19a4809832085830b042e2c68100590b0632382c10cf62dfc2e2467b858219b432386010c7e1b242c2845309ea0ffc33d873b0aa119ee0f987e88b8b19b432387790c7e13ac2d58681015e125c2cb93ff085a10bc2dd8681005608342e281148cdb16ac340858b044e125a160c6470ef218fc239858903be0b048098f8a8cd33ca4ad845898b1e162409f934712360cec164463f8c8e2dfc31f86470b561a04334858d0ec61d7c1da838d0ea6077433684fb017e0aaca9b887f0aae08e430080170c5212846d482c51bf919b633486470ea61d8c3af83b50c7e1b242ff83cb00221ca44e986170d02066a0efc6f303bd19a632382dd1e52191c99682ab0cd21952335c61919f6250a334c15f0cbb020c67746558d02194e05f802c8c7f191c364856b0c7e1594385463f8c8e18fc3bc85410a7e18045bf86812b6200b231fc56b0a8214fc2d5868107821a1c5248f91002a006400786530be61fe430084fb05ea02fc115819b04da18fa329c3db12a5191e34082d50f22191c2b587e88c8f16ac340838d02c518fe1058209011518c603f863086f7026c1bd463d9d4232843fb953c8127024c00142a981760aa231dd1b507de02ec016463781d204ba31ac91508d118c603a801e8c47087449f461f87e20f82305c07504a50cae02681652d1e0e8c03f832a8617050c4c242ef810604aa0a7c14f035a550c18582ee8c13184c79545e780da3d622f2d5e5003e053c03c815e8bc3404caf2814f17d506beaf2801f138e06bc83089ed043a0a022eec0bf025d176e34083c1112616fe37a87e88a63079c2df4313a14e1a7c39383a50ebe582429896d7062606bc4e245d98dea001449b90dd0ec606bc00889308aff15fc2c887968baf1e0c01545c9843a27c22dfc4ef0a4916d630b899c89cb139456645b187fe01a22d6d4e701fd15e623e97348aef183479541bb94ba06ec543457583ce3d622b9c2e902e515c6122848b073d159e20088d500d100a601482c50dc1026604c893e8a1705240b144f9869a00ca267c02d0be23caa166c62d059a0aac93c86bc897f10fc027806883871a4435e86bb0bc219ac3d0875b04ce23040e14263874e098cb12446988a20422232c0e92701105e01d81a3288d0f761ff8550806700cc54c421580a6022a019c21500650cae03a8832842b06341ee420187be4d020e6c8d50aa2022c211415982b613b425f412387f2133c2af89808067105c7ac8123082e00cc1bd8033002e105c1ee812b0652059c026862f1cc100ce20b93cf024605640a7814907ba00cc53d841712de068c0e585670ae1056620b815e8247299c20b8123025608541ee83231532105c7ac815f02ce005c0a1804d0c5e20b2091ca67082e2a640918159152e07345498f5902ce005c9f7804c839b13e45288a99082e07340e084ef152a11a419541cd882e001a0acc4171f35048e20b8215082e02fc54c8a67039a069443881a707ba00cc53d850b18ea3f14457889f024618841008159002e1c7c7f280a725ed048e1ee8417016a00cc53d8a99041a03bc0e58123003e55fc23244df8aca0b2c0b242159f362a5a0e6c41714ce0f740198a7b040e07dc0e581cd0ae202ec05a8f1f003e137c2f9841703ee15c405f83dd153221c410a8dbd1cbe0ae432d42159eb2549c10a97008ae313e420b892d0229159e05a801e8a4b02fc00344f989f2280c07483dd270200cc53d446588ca280a20bc06d00f2105c0928253140613e654c846583160f7220bc3dd082e299c04181e700da01e42328a98895b02fc205446582560c8c0c58a0304a603acb248a94882f105c1ee445981ba094a20bca99006629ec2bc806d00f25a3c12980dd003d0bc62ff83f2859310042a8417187ee105c0ad414581363d62019ca99031a0bc454c8171152e0b240048033153e05140c58017140615cc2b5869b02ce01e4036825280670b240048a9902e22a5c0198465002e0c7c38a86d9251a52dc0a1845909a5119601982c913ba2a642bc871b0ad62a642ac81672bca158c095807903ce2114528839115290b262568171152e00cc54c84651526134c8b486af276e1b4c16488af14ce227c4fa90130256404400b44d3809a079c0b044659532062c5018033077a12b40b88a970b360bc42d58681017e13e4369852503b2158c00b8a510e2a496423284d322662a52292c5730782404c3f444ad953205c454b855505e2050c2568681017e062c50184f90da649bc7b388d9115a521463a80170986076468e857289f31a0416a88930ae512b60b88a971526050c54c91690add11b6026816682e300cc1788a9902e216a40c583bd1406) (q (ReplayFast.packedGroup 6 0x2dcc0cb805b001607642d586810de61de43a1873b0e82102485681bd091e16140dfc551089e09e20dec4770476165c04d854b00d106ce0cb800b0d02086c205858b0b0a114c2bf856b0aae1cec11d83dc80b7077400581d90b561a04095805b032e06cc279821b037a44cc9809587103e010c19f801f05ea04f40e582a48367016c0ee800b0b561a040d98937071a07c41ce41b380b603045b98197025607740ec85ab0d021bcc3bc874128c2515c20482a505ea42b40e5419780161a044a987910ec61e641ce86f10aae030411d82430fa219a202dc00b0d02415402d89530f221d8c3cc839d0de2155c06082430fa20fcc334405b83ba002c0ec85ab0d02219c02d821b081606f4899881f08a611542bf833f05ea155c378866b010a20f411080af869600ca02dc00b0d02016ca30881f073a24da02dc1dd0016076434082f506ba1d0413c8ff70079002e34081df00b606cc0ee81bf0256065c117881d19de207c328800b03b21d045788ff716f1002e0df812b00b606cc0ee8197045e207c3288017064e18ac2d5868127fe02bc2288319001a002c677881d0c02077c3f4852b06f213bc22382ae832f1a0401681b3037e04ac13d86550402005c0ee83270da60834a4a88df0c921fec46581cf06421de40ef85ab0172030423981970b2e102409d851912360aac3f48631080207cc7f481f6839f130c2758061039e157c05496a5059908360df812b03ba005c19381b30da6130c340949511be232ca7e868d041a13ac223819a841b225401981dd07760d2c2244201837e04ac0ee81b300b6077c7b286f10402254c1e5858d0b0e15ac70d420183b21a043a082a5039613ac31687fe839700cc0e588011fee07a20e5c3bb0d620c8c0e5419783ba2dcc0cb41bf841a005c0df81dd0366016c0ef84c30b561a0410783c112a62254019858d0b0e1d8442b82b10476157c3148dc7017e02e406088370556080428c82c88403005c0ee870b040217cc1a584a085931bf42a986a10022066a158c20f03be06fc0ee820d10ae254c3b0858d036613ac2c483df0dfa14642a9809b07690a9600182b11b9a0a946ee42b180060ae41568eb484f707740ef82de843f4ebc345420f841a06cc0df81df0b561a04016810f017211cc190877903ba0b7c5b9859705261022106c20d03661bc40ef8f65061d08360d986f3037e07740ef85ab0ef21d0416f85c5017e03042048b73041e42b41ba41cf8b561a04155823b245906fe0d9805b0b561a0411786010cda069415884ef059206fc37983f3092e19442c284530e861d042ab861b041906fe15884ef0366180402d822f03ba1b4c2618681002e18a40df8953112a13ec22483db07aa073c8f588fc837f06cc36981dd00b608bc15884ef002e18a433685ab0ef20c843f48757037e1ccc18d9143020a09ea0dfc05b05620c84117866d0b5606cc3bc87570fd213bc1648601022a087c20f833d049206fa19ec1b300b608bc30082b109de0b2426181c10fd2107c08a821f019a238445988d7110e0c8433685ab0ef21d5c0d28681020e539c2b28369092e112c19e917718ea2b3220fc5ab0d024784295823b2cb9087e10f852b07d90b2604182b180b608bc2d586810562125c22882c906eb0aac04d42c98d02016c11785ab0562125c22984510b0a19448ff866d036618041ba804d076a155c27a87e90d8a0b241bcc11507da04021bac05b045e0ac434085ab092e114415542b183ba077c433846f00b608bc33681b30c0216ac28f823b1f9a10ac20f842f02760ac43d38f590fd10da6026856507e50d264ce855085630d244a941b380b606cc158822f103e2532158c1df06e907c640f8db483970d2c33741b3800a077c0ee8db505aa1a043c887e9126e1d8c0f8405b8d020bd402d800505aa24dc3c887630366069c0e54201818a5bc40fd859b0312453c3898957257e08440a189eb06da4ac43e641cb805e1fa20d9c5ab0d020bd402d857f015e06cc0ef8bbb03ba04ac31686b71d3e0ac4727405b8d0221cc2eb836905ea180402d92870e161b141b281cb0b0207744a9820100b606cc0ef868106424c7415583792b610da60e582f50c02016c0d981a507e608040ef85ab0d023d941b487790e821cec1558451092e0774ba3891b0a1242b41bcc9df08122bc21b4c601061f197c1e541cb8ad60bd40d9805b03961804943858100b606cc4a985450a8214fc0ef8681005656c40ee801708121fa431482af06362bc43d8830e839f00cc1d7834b22fa07ea0e5c6010e8a4a1c98e405b8aca1a0402d895d08fe00aa02dc6810b5627cc28181b305ea180437593ff0de6175c05c847f0a460b2c039836900b618fc98e832124e1016e3bc82cb0d0216ac4f981dd0de60bd49ff86eb0a06073c0e581c705a20c6c24f805b1f865ce41bc8a3f196d18fe17a86810b5627cc9ff85d7017211fc29182cb00e6083224fc72b0f5a127a1b4c68112a60f2c2c380110c360da40cd861529cd175e340802a855f365c75982af0cdd080634080bf005506ce0ef81b304021434019420184021fa419084b107be25743bc82f50b5614cc40e85030d02026c0a583b505a2127c22987ad092e0b2448d43b587fe13541a942c185aa1fa43c841b3809a13ac17a81df0b561a0401981b30c020b042dc88590e164a1c1b286c50aa257740b342c18582) (ReplayFast.packedGroup 6 0x11422d8351018a157499b88ad115e3d9c999850f07be5bc2022c1f10112086c384400183e2022400481dd0002005c36d8139094e3aaa000c1390c0601141b481f1103e000404d83f10c3e153c034400183e2207c0fe80010272180c022836907e6425c478824c800304e40fe845f03e20774301804506d2022440f8227047a19e4243847500020fcc84b81190fa2083c7fe89d706060b5c05e94e7068e19942cb41198012005c25386db08b63cec1a884e30189000600481e30136086400b84a70db6046469580011a8908663e8861e8273180c022836903e2022440f8227027208f410f870907e60864ba39571013601a436380bd0a9646f43328020843f147c10d80af1fc9086e28f81fd07be07c40ee8089002e4f6c90184a71f1a18a44ed8448827307c404481391fda1c249ed81f103fa02bc301804506d2207c8f7821b0172087a10dcd1d043609ea09cc1390476404a09cc1f1103e180c02283690271083e3a5882905ad07f60f8881f0c0601141b497350273026c0b3408980160222057c1f1103e020c02c8603008a07c440f809b2e6a0fcc2d38073040a020c1b482270b760074129816302f620ec28f814b0526246c1cc891508aa00ac05785970cf211f41a39281126204e20f8c0f3236a054c30180452e6a12c40b141eb9f7200ca038c63701d202d4abf813100e2007a0dec4cd09e9067e00984588253207416d92b082371d3c210855081e7068c18280450c06089c1b4820f054a07ac1ef842f03ce01d4079881d029207c448d81cd08aa102c24a867902361f442958129079903ce15281eb00ea10d40f3842f07be068c079891b2026180c0228369060a089c0e687110256017c0cc8017087a18ac0cf81fd2d1e0aba079c045054a07ac21181e7085e0f7c02f860306d2068c1828227033203cc0e690130e2204ac00b843d0c5607f4179872906561c8c19d898707d231dc22f8309052218d435581bc83fb07f4412873681e7068c15281eb025610d40f3842f01e6190c00b819f8c56260c74884e9141d03ce15281eb03ce083c217803305b607c422a840b092a08c428682d701e6067c32d42b3883214b420e41eb8c0601140f542b18d6e1db474f42af86520aca152c603008a0da40b3427bad92007a11cc4010835083e2d58603008a169c1f98487091211ec0f8820f03ce086e015809f0179083e0048033041a0b5c079802b0cb6027c10e834d08d20fac6a740f389d2135c0a08acd08d203cc0ad80f122aa0f1c1e4420d9d3213a40a0844883e3180c02283690a1607c2100c4e703eb18b474841f18c0601141b481670c6207ae88883f280cf1f4403341df89d222e20ecc9e71a19073ea7380fc8397002c4ee41bf930608420dec3ab00663a04940815b22aa295c1c58ac883671b2c330417982f200ca090c121094d069e25382d7094a1e9a08ccd451a56046479d41799c820cc41978e3a82af34ec08c8d10821f069c0164093821e18340494123a34e007a087c00b13ba0aea049c00b13ba024a07cc34b0c0d02be26884e4805f314c7f3400b80161a0401780f9021e09e40ab8123015e07aa0abc6810581048e340800b021e09e430b802f002e016c78985ab250e0f7c2998519087d02be340800b021e09e415d805b01f200bc0028601015e16042748953070639ec09186c91c9a0cbc019412381f21a04005810f04f20014017801700b63c4c2d584f502461c2a002c5ab000a0b5435382ce82470f7c8c440af8d02002c08782bb03ba02bc062408589ce08ec042410f8246016c0ee800b0d0206fc08784d50c1a139c049835b032d043e0ee8123037a03e40df8867034e002c3408179021e00bc2d5834f0b0206cc9288157027650a4856831b0d52065a0dfc123037a069c02d802f001606fc27384d5069e06cc7c541bf837a0774017800b0cb6397c18d82bd1d2e3e2c1ab81b2837b1a0402d80f903ba00bc00585ab005a06f405c84e7107232340fa8c8f0cb636f42f986c9058a4c7438592710a3235ea0dec02f01f202e42d586811072048c00584d50366494411241b38b561a041688f8d2311048e07c802f0d0221d4a238123017208aa091c00b0d02086c40f802c81f300bc34082c100b600bc00b81dd00161a0407c812b10e60c9c3158033024606cc2f98fbd032d06ce15d8e910696101a091c45107a61a841398fe91e2611a207cc02f002e077400585ab0d0206cc18d832522860d5c0e281230b6e114489980f9091e246c2ff85090cea04fc188830d0a9e49aa091c1fb005e005c00585ab0d020b8c0de845324a2123c1ef83d5024506f635282790be61f2411c831083671a04369805b005e005c0ee800b0b5606cc1ce848f08a2114c0de86210e66238445981970be6254c30690d305a2272418a87b1006606fc5a9818d150d06fe20396f118ea03120decf13013606e20d9c68100163dd401785ff06ca002c340819705ee18344a9931d1f1a0c8421884210e161b142a841979cc60adc72f405b80161a04256857f017e016c32e802c80b7002c292402f80b6065c01786f1001607642d586810ad606cc2c585850b22164c2288453033a0cfc3e885ab0d0206fa0d9d0550b561a04205848f01820fcc04d8fe4805f077400289370ec61a141b0802e832f016c0ee85ab0d02065c0028937071a1d8c017c02f034e36d20cbc1b30182))) (q (ReplayFast.packedGroup 6 0x7c064810b85b65d9a069c57d0b161242064c0bf10aa0c140388098816702fc10280068133215400f829524e2202a04bc0c509c602dc1104095817e024e0f88498811f044c750406fa1a6183468d8f2b0e8201bc4d496d2811318341028f2a80e32354a73812c80a73a3474e840d1d29010e6468c910d6a3262017c40501ce12ea013cac3016e2b32009c00f0002004c01080270072025c4e74027801e008413c802700e200bc2dc82d703ad00be0008021002607a4007802703fa00bc00980430baa074c0f182430112014ca2c4043801e07f400981e3005e090c013800100761f4402184f50a0e1542021c5470c3a010a013c02100260004013402f8002004c0108cf7001e07f41b4800f004207f400981e3005e175404381d30c36022600085090a060d5408f4087800207a2038c681009d00be0108013000200bc0f440438aa2073421193732e6a03b4a7b402f801e008413c801303c607f4000803b09ea00bc2a787232a16095c5c380bc805f00040078013004233dc0fe803b09ea078c283827903fa05340eb8269094e1fa408f839f0dd64c7c85385290a2e20ba010c013001e07f4000803b008601c40108ddb1f8a021c27a808f0a06078c01740878086003c0fe80211f8a140c6ed801303c600043098af51e210086038801303c6111c038801303c6003c0fe8641084210d421880010ae201c4021801303c6003c0fe861316d61fa4010836680e3010c00781fd000200ec03885030a0e0fcc0de40718002004c00781fd008601c4043808916d61d040f28af500761f44121809307e6046a049c5a72c02072a044c00f03fa004c0218071010e000401d81e3086a4cfc281808909ea0d6478840898baa3caa043c001007615c410e8243001e184c134826b09ea021c029933f003e052c3739040810f02f405f88e900b101c6021800f03fa090c00980010076376c7e297350a0613343e884f50dce0004629811a8087004c0f1800f03fa000401f80390086025c0498b6b06ce1d040584021843a09bc34781f28027003c0fe80010076004c010827f050a04ac03882070072376c21a933f0b8e021c2e185030a3e0464044863324060c1405982e6811313d47c6851320e101c60098094804301c400980010256081c00781fd0002022404c804f0042065204cc5030b76003c0fe800100765a7404a808724e24dcc27a9739011f1b14366808e812b000401e4089807216ec00781fd000200ec08f933f07e63f1410e8279019210cc2118077090e11d4340801f02de0222038c013001e07f4038812b012a00e41f9809a812b00041058093060e3632049c00f000200b4049839e80e3004c0078001025601c404a857104de0c1c05e4095800201c4007809504de024c04c8130812b0e7c140803f012a24fc07280a7a75e007a049c22904de02f2038c00f03fa00e40389735013501c60008071073e0874016800f03fa00ec01e8039010e024c92b80d304b21f240538073003d034e28185b90a5623544138155068d024e04385a70a0640fc04982590b721414059d2711391024e34083a50f920c440598fe31392209c57c8305240501c600781fd000200ec0108571091611dc1378279097a01c4043c5150a2e02c2038c3df0172122c281800f00e209643e483111fc6021c039891a810f029c8ac8297012613d2038c5b90a5623549388348804300e400781fd2e6a4bac04386230501004e00781fd0002025c010827504d20e7c2b8973500e204ac0438013127d01c6000800f012e00840388275001e000404b8269001e00041cf80d300b202d2069c5710b820e7a04bc03f0072015e1cf826b0179008603881c5001e07f4000803b025607240e384f5043e00840858057043a025c183801f027a3f14069815503b9015e08f8283275e015a085c00f040609e4245822925d60a0a010c0010076072427a8507038e00b41cf821d012e495c19b802103ba042c42e4021860a14f4010410b83ba277434080d2812f02c44e48af307c901c60e2800f03fa000401d812b039213d40858269073e15c403880b5012e1b1c113409784ea09a41cf803f03fa15c4b9a853b023e072427a85070b7606cc04b4227839213d4367808e80e300fcb9a800f127e01c2085c00f000223a401f8039073e09ac085812c843f000436786c7056a0cca0e2c00f03fa000401d836d025607140e483af043314ac54641fd8bf617d413c41d193d61a4c1714097807e24fc04b845c8367146c28e80b0823f09141fa839e8223047c1cf400f801e10b4217800103ed003e000800f022206cc1224111801e000401f839e801f044400781b30002249401681fd07de049c9d74111822200e401f821900022494016811509e209740768f7e8223086408880010366007c4928099005a5cd48a381270b9a173c2ff820b0456074415082ec843713c415580f72ab5004e00680130435086600682188437094c02c42198366000410c80b5005908660d981fc8223010c0d9811103fb00044928098822300040fe9637022107f602181b303e3000401641b38bf615e209cc3ad042104662ff82f12e6a1c040054099805a091401f809882031bec178409f813e01440804111824e07da057c1111a2102262a885970f6a06ca000c001015e3d62022c9dd0891000600084c303fa07c4044800903ba0f5400b86db094e) (q (ReplayFast.packedGroup 6 0x18b4037c0410d6e0ef4730404185c603141c889ea8073005401284ef0ab2005c253862905d2128200cce8f1a22104475040158082005405f886f004a07042778009003218348698039005a08fc26785f1043a346c136931d0e82081c058807b00dd00e6020800900321a3405f8621004a070427784c30bee15dc0d181dd00e200ac33386b9119e22cc99c80c5159a0d441fc803922cd01c60128041001200644f68015017e09cc08a4041804a003c05f84ef129a016c34086f5005a068c2234019802a02fc4378025001e0704277876b0032371c016802b0bee0874020852b0f860e1c134826f094e01c404489d70229022605f8015005a00940d182a90256085c03681ae80e31dac4ee80538bce1792020c0330bee1dac31084c305ae014c02089dd069a1db418281a307763d0c2238f2b19c21d1493840198ed6188401281c109de130c333801905ae0104029c78d026e0eea020c0330ed605041a6933907765cca00cc5f1002a02fc437802509de16e4295801900821d0402986330d0a29dc10c8521208e11c41d483a5027e3f8c2e4829880a717c43048f2b0baa014c49781dd29924372029c2310502039406f81250bca216a020c5f1017e0054437852b070e2344308856b13a500662f886670ed6130c00b84a7088e4c741c388a9282217541a381a3078a00cc3ac93390b3e22b480c83950edd00563108025038213bc26180150cce1a0404880090d7e233c459933914ba2b3434981410f1d005600a8025001e02fc6e381c109de00b401585f71b22010418281a3088e3cac2e985d50c2201c43a08747126e0bac09094350456125c00c857d28260a82020c025038202fc0158d91005a00540078dc709de016c020818f00a501c68e3877e80a700b44eb81dd00563644029874702c9014e8e3844905fa4a044a388631de5010600481dd0bee005c2538089088d0056012800f017e371c0e084ef00a6002432985f7008200ac6c8807103ba2eec00a8017094e022698e86db20162e749408f42802b01045dd8a65004a003c0e084ef0c6601143a087470e7e0c0c0ae8015069101c601281c1017e003c6e380530ca600ac6c885f709de068c2238f2b0c1e184403887bb0efd01c6012800f017e00ac6e38121286a125c02bc57d0351014e012800f017e253402d82e5005900e62b688c6804b00e401280bf00ae0254029877f29ee0384000808c80a7009401c80bf00ae024c00080888073009405f80c900ae126404a80391ade023a01cc025012a00e402b8053019e3a1201cc039004a015c038829a8113032c6b7803c80e3009405f805700a61aac12380eb0481014e012809500ae1dfc07594f6807302fc24c867f004a032402b809500e235bc00382051e563aa430891552501009605f8025011204bc003803900a600040b94089817e022402b892d025d022605f80d3093217f411880890bba02fc06c8025000e03742dc81070f62129c05983c3040a1d1c59d40b380a217944ee40899476009429280370302014e02880dd256e007a012c0bf01b200240648057004a014c0968033125a022400089eb13fa0d341b986d50e9a103c3f34089812619fc33c80d9125a0004b4582770952000400489dd069a068c10885770712262a029c0bf012619fc33c802501b20024064805700a60e7c000968b04ee00cc04480b313d608441c482d91cf502ce000834d0685014e05f80930cfe19e4295802500ae030c0974025819202fc02981070166075c08c8083004904664ec812c816702fc049867f0cf214ac06480570166111c2bb91a30889041e05f80930cfe19e406c80c9073e0004b45838700e215dc0d1804480e300040474053817e03643d884a70f5e1eac2dc80090192015c08c811f073e000403883c300a6026627c81d080e302fc1cf800101a6024c33380c900ae18843a0874700e202640838455092216649bc8a5d159a540c5074099817e0e7c00080d300e228ec049812d2a9600dc1028098823f02fc04980571f0204ba08cc0bf01261ec402b94f71f0202fc04991550806202c2a3854329ee03840738057073e001c01b81ff003e088c12d40d98d02024a064c0bf015b079c0034097802e129c873409585ae1fa4256805b0d021bd42bf40918c1a391202bc05708be02fc04a809701920004118828b015a1f1c36185df0c9e178c04883d90c5a0bba056c6b70fbe181429380910159032608c83c2812f047c00980bf012a1a04004867f019221bc3e8866700ae00cc4ee8759069a0364b7885a30282025c2aa9337115a406446e83e0823f025434080c913ba02fc33f886f0fa2015c08f869f0af60f8208fc0bf012a19fc064886f0fa21a0402b82d71bdd0466231812e8193177407680cd0192005c02b80950d02129c0048b35078a260c2cf8a0b014214c2064c0bf0c6d015e04a85f100ae03247f584471f7a18440098113809a079c22040c9817e02ce041800680af032405f80b30106015c10340c9817e02cc1cf821d012a17c433c87d10d0204ac064856b022604b402b80e516d6079400f849313b9044e0f3806d1e56007c308861306b214242a840c9825602cc04a80bf0d0201e402b814f13ba0792059c0bf016600dc00340b3817e025411880011476044c059856b0191044e06f954a819302fc2f886790fa208c442a83050002034c038968b1476) (ReplayFast.packedGroup 6 0xee00a80590b7600ac01b84850906030405c800f002a057c04d8b3100e60aac00f825312c614249588249048a08140d1894706c200e201bc02b0016121405c81a3090600dc41c86f5002e01ec37689fb047e0a8c3b581e3001e005422f87e900760aac31485d1011e02cc6df8fb5263902ce2f7819110321f840598e9b263a02fe2e98224816719cc325822a811f3a2c6dd8e8d10f617a41a2403b807610ec21b816680770dec00540378056121400581a3093a023c01b802b090a002c0d1849d2412023a01bc4d5005612142398015006e0a7c24682aa806f0114015812b018211cc05c8015055616dc01d80370c7218cc05982d70e8e148435185eb0a1256c409d81648167112401580450256030405c94c10ad6007ca9989dc806f00ac0228015055600ec0958473050e00dc98e85cf0bee17cc4ee897521b900de01b848c80770114095800b034600ec047861312dd023e00581a300561214007879d05820e841a740518ed6344402884a6808b011404780af00160c1400a802b03c6030405980610556111c6198d110ad61cfca99891b12463f0ca3540b3808a11b2057c00b001e02bc316862b009a0d4c00b854f0dea0f82057c0150056030405c800f1dce013411c8352811f0114125802b0012078c2428483001e023c00b84a70c56025475080978be6266c89589690e0d023e00a802b03c6030405c800f08be15ac037808f012e34a46888ea121de3a3c1a981931f96384a04bc56b05ae1cec2dc81f7103a51849d580d70835023e107806f802a00ac2b58009090a02e4028806109d61094037809505ae023c018409588923a943b68eaa80df1d0439e8ca319425ce42d680ae80a334443a081d8808b00ac02280090182005402c805100de005c0f194430fd2439a037c00b0ad613f42ec405180160ea41b14045805602e4007845f0ed60144037843b0872109c3188509008a01c675084491d1e370c3138147034101be028823f00561dac0f180c1002a0854045803d00e201ba047c83f192901c600a82ab29961a8c13882d71d0a0e3c1d7406f83c6111a028c1e30ed60094015848501820054117802d042a022c140827d00aa27b43b5862d19223a6c7508c9305621ec41bb85510e760afa016c02b045e1dac24280c1017210ec21c84270c6214240168045894e0b5c018c5b926d900b628481e308923a947508ca30eda18ac2a88eab002e518480d871f0e3604a412c8178804b00ac24280c108e6120c05c801502062bac7088051011631342758439084e03fc2a8816f004a069c3d9819a805701bc018867f0b9600b48f4802a805b003c016809700de00c433f8dc7008a01c4137802a80e357f40388120808b1734825802a805b00c433f810f001e194400480310cfe04ac01685f70c020114315874b002d01be00780310cfe0b84037801480f71bfc005406f82fa0162022cf3d094100c6018806f025600541558064806301bc09580b3006201f4a6e8f5913ba0a1a018c0310166005402c806f0256011403d8963122a1424144808f0ae61122047c7af06ee08d203dc015012a094c0398114808b01bc095801500b202cc03d808f008a0984129809580fa53744ee88a4808b484c07b80452d1e537400f408f802a016403d80b30062010203dc00f2c4a0e9c8d5961f03064884170406f802a016405980090062078c03784eb009a0104019807b278a016401981e306d64c4c04686631c120d343d88094811b078c161818d037501ee03d95b9089232bc1a682c31c2501be0f1801500b216ec059862d011a0b5c6508ea1088e15ac037408d817e18b4018801500b2484c03080b30012003c2618263011a066404786670d7e233c46488b31042267c0dd81f8811f18b40f1801524260b84015817d045603dc2e9808f1e563b9a05fc2ab002902ce018800f0d0216ac24b9435005500c6007801500621a04005894d0ca20b84b5c83050dea1bb452487e906820ea402c407180161a0448783ed0055018e02c80148063003c00a80710062045403d843b00c6025a018c015006200de07d8058806302cc038800f002a117c02c8037047e025c155826b1d1e10ec5b580311b8502ce437801500b200dc1d4817f08c6165413b4071802a016400a803700e208fc05f82ab00fe543c37b80b2817f264407d80b385ae01ea01bc015016600dc09581a52a1e011616b8044806f078c0da803713ba045a059c009001e00540d6950f11d20db401980b30cce120416b896900f61784224834d051902ce170802b0dee05f204bc2d70fd2002c37a894c812b0744707408f93ca022a033c06711a9022646a808a80f7354c0868d3a80df49c479540258a920092031c2ab00b7264402c4039802e129cb7b40258a9a56c200ac015004a0704277803900b61a042d580bf001e0b846e38795092e47fc4a684530dfe1bd4376879d002e1fa43148063005a068c037812a80c71c9481982a9005a0754085801e807300942778039025618b400480150382130c03d806300be3d6404b407b804a13bc01c812b0c5a002400a84f90d6d018e17180c500c64ce201cc0bf010601ec01c801505d201c203dc4490ab2129a038c11104150106355928105ae3aa201cc041002a00e404181f68083005401284ef025618b435b802509de0704095804109f2002201cc015004a070427780390256)))) (q (q (ReplayFast.packedGroup 6 0x940088093000a00ac16b87ad094e0c0401d936b002a00f40ef84e708d2056c03b8081094a008c01b802c807b0054002802b05ae1eb401c803b26d6004402c8c8d1cf601cc1bb807d007a06142a884b7013d00ee01280150076055c01d8015004a0044693403b808200ec0028fe5094d01060058011000203ba01dc02500160014008803b0082129c25285390b620f42020c03b00160044020815b009a01a2020c011004a00540ef8d2680770104021823b0075010e0058005041d010600a800b000a004425380da8077002c00880ee806f19fc04e85d10a0e209a016c12301f900960028015006e00ac25382d7004a01641bb80111cf63234018803d005a185c0608011007623a47bb403d8cb63564019403b896e05b2012c00500560b5c253871b060600b405c800b0022005427381df02b611a425285390d46384401240398f620b5a01bc005006e0b5c0154037805a1ec4015402d800a02e40058011002a09e40eb867f0cf2122c181802d008603bc1bb803700ce0b5c3d58479007253dc0bd80fc807300440058279002a00b4002848b01de0f0c00492c503be353c27c83ea806f00440058279008600140eb8679047a08a41bb82d702420d1c3b28917007a18740f9402d80220054016969d00b100b6005801104f200140eb83030cf208a433f801505ae077c019805907520ddc13b852104fe06ac30d4025ae72073a011c00b000a004421f84a5094d002e00580230255002e0088015004a0314274800b1a1201842364023802a009406284e9000a00242cf800b0c4200b44ee828f00460fc47f2937902861db4061402d8022005401280c509d2196a012c03300160014004834d00220094251802786ee059a012c005001200cc1a680150016004422f84e909ae139c22484a703be009c1f88469170a085c095400b804a08140028015005a139c005802b03c6002401980110cb6397c6de834d006e1cb43a0832d1d2e213440985ec806f0014253802a805b00ac012800507e2129a012c02500570014008820d002900960028461004a0014181802b086a10a401685510e7e129a016c0110a12034c05c8630805700940028303002a00442738447191a196c39f88d513ba546c0454025800a0dda011c00907620c2c0614021816e077a005c00500220a8c00584a30c0e191425a82a70be61d047d3878480170a8c002801100423bb46ec82c7055a3bac0058eb080430a8c0028011057212d46fd8443001717cc3a08fa6800b1a042d5800b00220014010827900461e5c1ce80f3138a00f2011c6810022008413c80050b56002c37a86990046123c3f4819c80471a04008802104f2002c011879d0c3203cc01e4023800a1a042d5800b0022114c015849c8043001400580210c1a008c37a84170f39008e34085ab00221e5c264834e804300140088681001628dc2d580150042123c229857f08a21bd43ce80170c1e184c0168023088e077c00582a30d02004422f8df31b7a068474340238022002c3408a370b560014010848f08a615fc3ce860f0c261bd400b802d002a078c26a84e700221a046f9800b05461dac22f808f1d263a546de864d049e0642002c023001600443408a37004a0014307860d0c261bd400b80bf005b068c80d812b032e0c44157402380221a0404980b90b56002c41c879701e60e72002c02500221a0404980b90b56001441c85f7069d00163408011002a0014012800b054616ac37a86ed00f63fa43ce83cb263a078c0d18453016e123c21a87e903be01646de8d090726008c0248f50800b009400580050dea3fa43ce81a30361009634085ab0016004413c8025000a1e7422981b1005703cc24740258d02004413c80150b5600ac355802510b23c4c00b402b80221a0404980b90b56002c228869d091e03cc4fd85bf1071009630b8615002200540ef8059191a0134b9c4011802a00ac01b812b090a120c007801100120094155802d087601bc2538097012900b600a8037025601140088025008216e4155804d001e00b41a9854f0a8e56d45bc402d802a0094155804d005600dc0958045002201040048473090602e4007845f00b2109c318802d0a1205bc3d38070804b00ac0088009002a00dc0958485018216dc27580610c5a009401d80391a1632442b5871b011100ee22380510ad61c6c04588d51942325461e883e804b00ac01b812b0c5a00540308011008a030416b8ea11a22016404580251f7e086a008c02b006e04ac0228485090602e4005803b09d602bc22386f5129615ac39f88390f2e58fc00840af801602cc2ed802b006e04ac01d84eb0c5a00540228473090603040578ea1127a016404587e90ef203dc0c0856b11ca0a22059c03b09d6002c0158485006e04ac24180c1002a216416a84470dda01ec05785d100b2086c045403b802a00ac01b812b008a0304155804d02ce0164962860a806f00ac01b8009090602e400784c30076050c05980c912d20a1c019834d02820ec419a40c9894e005c0a180090986077436d82930e12030c1a8845a81870cd406240b3816600ec01580b9052502ce00a80590076050c01580370012030405c84c301660314b788335079e1b4c0ee81a30a0215ac11640b38b7600ec0a1802b006e002406080b9002a06342b58ad51eb223c400e809b003e094c0bd8509029256c40ee87551ad9) (q (ReplayFast.packedGroup 6 0xcc062859d20ca22ac81190f305f222bc87f88ad1ece156c01782e309ba00dc3ae879b0b660eb40b593cb008e4f9429b800f002e4d042b580352de100f6acd8210806f1e6c16b8015001201d400a80090ce200cc3cd80c509ba00dc17c83af0e2e035406889dd0aaa5b44b784037802a0024019875d2026515416e86d32ba604741b696f102a214ba01ac0150b425d4c86b402f802a16742269368805701a40078352804f005436986f30d5e5bc200ac02f007a01c4006802701c600542b282cb02c50056038802701d201cc07580370d2601bc00a836b019a01dc015817700ce31d405088ab115e079c418889f01261fac0468016804f01c400a807700560214004817d0066160c2c785930b2a023c01a88ab115e408c44f90f300c201b412980790176024c0968017001e15ac38d87c5238e00c44ef85b5004d01b60368093002e15ac4ca95d481270c7c11b846c811f01c400a807700660dbc0158085001241ac0ee834b05a6005c1df855d0b5d0056038802b010a0024232803300e60dc40478061232a2404459801502fa164c2ca80350096095405285e704a500d6015817700ce31d483284c30069005600680cd01c603ac01b8015101e0b2c0bb408f874e2012042c02f010a007404781dd00a601c4006c00d033d023e0178351098e0074191808d8ab204aa042c76b094e04dc017407580ea03143b584a7026d01d600b80330ce213742d294e31162232c03a812b115a40642ae80430b7a4d9436983b103ba068c0a980b080eb18ac35f405b89da02aa021d2c70eb20d3401786711a4100f600e802e806b0424037402989c6136c01540278052009c26284cd12fd00a61a9874907fe1bc437282fe803b06340218035005200740438001007a01fc03a805901f6094a00ec0290ad6016c095802b09c200d402c801d07462a1c18e8e5e8087016c09580290056138401a862100b200cc7dc80090ad618840158f59003a058c02f80430746050c9a08a8715aa0c7480b843b1cbd016e01a81e3049600a4396802b09c201640c3856b028a513c4a4800103ba0c5c72f4035806a016201ec001010e003c0ad83fc806b00cc0148a5d026e00f47ac856b003a026c0b1814300b62a1c01a88f104a600ac14487c500122f3c19c8acd062e0d7c0ee405b805600cc1d38ae105ae4654027934111f659c456a403d826e00a42b58a5d005600740b3816306da00d40a1803d00660e9c38f8ae105ae46543ae804f268223ec2658ad51ece2b349a2815b234e211201ec12b005215ac5439313011a598a014c02b09c2005c0148ae10fd21c4c02d8a5d2ca62e84b3a837f11fe01348678f8f23da232c310812b159a2d9c35d809b02b60024333816106a600f43c8405b805201643f48ae1002e00ac270803326fa0ecc47d88fd03ba406444f9365001241ac21e8e99010e0004acd804d150e2524a9a812a805300a4042805b010d021601980290056138402c83a9010a2a1c04a814106de1d32042c029002e00ac2708727074a0e5c35180870126002425383b7006500a601584e114ba0164019837100520e9c0478e7a8053297402c803306e216e400b802b150e0c7c19c80090052021c000804d02b601940959313011a18ac31e8e0918da577a014c017150e0c7c52e805900660dc401584e1012e078c04c81a329ba3b7c3038eed1bb20e0c7748693159a484c04282651a7a245409a81490052365204cca87063e03e40ee409782560234bbd8e991cf63234705804d0f5e078204ac059002e00ac27089910752021c0498a8706de39ea049d0a722860c4c082868d025607748628ad4811f098c043408ba0d60772000c00109e10226000825c810f00040994085800224fa040c001097d01f60008510809f0004027407b800218ea03bc001150101ce0008a5680e3000420a406f80020e6a033c00123c5018e00093d680c300045644055800213da028c0012bdd012600093d4808b0004a0540438002376a020c001268500f60008f7080770004341403780022afa017c001138500ae0008ac2804f1fdc37284cd05fd004e009865a804b157402f81e701064edc26c812b115e0ca431790ff20ba415a011c575002d00862c9802e802b404c269917b002d004e1de8e5e800f000407380e102b6079c0268113000e01a401f80a71b1900462ad812f01524edc45790ff115a220c455888709b21674226800b23ba11ac066868d0cce04c44b28278801708ccb6c4005837e005a000c06300420014009800107f615c2002c02100560014008802505ae5a2c1d481210d3e2644253871b01a616ec1bb85510016267407a80550179002e0128011002a00ac010800505ae26440ef83772d160ea409084a70e3600cc06985bb001606e42b3807f1cf6076c0c2402180220054011802709ce0082013c0270022008c01b80b7007a04aa01bc0050022002c0118e950786026400440278046001401b8027007500de01180370077002c00881d6806f004400a809b00b201f40028023004a002c25382d706ee1c6c41480370242466401d80d303c201040d182088083002c002801113ba0f0a01dc011002a0004042810103b900de01280112d1604041a34023806e00ec095803d00ea0bec011403d801600441008014804700dc0958011004a024c33c802b0046185c0ad86a88047002c0438022806f) (ReplayFast.packedGroup 6 0xaa017c0010ed6001401383c3089200e4402402b8cb6119c0374005800200740008015000a188426181ea800b005403a8005094a079cbc4802a800b00543b58671004e000c002803b0cae19640208075011200b410786d3114623cc4598899276e168456a96d1005e057cbc482cb01c2565a017c127010633bc1cf402d81ce4fea002c0150ce2009c00180750ed617e4002402789f20002011c3bd0001006e00e8000800b17c41074001802a0314013802d04220004171805903a224ec4c18022800300b410880c5005e07ec0008457002a16748e480090ce206242ac85752ade04aa000c68d000a0004016815b00b200da002c02d0009000601781fb00021c9c2dc8d412de2006c3608008803700540628555003500b600a80c5000200bc0fd8033074e58940c180670d1a033495182e3096e00b2013c015018a000401781fb074a009c10880332c4a26440c180670d1a55441714027800200bc0fd83a5004e00248608456804f005403a8175018a009c1718189005e07ec00094af0b221a8c076805b006e1302013c015093601642ba800b011203340084001802a009c01781fb0b72031426e8047000200d400480750e3600c4021803c8063005401a8027008e00040188045005e07ec00480750e360b8c062855b1276074401983a91092277403180a3009100c600a802f03f6002403a8671018a13740184043802a031445688b11196406401781fb00ea1c6c2ce84a50096010c3a7404b802a00bc0fd8621099a131489f85210d1a0a740e840318ad600c466a8089010e15a201ac015008e031426e859d004e0be40258055002e157438a94e3115e227ca9a812b00ae1b4c3988bd10c4200d202bc015004e0be406280470096015400b855d09ba1674a7188af113e54d4095802f03f61d7c3cb85a92de22eac0ee89f5028645a40324055805e07ec38d916b2182015c42c404b802a000417180c5004e00bc0fd867d0cee14ac025801722d647243e281d1012224ec2528750809700543338001018a13742ce8027005e07eca7188b11196012c1d481d10d75012e00a80c509ba1674a7186671162232c01781fb0cee19f4295875f0f861a3435d4001802a031426e859d00c21a34034801729c622c4465917f002a0be401781fb00c21a5c34e8069002e03142ae8075001213742ce94e3115e227c02a804b0002009c449818080ab1b4c3ce91f903b9012e00a80c509ba1674034801729c622bc44f802f03f601d4004875f05f2018434e869700021ec402596f1175607743ce88db00a9012e025855280d300bc0fd80610d3a1a5c0008047004e1c6c2b589d3006215f4b5b87b1070a1b7c0b489dc80871b4c021803280c3011c00084c10b2601560be80268003011c0628027005e07ec016800100d2151434d402d932203ac07b80f10d1a12bc02a804d00be1c6c018802d0a0e01fc2e883e70881017e00a84dd0b3a005c03a94e3001222c404088cb0c421af202ac0150b3a41942ad88b10036232c004910b0772005a000c027005e07ec0758047018a0be402a80010972162c02f856b0061017e00a859d002e01d438a94ff00122f4433386d30afd015602682f9018a00bc0fd8027008e2644075805f2392005c07b80f100c205fc00a87210e4a13fc8e480170aba13742ce94e3115e227ca9a812b0f5e1e440ce86d3097247e402a81dc80c3005417c80c50aba13742ce94e3115e227ca9a812b115a3d9c023802f03f616e42a8802d0a0653140d296f117563e4c0ee405f802a031426e802f03f616e400480750e36129401987591a825bc463a8555023a22c442488cb0425011e00a802705f200bc0fd85430a9e0fdc019806102b6017c25984b700d2011c3af834700120d7c03a4047802a03142ce90651162232c45790ff113e22b480c8f6709ba00bc0fd87bb00da002402384a680db005426e802f03f616e43e2959f002e5bc438a949b20cd01a62ca817b0f85017e00a80c50b3a009c030815b20ca22bc87f88ad1ece156c20284dd02fa094c2c1801502b64f24b788171268a017cb854061802a00cc03383f7018a13741718061089a452a033c015018a13742ce802f03f622244439019115631d4a7196f1002e5b1400496d113ba4a52030c01505c60fdc06284dd005e07ec0c1817d0752160c0e8903b1276221c20088ab04a631d49e496f0808f010c1099294806f0054062859d20ca22bc87f855b09ba0fdc1088983002e1564095862d0825009e0138032806b013404d802a804f084422b8015018a016426e859d005e07ec01a90650ab622bc87f802700be020c095862d05660f5cb7896c52da200244ee8848804f03142b5802f03f61c6c01b89950f8a47248608027299e096c3c8869f0da100de00a80c50ab60024424815f13ba050cb6891692de100d602c8574805f00543cd8033018a167426e8035005e084409c8189036e008a017c0150066031401782e3006a056c2db84dd0b3a00dc3cd804705f20ebc38b81b7257e005c2aa96f10b521bcc9a08d4107c61c72023c033018a00bc171803502b601342db80372942011c4f585350b06163c2ca95370aa213fc19d8794808f005401980c5005e0b8c01a815b0b6e13742ce919512ae240400b88b30e3e00f66a08c752de100d600a8033018a00bc171859d20ca22ac811919521e627ac17c803d002a))) (q (q (ReplayFast.packedGroup 4 0x1a4c01b81ed03de18b40f38d008023000c002800f003613b44c180172682007456a802f0fbe008c72e400b80220052000c015004a0002004c00b0029000e001800880874edc00a404184be005201fc06b002900f63f180148077477400a4039988e005201bcbbd002900d658a8014806345a400a402f87ae0052015c59d0029009e1a5800080430df4000401d83160002009c38100010016000801d0009001e00a800109b60c9439c40058006005400384db000a00240098131009e3a1c1eb8021141a4d04041802680430014010812e800f0014084859302fa000c0098a0f000a0564346815b0012079c089804d025a00fc017805e800b004c06680eb01da03840738007000600544fe800909b60014015812b004e283c74c859d28321f143488a148057005431084db141e020c2ce93790cce137c03d95f7141900160018001002a136c4fe890d121600240028e91025618a43128017141e3a649db87c5115622c404184ab142a20c481188cb1a123d8c0e14021817602d4abf801f004205f2009c4570006005400080c7005602ec0048013005f15ac2db815b03ce044c040807d0bea140c2d486f30e3a046a015c0c7015a0054000801389b6004a013c12b088e001600a84db03e9000e00a8671004e000c3b5802f00a2195c2f88041000a) (ReplayFast.packedGroup 3 0x160c2c9859500024d0402995ce8003000c02188b1119600ac014801b002e0004005868d07065514333879480175e2426040098052022432d80231cbd001e009801b141e001c0448a0b0012033400540078006004c5078043115e00140078015141a16a48358565268207740038016802b010c45790ff005200bc0188143002a04ac31691c105650056018814300361582009c01b0add00460018011002a007452e8acd08ae15ac1288ae1119a004c00d8575006600ec83a9618802b0044010824b003605d400a812b010600749ca8acd006a1a4c01b88910c4220d491a8266802b00840ba801d0496006c9ca8acd0082)) (q (ReplayFast.packedGroup 2 0x9c01f84a30f8a2b82002c01b00020034075817d2afe060c2c98003000a003c00d80090016020c08a80bb003e1014016805d0706186400c87f72639002e00180170c52111c74486b7005e009c0458ad48013000c00d934100a62b540ee802f004e1f7a000c0030036002400280eb2426003c0be957f0306) (ReplayFast.packedGroup 1 0x110066006c0098007000200340028089159a000c00b8039007a2b842b18a5c8007000c014801b0ab2014c09581dd0c5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42360 : (runProg 6 (evenMask 217) (s42360,get4 s42360 0) p42360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h56 h64 h75 h76 h78 h81 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s42360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R Z5061 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R (R Z5712 u93 93) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z183,Z3658,Z183,Z183⟩,⟨(R Z1197 u88 88),(R (R Z5130 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,(R (R Z6458 u24 24) u88 88),Z1983,Z1983⟩,⟨Z2780,(R (R Z7664 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨Z1383,(R Z5230 u112 112),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6819 u24 24) u88 88) u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2991,Z7776,Z2991,Z2991⟩⟩,⟨⟨(R Z774 u80 80),(R Z4604 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1582,Z5531,Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,(R (R Z5078 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1866,Z5776,Z1866,Z1866⟩,⟨Z2628,Z7537,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5148 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2017,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2017,Z2017⟩,⟨Z2832,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2832,Z2832⟩⟩,⟨⟨Z380,(R (R Z4152 u14 14) u78 78),Z380,Z380⟩,⟨Z1422,(R Z5280 u112 112),Z1422,Z1422⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7807 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4751 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1608,Z5565,Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z7263,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5095 u14 14) u22 22) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1885,Z6096,Z1885,Z1885⟩,⟨(R Z2676 u120 120),(R Z7611 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨Z1322,(R (R Z5166 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2048,Z6570,Z2048,Z2048⟩,⟨Z2893,Z7702,Z2893,Z2893⟩⟩,⟨⟨(R Z455 u75 75),(R Z4316 u22 22),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1488,(R Z5371 u93 93),Z1488,Z1488⟩,⟨(R u107 Z2227 107),(R Z7026 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3089,(R Z7848 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z959,Z4768,Z959,Z959⟩,⟨Z1655,(R Z5606 u93 93),Z1655,Z1655⟩,⟨(R u49 Z2490 49),(R (R Z7432 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3262⟩⟩,⟨⟨⟨Z160,Z3603,Z160,Z160⟩,⟨(R Z1170 u24 24),(R (R Z5113 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z6320,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z330,Z3863,Z330,Z330⟩,⟨Z1351,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1351,Z1351⟩,⟨(R u56 Z2065 56),(R Z6706 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2968,(R Z7743 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z4424,(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨Z1563,(R (R Z5476 u22 22) u112 112),Z1563,Z1563⟩,⟨(R u107 Z2270 107),(R Z7166 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z988 u81 81),Z4859,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1770,(R Z5653 u93 93),Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R Z7451 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5065 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1833,(R (R Z5745 u93 93) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3682,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1255,(R (R Z5135 u14 14) u78 78),Z1255,Z1255⟩,⟨Z1987,(R (R Z6466 u24 24) u88 88),Z1987,Z1987⟩,⟨(R Z2784 u120 120),(R (R Z7668 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2995,Z7783,Z2995,Z2995⟩⟩,⟨⟨(R u16 Z786 16),Z4628,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1586,(R Z5535 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2321 109),Z7239,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z5082 u14 14) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1873,(R Z5797 u112 112),Z1873,Z1873⟩,⟨(R u56 Z2645 56),Z7558,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1310,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1310,Z1310⟩,⟨Z2023,Z6498,Z2023,Z2023⟩,⟨(R Z2836 u120 120),(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4168 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1431,(R Z5306 u112 112),Z1431,Z1431⟩,⟨Z2206,(R Z6877 u64 64),Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z7818,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z923,(R (R Z4755 u14 14) u78 78),Z923,Z923⟩,⟨Z1618,(R Z5572 u112 112),Z1618,Z1618⟩,⟨(R u109 Z2361 109),(R Z7286 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3239⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨(R Z1147 u88 88),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1889,Z6174,Z1889,Z1889⟩,⟨(R Z2680 u120 120),(R (R Z7634 u24 24) u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3828,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1326,(R (R Z5171 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u56 Z2052 56),(R Z6598 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R Z7711 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4360 u22 22),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,(R Z5385 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2233 107),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3099⟩,⟨⟨Z969,(R Z4804 u22 22),Z969,Z969⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5620 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2505 49),Z7436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3297⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3616,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1185,(R (R Z5117 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1965,(R Z6348 u64 64),Z1965,Z1965⟩,⟨(R u56 Z2736 56),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R Z1355 u92 92),Z5194,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u56 Z2069 56),(R (R Z6719 u24 24) u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2976,(R Z7756 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z618,Z4480,Z618,Z618⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5502 u22 22) u112 112),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7194,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3153 u93 93)⟩,⟨⟨Z993,Z4866,Z993,Z993⟩,⟨Z1774,Z5663,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z7456,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R Z5070 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1853,Z5754,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1283,Z1283⟩,⟨Z1991,(R (R Z6474 u24 24) u88 88),Z1991,Z1991⟩,⟨(R u56 Z2796 56),(R (R Z7673 u24 24) u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4128 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5257,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2177,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2177,Z2177⟩,⟨Z2999,Z7787,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4656 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,(R Z5541 u93 93),Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R Z7248 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z5087 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1877,(R Z5866 u112 112),Z1877,Z1877⟩,⟨Z2662,(R (R Z7572 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3761,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1314,(R (R Z5157 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2034,Z6526,Z2034,Z2034⟩,⟨(R u56 Z2841 56),(R Z7691 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4188 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1468,(R Z5335 u112 112),Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3073 u64 64),(R Z7829 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4759 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1622 u93 93),Z5585,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7402,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1162,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1162,Z1162⟩,⟨(R u109 Z1918 109),Z6198,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,Z3845,Z309,Z309⟩,⟨Z1330,(R (R Z5176 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2056,(R Z6628 u64 64),Z2056,Z2056⟩,⟨Z2942,(R Z7732 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),Z4376,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1532,Z5417,Z1532,Z1532⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7113 u24 24) u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,(R Z3103 u92 92)⟩,⟨⟨Z979,Z4814,Z979,Z979⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5631,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z7442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z1189,(R (R Z5121 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1972,(R Z6397 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R (R Z7655 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z341,Z3877,Z341,Z341⟩,⟨Z1360,(R Z5203 u112 112),Z1360,Z1360⟩,⟨Z2088,(R (R Z6781 u24 24) u88 88),Z2088,Z2088⟩,⟨Z2983,(R (R Z7762 u64 64) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u109 Z659 109),Z4508,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1574,Z5514,Z1574,Z1574⟩,⟨(R u45 Z2301 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1003,Z4876,Z1003,Z1003⟩,⟨Z1780,(R Z5682 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z7466,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1067 u22 22),(R (R Z5074 u14 14) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z7522 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1995,(R (R Z6482 u24 24) u88 88),Z1995,Z1995⟩,⟨Z2828,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z366,(R (R Z4144 u14 14) u78 78),Z366,Z366⟩,⟨Z1415,(R Z5267 u93 93),Z1415,Z1415⟩,⟨Z2197,Z6849,Z2197,Z2197⟩,⟨(R u107 Z3028 107),(R Z7795 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z883,(R Z4704 u112 112),Z883,Z883⟩,⟨Z1604,Z5553,Z1604,Z1604⟩,⟨Z2329,(R Z7255 u92 92),Z2329,Z2329⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1138,Z1138⟩,⟨Z1881,(R (R Z6054 u24 24) u88 88),Z1881,Z1881⟩,⟨Z2669,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z283,Z3765,Z283,Z283⟩,⟨Z1318,(R (R Z5162 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2043,(R Z6549 u92 92),Z2043,Z2043⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7695 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z429,(R Z4236 u112 112),Z429,Z429⟩,⟨Z1474,(R Z5352 u93 93),Z1474,Z1474⟩,⟨(R u43 Z2223 43),(R (R Z6980 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3078 u64 64),(R Z7841 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z936,(R (R (R Z4763 u14 14) u78 78) u112 112),Z936,Z936⟩,⟨(R u16 Z1628 16),Z5596,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7425 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1166,(R (R Z5108 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u109 Z1931 109),(R Z6310 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,Z3859,Z323,Z323⟩,⟨Z1341,(R (R Z5181 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2060,Z6664,Z2060,Z2060⟩,⟨Z2958,(R Z7738 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z528 43),Z4396,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z5428 u22 22),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u43 Z2245 43),(R Z7132 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z983 u81 81),(R Z4821 u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,Z5642,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z7447 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3652,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1193,(R (R Z5126 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1979,(R (R Z6450 u24 24) u88 88),Z1979,Z1979⟩,⟨Z2770,(R (R Z7660 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨Z1364,(R Z5221 u22 22),Z1364,Z1364⟩,⟨(R (R Z2099 u112 112) u120 120),Z6788,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2987,Z7770,Z2987,Z2987⟩⟩,⟨⟨Z750,(R Z4572 u112 112),Z750,Z750⟩,⟨Z1578,Z5523,Z1578,Z1578⟩,⟨(R u45 Z2312 45),(R (R Z7229 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3185⟩,⟨⟨(R Z1012 u24 24),(R (R Z5057 u14 14) u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u43 Z1789 43),(R Z5699 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7477,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1025,Z1025⟩,⟨(R u107 Z1827 107),(R Z5714 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3672,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1198 u88 88),(R (R Z5131 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,(R (R Z6460 u24 24) u88 88),Z1984,Z1984⟩,⟨(R Z2781 u120 120),(R (R Z7665 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z350,Z3886,Z350,Z350⟩,⟨Z1385,Z5234,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6820 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,Z7777,Z2992,Z2992⟩⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4612,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨Z1583,(R Z5532 u93 93),Z1583,Z1583⟩,⟨(R u109 Z2317 109),(R (R Z7236 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z5079 u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1867,Z5789,Z1867,Z1867⟩,⟨(R u56 Z2633 56),(R Z7538 u64 64),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R (R Z5149 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2018,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2018,Z2018⟩,⟨Z2833,(R (R Z7682 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z383,(R (R Z4156 u14 14) u78 78),Z383,Z383⟩,⟨Z1424,(R Z5293 u112 112),Z1424,Z1424⟩,⟨Z2203,(R Z6862 u64 64),Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z7810,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z920,(R (R Z4752 u14 14) u78 78),Z920,Z920⟩,⟨Z1615,Z5566,Z1615,Z1615⟩,⟨(R u45 Z2335 45),(R Z7264 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1886,(R (R Z6122 u24 24) u88 88),Z1886,Z1886⟩,⟨(R Z2677 u120 120),Z7620,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3823,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1323,Z1323⟩,⟨Z2049,Z6578,Z2049,Z2049⟩,⟨(R u49 Z2902 49),Z7703,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,(R Z4336 u22 22),Z459,Z459⟩,⟨Z1489,(R Z5372 u93 93),Z1489,Z1489⟩,⟨(R u107 Z2228 107),(R Z7035 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3090,(R Z7852 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z960,Z4783,Z960,Z960⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5617,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2491 49),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3263⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1171 u24 24),(R (R Z5114 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z3864,Z331,Z331⟩,⟨Z1352,(R (R Z5190 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u56 Z2066 56),(R Z6708 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2972,(R Z7744 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R Z4452 u112 112),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5478 u22 22),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u107 Z2271 107),Z7191,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z989,Z4860,Z989,Z989⟩,⟨Z1771,(R (R Z5658 u93 93) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R Z7452 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R (R Z5066 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,(R (R Z5746 u93 93) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z3683,Z190,Z190⟩,⟨Z1266,(R (R Z5136 u14 14) u78 78),Z1266,Z1266⟩,⟨Z1988,(R (R Z6468 u24 24) u88 88),Z1988,Z1988⟩,⟨(R Z2786 u120 120),(R (R Z7669 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z354,(R (R Z4121 u14 14) u78 78),Z354,Z354⟩,⟨Z1404,Z5251,Z1404,Z1404⟩,⟨Z2155,(R (R Z6824 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2996,Z7784,Z2996,Z2996⟩⟩,⟨⟨(R u16 Z787 16),(R Z4632 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1587,(R Z5536 u93 93),Z1587,Z1587⟩,⟨(R u109 Z2322 109),Z7240,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R Z5083 u14 14) u78 78) u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1874,(R Z5802 u112 112),Z1874,Z1874⟩,⟨(R u56 Z2646 56),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3758,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1311,(R (R Z5154 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2028,Z6502,Z2028,Z2028⟩,⟨(R Z2837 u120 120),(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4172 u14 14) u78 78) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1434 u12 12),(R Z5324 u22 22),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u43 Z2210 43),(R Z6883 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,Z7819,Z3047,Z3047⟩⟩,⟨⟨Z924,(R (R Z4756 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1619 u93 93),(R Z5578 u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2363 109),(R Z7291 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1148,Z1148⟩,⟨Z1890,(R (R Z6186 u24 24) u88 88),Z1890,Z1890⟩,⟨Z2681,(R (R Z7635 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u78 78),Z3829,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,(R (R Z5172 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2053,Z6606,Z2053,Z2053⟩,⟨(R u113 Z2930 113),Z7725,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4364 u22 22),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1520,Z5401,Z1520,Z1520⟩,⟨(R u107 Z2235 107),(R (R Z7109 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3100 u92 92)⟩,⟨⟨Z970,(R Z4805 u22 22),Z970,Z970⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5624,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2506 113),Z7438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3303⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3618,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1186,(R (R Z5118 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1967,(R (R Z6353 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u56 Z2737 56),(R (R Z7652 u24 24) u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,⟨(R Z1356 u92 92),(R Z5197 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2076,Z6722,Z2076,Z2076⟩,⟨Z2978,(R Z7757 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z634 45),Z4484,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1571 u78 78),(R Z5510 u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7196,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3158⟩,⟨⟨Z997,Z4867,Z997,Z997⟩,⟨Z1775,(R Z5667 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z7458,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u22 22),(R (R Z5071 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1856,Z5755,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1284,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1284,Z1284⟩,⟨Z1992,(R (R Z6476 u24 24) u88 88),Z1992,Z1992⟩,⟨(R u56 Z2797 56),(R (R Z7674 u24 24) u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z360,(R (R (R Z4132 u14 14) u22 22) u78 78),Z360,Z360⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5258 u93 93),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2178,(R Z6839 u92 92),Z2178,Z2178⟩,⟨(R u43 Z3005 43),Z7788,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,(R Z5546 u112 112),Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R Z7249 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1129,Z1129⟩,⟨Z1878,(R (R Z5982 u24 24) u88 88),Z1878,Z1878⟩,⟨Z2663,(R (R Z7573 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3762,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1315,(R (R Z5158 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2035,Z6528,Z2035,Z2035⟩,⟨(R u56 Z2843 56),(R Z7692 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4208,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1471,Z5339,Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R (R Z6973 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3074 u64 64),Z7834,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4760 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1624 u93 93),Z5586,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7406,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1163,(R (R Z5105 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u109 Z1924 109),(R (R Z6304 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3847,Z310,Z310⟩,⟨Z1338,(R (R Z5177 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u56 Z2057 56),Z6644,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2946,(R Z7733 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),(R Z4380 u93 93),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R Z5420 u22 22) u93 93),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨Z2242,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2242,Z2242⟩,(R Z3104 u92 92)⟩,⟨⟨Z980,Z4817,Z980,Z980⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5632,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7443 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3635,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1190,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1190,Z1190⟩,⟨Z1973,(R (R Z6402 u24 24) u88 88),Z1973,Z1973⟩,⟨(R Z2759 u22 22),(R (R Z7656 u24 24) u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z342,Z3878,Z342,Z342⟩,⟨Z1361,Z5206,Z1361,Z1361⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6783 u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2984,(R (R Z7767 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4512,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1575,Z5515,Z1575,Z1575⟩,⟨(R u45 Z2309 45),Z7206,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1004,(R Z4878 u112 112),Z1004,Z1004⟩,⟨Z1781,(R Z5688 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z7468,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1068,(R (R Z5075 u14 14) u78 78),Z1068,Z1068⟩,⟨Z1862,Z5760,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z7523 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R Z5145 u14 14) u78 78) u93 93),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1996,(R (R Z6484 u24 24) u88 88),Z1996,Z1996⟩,⟨Z2829,(R (R Z7678 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1417,(R Z5272 u112 112),Z1417,Z1417⟩,⟨Z2198,Z6850,Z2198,Z2198⟩,⟨(R u107 Z3031 107),(R Z7796 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4708 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1605,(R Z5554 u112 112),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R (R Z7256 u64 64) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1139,Z1139⟩,⟨Z1882,(R (R Z6056 u24 24) u88 88),Z1882,Z1882⟩,⟨Z2670,(R Z7587 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z285,Z3767,Z285,Z285⟩,⟨Z1319,(R (R Z5163 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2044,(R Z6562 u92 92),Z2044,Z2044⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7696 u64 64) u92 92),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4280,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1475,Z5357,Z1475,Z1475⟩,⟨(R u43 Z2224 43),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3079,(R Z7842 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z941,(R (R Z4765 u14 14) u78 78),Z941,Z941⟩,⟨(R u16 Z1631 16),(R Z5599 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7427 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5109 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z1936 109),(R Z6312 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z324,Z3860,Z324,Z324⟩,⟨Z1342,(R (R Z5182 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u56 Z2061 56),(R Z6670 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2959,(R Z7739 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u43 Z531 43),Z4400,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1556,(R Z5442 u22 22),Z1556,Z1556⟩,⟨(R u43 Z2247 43),(R Z7135 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z984 u81 81),(R Z4833 u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,(R Z5644 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z7448 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩⟩,⟨⟨⟨Z179,Z3653,Z179,Z179⟩,⟨Z1194,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z1980,(R (R Z6452 u24 24) u88 88),Z1980,Z1980⟩,⟨Z2777,(R (R Z7661 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,⟨Z1365,Z5223,Z1365,Z1365⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6794 u24 24) u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2988,Z7771,Z2988,Z2988⟩⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨Z1579,Z5525,Z1579,Z1579⟩,⟨(R u109 Z2313 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3186⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5058 u14 14) u22 22) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u43 Z1802 43),(R Z5700 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R Z7478 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z5063 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z5715 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u76 Z185 76),Z3675,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1199 u88 88),(R (R Z5132 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1985,(R (R Z6462 u24 24) u88 88),Z1985,Z1985⟩,⟨(R Z2782 u120 120),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z351,(R (R Z3980 u14 14) u78 78),Z351,Z351⟩,⟨Z1386,(R Z5236 u93 93),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6821 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2993,(R Z7781 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z776 u75 75),Z4620,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1584,(R Z5533 u93 93),Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R Z5080 u14 14) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1869,(R Z5791 u112 112),Z1869,Z1869⟩,⟨(R u56 Z2634 56),Z7541,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,(R (R Z5150 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2020,(R Z6494 u92 92),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z386,(R (R Z4160 u14 14) u78 78),Z386,Z386⟩,⟨Z1426,Z5297,Z1426,Z1426⟩,⟨Z2204,Z6869,Z2204,Z2204⟩,⟨(R u107 Z3042 107),(R Z7811 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z921,(R (R (R Z4753 u14 14) u22 22) u78 78),Z921,Z921⟩,⟨Z1616,(R Z5567 u112 112),Z1616,Z1616⟩,⟨(R u45 Z2337 45),Z7281,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1887,(R (R Z6124 u24 24) u88 88),Z1887,Z1887⟩,⟨Z2678,(R Z7626 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R Z295 u78 78),Z3826,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1324,(R (R Z5169 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2050,Z6582,Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R Z7704 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4340 u22 22),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1490,Z5373,Z1490,Z1490⟩,⟨(R u107 Z2229 107),(R Z7036 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3092⟩,⟨⟨Z967,Z4785,Z967,Z967⟩,⟨(R (R Z1674 u80 80) u92 92),Z5618,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2495 49),(R Z7434 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3291⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3614,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,Z6342,Z1962,Z1962⟩,⟨Z2731,(R (R (R Z7649 u24 24) u88 88) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨Z1353,(R (R Z5191 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2067,(R Z6710 u64 64),Z2067,Z2067⟩,⟨Z2973,(R Z7746 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4468,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5480 u22 22),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7192 u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z991,(R Z4863 u112 112),Z991,Z991⟩,⟨Z1772,(R Z5661 u93 93),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z7453,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5067 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1849,(R Z5751 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3684,Z194,Z194⟩,⟨Z1275,(R (R Z5137 u14 14) u78 78),Z1275,Z1275⟩,⟨Z1989,(R (R Z6470 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2787,(R (R Z7670 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4123 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5253 u112 112),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2175,(R (R Z6825 u24 24) u88 88),Z2175,Z2175⟩,⟨Z2997,Z7785,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z797 16),Z4640,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1588,(R (R Z5537 u93 93) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z7246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R (R Z5085 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1875,(R Z5818 u112 112),Z1875,Z1875⟩,⟨(R u56 Z2647 56),(R (R Z7569 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z269 u14 14),Z3759,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1312,(R (R Z5155 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2029,Z6504,Z2029,Z2029⟩,⟨(R Z2838 u120 120),(R Z7688 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4180 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1439 u12 12),(R Z5329 u93 93),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2212 43),(R (R Z6889 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,(R Z7822 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z926,(R (R (R Z4757 u14 14) u78 78) u93 93),Z926,Z926⟩,⟨(R Z1620 u93 93),(R Z5579 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7292 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,(R (R Z5102 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u45 Z1892 45),(R (R Z6188 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1328,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1328,Z1328⟩,⟨Z2054,Z6610,Z2054,Z2054⟩,⟨(R u113 Z2934 113),(R Z7726 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R Z4368 u22 22),Z495,Z495⟩,⟨Z1523,Z5402,Z1523,Z1523⟩,⟨(R u107 Z2236 107),(R (R Z7110 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z971,(R Z4806 u22 22),Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5625,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z7440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3619,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1187,(R (R Z5119 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1969,(R (R Z6354 u24 24) u88 88),Z1969,Z1969⟩,⟨(R u56 Z2745 56),(R (R Z7653 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,⟨Z1358,Z5198,Z1358,Z1358⟩,⟨Z2079,(R (R Z6736 u24 24) u88 88),Z2079,Z2079⟩,⟨Z2979,(R (R Z7758 u64 64) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z637 45),Z4492,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1572,Z5512,Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z7200,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3176⟩,⟨⟨Z998,Z4868,Z998,Z998⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z7459,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1064 u22 22),(R (R Z5072 u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1858,(R Z5756 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z7512 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1290,Z1290⟩,⟨Z1993,(R (R Z6478 u24 24) u88 88),Z1993,Z1993⟩,⟨Z2807,(R (R Z7675 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4136 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1412 u75 75),(R Z5261 u93 93),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2195,(R Z6843 u92 92),Z2195,Z2195⟩,⟨(R u43 Z3009 43),(R Z7790 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4692,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,Z5550,Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R Z7251 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1879,(R (R Z5984 u24 24) u88 88),Z1879,Z1879⟩,⟨Z2664,(R (R Z7575 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1316,(R (R Z5159 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2038,(R Z6538 u92 92),Z2038,Z2038⟩,⟨(R u56 Z2846 56),(R Z7693 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z406,Z4216,Z406,Z406⟩,⟨Z1472,Z5343,Z1472,Z1472⟩,⟨(R u43 Z2217 43),(R (R Z6974 u24 24) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3075 u64 64),(R Z7836 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4761 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1625,Z5592,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7423 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,(R (R Z5106 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u109 Z1925 109),Z6306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,⟨Z1339,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2058,Z6658,Z2058,Z2058⟩,⟨Z2950,(R Z7735 u92 92),Z2950,Z2950⟩⟩,⟨⟨Z505,Z4388,Z505,Z505⟩,⟨(R Z1541 u22 22),(R Z5422 u22 22),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u43 Z2243 43),(R Z7128 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3105⟩,⟨⟨Z981,Z4818,Z981,Z981⟩,⟨Z1731,(R Z5633 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z7444 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3637,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1191,(R (R Z5124 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1975,(R (R Z6404 u24 24) u88 88),Z1975,Z1975⟩,⟨Z2768,(R (R Z7657 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨Z1362,Z5207,Z1362,Z1362⟩,⟨(R Z2097 u112 112),Z6784,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2985,(R (R Z7768 u64 64) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z724,(R (R Z4536 u93 93) u112 112),Z724,Z724⟩,⟨Z1576,(R Z5521 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2310 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1005,(R Z4884 u112 112),Z1005,Z1005⟩,⟨Z1782,Z5692,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z7474,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1071,(R (R Z5076 u14 14) u78 78),Z1071,Z1071⟩,⟨Z1863,(R Z5769 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z7526 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1304 u81 81),(R (R (R Z5146 u14 14) u78 78) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2006,(R (R Z6486 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2830,(R (R Z7679 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4149 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1418,Z5276,Z1418,Z1418⟩,⟨Z2199,Z6851,Z2199,Z2199⟩,⟨(R u107 Z3033 107),Z7803,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z905 u22 22),Z4724,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1606,Z5556,Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z7257,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1140,Z1140⟩,⟨Z1883,Z6068,Z1883,Z1883⟩,⟨Z2674,Z7599,Z2674,Z2674⟩⟩,⟨⟨Z286,Z3769,Z286,Z286⟩,⟨Z1320,(R (R Z5164 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2046,(R Z6564 u92 92),Z2046,Z2046⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7697,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4284,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,(R Z5358 u112 112),Z1477,Z1477⟩,⟨(R u43 Z2225 43),(R Z6995 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3080,(R Z7845 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z957,(R (R Z4766 u14 14) u78 78),Z957,Z957⟩,⟨(R u16 Z1637 16),(R Z5600 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u16 Z2450 16),(R (R Z7428 u24 24) u88 88),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3260⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3601,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1168,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1168,Z1168⟩,⟨Z1939,Z6314,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨Z1343,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1343,Z1343⟩,⟨(R u56 Z2063 56),Z6692,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2962,(R (R Z7740 u64 64) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z606 76),(R Z4404 u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1558,(R (R Z5463 u22 22) u93 93),Z1558,Z1558⟩,⟨(R u43 Z2248 43),Z7160,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z985 u81 81),Z4846,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,(R Z5645 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7449 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3654,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1195 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1981,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1981,Z1981⟩,⟨Z2778,(R (R Z7662 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z347,Z3883,Z347,Z347⟩,⟨Z1381,(R Z5224 u93 93),Z1381,Z1381⟩,⟨(R (R Z2101 u112 112) u120 120),Z6797,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2989,Z7774,Z2989,Z2989⟩⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4596,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨Z1580,(R Z5527 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2314 109),(R (R Z7233 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3188⟩,⟨⟨(R Z1015 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u107 Z1815 107),(R Z5701 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z7482 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5064 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1830 107),(R Z5716 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R (R Z7503 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z186,Z3680,Z186,Z186⟩,⟨Z1254,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z1986,(R (R Z6464 u24 24) u88 88),Z1986,Z1986⟩,⟨(R Z2783 u120 120),(R (R Z7667 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z352,Z4004,Z352,Z352⟩,⟨Z1397,(R Z5247 u93 93),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6822 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2994,Z7782,Z2994,Z2994⟩⟩,⟨⟨(R u16 Z785 16),Z4624,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,(R Z5534 u93 93),Z1585,Z1585⟩,⟨(R u109 Z2320 109),(R Z7238 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),(R (R Z5081 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1870,Z5796,Z1870,Z1870⟩,⟨(R u56 Z2641 56),Z7554,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨Z1309,(R (R Z5151 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2021,(R Z6496 u92 92),Z2021,Z2021⟩,⟨(R Z2835 u120 120),(R (R Z7685 u24 24) u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z392,(R (R Z4164 u14 14) u78 78),Z392,Z392⟩,⟨Z1428,(R Z5305 u112 112),Z1428,Z1428⟩,⟨Z2205,(R Z6873 u64 64),Z2205,Z2205⟩,⟨(R u107 Z3044 107),(R Z7816 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z922,(R (R Z4754 u14 14) u78 78),Z922,Z922⟩,⟨Z1617,Z5569,Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z7285,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3238⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨Z1146,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1146,Z1146⟩,⟨Z1888,Z6156,Z1888,Z1888⟩,⟨(R Z2679 u120 120),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3827,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1325,(R (R Z5170 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2051,Z6592,Z2051,Z2051⟩,⟨(R u113 Z2924 113),Z7710,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4352 u22 22) u112 112),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1492,(R Z5377 u112 112),Z1492,Z1492⟩,⟨(R u107 Z2232 107),Z7073,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3095⟩,⟨⟨Z968,Z4798,Z968,Z968⟩,⟨(R (R Z1675 u80 80) u88 88),Z5619,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2499 49),Z7435,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3294⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1173 u24 24),(R (R (R Z5116 u14 14) u78 78) u93 93),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1964,Z6344,Z1964,Z1964⟩,⟨Z2734,(R (R (R Z7650 u24 24) u88 88) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R Z1354 u92 92),(R (R Z5192 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u56 Z2068 56),(R Z6712 u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2975,(R Z7754 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z4476,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5489 u22 22) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u107 Z2276 107),Z7193,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z992,Z4865,Z992,Z992⟩,⟨Z1773,(R Z5662 u93 93),Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z7455,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5068 u14 14) u78 78) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1850,Z5753,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1276,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1276,Z1276⟩,⟨Z1990,(R (R Z6472 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u56 Z2795 56),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z357,(R (R Z4124 u14 14) u78 78),Z357,Z357⟩,⟨(R (R Z1409 u75 75) u92 92),Z5255,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨Z2176,(R (R Z6827 u24 24) u88 88),Z2176,Z2176⟩,⟨Z2998,(R Z7786 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),Z4648,(R u16 (R (R Z798 u12 12) u14 14) 16),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨Z1589,(R Z5539 u93 93),Z1589,Z1589⟩,⟨(R u109 Z2324 109),(R Z7247 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R (R Z5086 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1876,(R Z5855 u112 112),Z1876,Z1876⟩,⟨Z2648,(R (R Z7570 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3760,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1313,(R (R Z5156 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2032,Z6524,Z2032,Z2032⟩,⟨Z2839,(R Z7689 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4184 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1467,Z5333,Z1467,Z1467⟩,⟨(R u43 Z2213 43),Z6892,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,(R Z7826 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z927,(R (R Z4758 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1621 u93 93),(R Z5580 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7399 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R Z5103 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u45 Z1905 45),Z6190,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z308,Z3831,Z308,Z308⟩,⟨Z1329,(R (R Z5175 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u56 Z2055 56),Z6624,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2937 113),(R Z7731 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4372,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1526,(R Z5410 u112 112),Z1526,Z1526⟩,⟨(R u107 Z2238 107),(R (R Z7112 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z972,(R (R Z4808 u22 22) u112 112),Z972,Z972⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5626,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z7441,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z173,Z3620,Z173,Z173⟩,⟨Z1188,(R (R Z5120 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1970,(R (R Z6356 u24 24) u88 88),Z1970,Z1970⟩,⟨(R u56 Z2746 56),(R (R Z7654 u24 24) u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨(R Z1359 u92 92),Z5201,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2082,Z6739,Z2082,Z2082⟩,⟨Z2982,(R Z7761 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z657 109),(R Z4496 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,Z5513,Z1573,Z1573⟩,⟨(R u45 Z2300 45),(R Z7201 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z999,(R Z4871 u112 112),Z999,Z999⟩,⟨Z1779,(R Z5675 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z7463,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1859,Z5758,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7513,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1296,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1296,Z1296⟩,⟨Z1994,(R (R Z6480 u24 24) u88 88),Z1994,Z1994⟩,⟨Z2827,(R (R Z7676 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4140 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1414,(R (R Z5263 u93 93) u112 112),Z1414,Z1414⟩,⟨Z2196,Z6848,Z2196,Z2196⟩,⟨(R u43 Z3018 43),Z7791,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1603,Z5552,Z1603,Z1603⟩,⟨(R u109 Z2328 109),(R Z7252 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨Z1880,Z6052,Z1880,Z1880⟩,⟨Z2668,(R (R Z7576 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1317,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2041,(R Z6540 u92 92),Z2041,Z2041⟩,⟨(R u56 Z2852 56),(R Z7694 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4220,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1473,(R Z5347 u112 112),Z1473,Z1473⟩,⟨(R u43 Z2222 43),(R (R Z6976 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3077 u64 64),(R Z7839 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4762 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1626,(R Z5593 u112 112),Z1626,Z1626⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R (R Z5107 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z1930 109),Z6308,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,Z3858,Z321,Z321⟩,⟨Z1340,(R (R Z5180 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u56 Z2059 56),Z6660,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2952,(R Z7736 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),Z4392,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1544 u14 14) u22 22),(R (R Z5426 u22 22) u112 112),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u43 Z2244 43),(R Z7131 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z982,Z4820,Z982,Z982⟩,⟨Z1742,(R Z5638 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z7445 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨Z177,Z3641,Z177,Z177⟩,⟨Z1192,(R (R Z5125 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1976,Z6440,Z1976,Z1976⟩,⟨Z2769,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨Z1363,(R (R Z5211 u22 22) u93 93),Z1363,Z1363⟩,⟨(R Z2098 u120 120),Z6785,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2986,Z7769,Z2986,Z2986⟩⟩,⟨⟨(R u16 Z732 16),(R Z4569 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1577,Z5522,Z1577,Z1577⟩,⟨(R u45 Z2311 45),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1009,(R Z4896 u112 112),Z1009,Z1009⟩,⟨Z1784,Z5696,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z7475,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3501,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1072,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1072,Z1072⟩,⟨Z1864,(R Z5774 u112 112),Z1864,Z1864⟩,⟨Z2626,(R (R Z7530 u64 64) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z5147 u14 14) u78 78) u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2012,(R (R Z6488 u24 24) u88 88),Z2012,Z2012⟩,⟨Z2831,(R (R Z7680 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4151 u14 14) u78 78),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1420,Z5278,Z1420,Z1420⟩,⟨Z2201,(R Z6855 u64 64),Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z7805,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z906 u22 22),Z4732,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1607,Z5558,Z1607,Z1607⟩,⟨(R u45 Z2332 45),Z7259,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1884,Z6088,Z1884,Z1884⟩,⟨(R Z2675 u120 120),(R Z7604 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨Z1321,(R (R Z5165 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2047,(R (R Z6568 u64 64) u92 92),Z2047,Z2047⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7699,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4312,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1487,(R (R Z5368 u93 93) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2226 107),Z7003,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3083,(R Z7847 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z958,(R (R Z4767 u14 14) u78 78),Z958,Z958⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5602 u93 93),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7429 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨(R Z1169 u24 24),(R (R Z5112 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,Z6318,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,Z3862,Z329,Z329⟩,⟨Z1350,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1350,Z1350⟩,⟨Z2064,(R Z6698 u64 64),Z2064,Z2064⟩,⟨Z2965,(R Z7742 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z4420,(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,⟨Z1560,(R Z5474 u22 22),Z1560,Z1560⟩,⟨(R u43 Z2250 43),Z7165,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z986 u81 81),Z4848,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R Z5646 u112 112),Z1768,Z1768⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7450 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3656,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1196 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1982,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1982,Z1982⟩,⟨Z2779,(R (R Z7663 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z348,Z3884,Z348,Z348⟩,⟨Z1382,Z5225,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R Z7775 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4600,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨Z1581,Z5529,Z1581,Z1581⟩,⟨(R u109 Z2315 109),(R (R Z7234 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3189⟩,⟨⟨Z1018,(R (R Z5060 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5711 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z7488 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42360 ok42360)
