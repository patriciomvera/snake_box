import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 9002812845468741419056) (lf 57349)) (node (lf 128654337392778) (lf 1144021519950659638) (lf 128654337392778) (lf 128654337392778)) (node (lf 106115557171361) (lf 9371864822732938641460) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 96766418878476) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3359031) (lf 15570796648) (lf 1006739467)) (node (lf 35737416605737) (lf 131952670539816) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262142083443753096) (lf 1004380791356112904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 6789167512429386874900) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1261056277933621256) (lf 3309933) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9002857885867424645268) (lf 136355548954736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192777) (lf 14966669354) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341966) (lf 1062947379332612146) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 100616656707719) (lf 756691601501478942) (lf 100616656707719) (lf 100616656707719)) (node (lf 1116998273120780468) (lf 9371756729744811786280) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1007699) (lf 91268592222216) (lf 1007699) (lf 1007699)) (node (lf 8523817079) (lf 107763145932836) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3187075) (lf 127555160834096) (lf 1597587)) (node (lf 103915460059301) (lf 1135017070347386952) (lf 103915460059301) (lf 103915460059301)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 114358605185036) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 129757942218856) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 105565196386356) (lf 3691405331) (lf 3691405331)) (node (lf 100344237589254090412032012) (lf 1071979316256817164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930661) (lf 846777894947979284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 105014166282391) (lf 3506553) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015777091735) (lf 6715389548831227346974) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080987069898670280) (lf 130856850522222) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312604388730732592) (lf 1062957274937262148) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 57728185999399) (lf 1008913529518686238) (lf 57728185999399) (lf 57728185999399)) (node (lf 138551351550124) (lf 8855446054063609479208) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389369933) (lf 129751499767816) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 6789203551122010554406) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 12617924658) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 1135030262339436640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503843527) (lf 9371954901322555981888) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 846773496498749454) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3408207) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 122606956314666) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 801730904363253796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15033958561) (lf 3539327) (lf 15033958561) (lf 15033958561)) (node (lf 31339772813353) (lf 7379517371482252951582) (lf 31339772813353) (lf 31339772813353)) (node (lf 679959) (lf 13154017348) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219))) (node (node (lf 128104447402149) (lf 900814494413422636) (lf 128104447402149) (lf 128104447402149)) (node (lf 516127) (lf 8264961094718503436332) (lf 516127) (lf 516127)) (node (lf 1826975) (lf 765699906978791436) (lf 1826975) (lf 1826975)) (node (lf 9187586568371679461560) (lf 8707655929791062081578) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 107764488110136) (lf 11208417415)) (node (lf 2886000655) (lf 109961766567966) (lf 2886000655) (lf 2886000655)) (node (lf 128106595147973) (lf 9372026965513663807564) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 801728704534691860) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 253975) (lf 3473761) (lf 253975) (lf 253975)) (node (lf 134702322573461) (lf 139651399532616) (lf 134702322573461) (lf 134702322573461)) (node (lf 131405532684431) (lf 1062972118612672548) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 828755800662409258) (lf 8523751535) (lf 8523751535))) (node (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (node (lf 66524816023593) (lf 9298086841542593069086) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 7010402333927667777544) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 7010564478907416199204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 128105521160329) (lf 1008913530995081268) (lf 128105521160329) (lf 128105521160329)) (node (lf 139650796011678) (lf 9372062976718496792620) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892581) (lf 8781397853597086302220) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 1062952877561839658) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 1138821)) (node (lf 59926672416811) (lf 1008911876090257472) (lf 59926672416811) (lf 59926672416811)) (node (lf 869299194305118384) (lf 9298167918430513791028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 97865930522636) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3522871) (lf 16376103028) (lf 11476770955)) (node (lf 11216124835161333661736) (lf 98967589650476) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13758980235) (lf 122608164077576) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 93468420816916) (lf 8255299691) (lf 8255299691))) (node (node (lf 19059081228) (lf 3408241) (lf 19059081228) (lf 19059081228)) (node (lf 34638441930791) (lf 139654620758136) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 1044957720908464176) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 936849888300892216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1035920284480454790) (lf 810737553727979550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228276267) (lf 9297978760649094119464) (lf 4228276267) (lf 4228276267)) (node (lf 1810635) (lf 846773496096096264) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 130852890460196) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 130853695766576) (lf 2483101701)) (node (lf 130304812884139) (lf 1080976073842098252) (lf 130304812884139) (lf 130304812884139)) (node (lf 11953940561512599404548) (lf 9298276005921082507318) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 130851279847436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112161729912970) (lf 3227973) (lf 134156257230956) (lf 112161729912970)) (node (lf 819754100241744018) (lf 123157382692916) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 130305886871749) (lf 1004393985898496014) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 855787293226024980) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 105014031999119) (lf 3391869) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015642841255) (lf 9371720695450234617886) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832672917) (lf 1004410481794383934) (lf 14832672917) (lf 14832672917)) (node (lf 132507192074449) (lf 15570567272) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 57727649128485) (lf 1144021518340046878) (lf 57727649128485) (lf 57727649128485)) (node (lf 532543) (lf 9150666016837537234984) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 8781289767206029213708) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 8560118003799113007142) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 127555295051826) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1144037463741677664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 846777894545326094) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 113262583201856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8707854109071898083468) (lf 129757338665068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1062939682751217700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 417827) (lf 11274838056) (lf 417827) (lf 417827)) (node (lf 4362543159) (lf 9371765731446508404766) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038938879508502) (lf 1071984262045827155) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846348531) (lf 9002776810074652622884) (lf 16846348531) (lf 16846348531))) (node (node (lf 101716168335497) (lf 1008900880973791267) (lf 101716168335497) (lf 101716168335497)) (node (lf 8523341879) (lf 9150485875051465343020) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 855771899526365196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849851) (lf 846774597889441834) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4899020807) (lf 3162407) (lf 129754720993336) (lf 4899020807)) (node (lf 7449436175) (lf 131951999451166) (lf 7449436175) (lf 7449436175)) (node (lf 114912455598217) (lf 9298276019115222040654) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 1098966279941685268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546515) (lf 3162467) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 136353133035596) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 1004403883113906214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 1044928582776586282) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 125906229469349) (lf 15033172035) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288719541) (lf 9371954882630858309662) (lf 106115288719541) (lf 106115288719541)) (node (lf 729161) (lf 1062937482117349384) (lf 729161) (lf 729161)) (node (lf 139104664576181) (lf 846777896021721124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8560118005452542083208) (lf 1144021519816441908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1441187619047669808) (lf 9150404814656219037748) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 6789167508031340363788) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 9002866885365735079978) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 140204578889919) (lf 855787295105073200) (lf 1138823)) (node (lf 26941055082509) (lf 1116999922857476160) (lf 26941055082509) (lf 26941055082509)) (node (lf 869298094524989600) (lf 9372062981116543303732) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 101164465455116) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3506491) (lf 130854635290686) (lf 11476885643)) (node (lf 132504104607913) (lf 112161729380396) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535388921869) (lf 1004380791624548364) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 8707655917696434176020) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302559) (lf 3178869) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 7084306415907579953182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 1004407182454145074) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 104466222415934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26940786663461) (lf 819741998096760862) (lf 26940786663461) (lf 26940786663461)) (node (lf 172631513251882) (lf 9150449844055423057960) (lf 172631513251882) (lf 172631513251882)) (node (lf 2056415) (lf 846777894142672904) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 6789167522324991524902) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 8560118010396182773810) (lf 4630618117)) (node (lf 130304007577765) (lf 1117005970372755534) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495621) (lf 8265060184905422045248) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 846766899428884494) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723143) (lf 3408201) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177395601554) (lf 139650057355316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 130306155323589) (lf 122608164126734) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 104463537258516) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8191210140627843072142) (lf 3506557) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7010591510958326464662) (lf 7527082316872943042590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134155184308372) (lf 1071979319612260414) (lf 134155184308372) (lf 134155184308372)) (node (lf 132507057856689) (lf 16375873652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31339370061833) (lf 927848736896958504) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356211743) (lf 9372062974519473537064) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 6493920523659648335884) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543862660726840) (lf 104464745218086) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 855787295641944120) (lf 1006706695)) (node (lf 7449485355) (lf 1135043458626453624) (lf 7449485355) (lf 7449485355)) (node (lf 57729259970569) (lf 9150503904843137646664) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1062952875682791438) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 138551351017536) (lf 101716973740197) (lf 101716973740197)) (node (lf 100948774286038799349235726) (lf 1826976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167116) (lf 792724804620124198) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 8120639543) (lf 9298023791147809767454) (lf 8120639543) (lf 8120639543)) (node (lf 1777815) (lf 15839518828) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 846773497975144484) (lf 2007157) (lf 2007157))) (node (node (lf 97318121808009) (lf 819754099167117364) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200686117047) (lf 9371864818334892130348) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 6493992581253686394892) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1007723) (lf 9002812842170206535722) (lf 1007723) (lf 1007723)))) (node (node (node (lf 110512261111943) (lf 3244337) (lf 12752224318) (lf 110512261111943)) (node (lf 7449600015) (lf 94569274638376) (lf 7449600015) (lf 7449600015)) (node (lf 119311039013001) (lf 9298276029010826690656) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 6567779561946705330196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282159239) (lf 3178857) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460773) (lf 131955220676686) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412365) (lf 14966636582) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 801737501433020464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8412526040113757855906) (lf 16644333688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 136902151184567) (lf 9372062969021915398174) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040025) (lf 6789140484234552836104) (lf 2040025) (lf 2040025)) (node (lf 16712114405) (lf 9002839860469435924516) (lf 16712114405) (lf 16712114405))) (node (node (lf 368683) (lf 927841589735833654) (lf 368683) (lf 368683)) (node (lf 175926222979120) (lf 8855301945472603127860) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 9002776796880513089548) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 127554758180906) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204363) (lf 1148555359906676926) (lf 7674701315354766327856) (lf 1204363)) (node (lf 97318390292645) (lf 927851487487967304) (lf 97318390292645) (lf 97318390292645)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 8707718963693170966540) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005387) (lf 3408193) (lf 130855037943876) (lf 3020005387)) (node (lf 131954281685164) (lf 136350985551916) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535388872717) (lf 1004396184787566604) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 846774596413046804) (lf 16846250155) (lf 16846250155))) (node (node (lf 10551960982613777367054) (lf 3408249) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107957927) (lf 9150341752166807830558) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966728) (lf 1044957721445335096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 134153036365940) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31339370061863) (lf 927848736225869854) (lf 31339370061863) (lf 31339370061863)) (node (lf 139101174472877) (lf 8265060171711282511912) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 12617580552) (lf 1810525) (lf 1810525)) (node (lf 16577880247) (lf 846773498109362214) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 855787295239290930) (lf 9463472261)) (node (lf 103915460010125) (lf 1080987068958376032) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302198343) (lf 9298086860234290741312) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 3391821) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864371) (lf 113261912113206) (lf 64325255864371) (lf 64325255864371)) (node (lf 121509793800333) (lf 1071979316391034894) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 134150351650836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15033704606) (lf 3408255) (lf 15033704606) (lf 15033704606)) (node (lf 9076653869361651826838) (lf 9150395795362336374814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 936856480203276356) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 8560036937906308562980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 89464347826477860678582308) (lf 1008913530189774888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956063) (lf 9150395803058917769260) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 8707529812508821061644) (lf 778271) (lf 778271)) (node (lf 136904835801273) (lf 6567833617236861780010) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 1098981675520393272) (lf 11208302727)) (node (lf 4228259855) (lf 94568603549726) (lf 4228259855) (lf 4228259855)) (node (lf 99135754527523827993837576) (lf 9372026963314640552008) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 130851414065166) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12147925125) (lf 3318163) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995733) (lf 123158724870216) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405666967751) (lf 828752496960143396) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 1062940782262845478) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88255274414894044227608610) (lf 12885426211) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 3825639465) (lf 8855337962174994251806) (lf 3825639465) (lf 3825639465)) (node (lf 2023623) (lf 6051162634893771505672) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 9002803831672416895012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 128104447385737) (lf 918841538447507508) (lf 128104447385737) (lf 128104447385737)) (node (lf 139650863194294) (lf 9150593961442522431532) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976446263456) (lf 7010501415318493364236) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17114816755) (lf 8707691958588081111082) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 900812293645844612) (lf 3309875) (lf 1071971073140834384) (lf 900812293645844612)) (node (lf 7583703085) (lf 109962437656616) (lf 7583703085) (lf 7583703085)) (node (lf 7969930299079227113608) (lf 9372063014101892137072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 90169885884436) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3825377289) (lf 3342697) (lf 3825377289) (lf 3825377289)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 1004407181917274154) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 11812470832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1368103) (lf 17046683683) (lf 1368103) (lf 1368103)) (node (lf 136901614280873) (lf 7527082322370501181480) (lf 136901614280873) (lf 136901614280873)) (node (lf 761939) (lf 90169080578056) (lf 761939) (lf 761939)) (node (lf 16980549813) (lf 1098981674178215972) (lf 16980549813) (lf 16980549813))) (node (node (lf 94569476931722) (lf 1008906378532118582) (lf 94569476931722) (lf 94569476931722)) (node (lf 106115691389105) (lf 7527172400960118521908) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 846773496364531724) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 134151828045866) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 97868346441776) (lf 155655)) (node (lf 1417261) (lf 927848738507571264) (lf 1417261) (lf 1417261)) (node (lf 106115557105825) (lf 8265069185507607035956) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 846774595876175884) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3408183) (lf 1071986466303623276) (lf 2885787659)) (node (lf 62125695672361) (lf 136350717116456) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302231115) (lf 1004392885984198664) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 7010528441314304147476) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671579283) (lf 3342701) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220488) (lf 1004400585250062384) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1144045712696983758) (lf 11946688562) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 127005875314855) (lf 756694358199435294) (lf 127005875314855) (lf 127005875314855)) (node (lf 1116994424628740264) (lf 7084369471799921393704) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1007691) (lf 6789167505832317108232) (lf 1007691) (lf 1007691)) (node (lf 8121147495) (lf 114360215797796) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8781713125362212110384) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1144024269602144328) (lf 95119232770189) (lf 95119232770189)) (node (lf 55530505183301) (lf 9150593966940080570422) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 8707908114877520871436) (lf 16443547845) (lf 16443547845))) (node (node (lf 94567463469188) (lf 3547567) (lf 130857453863016) (lf 94567463469188)) (node (lf 7717969971) (lf 109963242962996) (lf 7717969971) (lf 7717969971)) (node (lf 114912724082885) (lf 14966423564) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 8707691946493453205524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 105014166282383) (lf 3187075) (lf 105014166282383) (lf 105014166282383)) (node (lf 135802505339063) (lf 8264916051025648255006) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 1540179) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 13154648132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 57727112241161) (lf 1080971123556745246) (lf 57727112241161) (lf 57727112241161)) (node (lf 138551150149804) (lf 9150593959243499175976) (lf 138551150149804) (lf 138551150149804)) (node (lf 761933) (lf 6124958620587021942796) (lf 761933) (lf 761933)) (node (lf 2039929) (lf 846774597621006374) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 8560145031993947045938) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1135030264486920288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893165191) (lf 9150666030031676768320) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8707655914397899292686) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3440975) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 139650191573046) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 122607358967856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 828752502127525924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 303139) (lf 113262784528419) (lf 303139) (lf 303139)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 974919) (lf 1044957723055947856) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 846770199440212004) (lf 16577896691) (lf 16577896691))) (node (node (lf 101716705222823) (lf 900827139401121836) (lf 101716705222823) (lf 101716705222823)) (node (lf 1040447) (lf 9150404810258172526636) (lf 1040447) (lf 1040447)) (node (lf 1843297) (lf 792721504743063564) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 9002803834970951778346) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 8781695115361749106744) (lf 13356032135)) (node (lf 7449436199) (lf 112160789856286) (lf 7449436199) (lf 7449436199)) (node (lf 128107132035271) (lf 9298276018015710412876) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 828750302298963988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 103916265447589) (lf 113263388508236) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 103365502828586) (lf 7584211023) (lf 7584211023))) (node (node (lf 95119098552453) (lf 13691805772) (lf 95119098552453) (lf 95119098552453)) (node (lf 8120705081) (lf 8855446048566051340318) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 765699906710355976) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 8707664933691781955620) (lf 16712114419) (lf 16712114419))) (node (node (lf 6789194545579406164104) (lf 1080971125033140276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756268) (lf 1071960076816597034) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1204357) (lf 14093884494345342271550) (lf 8707691961886615994416) (lf 1204357)) (node (lf 24741897609229) (lf 1008913531800387648) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194305118368) (lf 9371954894725486215220) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 846777894411108364) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3277113) (lf 127556100358206) (lf 13624254603)) (node (lf 106114751766697) (lf 100067101294636) (lf 106114751766697) (lf 106114751766697)) (node (lf 15772278987) (lf 1004407179635572744) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 6567833605142233874452) (lf 16040960235) (lf 16040960235))) (node (node (lf 156136825323532) (lf 3457393) (lf 156136825323532) (lf 156136825323532)) (node (lf 34638307680295) (lf 139654889193596) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 1071979318672736304) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 1062950677867495480) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8486322021408760414342) (lf 810734798842003486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 172627486720042) (lf 9371765736944066543656) (lf 172627486720042) (lf 172627486720042)) (node (lf 2056413) (lf 7010555456314998652936) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 134151425392676) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 134152230699056) (lf 4630585349)) (node (lf 130303739125901) (lf 1117004870861127756) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758963909) (lf 9372062982216054931510) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3260741) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177462849698) (lf 131953475846196) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 112713566560397) (lf 1004396184921784334) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1098981673104474132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8191075032088930599054) (lf 3416479) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100617327796375) (lf 6715425577628246376478) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443285653) (lf 1004417078864248894) (lf 16443285653) (lf 16443285653)) (node (lf 132507192074417) (lf 1099008062188847212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31338833158153) (lf 810740302842593320) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592287) (lf 9298239969427482083368) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 720657313635139596) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 101166210285606) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 9003074055346641010738) (lf 13221798021)) (node (lf 3288686631) (lf 1117024662070427760) (lf 3288686631) (lf 3288686631)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8560117990604973473806) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 123158187999296) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1695823) (lf 130856850292846) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1098968479770247204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1351843) (lf 13087604776) (lf 1351843) (lf 1351843)) (node (lf 66524816023607) (lf 8265006123018195828766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 15570108499) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 93469494558756) (lf 16577880243) (lf 16577880243))) (node (node (lf 128105521160359) (lf 1008900885470511148) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216672799) (lf 9371846803936382615596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 1062937482385784844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1024123) (lf 7010564482205951082538) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4899020805) (lf 3227943) (lf 130854232637496) (lf 4899020805)) (node (lf 4228177935) (lf 136350046027806) (lf 4228177935) (lf 4228177935)) (node (lf 128107668906181) (lf 9372081009808703979598) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 10738630676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159251) (lf 3228003) (lf 12282159251) (lf 12282159251)) (node (lf 134702591025317) (lf 138552156323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092016033906830) (lf 122608164323366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 1062942981286101034) (lf 8523735119) (lf 8523735119))) (node (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717107974313) (lf 9150666011339979096094) (lf 101717107974313) (lf 101717107974313)) (node (lf 991321) (lf 10738532360) (lf 991321) (lf 991321)) (node (lf 139104933028069) (lf 7010591500505180471332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8560118009301034123400) (lf 900819991971561526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 175926223028280) (lf 9371765743541136310324) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 846770197829599244) (lf 1925351) (lf 1925351)) (node (lf 1711436585663037532) (lf 104465013653546) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204359) (lf 140204578824383) (lf 1062952877964492848) (lf 1204359)) (node (lf 59926672416805) (lf 1135012670153392192) (lf 59926672416805) (lf 59926672416805)) (node (lf 1597507) (lf 9372080995515052818484) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 855787292689154060) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3522875) (lf 134153170223166) (lf 13624500363)) (node (lf 105564995944616) (lf 113261241024556) (lf 105564995944616) (lf 105564995944616)) (node (lf 42336231399437) (lf 122606285062156) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 9002803822876323872788) (lf 16846282987) (lf 16846282987))) (node (node (lf 1288081172555022350) (lf 3277173) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 93696104703966975552176150) (lf 7379454321087469649950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 1062972119552196658) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 127555966599272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31338833174565) (lf 878301993499017246) (lf 31338833174565) (lf 31338833174565)) (node (lf 1414197357364789290) (lf 9298023796645367906344) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 846770199574429734) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 8707691962986127622194) (lf 2483200005)) (node (lf 103915728511117) (lf 1135020366734786638) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369609413) (lf 9150503900445091135552) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301854223) (lf 3424585) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 1004407180038225934) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 8191210140077751713934) (lf 3539325) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9076653869361651925158) (lf 7600869293167915466782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154915709076) (lf 1099000917376532542) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507057660081) (lf 6494001601647080685604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57728186064937) (lf 1008898681950502947) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956087) (lf 9372080988917983051816) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 6567707499954620760076) (lf 794719) (lf 794719)) (node (lf 13872496542763149099064) (lf 107763280150566) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 1044938479991849016) (lf 2617319431)) (node (lf 4228259879) (lf 1144050657881211000) (lf 4228259879) (lf 4228259879)) (node (lf 57729796874249) (lf 9371864833728054919240) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 12617629710) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 172051) (lf 3391835) (lf 172051) (lf 172051)) (node (lf 101716973740181) (lf 139650862661696) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929465358) (lf 1004393987374891044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 828753601639153702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1351717) (lf 12080144436) (lf 1351717) (lf 1351717)) (node (lf 35737953542185) (lf 9371810767442782191646) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 15973736558) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 7010555471708161441828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 128104984289445) (lf 878301994975412276) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117023) (lf 8265069181109560524844) (lf 140200686117023) (lf 140200686117023)) (node (lf 8302034753247350751392) (lf 6567779557548658819084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114833147) (lf 97867943788586) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 92368171745412) (lf 3309873) (lf 13154877508) (lf 92368171745412)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 9372063005305799114848) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 6789140490831622602772) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 819742003734659206) (lf 3211625) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134702859460757) (lf 136353267253326) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843434573) (lf 792726998475997226) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 103365905481776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8412490009117514285188) (lf 16644595832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 136901614297257) (lf 9372080983420424912926) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272265) (lf 846766899026231304) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205941) (lf 101166076067876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 352267) (lf 927848737836482614) (lf 352267) (lf 352267)) (node (lf 106115691421881) (lf 9150449850652492824628) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 9003074050948594499626) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1335435) (lf 1148553160883421374) (lf 8707718983484380266544) (lf 1335435)) (node (lf 103915728511147) (lf 1008916280780783688) (lf 103915728511147) (lf 103915728511147)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 9002866868873060663308) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3440961) (lf 127557308317776) (lf 5167489035)) (node (lf 131954281685160) (lf 138550008840236) (lf 131954281685160) (lf 131954281685160)) (node (lf 59928820162573) (lf 1004399483322499084) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 8707664924895688933396) (lf 15772246187) (lf 15772246187))) (node (node (lf 88521357615247) (lf 3424633) (lf 88521357615247) (lf 88521357615247)) (node (lf 101717107957911) (lf 9297915704756752678942) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322191048) (lf 1062972119954849848) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992432) (lf 1540256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26940786663433) (lf 1008893184392323102) (lf 26940786663433) (lf 26940786663433)) (node (lf 139100905971885) (lf 8855355982071061905448) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321741) (lf 8560145008904202862600) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 8560081975002093977638) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 1062952878098710578) (lf 10000343173)) (node (lf 130304812884133) (lf 1117015860944044067) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893181639) (lf 8855446067257749012544) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 6789167509130851991566) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3457357) (lf 113259295359110) (lf 113259295359110)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 14966439950) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 747687708834709540) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 123158188531870) (lf 3441023) (lf 123158188531870) (lf 123158188531870)) (node (lf 9076653868811560468630) (lf 9297969747952281223198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 1004417079266902084) (lf 729111) (lf 729111)) (node (lf 1085498367919390896) (lf 91270471270436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 97318121824421) (lf 810742501865848876) (lf 97318121824421) (lf 97318121824421)) (node (lf 516151) (lf 9371756731943835041836) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 9002677717688710758412) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933528) (lf 6789194546121779052586) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 12617973816) (lf 13355786375)) (node (lf 7449600049) (lf 98966650126366) (lf 7449600049) (lf 7449600049)) (node (lf 99135754527527676485877768) (lf 9298167931624653324364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 738678309751390228) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 98966046916740) (lf 3375457) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702859460787) (lf 131954818023496) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858267791) (lf 1004403882979688484) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007367613317292) (lf 11141382182) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88255274378863047984037892) (lf 12886237248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66524279119913) (lf 9150485867354883948574) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023575) (lf 6789032397843495747592) (lf 2023575) (lf 2023575)) (node (lf 66528306044981) (lf 96768029491236) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 101716705222793) (lf 927848737702264884) (lf 101716705222793) (lf 101716705222793)) (node (lf 1144019871287656606) (lf 9371954890327439704108) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 8707601870102859120652) (lf 843877) (lf 843877)) (node (lf 17114816747) (lf 9002839863767970807850) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 109962438189190) (lf 3326259) (lf 13960183888) (lf 109962438189190)) (node (lf 4362477609) (lf 112161460944936) (lf 4362477609) (lf 4362477609)) (node (lf 8560226109437932765320) (lf 9372081028500401651824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 6567788569145960087572) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1261038683465875464) (lf 3178861) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 1004417077522071594) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 828760198708920370) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691323431) (lf 17046986878) (lf 3691323431) (lf 3691323431)) (node (lf 136902151184553) (lf 8264952085320225423400) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 6494001586253917896712) (lf 1007709) (lf 1007709)) (node (lf 16443547829) (lf 12617809956) (lf 16443547829) (lf 16443547829))) (node (node (lf 128654404575394) (lf 1008913531129298998) (lf 128654404575394) (lf 128654404575394)) (node (lf 106115691389089) (lf 8265042163909842763828) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 7010555458514021908492) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 6789203556619568693296) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529118) (lf 846777896827027504) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1008911876090232867) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115288670369) (lf 8855446060660679245876) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 7010564465713276665868) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3424567) (lf 15839232108) (lf 9597722763)) (node (lf 62126769446957) (lf 138549740404776) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893214411) (lf 1004399483054063624) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 8707628896098669903892) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671579275) (lf 3285391) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930803) (lf 139654083887216) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858317001) (lf 1004403883784994864) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 103366442352696) (lf 1974385) (lf 1974385))) (node (node (lf 819747502366670982) (lf 756691603313459230) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1116998273120780456) (lf 8264961092519480180776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12765696389844770111562) (lf 93467615510536) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8121147447) (lf 9003074047650059616292) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3285391) (lf 9003074054247129382960) (lf 872488965)) (node (lf 130303739125925) (lf 927853686511222860) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681079912863791333380) (lf 9298167919530025418806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813))) (node (node (lf 112159649513604) (lf 3178821) (lf 134155988795496) (lf 112159649513604)) (node (lf 92487031301390908245950482) (lf 112162266251316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323595) (lf 122606285078542) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 9002839851673342902292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 105014032031895) (lf 3219847) (lf 105014032031895) (lf 105014032031895)) (node (lf 101717107859607) (lf 8855211861385427648542) (lf 101717107859607) (lf 101717107859607)) (node (lf 680003) (lf 1540191) (lf 680003) (lf 680003)) (node (lf 132507192107217) (lf 13959954512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31339370061861) (lf 1116999920575774750) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564735) (lf 9298167911833444024360) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 6272532573176966791180) (lf 1024093) (lf 1024093)) (node (lf 66528440393785) (lf 8560090982201348735014) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 8707718984583891894322) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1144037459110920227) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503777927) (lf 9298239982621621616704) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 96766553096206) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 109964048269376) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 122608298491966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 103365100175396) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 66524279136309) (lf 9150404802561591132190) (lf 66524279136309) (lf 66524279136309)) (node (lf 581655) (lf 1071979320820219984) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 7010528450110397169700) (lf 16846332147) (lf 16846332147))) (node (node (lf 97318121824393) (lf 918841537910636588) (lf 97318121824393) (lf 97318121824393)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 828750301762093068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121530463204868280) (lf 96768432144426) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1122313) (lf 3309861) (lf 127555697705016) (lf 1122313)) (node (lf 4228210703) (lf 113260301500446) (lf 4228210703) (lf 4228210703)) (node (lf 128106595147913) (lf 9372062994310682837068) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 103364831641620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 450583) (lf 3514795) (lf 450583) (lf 450583)) (node (lf 103916265447573) (lf 123158993305676) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191291231262545068174) (lf 1004396186532397094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 855777398426681386) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 125905692598437) (lf 15033172003) (lf 125905692598437) (lf 125905692598437)) (node (lf 8120639529) (lf 9150593953745941037086) (lf 8120639529) (lf 8120639529)) (node (lf 794713) (lf 792721504474628104) (lf 794713) (lf 794713)) (node (lf 136905641320629) (lf 9002812838871671652388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8560118009301034123428) (lf 1116991674574110772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356228145) (lf 8264961099116549947444) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 6494019602851450667020) (lf 1990885) (lf 1990885)) (node (lf 1711436586065756252) (lf 12617859114) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 9002839867066505691184) (lf 1335429)) (node (lf 59926403964965) (lf 1116998268757737507) (lf 59926403964965) (lf 59926403964965)) (node (lf 869299194305052832) (lf 9372026952319524274228) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 3359035) (lf 9003074061943710777406) (lf 10403045515)) (node (lf 132503030833321) (lf 105564659515436) (lf 132503030833321) (lf 132503030833321)) (node (lf 8634004080183119200394) (lf 1044957718224109576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 6789194534027151147028) (lf 16846266603) (lf 16846266603))) (node (node (lf 19059671060) (lf 3482023) (lf 19059671060) (lf 19059671060)) (node (lf 93694038668630720082395158) (lf 6641584558137745408030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595529) (lf 14966718512) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 1098979474886524984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1035927981061849222) (lf 819741997224189982) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 172631513350194) (lf 8265006128515753967656) (lf 172631513350194) (lf 172631513350194)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 7986798647) (lf 6494019617145101828134) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 846777896961245234) (lf 1409392645)) (node (lf 103915728511141) (lf 1135019269370642508) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840344261) (lf 9372080996614564446262) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 765699907113009166) (lf 7449944167) (lf 7449944167))) (node (node (lf 112161729912964) (lf 3293509) (lf 112161729912964) (lf 112161729912964)) (node (lf 8929043885775664726162) (lf 136351522422836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 1004399483456716814) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 12617678868) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (node (lf 134155184308420) (lf 1044957721847988286) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507191877809) (lf 15839002732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57728185999397) (lf 819747502097350696) (lf 57728185999397) (lf 57728185999397)) (node (lf 8523358271) (lf 9372026945722454507560) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 6051198665889813790732) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466033208) (lf 855787294433984550) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 129754318340146) (lf 7231862348606289805445)) (node (lf 4228259883) (lf 1135039060579942512) (lf 4228259883) (lf 4228259883)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 101164599672846) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 131954281152576) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 61028331806735) (lf 1310803) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 11007164452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 3825655849) (lf 8855301933377975222302) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 1071986468652433516) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 6567833613938326896676) (lf 16846315699) (lf 16846315699))) (node (node (lf 128104447402121) (lf 1008900880973979692) (lf 128104447402121) (lf 128104447402121)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 10738565132) (lf 123709890896033) (lf 123709890896033)) (node (lf 1040507) (lf 8560090984400371990570) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4899282953) (lf 3424553) (lf 134152767569976) (lf 4899282953)) (node (lf 7449600039) (lf 138549069316126) (lf 7449600039) (lf 7449600039)) (node (lf 128106595131529) (lf 9150666047623862812768) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 6272631656766815633428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671546503) (lf 3309923) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025301) (lf 139651667968076) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1004407181648838694) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1098971778305130538) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125906229502117) (lf 16107462768) (lf 125906229502117) (lf 125906229502117)) (node (lf 136901614297269) (lf 9372026940224896368670) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843417) (lf 6125057697579801018376) (lf 1843417) (lf 1843417)) (node (lf 16980582645) (lf 8560118002699601379364) (lf 16980582645) (lf 16980582645))) (node (node (lf 8560118009301034107016) (lf 900827140072210486) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 175926223028272) (lf 7527136372163099492404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 7010528436916257636364) (lf 1990887) (lf 1990887)) (node (lf 139105067245757) (lf 107763548586026) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1335431) (lf 1148555360443678942) (lf 1071960077219250224) (lf 1335431)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 59926672416781) (lf 59926672416781)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1062952875548573708) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 114362363281476) (lf 7453250302387237781643)) (node (lf 1080969475564863656) (lf 123156845821996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 59928551710733) (lf 1004392886252634124) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 96766955749396) (lf 16040943819) (lf 16040943819))) (node (node (lf 1288081174635470870) (lf 3252619) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 93696104730989123407757334) (lf 8264898036627138740254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353741) (lf 855785089840693304) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 129754989854828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 22542605918217) (lf 864780749256523806) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056347) (lf 855787292420718600) (lf 2056347) (lf 2056347)) (node (lf 16712130743) (lf 93469628776486) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 130304812916909) (lf 1135020368882270286) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931077) (lf 9298077853035035983936) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 846767998940528654) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3457353) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579237) (lf 109963377180726) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960662733) (lf 1004410478573158414) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 9003074038853966594068) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 123708011454623) (lf 3359103) (lf 123708011454623) (lf 123708011454623)) (node (lf 9076653869361651925142) (lf 8264952079822667284510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134155184144532) (lf 12751364158) (lf 134155184144532) (lf 134155184144532)) (node (lf 132506789224625) (lf 6567788577942053109796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727649128457) (lf 1008898686447255592) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 6789068428839538032652) (lf 778319) (lf 778319)) (node (lf 136905775456441) (lf 8781713119864653971494) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 1062952878501363768) (lf 9597689991)) (node (lf 3288653839) (lf 1144052856904466556) (lf 3288653839) (lf 3288653839)) (node (lf 99135754527527676485877828) (lf 9150593976835685220424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 8781713106670514438158) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 134702591025331) (lf 112163608428616) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644900102929432590) (lf 1004396186398179364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 103365234393126) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29140078370853) (lf 12215148598) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543157) (lf 7600959365160463040542) (lf 4362543157) (lf 4362543157)) (node (lf 2023647) (lf 16376389748) (lf 2023647) (lf 2023647)) (node (lf 66528306159669) (lf 8560081973902582349860) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 101716168319113) (lf 864790095440904244) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551833759) (lf 9150512896649229615148) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 6789140486433576091660) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599027) (lf 846777896424374314) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 109960357789828) (lf 3326257) (lf 1044949475376562256) (lf 109960357789828)) (node (lf 3288703017) (lf 100066832859176) (lf 3288703017) (lf 3288703017)) (node (lf 128107668906121) (lf 9372081019704308629600) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 846766899831537684) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3825393685) (lf 3228009) (lf 3825393685) (lf 3825393685)) (node (lf 134702322458773) (lf 138552290541646) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412361) (lf 1004399485335765034) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 1062946279820984368) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8412526037914533249156) (lf 16912769148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288703145) (lf 6715425583125804515368) (lf 106115288703145) (lf 106115288703145)) (node (lf 16711950553) (lf 8560027915313891016712) (lf 16711950553) (lf 16711950553)) (node (lf 16712114357) (lf 1044938478649671716) (lf 16712114357) (lf 16712114357))) (node (node (lf 876587) (lf 1008906378532012067) (lf 876587) (lf 876587)) (node (lf 106115691421873) (lf 9298023803242437673012) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 6567833600744187363340) (lf 1925315) (lf 1925315)) (node (lf 139104127525053) (lf 129753781469226) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 9002866888664269963312) (lf 1597579)) (node (lf 97318390292621) (lf 1080973874818842696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630403) (lf 9371810780636921724982) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 104463000387596) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489029) (lf 3473729) (lf 129756331606096) (lf 5167489029)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 1004403881369075724) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002812830075578630164) (lf 1941613) (lf 1941613))) (node (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 135802102669491) (lf 9371702681051725103134) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080978823360118984) (lf 12348710968) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 111225344864161882050265136) (lf 1062953976402378814) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 57727649128487) (lf 1008895937332641822) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565801316524) (lf 9150503887250951602216) (lf 105565801316524) (lf 105565801316524)) (node (lf 8389402717) (lf 104462731952136) (lf 8389402717) (lf 8389402717)) (node (lf 17114783927) (lf 8707655927592038826022) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 1071960077353467954) (lf 11074084997)) (node (lf 130303739076749) (lf 1117015860944044099) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 9150593972437638709312) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 846770197963816974) (lf 16577781927) (lf 16577781927))) (node (node (lf 113260302033034) (lf 3539277) (lf 113260302033034) (lf 113260302033034)) (node (lf 64324987412517) (lf 131953610063926) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629901) (lf 1004407180440879124) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 765702107344224292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 123158188531870) (lf 3473791) (lf 123158188531870) (lf 123158188531870)) (node (lf 1515577) (lf 9371756724247253647390) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 1044957722250641476) (lf 680007) (lf 680007)) (node (lf 1085498367650955440) (lf 6494019616045590200356) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101716168335525) (lf 878300894926897196) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309023) (lf 7379517379178834346028) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933496) (lf 846773498377797674) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 8707718987882426777656) (lf 11208351879)) (node (lf 7449485327) (lf 100066161770526) (lf 7449485327) (lf 7449485327)) (node (lf 99135754527527676485861384) (lf 9371954907919625748556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 765699907515662356) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 136352864600136) (lf 99517816152213) (lf 99517816152213)) (node (lf 131405666967695) (lf 1004407181514620964) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 792727003643379754) (lf 1957999) (lf 1957999))) (node (node (lf 88255274414891845003001860) (lf 12885450816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8120639541) (lf 8265060166213724373022) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568620961942) (lf 8707493781512778776584) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13724918087124272316468) (lf 6789203550022498926628) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 128105521225897) (lf 1008905283517022260) (lf 128105521225897) (lf 128105521225897)) (node (lf 139650863194270) (lf 9150666019036560490540) (lf 139650863194270) (lf 139650863194270)) (node (lf 876647) (lf 9002749775282748817420) (lf 876647) (lf 876647)) (node (lf 1144052860663513322) (lf 101166478721066) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 109962438189188) (lf 3391797) (lf 1062977068025610344) (lf 109962438189188)) (node (lf 7583703081) (lf 113260972589096) (lf 7583703081) (lf 7583703081)) (node (lf 8560262138234951729288) (lf 9372081032898448162936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 6494019607249497178132) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1261056277933637652) (lf 3195245) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418185) (lf 1062972119015325738) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 103366039699506) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6912663591) (lf 17046683715) (lf 6912663591) (lf 6912663591)) (node (lf 864792845495992488) (lf 9150395800859894513704) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618513076) (lf 8707718976887310499876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1053936882281627786) (lf 1116999922186387510) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 106115691323553) (lf 9371846808334429126708) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 8707655913298387664908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 7010564485504485965872) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 7010591507102250238000) (lf 1106053)) (node (lf 26941055131661) (lf 1008911880586788928) (lf 26941055131661) (lf 26941055131661)) (node (lf 7121298999747529801888) (lf 9150593965840568942644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258149) (lf 8707664920497642422284) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3506487) (lf 15973449838) (lf 10403029131)) (node (lf 62126769446953) (lf 139649252048936) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772262603) (lf 1004403881100640264) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 9002776801278559600660) (lf 7315742763) (lf 7315742763))) (node (node (lf 86871821664394) (lf 3375473) (lf 86871821664394) (lf 86871821664394)) (node (lf 31339772796967) (lf 138555109113976) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573325) (lf 1004407182319927344) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 855785095008075832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1035927981128999074) (lf 810734797835231262) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1116998273120764072) (lf 9150404808059149271080) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827037) (lf 6789194527430081380360) (lf 1827037) (lf 1827037)) (node (lf 8523800691) (lf 129753378816036) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 129754184122416) (lf 1409359877)) (node (lf 103915460059277) (lf 1008918479804039244) (lf 103915460059277) (lf 103915460059277)) (node (lf 11953940559313576148996) (lf 9371954895824997842998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3195205) (lf 130857722298476) (lf 918828891447050372)) (node (lf 133602945179827) (lf 113261777895476) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724082829) (lf 1004392886386851854) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 105014032031887) (lf 3375485) (lf 105014032031887) (lf 105014032031887)) (node (lf 135802102669479) (lf 9150359766565317345310) (lf 135802102669479) (lf 135802102669479)) (node (lf 679955) (lf 1827004) (lf 679955) (lf 679955)) (node (lf 132507192107185) (lf 1062977066146562152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26940786647049) (lf 1135014319085289502) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592311) (lf 9371954888128416448552) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 846754804666581004) (lf 1843421) (lf 1843421)) (node (lf 66528306077753) (lf 7010591501604692099110) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 104465550524466) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1144037459110920259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 846774596010393614) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3490127) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 122609506451536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 855774099891798052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 352291) (lf 13087522846) (lf 352291) (lf 352291)) (node (lf 35737953558569) (lf 9297978755151535980574) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 13959323728) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 8707628904894762926116) (lf 16443662515) (lf 16443662515))) (node (node (lf 128104984289447) (lf 927848737165393964) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228309023) (lf 8265042159511796252716) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 103364831576076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 6789203553321033809962) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2751537159) (lf 3326245) (lf 9003074058645175894072) (lf 2751537159)) (node (lf 7449600043) (lf 123155906297886) (lf 7449600043) (lf 7449600043)) (node (lf 128107132035269) (lf 9372081008709192351820) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 1062937482922655764) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691241495) (lf 3539297) (lf 3691241495) (lf 3691241495)) (node (lf 134702859493557) (lf 131955086458956) (lf 134702859493557) (lf 134702859493557)) (node (lf 8781650092566125297806) (lf 1004399485067329574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735147) (lf 882798996190953514) (lf 8523735147) (lf 8523735147))) (node (node (lf 99517145063557) (lf 15033720928) (lf 99517145063557) (lf 99517145063557)) (node (lf 94300641436780481776877608) (lf 9298167906335885885470) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120901705) (lf 103364831543304) (lf 8120901705) (lf 8120901705)) (node (lf 16980549875) (lf 97867541135396) (lf 16980549875) (lf 16980549875))) (node (node (lf 8560081976655523119240) (lf 1116999922052169780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1441187619047669808) (lf 8855256909476329340980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 6567806579146423091212) (lf 1876163) (lf 1876163)) (node (lf 1711436586065690716) (lf 8707718980185845383210) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1597573) (lf 140204578889967) (lf 101166881374256) (lf 1597573)) (node (lf 59926403964941) (lf 1116998268757762112) (lf 59926403964941) (lf 59926403964941)) (node (lf 869299194036617376) (lf 9298276004821570879540) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 8707691942095406694412) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3391803) (lf 129755123646526) (lf 11476787339)) (node (lf 132504104607917) (lf 109962706092076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 1071979315988381704) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7010555462912068419604) (lf 15906726091) (lf 15906726091))) (node (node (lf 19059671052) (lf 3506545) (lf 19059671052) (lf 19059671052)) (node (lf 93696104730989123407855654) (lf 6715371534432717832222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353743) (lf 828760193541537842) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 12349341752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1384489) (lf 819744752982736926) (lf 1384489) (lf 1384489)) (node (lf 172631513350186) (lf 8855301938875533361192) (lf 172631513350186) (lf 172631513350186)) (node (lf 1827019) (lf 96766150443016) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 6567806593440074252326) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 7010591508201761865778) (lf 2483134469)) (node (lf 97318390243469) (lf 1008919579315667022) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369576645) (lf 9371846814931498893376) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 10738581518) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 138550545711156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 121510062301381) (lf 828740402332237838) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 8707718968091217477652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 8191210140627843104910) (lf 3473789) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 135802505322663) (lf 7379508364282998194206) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776175764) (lf 1062972120357503038) (lf 120960776175764) (lf 120960776175764)) (node (lf 132507057856721) (lf 15973220462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727112224777) (lf 918841537642201128) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592311) (lf 9298275998224501112872) (lf 4362592311) (lf 4362592311)) (node (lf 2072797) (lf 6272559594774731063308) (lf 2072797) (lf 2072797)) (node (lf 113643491687329514818043960) (lf 12617826342) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1105927) (lf 3522845) (lf 134152364916786) (lf 1105927)) (node (lf 3288686607) (lf 1144046259834699888) (lf 3288686607) (lf 3288686607)) (node (lf 44535120437257) (lf 8855355999663247949896) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 855787292823371790) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 801725406134829203) (lf 3490135) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103916265447603) (lf 136352327729216) (lf 103916265447603) (lf 103916265447603)) (node (lf 100949364644900102929465414) (lf 1310815) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 765703206855852070) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 66524279136297) (lf 9150449838557864919070) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 15838576723) (lf 2023641) (lf 2023641)) (node (lf 1126035163149394098) (lf 6789194542823244169252) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 101716705222821) (lf 1144008874291871788) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691372703) (lf 9150503889449974857772) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622460577) (lf 6272631652368769122316) (lf 123709622460577) (lf 123709622460577)) (node (lf 1007731) (lf 8707664936990316838954) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 1062953978281427006) (lf 9740205152082650513412)) (node (lf 7449403407) (lf 139648580960286) (lf 7449403407) (lf 7449403407)) (node (lf 128107668971721) (lf 9298240000213807661152) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899561) (lf 6493992585651732906004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282224791) (lf 3342691) (lf 12282224791) (lf 12282224791)) (node (lf 103915996881045) (lf 123159127523406) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 1062972118746890278) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 11409817642) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6641602578041397330052) (lf 16107724912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288719529) (lf 9298275992726942973982) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777865) (lf 6493992579054663139336) (lf 1777865) (lf 1777865)) (node (lf 139104933028021) (lf 8707691955289546227748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400875) (lf 918834390481076278) (lf 1400875) (lf 1400875)) (node (lf 1441187619047669808) (lf 8265006135112823734324) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 139105067180221) (lf 114360618450986) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 12617908272) (lf 1597575)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 12617613324) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3375425) (lf 129755526299716) (lf 1155085)) (node (lf 131953275011240) (lf 131952938975276) (lf 131953275011240) (lf 131953275011240)) (node (lf 59928820162629) (lf 1004393985764278284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 6789203541226405904404) (lf 16040943787) (lf 16040943787))) (node (node (lf 1288081174635470862) (lf 3375481) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 105015777091763) (lf 8855193846986918133790) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353737) (lf 1004407182856798264) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 130854501482606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 57727112241189) (lf 900827138461597726) (lf 57727112241189) (lf 57727112241189)) (node (lf 139101174472885) (lf 7527172394363048755240) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126021967398912154) (lf 1044938476770623496) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 17114783987) (lf 6789194543922755797030) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 101167015591986) (lf 4630814725)) (node (lf 130304007577741) (lf 1144027568137027662) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412634141899923931268) (lf 9371864829330008408128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 8707610878401625505806) (lf 15638257831) (lf 15638257831))) (node (node (lf 86871016292486) (lf 3375437) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638579221) (lf 112162400469046) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 1004417075643023374) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 129752305074196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12886220958) (lf 3383707) (lf 12886220958) (lf 12886220958)) (node (lf 9076626847213796245654) (lf 8855247890182446678046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729171) (lf 14966833214) (lf 729171) (lf 729171)) (node (lf 1085498367919587536) (lf 6789149506826970382372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57728185999369) (lf 1008898681950724136) (lf 57728185999369) (lf 57728185999369)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 7010429357724455305228) (lf 1040479) (lf 1040479)) (node (lf 136905641238713) (lf 129753513033766) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 1071960077756121144) (lf 10134560903)) (node (lf 7449485351) (lf 92369580261406) (lf 7449485351) (lf 7449485351)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 129751902421006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 434197) (lf 3490139) (lf 434197) (lf 434197)) (node (lf 103915996995749) (lf 113263120072776) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967755) (lf 1004399484933111844) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 855775199403425830) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88253503491431971867082756) (lf 13087719478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66524816023605) (lf 8265042151815214858270) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826967) (lf 720652915320127496) (lf 1826967) (lf 1826967)) (node (lf 68727597867109) (lf 8707655926492527198244) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 128105521160357) (lf 900827139937992756) (lf 128105521160357) (lf 128105521160357)) (node (lf 105565935550622) (lf 8855446056262632734764) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714698912) (lf 846766899294666764) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980599019) (lf 8560118005998136262698) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 900812293645844612) (lf 3162419) (lf 1062963873886077008) (lf 900812293645844612)) (node (lf 4362477613) (lf 105564391079976) (lf 4362477613) (lf 4362477613)) (node (lf 8560262142083443769540) (lf 9298276037806919712880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 9002749779680795328532) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3825393673) (lf 3309929) (lf 3825393673) (lf 3825393673)) (node (lf 6936804533563976614036) (lf 139651802185806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843434569) (lf 1004403883382341674) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 1098975076840013872) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 136902151184565) (lf 7084360464600666636328) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885001) (lf 8707601867903835865096) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 1062952877159186468) (lf 16980549861) (lf 16980549861))) (node (node (lf 129204227498123) (lf 1008906383028650038) (lf 129204227498123) (lf 129204227498123)) (node (lf 106115691421857) (lf 9371810779537410097204) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 6789194529629104635916) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 130853293113386) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 104465416306736) (lf 1335443)) (node (lf 130304007577771) (lf 1117002671837872200) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167751181) (lf 3506497) (lf 130855843250256) (lf 5167751181)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 1004407179904008204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 97866467393556) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 88521357582479) (lf 3473785) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670284) (lf 14966784056) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488242360368) (lf 12751994942) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31338833174537) (lf 1008893184392585246) (lf 31338833174537) (lf 31338833174537)) (node (lf 138551351550132) (lf 9298077839840896450600) (lf 138551351550132) (lf 138551351550132)) (node (lf 794717) (lf 114358336749576) (lf 794717) (lf 794717)) (node (lf 16577781943) (lf 96768163708966) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 1098981675117740082) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1117015865977405536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 9298167925027583557696) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 93468018163726) (lf 15503777959) (lf 15503777959))) (node (node (lf 113260302033030) (lf 3359055) (lf 113260302033030) (lf 113260302033030)) (node (lf 64324987412501) (lf 136351656640566) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 122606553661476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 792723705108496420) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 123158188531870) (lf 3506559) (lf 123158188531870) (lf 123158188531870)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 974931) (lf 1071979320014913604) (lf 974931) (lf 974931)) (node (lf 1085497268139327664) (lf 6567806592340562624548) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 92919941079177) (lf 819749701120606252) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341879) (lf 7527091331768779194412) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (node (lf 1121531563521802424) (lf 7010555475006696325162) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 104465953177656) (lf 13355835527)) (node (lf 4228210727) (lf 105563719991326) (lf 4228210727) (lf 4228210727)) (node (lf 114912455614661) (lf 9150666036628746534988) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 792721505279934484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 188435) (lf 3440993) (lf 188435) (lf 188435)) (node (lf 134702322573477) (lf 138551887888456) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532717255) (lf 1044957720103157796) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 801734202898137130) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88255274414894044026257412) (lf 13087801408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543145) (lf 9371864810638310735902) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 76974940848136) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 846774597486788644) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 128104984289417) (lf 1008905279020490804) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019871287656606) (lf 9372026947921477763116) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 90169349013516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 855787294702420010) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138699) (lf 3424565) (lf 1071984267280367720) (lf 1138699)) (node (lf 7583834161) (lf 123156577386536) (lf 7583834161) (lf 7583834161)) (node (lf 8560262142083443769480) (lf 1004379691844468744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 6567806583544469602324) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1261056277933637640) (lf 3244397) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 1071979318270083114) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374734) (lf 855781796473192498) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 88859811120682653817520134) (lf 17047249022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9150449853405433594024) (lf 9297969753449839362088) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 104464611000356) (lf 2023543) (lf 2023543))) (node (node (lf 1053936882281627786) (lf 1135014320695902262) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 106115557171377) (lf 8265060178308352278580) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 9002803818478277361676) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 8707664940288851722288) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p37363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc44b83eca4370d241f751418c6218548a052199146239a90bc29f208148563b287730bf9484e13f83eea4131e442df87610ed61f4c90452118b720f0408a485990b20e344728890a41f23744958929241b1f2c3f2520b853e40e2904c815240f1bb437885fca3ff16dc8ff5205926e236a8e4c5b72391480e2e083cf240303bc09651ff8b92236c49b91c990a224d48e451df8b6e477a8f5c5bb23d522264518888a3fb0fac8fdc8e311ca227a8fcc93710a204528fbc5770ce21f0a8fac8db23e724dc49a51f18b6e1e2c1d98806a3df16dc3c583cb100d474608691d1109947b62b285c8a3d715c48f4c5a70ba9479e40391e5926a24dc8f1c89707d547863708808a3bf16748d091cd125214e449588dd0b9147763e591db8b72039c14f83bd071a223c49588530229471e2dd91c6a3b310ec23f51d7a1c61f928eac92b1251474e2dc83ab0229474647289310fc922c649588b0a39f0e843b7839ca39b16dc3e491a1100e24a48e5c92b1271472608a8547100d471e2ba91aea38b212408651c38c6220528e0c7e50b92438e8718928a37f1e442df865f0bfa1f6c3768814a37b1dc432e85fca3771d443f251b98ec21dac2fe51b791ca21628dac7950f7d46ce872810ca36324ac42351af8b5617528d6c55b0f7d46ae47188e5124146a61d890bb07d6469e42891a5926e225a8d1c5bf0f22205a8d0c7c90fc9467e85d919d821a466e4289199926e211236dc5bb0db5465e2b88530a32b1e448c9c775232315c43df518f820a04b20adc03702b546362d6842b0a5d462e1b1856b01fd46260449102a30f18fc31e855ca30b1a5c37d515d8f3a205a89fc14d0c7e44fa3e2c14d0f8a0c9c2ae863f22b91f160a6818706fe1e4c3e25183808202aa8c0c92122ff2394421517d900221728bdc6150cf545e630b867aa2ef1864878867ea2eb185436a41ff829e022411381fea2e71a44044822b03fd4496892885ea27718dc89d51718c761bea056c0910b2d02a60548009015945be2bb855ca22718ec34b9113031945b634881faa2cb05448b2516b8c461df28b4c637038e449a589c54d0a9e2c4a8b3c6310df5459606482e1220d458e09183d6a2c3169c298515f8aee19dc3e0515d80c606228adc08f03f9456620a849d085122b646c88aca2af21a442e44ad895a12f42cb51558192454e02080daa2a3087404481f8a29f1a1c358514d87f20a6a8a5c21d03fd109e20a8426a29305442f585f3031a004c158514782a2004400c818d0bda0ac28a2c56f0ab9450e30b867ca2831c8c33e513f80c6062a3e2c63f0ab91ef63de854f0f8923d648a88f4a27b1a2c369513b80ba0632419c925106544e61e886faa26f17cc37d481f903e001289ac6990b2d44ce48a88fea2631fd43f790b0a25f10543078428a25b052c02382ef02ed21de2b785309003248c43b47f98ff2162c400512b80c61572489c6310cf922ae318867a904b22ac48289129043030c3a08149114a22ac410882510ee244c15283510eb944a60a58043047205ba893c05d03114496492886ea20b06140c380110bd60802481c14b220920a6414890290d3248c434486b8296012c31381749047208c43548ef8bbe20a447744e1883a017c2708639088d448e36891218d1a1a3c2cb511f829618943a3817700160ab288ac1bb0296447c0b985e10bc6445288fc007001206242f581fca23b21dc4918910a2371a440fe51198836012c3138436a22f15c42994003829206841838002890316b425f40038902000c15251158312444e00881fc8993154419c44c3899216242615111920220de46c8836a21f2454454510d8296012c3138172a21723fc430c91510c1442634d809303fd441e3a382aea20b18943a382af001605da475c82311d6177a881c69703f91b6e2d3856d0ba51b5e36b85e30db5440649b885095af186433c40bf8c3e1fda05ec0bd002202fa27ecad7220213f42778af095af440456d84f315ad44065718ae709ee2b5287fc1eb03c6186c33c50fd8126165a87dc08f0d2208025adc63b0d161c0a5acc3ef162f246c48e889a962716ec2e788150b26138a341c68316262d6c3278b588d071a0c58c864d162d1a0e328865316d51a0634185e10d0143e62dd856d0ab935d60ce81911ae943de2dd85750ba943d62dd8507090a1392274c5bd09d143ce044821d014543c623584610ab943be34b86fca1db327c2ae50eb8d3207f23a4c55d0b2e1d242fe87db0f4143a60828022890318bc0bf447b8902153423d465d8d2a1a4c2cb465b8cba176c32d50e7820a0252872c84721c724ac46e50e18906128286fc7930f1e1f5c2fe48c78b7e15744088596905720ac46350dd8ae616ec28590db0b121742282c5bd0876121428284e489d310ec27450db887616ec28584e4a1b316ec28885a90ba1435e24284bea1ab1d3415747018d2e080237fc7010bd61bfa869c851126e20ea868c5b90f9a045c867c807219b2164472893ea19702440ff50c98c2e19e2863c35707d51ade35b86c98d9217f285dc5b92175431635c86cb0bf9430e19f83a721830a7c18850bf853e0b2a85ec56b06a21eb285dc3b1216941f6386870920f942e6096810301b542de85b8c1906862fca85bc35506922fa285ac0e7022942ce2b285c4a163021c0458596a15f032415650ad8286056a855c0410149) (ReplayFast.packedGroup 6 0x498e2b29262a517167c2d99289257a23744958847021a49c4068928b1775434e5388a8d06be4db49b88bc926de2f1c591856900da038407f90d323a52f263e9930b25de2f229b8d34706c24dbe2d59332a6db29c4546835f26da1f4c8ae838514e201ec13d82932236361a98acbc107521e1498a536d94e22a341af8a99257a2a721b0c361178d4d1e1af934724962f829a3c5b30ac64a2493188e311be2f2c472891d00da194c490883f266f4cdc07f5249a46a2c8c1d587d30b7e2f4c9a34bd597aa214413d9248a46b16ac94b4bd38b721bcc5e9827b016648d29b5c2e507394af62db87cd25790d865ec8bdb0ca6159c1b087810f9a0eb49a5c7b1122e24dc2db8935100d4c1e2dd91aea5df16cc2b092ef0efe2a641b092890ca64d9a977c5bf0b66205c40a83a50de64dac46d88e3126e2394428889f260e45749778bd5964e4d2c5ea536b8ac2167c2d992890b8e13d45ea5307a5de0d1e5e18347260d498e2cf85b30f9a498c2e453698f024d9e8d587b0a6cb24dc49a91caa6c716cc935936191b64d7e49b893526bb1f349a7535b8f2a1dbc1b687bea69f0f0c92ec5b723c1472e3e6925c911f1e2c9a792d12396223a9acc59f26af1f349aac3c523ff47fc29d93538a72433a9a8c39d0ff14d3e3e683bf24fd4b5e2db87cd0f021ec496b8916a69b16ec2b685d0a69702cc08b53498b7e1bcc9a3c81510321e741eb53458ac61f341e291fea6870d3c9a0c7850f6145762e083d522b94b463e685b725a14cfe2969237085e1b5299ec0d726774c3c1f8533995122a441a993390b464cd699a83e6a673034493652bb8b724aea99bc5470f614cd608692f1a3622262442c855123a22149785235a46a0f9a999c5bb026e1752998c43908b54cbe2b8926ca65b1e443df482790f2001600288d9104d4cae2cf92658b724992881c14f22054ca607080fca64f16bc992d2ab0a6142d62dc83cb2169042e04b810aa51b16e494652478876491a45fc937117d4c8e01d8072a6430a1c54b531fa1624c7601c80a2a23701b45474907920e1c7a080c14f223503ee080853b01f54c6e1e492f0920f47cc48352098f22482498cc7bb247a46fa98bc78b262b0394989c17b260e0c544408896a62315ec086530f81fa4c36929889aa6170d84982530991ce4a541f8530784f60ebc1f353058b664a2447188e5113e4bca981c90d121546b62a891aca60316c436187f6a5ff1e4c32f87baa5fb039492b52fb8b621fda97cc64f0f614bde217852c90ef16bc3bc8876a4db1db493652f58b621ff2979c27b07e14bbe1b092eea5e305ec18a44e98a1a13a2977c27b07dd4b763e5878125b94ba61d5836325d14bb63d68333866624a2975c3ab25d303848d3c3eb234e474a973d1d511314b962d280d725c749c491280fca5c3038496fc7cd25bb0f14867c5b7219d4b1e2b592c6a5b716dc3e683632579479e2db91e6a5b31d443fd52d7926e24d496852d58eb24702969c5630b66167c2e488db126e24d43c087cd25a30f0c40352cf8b5e1ffa966c4850b2d4b2e180831905fd4b263b385fca50b16cc2ce87c925094b1e07e91810f5947a62dd856d23d10cce495891886630cc42ad8332a58b21344728930a5871f2c3ac87e4a19f433c08a52c18f3a4a462df9290a57f0da420552bd8f020eb48f352bb822a469c1f752b7a56e211a95cc4dd01794ade495889925594ad68d283eca56716cc94492b191c6239444f92af86c64ab61d483eaa557034408652018b1a161c90052a992564a9e423810ca39b1e048e651c18b66158c2ce91c0a54b0c44951c38d11064a86495888e910324dc440502f853e40ba94fd1f3122d4a7621c88cb926e232c2a4529b8f2e1e6c2fe52998ea21eb294bc5bb0a2e15cc2e8529591462282949c93d118b243446252918fa6205a947c7790b5e1fea8f7c5b9079647ba946c3c721694a2e3bc926ca1831e141a290c0a513158c2cf85c8a50f16cc3c287cd077e4a1640391f50b914a0e1dd8f1ea5030e9c1f5527f853e0e3293ec5670c9a1ec293dc5b7079a47822e2c5610a02171293cc6370cf9332e37f8ccaa4ef150c22d52758b5214542e852738cce49bc2fe527181ae043292ec5b70f164972937c6b30fae1fda8e4c61b02e146663e483c5021a46648e451ef8f9247bc85a526d8b5e14c2935c59f23d949a63e69262a4cf0ee42db86e104fe0fb444b893710a224d408a85471015498e1d685b724c549968f680e111ce045442dc8a310b5498e46d88e3126e23944468935113e0e3c404926184a20fb292fc349249949761e48806a4b716543fd5259923a221292bc59f0aca47b407e925591be494e48e883ea4a31e4c3c785fca3df43348f7524f925624a43f3524d8f9a4792925c3b7245547e68fc8896a49324dc92451e5876647948f851a5a34a24d2924c89707d148ae2db859f2455491e37984e2a48b16fc1e9812d0b2a205a902d20510a1490e26e86fca4831f6c3ec85fca47f010406d8019015548f63ec874ea47709a480a52398b5a14c291bc42b0a5948d644f91b7022d48ce13f83f0a4632394471522f8d161c8c8ba522d81920aa2915c56523fa1722914c34901ca03f4913c10d244b46c441e519d81c2467408a5223a1a603f2910c0e123a501f6076843f0ab901ee03d800700f9487e2d587faa37f199c8df521d90a2)) (q (ReplayFast.packedGroup 6 0x55e0a181569127228c44948d391ca234a467c8e5119d2136472884c905b245441648a7924a229a42fc92510bd236649288fc9177243445d4549923a1522436c91d10d9235e48e891a90ff247443f48cd9256233245cc92b117121f6495887c91a324dc468488d926e223244ac89511f122be44a88ae905f2364417488b920a222a2efc9230bbd207e491881e8bbf23a42ef48d591da177a2c2c8d50b09234e46b858491a323442c248cd91a616122a4c8cd0a91233e4678548a5bf1e0496f53398c5e05fe0a2817e8b8b16cc2e2533781ce04562dc8114a64f15942e3c5b30b8d0b5616a874701960c6c15652378ade16b491b480b8b6e202a85ec78521794bbe2d792eea38716fc8e1518f8b82463a916c151245946be2df91aea25f00d4897513b829a44ea8adc14f22b5449e0a69126a313053c8c450fb829e43ea883c151220d240e16f8902a23f0b7c88f53178c7643ba875c14f21d543560a890d48e03053c3804177829605da0bac14b02e9432e0a790ca82e3052c0b84173829605ca0b7c14b02dd062e0a6818a831b05340c641f9829e07e22ebc5bb0bad17562dd85d48ba716ec2e945d18b7617420c4c14d0311061e0a68186830b05340c2448d883e123221bc41b086d13962de84e48bb316ec2ec4447883a111a100c14f040107ee0a781fa83fb053c0fe44e78b7a139a271c5bd09c513ae2de84ea903b16fc40e48158b7e205240cc5bf10310abe0a882ae8563054415842ad82a20ab2154c15105510aae0a882aaa15f054485741318b8204c2095c5c1025504b62e0812c825f170409748178b7e205a40dc5bf10354c563e991a2a6270f44960523d8f2e48f28b9c14f22e545a60a69168a213053c88451158432445286cc57321b149ce3df87bd25fe1e3c93941338b8204ca92ac43d0ab942ce2b285b301fe4954859530b890a1312984c577260b19c43dd52fd807201ca97bc0e506294bbe3bb92f6a3871e6c8e152dd8eee1d9c90352a78fa6457222cc65308b11ace359929aa51716f421d855ca4eb0f24942526d858a0b1c7b4526ba542214a8f6c5b3069a4bf2899c5a5241917262d285b323da1722454c6af226622a28f6c8dd108f24ac42388e38b4a043245ac7950c861f0a459c5bb24e922c645888b89087186c33e483f8b6647b447188df11ca2474490883f230121062d9926a88b301b42b583651166151c2a180ff1082210c48688e5116a248422c87b3249310843a8852ca39f169c94b51818ad60d940368653266d26f648b8851926e214494649298b6617221a3c563068d247e3e591c09217038496e48b38ad60d9432988b30f62151448f8921121a239445a884308b203ec21080d10a5d22ce2b5836500da194c07f91810f6122861e192848e3b1e043e485a50eb20d1e3d68919125624a43f24295937a15c41a388b30fa626f48d187910b7e205414a86dd074a2a34538835f152e0a1c1f3889d121a242c45085ab260e1744276871d239e1dbc802837d22ba04da38ec7bb0fee190c34e871c914329c454689bd11660d7c3e991a3074a0d1c4508a97050e0f9c44b893710a21e4490c8b2322ba1db42d7926d0f7e1fec8e9c2e506f926f65468a7106be0d1c45988a1137a0a1c1f8889d121a242c44d891d1236225c49b8851153229c4143835f0fa616fc327856b0f621ecc3bf85470ea220548e986dd052a1c6c807869d070a1fdc8ae85a7164548662dc80e1022926f61a38a96914322cc1a38a8d14e21f4c4de91a3074a16cc1af827b11420f9a4dec35f137a4c145ee520989ea4cc24dec35f0b6626f2450c8a1243249aa8f0c5010e3d47260a591c897a71dbc3df4bc787520fb2459ca71151a0d7c5468a71068e2a742db87cd075a22cc54b49bd850e4c2493549bb8ea203f449ac0d10a6122ce14383e9112e24dc49a91e086a71f5c3ea85fc868f0d4c2b8834686c324744594353868e0d843c883530ce249221a9ca71151a0d1c1b083530fa6468c1d287910b7e205490489bb22ba4dbc5e98b2293772a341a3836114e22f1c1a9c7d30f2216fc40a833d06a61efc3b787610ed626ec4de9206a413170c1b083470fa61e442df88150de61bc48d1928b22ba4d6c09d839d1e0a0c8418b855d083a111c00a9208a5170d1c1b08bc78f222f1c3dd87c30ede0df25e3c34706c21f4c3c885bf102a1c8c5e3876f249716bc3fb4bc7873a0df482d4361868e2a3453883610ce248d41af8bc717b6492c9458bc0a4970eb498b4bc786be19c4925928b178a0e9c5e3528b8f2a49263b687ba978f19c4072876d0f761dfc9894361868e2a34538835f06c22a74546834714e20eb45e3936f0b562a34538834706be17042e8851524924d6c13d9338a4932a3c5488a8b0ad201b42d180e501fe20f4936892b01a24a9a5e3c3ad06be2f1c036926d01a203ec869c83f123a226c1f543618b3e492c5e5806d24da03445ea4347868e15bc1b04bc9a5e20f9a1b0ca71151a0d1c1b087d30a9e152c40a8817074a2f242b6835f17b24c545e9915d16450d862b78360909f228c4274361a68e15b41b04bd5a44e03ea1a3ca8d14e20d7c869923525161f4c1a38bd92492457498a4347a5161f4c1af85b30b3e4c2c1a39349164e0eac5ea43478fa645741a388991256211c9388bb90ef24c9a945d23506be4a2c5ed92bd17b14a2e1af928b17c2) (q (ReplayFast.packedGroup 6 0x47d42e3446388de118c2ae46358c6a18cc2ae54938c2e524aa73d08920820af47bd54e58c4208f40bb54e38b8216fc1f054e18f021e1456154df81ca03f2a6ed1ab0b8d536e2b588d724a61ec42a380fca9b300240fe54d781c22d12a6ac50f0bad534e1458248911322244a054d181ca4b1aa67c5730ba9533694f91caa9974bb496154c981360012a63c5a5021d11fe21d850d08fd50d62b19434a1730ec407390b907d553161a192e4a97352e446e54c381ae4342a3fc0d728fd435e36190d6a9830f046ba54bf86e21e548fb54bd909a2242a5dc5b10d8612faa5cd1b124e152de46d94b5a3e64b42a59c5770ce211daa58c3770f7952be31b818ca95b1e049bdc3cd26f552ae89991d510a552a6498884d1245529e0048074a94b0f0483854a38786417aa50c575236b0dc48da54518b5615d4a28549f81ae0d74868549d8776417aa4dc0430145526607092dea92f1b8438c54958ede1ef2a49c6150ff152462ef88a4a91f0f0499551b3a3662102a46c8e3291743944205489877a35d2a43d28d2202236c42054858b121742a41c3970ede1024a40d4730ff151fe1a180fca8fb235c85e547b811207f2a3cd3c911b551de440883aa8eb016497e54738e621ef2a38c41f0b2d51be1b7946d85221022a35c34d178551a637984e2a8cf44049fd485190a220ea48ec78112395196866880aa70f03843c59386a8a31f4c3c89315102a0fec1fb932d0f861ff43b587610c625142a31c78b24e94d3e3e4934ea8c31e5499683d10f86205c40d877328bf18c4920545d86e2516e40b881b265a1f0c3ed87d90c62185c2fe5459877a236c8809336a8af010c0bb54558f021eb2a29c78125a1514634585fc8def1e7437b9442a89f0d9432787b2a89b19dc3e1544b822204e2a24c8df24a6236c44080e501fa03fc068806505f607ac14e81790625511e46d9445a2024842a21c3d12482205aa20c173000e0622a1fc1a7201d50f645788668deb1bdc37a85fca877187c21b4921888e1572467c7cb11a1215e46789208227044c42b86e3118a1352a1cc5ed0ef9224e1c68893126550de4969132891312242635435a1ca24a2a19d23112511d163a2877ca8631b0c35e8436a85f0214051542d8876138aa15c3530fed50a646e9395a36247549ca5427926248c499354258de62052359c6bd0d65508e24188d0a84310e499e541f80ba0632a0ec7a71e15435e28490d6a8371e443e154198d3a131aa0bc7d3282b1e4440a54138b82156440e811d0b2d50463c59396a81f19bc2fe540d8876147aa05c68b0da9502602c81e48bb315cc28b85d8a80f16a487b54058ea244caa01c3d50259500633987bca7ff231449e880aa7fb18c437e53fb878a48629fcc045086d4fde2db80e50f16233c49f8804a527133c9498804a7eb46f40f653f38ab604b29f8c67306f21ef222bc36108ad4fbe077879d07aa0cd29dec5690ea214d4210845d277a115a9f6c593098d4fae04b84c6a7d31e741ea881ca5334a6429853e79176212a9f2c6770cde10da9f1c05500e94f4e3c093d2a7c301d49efc01301b54f763ba83790f7d4f6e4628856a7b30d4c2cb53d786ba03f49eac5470f594f4e36f8804a7a300fc01c84c2a79f16ac2e853cd8082028a243c4870bf94f2e3cc82a70e9d4f2688090b48e3b15ac1ae871ca78f1f249e2c78110094f0e01d8074a783006406d5103811e440a9dfc81f10b94ef62a287a701fd4eee94d8814a7731f349dbc781100d4ed6375880a926b1d4449a534186a24d029d9c43b09c94ec697f83530ff54ebe072835101fd4eb630e86d2a2b303c48ac4119a36e04629d5c5750ba14ea60708112a74f1fbc2cb53a5a3ea24a29d1d293099d4e8626a92931011243e2678719105720ac48748b188aa22c424f539f8b3e04329cec0e900454e6e07c8f0ea7331e049cbc7c9100d4e5698887e4a72723742cf92a8a7231de429a538f8c4610da9c6c48509c54e2e2d585d6a71315d42ec53878f9a0ef48675125a15a449414440cf81d2033a9c2c63b03194e0e43090aca70314d488c8300a6ff1f4c40c537d800a23528bed17d05494dee90c91b7127e4de6370880aa6ef1e7440b53758896232a9b9c619086d4dbe04480aaa69b169c9a6536d91ae4db49b784210ea214d29b8c04b0c4e05da9b7c64d0f654db61b088d70c9a11542a187b0a6931f4c40a5347a5ba205299ec483099d4c862cf9326a63715c43de852d0a6219bc94352898a5a14c406c8436a50f012421b52578dc20f24405521181c24842923c4a50b2d47e603c91bd807600fc297519d81e2016e02d855ca33316b42e8516d886614b28acc0eb0045452e3b191bca2270d5499e43478b3a0d1a882c5a5233143462d99256a17316cc8fc4d758b724672410c2b9104124de2e090b892571e2c98d49258ac64a1a491c5a524e124761e290d092371434923428185024c820adc61302b524562d291a0921b16cc944407d8b8201f2482c14d22d923f60a7910491f3053c8b648ed829e452a474c60b22b123960a791129147066c6ba41178b72045a2e5c5b30b950a960a482a4884b10542124429882a10a20acc14302b1057e0a1815e89a316d426848078b6e201a089c5b9022504662dc8118901316dc40448058b6e2012406c5b7101913562da84d4899f16d426744d38b6a134a0aec14302b9) (ReplayFast.packedGroup 6 0x53dc7ad40bf8b5e1ddc05f852cab9b3fec80383891f7556be1cc93132b5e09e454555afa6262af43e9881925220e5c98986ed12aa1f4c2d795951d2f56bc00e8e96aa6f158c1ae80e12a6d2f9e0a5814f1e95274e783840307320e5c3e988192626274c5f38bb503e209e4ada8fc493a74c4c1cb89d113a656ce94887970fa656cc40c4f859e923e141048f58ab9737747c282151eb1572615e8eb8ab8f3d6c6ef82151f0d57167ad824d1e95570e796820f1ddd57061c48eee9e0f3c1c1cc87d3103256d4adfc1f11ddd56f615a8eccab773f7415a8f4aab73442434b90cba196165aadbcf4b057a084c7fc87f11fe9423e7f5901f040a08241038f7f211e539470e54dda9ba1ec2adac69703f556c60bd8faaab5f16bc3e9929b0eee56c43fb557b83463cca783cf0707324c4c948854f260e4c541cb95af2af62f04ad58bb4ab67565490353678ac6193c9b38928ab57167ca459270aaf755ec1ff958986a23c3aabdc29f081e535e93a83829daf0eec0bd8ed69e0f56bc1cc8397262a4c4c7838bc329130a7c5dc4f07a62a0e5c98987d310324a442ad83992b5e3c1ca44918f053e55eaa44cbe9231e04c40fc941f03e23b9476782531dba0ffc77082b505720adc75e8eed29ee3972783d313262a0e5cad792910a9e4c1ca8783990fa63c1c207833d0706535c14f92749e0f0ffcacf95ab1e0e52245f482b70b3e35d2a44cf0729120c1c15b8ed72b120044abd55ab8782567aa6bcbe929ae530aad1c1d102dd52262cf9488ab3f2ce414f8b44aa1f301c14f8c229ecb400c7b3821320993d76a8783bd2b453a7674e8f5d1ffe08147b14f5d841208347a64e9d9f9e3ee41098f3e9d2f153cad295ab2536005cacf4e719d2e3a747b282c51ce13a7616182c11d393a5e81a8e97058e3d72824d037209e1e9c82455b18a9e4a64296861f2b5556b6ad68dd3040a37d2ad7d313072e55c478155ad8416081c7a655ab803e008494d55a99bce3ee41088f3eab4f18840b855a5801a003c94d55a391065686950838aa83f18eca0f559f81b6008c20d852eab3b158c4945365a6ca24a2acdc1f11fc956562d786bd0eee1fdaabdcbb903f20eecabd558181a2559aabdc1f11dc955ae40c881b0f364902a68c59b0b8d4fce2cd84ff0b8d49d6abd956b1082237c929837506de2a7c2b2837b155a4ebc46b93410f0a0394aca85b324ea15bcac08aa2a4eb55ecab5833d06ea0dbc54f80e506f62ab442088df0aca1e14a688a5b2b2a26ec2d78aaf27e649d45585599808a0214052559586ea0dbcaca8a9eab2f1cfc26e8738ab2b0fec2009593877641c2ac8c0470a6956062259580ab1f011c025852eab1b17bc2fa86fcab1717a400685fb01b61df42985589831a1e6c31d881cab0f1e04a5b5585a6ca2102ac0cccd0a915346a689580a6cb4d9446d5479a8f224a2a68d45929a1560e3fe86b30ff553461b78375153d46361d2932a9377235c92989ba862715bc91b918d0ea20344a684145828a052418948d58c8e2352ac0d57b108255aaabfc57f099d55f62ce85c6aaf70dec1ba8aad23d204d41ba8a5b0b4e15b4abd80d10a620dd41b78a9f137b1d444de90bcaaf747a409a837506de0cf454f8a5b10a3039c2b5885101f955e62b580fc937715ac4dd90bcaaef160c26754d18f0a5342abac56d0b4e4a6629692990a6155ce20085d4aae30aac3a6874b102d55be2d68534aadb14c429680c92533012406d52238f0a15ac94688552446235c0689298a8cb0f2ca3290b4a53f1eb494f88048e8b0d4c3a2556b86ea2aa2ab4c5210a3e559e2b7918ca7470104022852ea68f1bac21c848327462032874c64d21451ace3e986b3268d03b6aa58131025e03b48745565a536206aa72c04329c9558e04280baaac31434379873ca993159449448d589f616742b285b3216603f4013844b00d21144465857f0a4e128424f869f29922352aafc6572abb2254433555b8b2612faaacc08f0e01555e85e9555a3562102aa9c2131e89554659884f116654b662cc92d8aa9f1004820554d8f164a12aa5c10301d204b2aa4d43d0849033e08180ceaa4f1f2ca935547877a039ca878119110d551600c81fcaa870384a6146c98d161b22aa0c5b10d9e1ff2a9fc211042e3a42a9ec65700de20bc47b553b91ba2102a9cc0e5298554de06b859f25c554d626e851eaa67039486844d38906134aa98c2412a5f09240448200aa5b15ac9eb49258b3e2492a95c6c50ff9544ea879513251954a607280e11655535e07294d6a73b03b49ce5527853e0ef4951950eaa371f4ca8d5525a7e61754922c54f0aa2491242bc8570f614fce2c6858b07a64fcca91c3d3102d54862db85b515ed547e06b8e6aaa3b153c40b529d8b6a4a72a8dc7fb07e64a42a8cc6a30f961f9aa87c0e72a1d545e2f986d4aa2b12342cb5513a36e221aa88c759123d543e1de90c0aa1b1674a65533791a624c2911c0e724464cdaa7dd4fb1bfe082c7e1550b83f253f2a84c8611069541e35587e6aa0b15442ea54cb8eb2532aa81c6c5049153f6a7e95052a063ef2a82c205042237aaa81c20b1bf153f67a894fd1e85540610282131fc153fe1069012a9fb081c6eb54fb840a08446f854f9818a03caa7bc04729eb18940bb54f387760f0c61554f187863c7aa77c6c5048153b60709223243153ae49d91caa9d3)))) (q (q (ReplayFast.packedGroup 6 0x16fc2e083dd2c1e34bc1298cee818316fc2e0825b018108ae2df85c1045208ac67f825b07ba33e2115c5bd0b7e17041ee8b5b19f2094c67241578172055c126809702a609cc0f7824304a216f42df8d3104962d6c6764157872a5872060c3dd1a5d02e605c83950aa615542df85570b82152c060822b018202e40ab8c9b04363264132961f192103060ab80b9072a16f42e08233044e33d4b0e8d0704ca097c65680c119cd055e05c839502ae31fc1ef4c898e0a354437f8d5298ff16f42df85c107ba31fc126825904a6332a63fc5bd0b8233e4127824b1966030467643df8aa615542df85570b82152c64c824d04570f748764157844e055c65d8ca082af16fc2e0960f07ba325c1298c9e8173080c651962101720accb0a802902ae2174434885f10de5844115806504e616f42df85c118fe1a5cb0786ff0e06584c382862b03ce0a241f18c891a6e0f7c1818cf11953014c0bf4c898b7e17041db83b5163931feb108d52845709cc11540b9ac42328c1399611017208ae120961f0b7a16fc1158b5b18fe32ac1258ca898ff093cb06422b99fe093c65c40b9ac42328c644822b194231fc2de85bf0b822d6c64b82551922023c05c4c89ac42328c1399611049202246444cb18b7a170405c4c898b7a17046908c892c1e33ac12a80b91961588e2de85bf0dfd5886651825d1962587e2de85c10179586631686569997339465580c180ba02140604cbb84ae097464b8d191921328e6868cbb043a328a65dcd0d2c3234dc2de85bf0b82587414783fd017a332c6808269197558762df85c107b95866b0896192c3a087c10e83c30b7e0f042e08b1d0752534c5a9561dac32326c04487011a16586e1368ce71a3209c465656199a0209942de85c1017a32eab0bc5bd0b7e1c8c37f5615ac22338a35dc6bb0bf9583e2de85bf0d2e583ab09c5bd0b7e1a5c3188702ac2358440b0961526b2584ab0ac5bf150d584e2e08a56ac2305842dd8a7eac1f18ec381560d84aa339205cc0550171582e2de85bb14fe29f42788a7aac1318ec8935607805e055a6a8c70b1aa208a41288d009a3316f42e0808f00ba0302187c30f1a3234140d48cdaac0b0b047bc430f861e34240d68cd6861f06940d98cde861b0c3c2a3830cac0706a40d78d86ac0300a485655ff80c6017427255fd8d22087c8ad55fb8c1a57dcafcd10b0d5d557e31686072abe57da921c68b0c761c9492155f7805e42b22eed119086e00fc0f645db8bb6177435755f5915e20c2af9c0d706b24342af8c6eb101157be30b86310d2e43243b185fcabdb0b0415b8f4cabd757ac16082b71ec557ae7b782bb206555f634586d0aaf739ac76682c11e1d54be2b885af0eda14b29ecc5b127b14a7e30a861d0f75410e2b084f50b8d3e962b0957c9f1f167c8fe89289e7f37e47a8821720253cd6a9781fa9d2f00fc30c846d086d26b61a18c228d931e0494f411ba5221e5c36489ad0236008474b9313056241024dfd30311c126b674b86c90fa605440a5814f1e6a26b44df800d0036029c7d284bb0ff926b679f86c925221e6c98a828b051e3e3c4d64f3f829e1b240a5800d00363cfa7d2c00d003616c40554f618b5e165a4dfce0320724c4c1dd89be9e7f090411f86cf01493cd600f800d0d924a442a787d30b5e4a3c06d852e9af7003400d80a2935b1b2474b814f02a2052c0a689ad1af63cfc7b0825f1e6926b698989ad0776054474b90469af735ec0a68151032e3e8a6bdc14f02a205347d24d6f8c3e188c3fc4d6d9ade06a40ce81b51ad935be6b781af032e35ea7e6cfcd202d35beabd8d6e9f9b3dec1088e169f4b3f347d2825f208557a601d8078abcf139437e4e039ebe3f241058e02a927524c7bd55e5860203241584e3babca38ec6f5820d1bad38ee1078e3aabcb38547bb820b1fc1046e36487d31032046c34585af0ff9046e948929b0fa64a442a780be811b046c04680b6abc7007400780aa9c2741bc7ef820f1c25578651f864d1435577e31081729d2f3a5c36495dd8fa64a3aaedc37505161022aecd5d72bb2287427f8a16abb3140427d8a28abaf28e450d84f7145d3a5e2d78e96abab0e247f255cd869e4d9a74bc6c925221f4c40c87fd0d16573474b55d18b3e4d9aae6c95126260a7c4aa55a58a0e1742a49ce1704163f927c8c62502e13e3ea49867a9e0f027c55b4e3b842e3d0a4e9c04302dd1b2698a83972b4a2ab44e9829f1c7656944e98399072e4c54364834317711b26ae68e3b2b4a274c783840326260e5cab8839925221e6c3cb87d310324c542df95d706125754ada8f8f2ba202a42d890b10d9200340514f8f8f361e5c2ad8f8f029a507c09981050d92379c10882151e7e3e447e746c98152028c00780430d923a72aebc7d30b7e5764aeb91891f95576610282091ec23e4482255d586865752aebce051f960854adc87f5208957561de8b38aba70a7c81b55d18412081cad68f911c0d56964e983511c7757344e98f0708024c4c1cb957107321f4c40c905f049a38ea7c8c68b0c4256940bb4e3bab6a3f1c1858f91283e096471d4e978a9e1f4c2d780bf1d2d5736783840308024c4c1cb957107321f4c40c95d12b6a5732ae8d313072e3c1c20189d32ae2407c1829002ab5f42c49e649d3872e0e6498995711e0e100420189d32b5e573e801900f05720adc15a902b1d2a) (ReplayFast.packedGroup 6 0x33ba676c37519d953fe1ca95daa9ef06b4b0152578f16495aa66c2c52c0952ee10294fea9070ddca4153418ad64d029d7c56b275d4f762b893dca9730e5c6a651f18f9247c2a3ac1c528e952ce2d495a4a8b7015ca7c5451807a568aa20c08f03f1500e2ba932c923703bca01415b8b7e246a0a1c14302b5241610f8904a2a3053c8a8540f843e23e2474c03111d14d56880921899d315b467452ef826a5492911c2f529ed45f62d593aaa1db15bc9774ea58f9a39de1d693b689b743e49a684db09c218e428b86fc9aff0a741c881ef048a0b5c1214d6da8a2471a696c38d11224a848db89391a59354e3cd87972482481c40c44dfa1f218e426f86fc9aa315044684d4d8ede1fe26a2c56d0b4e14b26a1c395082134fe2d485d49a7b1f742cb4d3b9ce23a9415a8e769a6f1bec2754d33801e179c698c1d102e533f6af08a38914735b467e88a31e72069c6bf4d2d878a201c2a381149a570a4433981ea9a530814106900a9a430dec0ba4d118a12344268cc4ed19f6344468bcd1709e213ec50c4d17944a13d450b4d118836107ca5d4d0b9bee383c1048de89a13107c20e946899ff1b141cd87f899fb35b46c68f55032a3e6a67dc41b083a52ca67cc5710a5d33d6a5c932099e303bc19c4cef843e1b52676c161051607b2476c08911d933ae1b195788d1b55f4368868d102933a62d3852e99cf1994a074ce58c621a4c2fe47eb8aea1e44a2d47e38fc615ec3f54cdf877a0d449114cdba64e481408b4cd58af64992669c56b299a4d02643ccb3190d332e1de8ac2998b0f046624cc98c6e06ec30d9440998f0f041e18b28998b16fc2e083bb07862d2265ec1f903f6002465e4c8980b201ca643cc871911202e1f791a5101502e61f185bf0b820f7405c4cc3829e07f42fa8022827f04fc6684cc18086577a65ec5e302e532e665c8cbe997702240fc4cb9998608146604cb78c36323602181728aa7154c2aa85570a9632348764cb59a0a085468d4cb38c6e061a658c1a9042229c2656c637063e061a655c61b03b2329e01e8172861f07341874ca580de20bc4324ca18bd61b52646c2171a5d321e6438c8d034e337a643c1a91949321631d818a9907321c6418cd703563212641c1b1034a320a643cd0519b6069c6434c8b88e601da644ccd7190a06bc6844bd38c6e062a5a9c74101860a92187c63700b2062a03fc07f031e15542df85570b82349c1ca83dd19422d4c68b830f045a2f4c66e8c8b06710c3e2aa8557061e322416b83349943349c1ca807f04060acc17182e5059e0b9c2e085bf07ba32841818b5319ba34cc65e8d110c2200cc3a080c322fa057a650c5c10b7e0f7465083bb07860ea460e4ca1831e33746998cbd1a22184401987410186057c42e8801054a05ec6768c9b030a23f4698805d194132960da8c82991706b40d58d2d10be322a5e9c18f1a2e33740c981ad03562f4a651cb531989328667c826919652d4e2df85c116a5326e31d8186993301740c24c8f8d0a1aba644c18f1a0e345c0cc81b103662f4e5e98cec861f0c3c64c8c8f1a0a064c0d58c8899330c3c0c78cd719b606640d88cd310be320a647c18f032206940d38ce910be321a644c18f061e339c42f8c84990301640c44bd3830e061431b805919192d6e02c818490bf01642c3c637031113f6866880c87bf0f0c58e41f786ee2f4a03fc07f1a4d02e61d48d3680ff587c03f839503ee329c05c821b19aa16fc2e083dd04ca337205cc0b903ef0bc417781f684570f7419a41f78b0e152c298415787564caa060c5a50f964d5205cc07f072a329c66b85bf0b8209641ee8cdc80ff0e5405c809702a603040ab961f018201fc15982030172581c432882f106e00bc1ca85bd0b7e16ec2e0823503ee020c09e8ca500a209a403780a10892123c28d822b051a1bfc27e8d448457582c66341f7840616f42dd8cfd1956020402880a100de123c24d84490a3633ea0abc24307be055c11540c180fe0acc10180b92c0e21744348395043603042de85bf0b820f7468383bb2c36342c34b87032c1e18ac6548ce681830acc10180b92c0e217c43783950b7a16fc2e083dd19120a241d480c11a621c04b07808f19da095465940c184ba095c6598d1919d901fe05c8153072a025c060869d19322d6c64d8243190207dc03f80810b7e17041ee8cb10e0232cc12d8cb899033204b0e8c8b04b61c046474c818b7e17040478c8107ba096464541f78172025c0a980c10d3a0e5401782b30406581c432883719322d6c1218c9b0b7e170465083dd0142123c24d849d194609646958d2908d217042df839507ba16f42dd851904b234a474b81f69947023c2de85bb196e32d474b846903ee1462650c2b32c0e219441b802f0142123c24d849d194234ec74b803f1a861c4c6518449086e178c1004ca3aabe1c046a24ca1893a123c650844908e611a469e87132abe1c0469f4ca18b7a16ec28d4c9b81720e540608c9916b60f7a0fbc5bd0b7e00240fb84370bc21c0c39c43df8b7617041ef4b5b84362d6c6604c998d3a054c04b85bf0b8207bc12183dd19322d4e1d483c107862d4a64ccc8b2c3e32cc130826919da34c464bc1c51923016463fc63b031103061ca80c119922d6e2dd85c10279030606083950b76170411a83df827a330a060c0b902a60e5404b827302ae08ac12180c11a9a)) (q (ReplayFast.packedGroup 6 0x44626a9cd53102d135613c84d4ae734a841c74b7786ba0d945bb57379d9a064476d5735a3ce5cceb8f83eaae63470cb5790c90fed5cbe14e8336ae5b085c77a572b8a02172ab94c6dd23c319348f05433a866227a9a5c78126955c9e023816e8fff4f2c35b87feae4b098477757239ad63b340ca8edaae4305440a6833aae3f2264b8ed1b1262126fe4df871eae371de48b057198ea24582b8bc0d729d95c5618f8816a59f1de496753818b5e4e02b89c3b529d94b061d292c0a6031f4c98057118c3e1874296488581ce0f1c442928c89ab10e405984d4ae1f0f04a76411389ee10e40598112ae1b09e4813570b91c65c26912932890af15ac1a8878510ad4b162d286ab2de24b143f355c1ab823c0ab83c56b288e20aab82c7510a655c0e1de9264a917522ca6357018bd61b4ab7fc5f70da55bf634e8d0b041e08547dd52658b3a4992b7dd26b071d53262ce944729915be61f692f1021d5bde0d487b0adeb09fc58156f38bbe2442b78c5a3013e043ab77c29d0719444688886aeaddb179c01156eb8ef65ba62198534adcf0a7417e56e58c0e057ab07c0d129b50a06140960f1501135637184d4ad730a141f8542180ba02da3f0d3a30149127e24f96b90fc1013621891bd2746563c026521d84fe487408a4b1396261bcc28785890b16138c2ac8814a7cf13bca1044a189064f9c2504c4f8ac620aa5cbcb97189e194c5cd4b978c9e19345cb45d38a0e174ab71c1d522515b862198d4488af115c46f482b8b3a24a226ac71f1056135295dc3b504fe4aea9eac53b27a95b7e26c855cadbb24cc899516b8a5e45ac2984117876a045ab6dd2c5021d5b6677c8d6b034e3b323d9c64d0ace235c3d9854324f95b5e1f1839f1e355b560b08248ada71e7c92a56d18fa65b3e1eb8816ad9b0f6c78f56cb8a1e4d32b64c35725795b1e2b9850b0ba12d665ac87acad8b1a6c24656c38c9a4d02b60c6a30d4e2a6a8b0c56d22c10fbe13b83eead7f0d741a88be2ad170344674528b8ada4e8c9c75249a2b259f494547b391ae0d843d9924908a953561b1856b0f020ee4b454b138de6143ca6a8b130ba15af629e88ccad77481c40a56b988425ade3a88d44ad6b0124a1d56b38ea20cf417d56b18f0a0d2c3d656af8c2a19e2413c8270549541e2d09506ad5b0ee41d88c26ad571e6c40e44d389e602cc26956a983de08fab53c483117e234429e933cad4b0eac1e28c408bf717a42fd877cad47178c360820104855a863608625048550e62f094389127224c906569f8bce17e43be569da30e062a3d0c5ef0bf21e84afd4d3d8bf217d420f8d3cad37179c2f78678ad3318d433c4d378bde10742fa841f1a6d5a5e0429692ad2b087c36b569380aa02dab48c33906621e6415745858a921612b47c2e92d1b011c0ba4cef8c3a33ba1c9c29d03de0e4ab45c7ad26aa245ab44c4730d015a1e0a3814907255a160239640ad07058418055e5abca0be2b40c085016d59fe06482aeacfb1e7c3cc90c480e3502403881ecacf7402c7b782111c1d59e69119677a2323512b3ac185030e01848c3538f8ada45849c78ce8ace711a48de8436ace3245c92bd1f324ad59be0498200887f10fc8a255178bca545ab36d1090b2d59ae0a5814f047d59a61b781ecaccf0f141de8c26a7031de49c0566583da078c31b90c8acc70584a69537388ce4dcab30c62722590b4e06482d305591a3e30f868f0da1597e34886d0acbb0d44834565b8a9e154419a56598bc617cc3be5657878a332ab2ac05500e5594e1e89376ac9f593c78556518c4a08bc646564f9cce03e46b4564d86620ce407582aeac3b0794b0e81eca6df08749b7564b856a3a6ab24c79d1035152e2a58596ac8f1d1cb1056458c3a187c29a564389e25342b20c62102ed22763c083cd113958fe34e8244ac7b054c120563b8c4a05d2b1cc33d081151f6a3e892cac6f0d443c288d724b242f41888751053a0bea0adc6f302b558d61fd8f1aac671f4c3fe563184821f5c79a55618b7a10ec8a253bba0da1004798415b82b655842c9848b0cd24eeaa04d40903d958be1028eccac5b0a3c204562b87a21022a83c7cb2a0d1ad635a85fc8993153c264562999da0584a04d40900e9589e1e8840aac4b0e9408d53d78ac624a446f88d724a64f5aa06c47d281a11eab10c6250ef9587e27384eb0876148a9c0c5310ade4e02b0ec0590319586e0a582f6ac2b13ec56d533f83e20e3a66ac56f267d11763d3845c913b3354403433386661eaa1f4c27f07521b8c1f4871f26062272b09c64d0c9e29e2405c27f0f021b841db880a89a71b8c26952e7a5ce0fb2b08c5730a164762b07c287050a29c28f1c3b923c64404b03560d853a0bfa8f1c36323c5582e35187e2ac0f0ee490c56058ad60d8c3d8466b8cc219ac920506f86d605840f1503ba0de3f841c4903aac0707f42f18176abf710742ae50259c560af47044cb19ee6403c8328cb11c213e167c29025042608147f95025a04a08347e155e1ab4e05c431287f69b5b36e46d682131b6157361d595ccabbf015401c807695df13fc2798aee8f571eac29c87b285630c0417b87470561541609781310b1a5412aedc7810f9a1b7c94955cd874e0eb45a455a5842e57eaad1c59f28f154963c295cc9ebb0a7c7ae55198b425462a3fc0e528fd513e2b5944e9a570dec6954cef8d22) (q (ReplayFast.packedGroup 6 0x541c871d0e329a122862b18781114134b63e683c51a5961a606b948cb0cf48c442058658b4a5eba8dbc3c1267e46dc4485863873258b2c30c3d120e11c6e139871ab0bf1f2c99f585d8f960e32c2dd85b07ea0fcc807585ba0be0ffc80f525d8f924972c2cc3f920e160ce19f83eaa8671b146a65285a8660fb2373c7c90b3a1594c198929250a236c46e88e70f121e1c8f991d5252a20243f387e507d61b9c304835530af5bcc3ae5855a2ba16540a0891aaecb0ea4bb25853a266034414e875105f96146033937cb09f4304a3b947eb09b0d2c940584b8f924792c24c3631015611e3c583b32e6961169ae984392824a545e3584180c60622c1fc269071d60f60f78242b07716742b294332ffd60e63c2950c978f09fc5e348938f96224a9d2c563274a3a92c1bc7fb0f7a1efc3198352b06b03941a880fca3cb0d248f258338f020d8c8f35831a10a3dec1068fe4a5c7035c1aa92e2b05f1bac94944578ac210e422b582d8b4e46f49c7582b8ee660a630a87bcb04f13c4a68859b11b560963c8881ab047591429a8531097615bc9fc5821892e113c212482584061b52384c427104a1d72281c709099a140ac0fc20303f1607639a84630d01606e2a88325227d606615d82bf1d95605e78883891dc51f1619287c4b02b08b41718170a27f44fc0c580610ab9604e885815eaffb11b4bfe58118022002403b580f9d8a3bcc0c88ed49ef3603c73a8f79057e3d7ac07d80f1d320af4755580f858e0aec81f580d802200240394c8f8e16323ac05c709191d3ace01980371d65602623a807a88df1ee42378680b00f1d04152415d8c220b1c019815cb00b3c6c78f83f51df1600e07797a73003165409957ff86924a02a6fc34929bd5ff630c867eaff70f4c08d57f980aa558abfbc103025512862d191611a8a034421084a102115706ae08f1eafeb0fcc1c057f3841a453abf8c7310d015fbebf782c1057640dabf7cea7056a3a7abf4ce6b05763c0aa06d7e9281a148abf6cf7b1d5a0aec82057eb9b32114483942e185c242babf4c5770aea148abf3c48b09d55f96009801901755636a0f863b017a563437f86fd22ba178c92057e38e1e1c4c85353ff89e64ffabf0c0c7020d316e2d185a518b553762b194dc990f321cb3a57df87764a928ddd1bb22c146ae3c0878517d517162b1864d0b8a46ac3d456ed82965bb40ba508ba03e3ec40ce819b0322422c6ce8f7f2fbb00f4bedc61b02e95f660bd83bb1f615f5e0f88bb6a74f1fd49d357d5a0421e9c81557d38e8e0aaa964c5af2b2a4b243fb568d85ea5a32be8c0512f9f009403757cd8c0218bc22987110cad5f2e04782009e7f015403a80090175375e79f8dd688b715a42a280f708b501362b7804caf9340fc7bc82b520b15d9646d88e7111a4a541c683eb053a5d92be3c56b06c61eb2be2c5a523624754471971924195f0e422892711c644ccb8cc0d12e314afe1e792bea8bb0f443ce857128b9139e37994168887138c2738443016d5f0667c877caf7f0b5c11097a5055e0064b0157bd844207e2bddc2eb2c755ee604080a09edb3d3c7b6819d1e6d5ede73982bf1ee13cfebdb8f3f04223852bdbc217042637e26ebcf771bae3cfabdad18712415ece3e9921eaf631a640fd57af81ae35d26a6c39b1a99166e2da859b28455eb62d787d30fed3ae675c906d05823e2abd5c0c701b5484e1d79212af530ea47c754d7a9ae0e02bd3c79d103949864049261071d5e960058009044207f42f982aeaf470094300849d2f431144212579f85520aac00985ed03195e761aa83eaa2b71a448ad550d8ac65432902d28d240a313abcdc59f12515e6606893bd81f24ef2bcbc0f106695e5619f83e6af270f5c98a57918cda198c920578f8b3a4c9abc6c8dd23aa59babc5c015003602dab37c59d2ea545b63b8857122d91a3e1aa92ea895312a434751498d3659ba8a3c329228e452410049bb86a226ea9b6c56726d9562e00f958aabdf053caf755cf8566573a189c35106254d1e2779346a98b0394a62546186ee5182a21c79d28855e2633187ba8e7b1cf42588738af0f1674907882aaf0b1db491b57838ae21db48da577181ce5dc2a10c08f28415dee9e4977aaf030d541a18c1aaeff1afc39f577d8ce61f0a6ebc2151bad5dee46d9326aef3011c0bb576d8a565db2b74d4f52dd205dabbbc41f0836131abbac7c90fcd5dce3c8932d0f7619cc1be4119823257c285cc3492171046649f80b3023124ae1a6892aa36f46dc90c57718f16433abb7c57124715db69d684c6aed7005c00e841d016e1392bb4c37708115d7e36e975eaecf16749615765867a0cd295dc0e125755d8e13b83ecaeb35d6456257618c721bf2bafc64d0e315d7626384c3090a1482badcf4b1f0e083c6ef57598a022b32b0dc1512c355d5e0708ceaaeab438c3f357538f961a943f357518d4a4212ba7c4850a12131223bc67508ed4b362de92cc886b10d4297574da4ea51b2ba5c0b315e95d2603d86811145583e2b1864d2e56140446f960f26d95d1e45388f2ae8b35bc1a954698f3a0f4440d5043890a1424a34445789ea115c8215743a8b2171a26ac4f709a95ce6b9c8938888311042ae53ff8dbe4ffc99e57418c6a19ea96ec7d32b2a4b7491e9206ae7f193c9a1573d801a007c06d568387365a0aa2ac75128a95cee29885350ade) (ReplayFast.packedGroup 6 0x20864108eec91ef4434773860b008659440b78eed084e3b8c410c2d705c63b7c4108ee0897338b46b18d691d7a1a7410198ed31d6010c77184b902de0bbc1718f268973080c6b48ebd0d3a63b4c7580431dba3b8cc778eed0c1238b46b1818f097244b430d86271dd23b9c228871328a222b447b8f2b283a196aa28c02b1e03114421344b9840635a475e869d31da63ac0218ee31c5a358c72e8f011dce446425c96e905c636aa780c2031ad23af434e98ed31d6010c76e8ee331de3bb43048f01115a23dc6d58f2b831e06f40eb8ecf1dd218bc22887130cad3c0601382031ad23af434e98ed31d6010c77198ef1dda182421384511dd2075c6d54e2d9ad23af434e8203007a32ac77486011e0263b476e98eb1dc63cac0df8ecf04aa50bc7164f2b840600f4c778eed221a05bc77382d705de0b8c76f8e5d1dc22084897848f31e53c066b48ebd040632ac7748601007a1a74a288d3103a218943138eed1dce3cac7908dc105ae0bbc1718f00ac9f015c039527980ea45d600880a29e5760440514dc5838e49e26b4c20d1ddd355e1018f9124461894a7a9457007a355cc768d69039e593c1078f269b5703e47704d579b5663ac6ab81cf01f23712790d9031b8d3c4e39891749ccf076c1c345ffb02a3c4cc7b82033202640c6b4803d03a2514469898ef221a0bbc16b82e30bfe399c1078eed1dce3c0672e8edf1dc220844744e679e423cac7338f011e1600c4c0b4d699ad2083c6b159019e2663dc10186211a6235aac0bc821013e10a2698c03d1a613c4e78998159dde082c76657f1804a1264bd05661813e2b9aae1cee304163b12793cee11e3303e472e4f139e263c9cae1862504063c6c1788f189e4f1894c7b82030eea15c43b6817130fe073c1d199030dae0a44a0d87c30f2a447c1ec8efdb02e3bf278cc7f12cb21b62789d8f704063c4c78c990331f615c47938533221a012c9f29473839e1ef2793c621008e5a140b982e903a61ef278ccf1331f663dc10185711e3216bc10195c30c421b5cc0a94729e335cecb30852c9e2763dcbf88203008e640479399030c425a140b982e903a63c1478987a71e313c9e023912d05de186c310816f039e3c9ac80c0470406083cc808eed225a0bbc30d816f1dd2073ca0e57f1b1ee080cbf895c2a83b1e9c7704f279e56507479359039e2a64061078ee2afe35fc40e781d331ff3cc479487a71e1d5fc631087a302e64434ac885330b5e15bc36b97f10e663c8c7948f2508a263f624c8ad4b1f7027c57458f9b1f237041028dbeb1f308441038ebcb1ef63d46e68ef9040e3bbac7ac203015163ce10198ed015263aac78c2d721a963be17894f4b1db63b410a820f1db963b677582071de963ae6e18dcb04123702c74c3af069247f244fc89f178d639ebe28899255d63961aa94c2b1c720dc05058e1a21a14ca44fd867113d26ee07289bab1bf5f1444c54858ae6142ca42942ca87b15dc3ca837328993b46a1e81429acb3b4475f81951ac963768b487bcb1b7017405d559180965642c6cc91b0b2a4fa29ced39d0ab94e8637593a0a6331e4498c58d782f626aa9e5c7d5279552dea5b959cb1ab0ee49955393a7262102c69c3c3267d4ed62d3856d0eea35149da9288b1a303841dc90ceb19f0d8c82d58cd86c65ea2c65c5710eea63261bb932cb18f0344c5d58c586c64f5467558c389da4d32c60c7750a6162fe09b91e8b17b141c9a6404d81b20132c5dc7752edd62e62cf8cf4b16f050478d58b580220292c59c5a90a0e1302c58c135260d62be09a91eab15b440408a58ab908a46c48f988dd100e14e4494582f890610e4c1758a9a3e65f0ac53d0c51a9962963e692d131470f0c49c92a1267d628631a867cb13f0cf4bd4589d83e23b8ac4dc65d19cd626634a848ca76b18643dd4fa787864ed27b5cf6b1f4e0644803589789ba1bfa1efc3c107bd5d0630d9740ad1b1894b46589582a2053419857a18c0a5e82b55c18719365aaac49d0871fca098c7d7527b84fa0d9480250cd879a49ec8668114aec70ea4bb150cba2121a448655891872e1de42d7971b269a35143fc87fb01b2187c25887d7086e4a5c36a588f8ede4fc28fed1fd1081623606b87592a59622e28f92370a4162260689160b10f021c0525885856a412ac41c281151a29dc1418accaec3194456e54bba9763afab80c20f1e7954062f09700a9773b741058dc2a2df157432e9760a107197426b848ca0fb0ee43e491e720f3151c8d3457981ca51fc06b883b107a232c8d88579021941de2b689baa0eb5ec4ada88148c6718cc31a90f10ae21a027bbc67d0cf61e548b74f519ea241f483a870720ed3d4683c907f0e22420a7a1cf432a0252ec7de4f439ea23ddc1048f42b06f15c42d79836b103416c7bd81931f5d49b605485b12161416684487a721013a86750926d20b13d7ec4082b905863d7ac40cf69057a40b2c3fc1d323911bbe377942cb0fb0cfc8d45157805232a48ab90acb02b073cc0a587b845a5142c3cc03b03b659523e2c7c52ce961de30682172bed201645f91f3267a150e2a18804b0eb0dc43ca8334869f0d3c44245d38b52174ac39c50f0e755aa6a63838f012e5aa2c38c57506ee16ac1cb94b90ede60acc1b586f878216943e5921910a646c495091d5298e0e3c10787e6b0db4754ba9586b8f964b12a68c56109f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7a83bd6712e7d40660f194af03d93c660c690fe9ddb0cfc9264e2d9f565e7c81b4b538692484a47bc27f25691dae49e88c527cd0a5678c8e2d20322a6c8f48295026a2a341a485ab15320394940907711350a568be8eed0a16471c09a9235052a2a4c54b8a8d06920a641d7827f0dc6403c80f902906f21bfc5a987d30ed623da776d1c7026a0a54a97841b0eda15d48be85ab26a20de498d894d1dd94d46a97932f0092106c3b6857522fa16acb9e8eed28764d4278cd01915153bb6a97876d22da3bb4258866528553bb6a97876d22da12c43dd90df0fed38b680c8a9b23d238b4c5f8a8b27962a24a898a991dda15b4459923527964cbc3b688f3245a59e420094e69ddb4f2c2d5934d0b764cbca97876d11e601242008eed1e321fe2c97c76d0ff564b61a492ea9c5b47a4716813687b70f6cae68f1eada3153cb6850199536406454e93130fa64574c5f57318fa65cc2c95c845109222fc92984d10a8a33aac94c56d316155de2ba935aa78b10e427b86df2aee4f129e5d891026d40260c990088ed31da49e559218f020d5cb9a501995364064c90590f81c20d548d35019a032643ac90ca9b151a47a4716978301c24b7c54c5019a0326482c93c397257d406680c8a9707c60a5496d8a99324b15d4a82c7950ce60dcc3e15019a0325414c228a8caa0b04d41e79504b2471f3495a50198dc21c14401901909da45f4c918a8d30922a6280cc6e10e0a200cc918a8d076e09fcc92812305324244c4b9018b24b0a6477c59238b5604d42eb98971e5d6486c8a8a8cb23f0ea4838591d87823c7ac8dc00902ed64661b699178f2a464a9bac0e50f0a4d049ba93aeade75bcc3af5915826a47a29f5c69d27d5644e8728108b22301249b9577d8aea5df2c87c3e3317d64361f18136b2171b7cb5e93c4a66f4cdca8c56bdabb65af449c52b5a56a2022c84d27514e13f5e3b6952f0f7a119c98d4fa987aa5922725cfd72012092c1278fa9283e392ac83d58f29e96416bd580092fc1640e7d48e4b04c23f5ac80c12301795ed689597b4b1e70034b9e938eb0ff008400780db271d605e9a691611a8a1864024937308ce145433e519ba73e466c08a5815839a217a86bc5b121ad49ae935985c85c31d1c170465f8f26197c3e14d8785e23e42495c0e5125535f643e883c9ae3361c6be81911ae15e8644090c291e716bca97876d265e1ef48c8841b0c320124b9e85550f261e3cbd585fd06a623caa9cc3432a7152063b79480aeff17b43cf9743855e0cd29f0c03b27c1560e1e297aea8e316bc2b8876d24e5517e2cf9742a8a300acbd054438ef25eb2a16c3d12c921bc4a21541d8cd25dfa9d8c017004203ccafd52a387a20ce27d0c5710f853e5e7d481a91f2d0d06181817b06820a7c7958fa0a4171e44c12945f102d44a61e0986489c313840994f2b8b7e59d2793c31f19353c66258943a9ddb54bc3b6932f08621fe4bd5912119a93ba6a97876d0b5e35bc9d84ee7a64600ec9ef430da5460c32770c187193618f440d4edf830e326c3cd934881db061c64c81850bde001c0764ecf803a008408394709d7b1434a164e5d87f6046a716c13514b135860368d609b833e44ac8816e9b5714549a64d69874e482a6b1c0e125c9355e2d787d32b052fe629c92a496f31d8c9034b538f22505c3e985750b565dcc3fb87bb0d164a7c31886d529661bf247bc5ab0b760f5c08e839d0ffa1a2c92386d48af315a421c857891e744843fb48a7a51e0b94b8d482187f647a2400c2cf055519663458727275912e634587270da9110e22180bc884f12cc9b942ad8c324fe20c5c7110f4e114c0db865a82ff010c17793c10145000e0f88ee309723b840018ee70c160ab46b48ebd0d3a080c1718d5702fe07540e781d71ac63b7477488a71e5505fe77682e30c1611240b7912902e2001c0058047007a37042f085e50c3639746b1849d1dd2109c4528869100205fc776865903463b3c0c5830306322d4c76f4659a46e2de225cc0031dce182c15684491ad23af410186591dc612e40b78047007a397407c8d628cb33b8c0c780031dce182c15684491ad23af434e8203097220846ab987f30f606ec7768ee91ac63b3c3d3862f0cb120866b48ebd055a1a7410198ed31d6010cc77923731e5109e01a84268973208417780351cb9000e15684491ad23af41018627009644340bb818f056623cc77084b91ac632ac69881bf1dd23b7476786010e2618bc32b8ee311e263bc16b886910023bb476f8741000512e647984b91dc123ce6b48ebd0096080c313817705c63b8a25ccf191ad23af4101862711ed0ab66b48ebd040638b46b184b9055a073c77088f31dce189c78c88f7a25a3b8a479c4b91ad23af415681d31dd206ec767862f1c5a18040e7818f0d3a3b8c6b1845100563b844108d571dda1e9c32cc659114f23cc453945090430bbc72e8821084d0ab625c8d691d7a1a74101910d1dce182c1568ee90c3661fc65b81731e42370402382f1093a39747768821225d0ab66b48ebd04060ab4023816f05de3b8a156ce2d1ac635a475e8203221a3b9c228802b0c1612e434e8e5d11ee3c846e0849d2f4622944348f27001620847c881711dda17946d58bf902ff0afc76f82ad06060c6476780530c5e068c0bf4bf997f216b4ac84dab9cba36ac6b1482185e22082793c16f31de) (ReplayFast.packedGroup 6 0x3514068875123a111de20d841d0ae6145c23b4a3587aa45740779800946315dc1bd944c945f1f4c2df85b11d9d249636794b88f4324944bf87a112df003c010896f3196036a512c29f1d3d25be3c885bf083615c4297858b102e548c1e893b0927f34ec73882b9057a5eda3d0c7a112bd249649f8925128d24fe209896b078649949e58976924b2494209896b078604944ab878b1f4e24fc9188565024a4c84aa6896e943337b47a98f45040e3762501c2c11df527ee36f83bf0f1620324edc7912d9d211e423893893631f343e58a5493330eb44cc459b89e2166c46d978e92df13e44b7812509ea13b468c8cfb14411eb62ba93328f431e843d649a78aea22ca4ccc7cd0dbe20223d6c9db0f59250e2ba87be8f5b1eb44cc841324c6250a4ccc41b2a5e29524a1c41b14051eb64cc85c108261eb407789b08f5b106c2d289a70f5a27ec50080d1075a250c8ef49a7b09660ec52447a18f42276c9e589a71333266446e8841082626824edc41b0756276c209932b140754bc52149f3a80a500a4edd22110a626668ea91b10836238c89980d112871d4488b47ada36627ea3d0c7910ae2650c2df95fb083654bc1f1800f00421eb406d839f0f4214ba3d6c5710f221dd48ca93dd0a5a14cc8e987a18b163c6c09088168827106c007802119d235141a3c77501b5049620d812514061e843d68a37082628c42ba87912d16250c4cc994313e60d2494088992362238c1a349438f5a28dc2098a31024a280c34792eb13b622e619e91948827104c4cc87ad146e1e840928a032d1622e451a894311ab15acc26930d29bd22e63d0968b024a280c20d88e31092235c9298d450ea26312209c56b024a280c1b187a1082628d4b45970a900f489c994441382221eb451b87a10b76104a3d6c7a1024a280c403883b0f5a266445c8a312d165d5a45cc7a111aa28d42ba812514061eb44cc868f270e276c9ad89f28f5b235451a841b11721e843d689f3100e245c20d96b721791eb63d08807122e0494501841b01de286451883630f0215acb5b87ac94331e54bee48078f42049450191f3143226643e683ad1d4a472c4038a3113e61dfc2ba9942943344040929607140523563d0841b001e008467480db08361e846a2875111aa1dd451889150f0215ac97648d58f420494501841b06aa0d8c4ed8a310eea35123d0c7a1146e04945018a2f11aa63544cc48d5824a280c05c87a1146e235451a8a2f0aca20ac46d91f323e227cc3e480ef136239dc51849b18ae21e54afd49258ae2651a46ac7a1146e28bc42088db23e60494501841b1d4a22e6a978a308f4328bc3d08a3111aa249445c80e512874a9c4f94925945e15940928a03146a20ac47392950f424abc51848d58f4228c40928a0325d2266245cc12514060d8c20d949f21a2276c06885af27211e865178791024a280c3d08999117228d4c1d89f30ae2650a45cc7a1133215940928a030fa64c548ae83a51f1e0d244f947a1824a055c50144138b5652da1a3d52f14690496a468a31136227cc4928a350b4a04944cc83bd240a28bcb458d74824b17044928a350f96523451889b113e61e147b889db08360d44072834721a228bc97785a70ada33a46a28a371a7a1e8417982ed077e049482843478ad6250c20d841301a25a2c517834710821d443ab875311b6237446f85350a6622e446b92530b5a15bc3d88a2511aa2862492c925145e16ec2d59035146e534697794b78fa63b3a81ad48d14622494517856b136227cc1a883bf2d1653b4c8a8998924b26c44f9948d146240d44928a36a06b3dc44ed83972bb926c6a468a31206a28bc2cf89b1146a4c4c51b89c78f0252da4d8d035145e167c7b889db291a28c420d87cb189e247c46e87512362475447194c70fce034404b869d0a6614d42b785ad1432289441f94d11362271ca60c3952cc540d67b889db083635143bc8a350b4a5a2c8f48135298226627b8c41b001e17e401082b3055e3dc4ca28a2e9ee33dc44f985f9291a179c15990350efa4c4c51b8751291a28c42b1878106ba55543d650358566106c0078021206a546e2d7950d81b614d281ad48d1462106c6a28a2f2a2228d27b8c2b3291a28c41a2829f1ee228d4b4f87592a1a40d27b8d48d1462544c4cc97fb1ee15436a468a31068a1e1420d8d45145e543451a85af0a5a153ca8d8f71911e28da69dce711a760adc15d8f70afbb16ec2ba95faae0b0764bee548d883654bc2b88a352e0a1dd46a28533145e0344a4659478f2a650ab82d947145e106ca978a350ae25c12ca3c41b001e0084ca2c0db19d1650e2e080ef2bf55c162ce89db0836003c01080db2e0a50a2b45c41b2d1548262c8855ca217158490446ad8d0a1834356910b2c0137b66f6821104163efa6f6cdfb040a37b26f4cdd51bd20834707594180da2f526b1c56b06ba358ab84d709021164fe1168d86b27b16bc296593b813e2bb235ac6c10d6964e630b8f76b26f011c177816eb26b15d43dd59338b3e4d9c2a390d0b26341cc24e8e16a853210406b9428af77088416b9602ad27102420881232d255cfe10c8d30ace30754bdd54afafb65eec3dd542b9bee37541028de8a3eb1f349db91f52b393ba677493cb883654ba9a8c6730e713ba62b88ee8a6971594aa6531ba696405c0ce8faea56b57ac751524da0820c1c82d50ff834a)) (q (ReplayFast.packedGroup 6 0x12061d7921a88ef0a3cbb443478836003c01085710b5a14b41a381258b5a33e208bc3c9269503de68c8a3e81eb1e844b98125022e03dc2b1859f090213e42e388db11ba47cc8d8859b01ea49c42cf841b021a03442d786c90a6a1de44f440f5824a03dc08b84770902167c2b184f90b8e23748ea85c30f4217d42f785e70ae61b444bb97532ece54644e289d9072a03d414586fd0a3e19ec7a847a586ca64ca2b9c59f0ac613e42e388dd236215cc08685ad0b3e158c27c85c711be0d84ac08a210c9a442c07c960e8ae716b43e585728d9316fc4cc459b8f9a4f4a240c477022e049407b84811346166cbfd87a5149d166e23b812501ee29343e5859b0d9228a22cdc5630836590c2cd88dc8d9316b42b9c84112c22372240c59f0ac6106c20f93592f36293c46d88dd220246c48ea928d157a4c4c52687cb298e166c3f380970ae628a207bc0f708ee120451b8d19149912062408a37024a045c2b585bb0836008400e80171a8a169c68c87511a7a29544d881070dbe1b2409a835113fe0f3c07780bb0261120651b8117090225da4a3cce91a8a1be6068851b8ea213ba240c5ab0b76534207bc5f508ee28e408b87a1024a17bc24089470df229243e687810dbe4f4c49d851906c2235c2b581250b6a5a6c67e95d71436352499887b1087203dc2a44481824a045c23b851b0836107c52185ad090224c442694c711c6025c0689569098112062d287cb08ee1f942408751311525862d2841b083e46c48ea810f27d61f9a28dc5f51472179c513848309e6168c28d8a49128e290c36886a31a9e258228dc5b50f9a642a23bc4770a3625aa4a3c5bf2ff61f4c2d78ece8f4b167c4f340f58b3e23748d8927123aa236c2b185b5083617d400e8a2d13b21f2c48f94c711c61d443f3809701a214cc34e856f142e10e441f89af24ea251c0fe89c5042a5bf41078cf30f4a03d44654947872a5b522cdd1d52362167c3e594c7304e1f9c24e8d408a37167c2b18477022e1e84092841b128e25dc3e58c4f11ba46c48ea94c711c61f9c06890bd0b36258c28d8d17093a34e4c1349478b3e158c4a3897f13cf1e04ace88db23e63e9a4f1c3690811251ebfd9313128e28bc4ab896309e2517a4ebc77919fd2666bfd94b68ae716b4a0c447788ee045c8f48135128d11de08b811108ee36ac2b9801d0042041c2dd841b083e107400b856d19d235142d3987f1a320bb41798d3d08120f4407988c68ae7045c8f48dab001e007405285f50bce0a3c148840303fa05cc68c86d91c76253a23cc3692c5511de20d800f083a005c2b984770a2e11e21f4c78506960e9c5ac411793320fa44af87a1022e25ac20d85f90bce33a46a28ded0ef9045e08b8519801e15bc20d851893330fa408b841b121a167c46e91b1021a03444cc856f1e8926662cf890d11ba46c408680d123aa166e20d856f0a661d4489989768b33106c0078519804216bc28c852e87d3045c3d0841b07d228fc6748d4501a21d4468c8a5109df1694471884f126648321f4c56f0836003c01083e901a213bc2d7851993da14b2277c5650b9229421f4c56f083614bc29985990b5e1d44420920f14a1045e3d081250836045c27785190b5e275c1f48a3f143e13e42b0972b11ba46c42cf8cf5021a166c4f343e9824a1e844af811709de14644eb899919fa575c1b183e8933304943d089d70ac613e42e581250f42275c46e91b1133203449cf49998b5e106c29a87510ef2237c92988d70b5e631406b899893af16bc20d8a1d149628e42b384f50b9623748d8859f19ea04344f1859b81a24e4228cc4ef022e257c3d081250a3228745258a39149a13d49588fa48a331e84092841b083e146451f8a1f14a213e47d287cb0b3a23748ea95190fce28ac34e85ad0a4212fa28cc7a12d36106c28c85ad13ae1f2c2cd8cfd21020d8c81a899920ca0b9c17285348b371694486891f11ba1d448d88e708a331e84b4d81250a3257646a3909b19fa19345108a170f96166a81ad69b05661d64b4f90a5238233f24ebc3631486583c510499986c62784b0789d689df1e844af841b001e0084277899919d2351406d8ded85da0bccc67485781ca215a68cc41b001e008468c49998836003c01089991a3333a46a289ed8ef2036a4ccca51132e27f43ce899713fa15b4be2994310a648844d249978692637c94049618f9616d4241933689df1e8408b895f09de293c96d8a4a89df257c3d0812509de294cc21899889df045c2fa85ef0df21e84b4d812512fe1b7c874896089a33e1c713820b1fe9045e4af87a1024a045c4b08973132e10e420d856713da120c27785a319d2169c2b680d1266604344228849117e494c9f384d10dba02bc68c94df12ad27b66d58962932f36ac4b9896312fe1f341d68dec822f257c3d08125206a286c50f890d11b644044f68117132d27b650d8a1f0b3e4e94511890d11ce4a54c2689ed0f3a4a9c07783d514421f2cbb250358f42257c81a896aa17b106c4b98977123e1d44ab750358ac263344b94f8d840e37327b8cfe5202e082484244818b4a1f2c20d841f0fce1a7424041178166045a7a2c5af0a5d3a96277848308724f9c75284d088f301cc23c4efb91ae494c8c04ea584de09741348f8c9cef02cc9d44e71a55614d26f6c781268d34ee67492231a8934661ea9802946f1f2c20d85a519d2) (q (ReplayFast.packedGroup 6 0x33e497780d70fb61f4c37e85f128ba29b4907c9af158147ee1f287d315a147461ae9578a2db1f4c57e5163a02a1f4cc618afca02b56ac3f24fc98ab2206a3f2c7d3155d0f963e987e507ca2aba6b4d2e70fcd0f963f28fc907ca1f4c1f1839f0692416ca6b92ad0ae240521f2c7e51f920ea46b487d307c60e7c5f283e51081405649a88989ad33f243e983e3073e35a4724c7a306c6483a6b4cfc90fca1f4c1f1839f0fb61f1c6b48be9070242dc1d790511026415c7ea8e489ad33f243e983e3073e162c87b990d0b1643dc2ba8791075216fc83890150242048c6b443e5a3f60fac1f283ec9f930ea43e983e3073e41c47e483e323a135a667e90871ca609bc7d74cfda30e33f23f2c7d307c60e7c6b483a922da458c99b837d26660cf43c887c707d622648ea85a50fca1d442b887bb03ae539a9a3c12107ad4cde99991630fa60f8c1cf83a91f9245b43e2832120e11f161b987910f8a47461ea81368f8b16fc19d91d10f894cce8b187d307c60e7c1d487d905560c5c83853318f2215d4a0193218c2e1f0a986c29f170945b61d487d307c60e7c1aa916ca5db238ca5e985ca2db416c8b68380a56315b48b5528b8c72111a8e8c59501de04cc3ce91d099f30084007841b01b633e292ec5310a5a200420d86192e7a482a90dd41f1f5d483e1c0905a926b16943e3858b2362475408689350fc9477e43586252f814606b3f833a9ad3458c1f18d6923be0f5c1d2833d0fa646028efc3e30fa60e7cc8f51638fa60f8c1cf835520b50f963ed83e5202a421c128825d22c63f9280ac81320e1392680283a920a23c141f38eab112e40547244fd584a209747ea97cb1c914056446983e9f333e6413790148f8b1f1409d51d186764706b0496489d5308fca7e8a9a9ad30ea46b483d50fa60f8c1cf87d9238259fc06b8ea8a3831f4c1f1839f1f9235a43ed83d50b2a03bc09997cb0f3a16fc19a833b00ba05043e281c3037a4044b7a827716262a6cab1823e8f8b1f142ba83869ad31f4c7e48d69102647443ec82ab07c60e7c14f91c1207935a63ec82ab0fa60f8c1cf8d6923a31f4c5604fc98fa65b5a723c26f04c6391cbe58fc8a3830e9c14f90390246391c12e82692f2a0e2c8d9c88d112d46061cf916d8fb641c482d831f10263ebc843989304de458e100808f1ca544ae14f902ca22f1834c0986aea21708a447c50e9837a3c9a85ec2032b6942d611095b4a14b18ec0c4909d80221c020f2c1e5036629c284dc31f19314256091813aa0eb0fdc8b14657ae8e195a81ac1d72fb5408e30381970c5e195a809c7292a69402630a872f0cf93ed634586fc8ceb071442f4503892e140a24cc44f093229ec33a8ad49e8f080c1048deb225a36ba6fcd0131bf2083c7de4d0badfa342c1038fd89bdf5bf48054ddb9bb6084410a82071e8d376e6e78ddb040a37ba6e7c2090426373a7d2d1192d1a14b27d0c28d2cf207a27cec2c331093e6e1af8b7c9f2f17842f186fa9edb005c00e80b69d57048c1fe81369c43388470f90950936425a750c44f31f93886710909d0932389a710c497093a388273acea1299a39d41618eaa9ebf3d7cbe44d859d12361407c8fdc919316a42d5957c8a07390c227910f1192140a194c3292f3d3d56a158f551e9e081c7a04f558422082c7dd4f51b1f252ea7a2c6f5282d3ce62ce856329d24f1a79bc08509ba636a78bc72d2a693bfe2ad981a9db30534ac64bf9806e2fe2769c56b30693aee2d297749ce315b4c164e558f3a41d2721c60b304138de1a298388c271834bf944298c2610a26f6cdbf2f7520063c899348ddf0c5c400448b89161bba6f0c1e1301136fe16b97a4995b072c6564c5b8b3e316a6a7c41f1a9d34de69b80f4998300f4b38423d847a3302049c0932d8936d62d6916c9a13342407a4d119a2203d23ffc5b10ffd36ce07296369b530a2cb144d878a024db26b8c5b52d4d01c600380708def1bdca344d658b5a5ba26a7d76b01e92dde1b18b769a9316aca954d478b4e4a2a69ec2ef008e036a214c037085134e618390469a2f52ac9464cfda9c60634030912a99eb1e4c3328fa099e700e4a174cdb9b0e63825fcc6132a92050a5e6c04705d205ba5acc60d21592bc6017950930ed00be017849b0141033616d80cd220d295610982151b7d2936a148bcc947335945268a391d7529360cd81991ae1292e15d82bf1f1510d62d684348a43147469f85209473069476947099ede08546ea460f8c1e1c220d9c1b314723db40cc81a11ea906ce0d98f97034a06b47cd41b39e6e3ccc0d98f38947306440cb9008946f16c41d14a2fab9239e2278c4f115e105c60b8816f0bc65362514d441145128b66da8dbb057236ca515c60d2c0128a6097810503f128865108fb504ba38da510c25704aa395250fc215143e095c12a8da8943f378412e8da2943b3e74811826f1c85286e5bd8b752b0a2e02501c2bb1405285e1f9954a93ff03bcb4849ed82c219f24f4ced51de6095c78b49e79e3a3bac12f8ed893b3167c66d49c5876e49724d8d54b05523bfa4d7c29f077a039c1a197af29da15ec5fc4119879a04624d1c5ad2ed9266607090cc92c7153c9a442ed99d20bb46a248c3918624ec9e248cb8f0a039446542f58a5a0bd42974961ad3e54323d0c41b001e008406d969f0a6515ce06b93d689fb0f2c3c584fd2169) (ReplayFast.packedGroup 6 0x238c3f4884916562ce49298ed2a303162c3e987d922d6562c3ed85950b2616fc94d877d240e490494c852d1036002c06288c70c6a10f439e843686830f943e983a3051e1f6433682ab01ba1f1c2c58791269633e42b883412302007c0a5814f25321d444c487e98b4a0f0490c88532362475408787e9012e1a741215181a37e46021a0d1290f221f648ef87c3237e19cc1a0898ea3bf1f642c583f32ae66094903899d2a72263a8c0d20728360fccc124d61806e4492336c3e50fa6162c3ce83d10cda5c84c4a855106e2562a336c3e528d2164c9b6879d0fb21f4c2c592070cda15447d18d6122d545de80b8e5304aa3eba6b0c3e528d21f642c9936d240e1e7433685511f4603ac37987d30b1616fc8fd80db1872588401d8d61052259a26b0c3e528d21f642c9936d240e1e7433685511f461bcc07580db0082162c2df91fb0fa658843ed8d5104025c4406880f10de20f440c4964d1ac245dc14783ff1c7629628bbc3e528d21bcc33687d90b264db4903879d0aa23e8c068858b187203ac06d803b0b7e47ec311804107a203c4378818901ba1f6c6a882010fa658844a38d610f8e5a8445191df161a4b5458a4d61878203742d28d749807001c9ef4bfb8b1616fc33591770c2e14d2336c59326da19b492e8bfb225203725fdc66d07ca51a437883d10f3a1f643e9858b0b7e2fec21f856f22d659fc19a833b24ea06225fdc66d07ca51a437986f101ba0f443ce87d90fa6162c2df918107a21e743ed8bfb053a0f04935921097f70cd419d833d24ea449c0c48c81002208045fd92652b821004aea89b097f7300c5fd8b7b078202cc6b0525da4ba296a336c3e528d21f64903879d0cd949761f280dd14d651a437883d10f3a1f1c96a925ca30315b495897b5230149763ac85a501ae15ac1ae892317aa4b94424854710fe235c3d782cd059606bc14e833506760dbc0c48b1500c643e28efc3a3164e07eca3781f1163209d47de430d877605ec18643418682260a199c3332265438e7b982b71ecd2fb627f90e32a312f8ec0289f384a23cba3e2d68d23bd1366155904087cb0f949d284d917c62fb42c587c521ee04dc3c887db0b2a03bc1ea813309b63ea23e2c4d907ca2fbc5f693c501b919b62c5934a89b30f9406e93a509b219b460b81410f89060e0c183388f8b248c42291010b2a246c9088b4a8cdb61a406e44d997da0374491884f126627cc1f28bed01ba162c87b89231092035c43f84d9274a19b43e28ab28cdb0f945f6858b274a2acc87b80ef026d13662c585750ba21e442df8151053a435497680130042032c1d2855d0fd6609419e863909b20b2c1649241088e1d440a9929f0cda117c31450bf8aea0a7c06b834312464bb442483a510fe42fc92e53a5a74a1f6418182ab0fa60e7c90b50bf8ea242fa9e2c571278324d4a9d53a587ca2a826a8c00927813086b10967697db1f4c1cf8bed316d2fc6427893325852fb66a887d3073e03742d283e50fb2162c9d28bf317e23c6c2b692b1126a034441e810d1da6213c5f18933241a54643a88bed2dc230847d48136a77724c44269270a74b0f9406e8acf2723248c424925311ae62326a8c0dd0b4a0f943e3858b252e2c4c550856d11662b1c5678ac51592159c2da848306ba248c9728d5110894d2e2b8934a93d30fe44f4536d883a03d47b686f309d527a679589e8a69730e43b887baa66f097c76d5333aeaa171a895c34322554ca6205840f05160e8a990c3d106e26254907c4130fd545b61a190be8c671e442c585bf12de15c48c885310a5a1eec94c837b2f2230e406286330cf9458e9dd9088a0af1c4c807503da0be10048384a3387a21e745199468a05b51a437983d10f3a16540778a3302665f9486a50158b2a162c096954b0aa24a627eac3d32a96491494c4fa386e24c848da4c69ae2230e439c485990b2486261cc6190c2e14b206ed01501b91f96a9c8b4681bb31a406e8c390fca51a406b87d3241e1f4c5364e47a0ae3f548024c6998721f9406b83e50fa6162c61f8b51026e43dc6348c4899fb035c634c56b06ba5c3a61cc0dd0fca0f943e995ab18720e7c61f8fa918d21f4c3ec87db0b7e0aac60d9781053e40f481683810f2260942ba81211c8e33f47d14c698fa61f642ca858b21ee246c1558c1b2f020e048954c39a5de1f9406e95ab07a61f4cc128c711482290c06b87db0b26162ca34881b2aca30942a797111da620f48d892710212316c04b8433098d2d861dd927e946703bc19d8133066a0dbcb0449b1aa9e40da490c5950b1615c48c887c30c62452a06ed01501ba45b2265c29f077626c206ec80f0fca0f943ec87d30b1616fc2b6934d14664ac461085e12e22132c06e94b30866248206ec0d7101e1f4c57585a324e2212492980dd18d215ac1ae8c3926524bbc5b040dd89b2482406e91d1160d132e2c5856d14661f4c3ec92b118425c442f09163101e1b743f287c70b7e132c8fd852b25ce2bac490c56d0b26162c86c84c72746036c00980c512414b9e2d18d71108a49c28fdc5e10b164a642968013018a10bc4904c218b161f4cac587a1101e1f643be9241253218e4062920894674d342b687e510261f643e9858b19f249743b891fb25de4b9c5198c2112ea481a973c50b0dea141cc794c2189964b9a519c0d716c228cc4d7945d18414b9e3f291fb0b16)))) (q (q (ReplayFast.packedGroup 6 0x417c5568351153d29361f292750fa64ca221eca4d07ca10f44f5c33d13a340f478f443d81d6417c21e901f1efe0694539443d81ba0f9421e89478272103a21ec86b128d03ae1f287d90fa603ac1d1840307fe0fd410d828b13e20aacae04341871256ea10fd85b1efe0ad482340eb87ca03ac1d283fd04e660141f240eb87ca1f64075843d0682087c4f5840513e22742526c3c114730eec52e49f18fb21e74b2694690c76062400980f12e8527ae1f287d908163c4477e8ee305560c6412f8ed486830d0478d49e98b4a5b6c899434187ca0d043ed840513d223b44f549ef9cea59fc7af49eb87ca04e44f287d90fa6162c958967f0cd527962ba89e493d30f9421e83410272101407587d90fb61f4c2c5934d0b9e27949588d510402091c3e2886b1a8927962df87910fd64c849d8443d81d6045414b40eb887a03ac1f2834101ba1f643e984050272251c20d86230fd61df2075c7db07ca0a2c0fd87d901d62746155866a931f097c7d747e98ada4a62075c3e5068210f420281392806162c3ce87e9066a154407592988fd31f643e9858b2cfe4ac221ec7db07ca0a2c0fd87d9087a1e741b7964d038a3bf4b3f8d672736399221ec7db07ca0a2c0fd87d905563bf21a0c34107ca0f4c3ec87db0b2a162c2df843d0f22609467c945d12420aac202812f2f963bf221ec34107ca4bbc1e980dd0fb2263c3f4879d0879263e1f292ef07a6045406e85a50fb21f6c3e985950b26162c20292452a96246c097901522d60abca6b83832f961d44b10852b0efa036c14597110082268c81d8e3b326229323f4c3e507a6206c1a080dd0fb216543f48a332c9a59fc64b8961a0b63ab407c8d988fd34bbc1e987d9087b0aac3f4828b08791fa63ec82ab07a61f6c0fd866ba0e25754820443d887a19ac82098692a1d19aeac98be8887b10f4838905b20820c141b28b74887b0d7482d434187ca1f4c1d1840304360f941e987d92a960abcae041158cd610f41f28115205a0d0497780dd01ae19b4a9c8abe8cdb543c61183bb25d919ae21e80dd07ca0454977902d0f8e035c96a88e31092494c7698aba887b10f41f28115205a0d0497783d301ba19ac33680d111c621248d8925311ba2ab46278ed317c919b655685e70bc2535c3ec82ab0fb61f4c2ca858b22d6153c2a8856f10362fec09986f32f963cfc55485a5123e313c6c2875111ba41248d88389021a417c07c8d9c8cd70d041f2811507a61f4c2c587e90c831f643ed92072ac910f63ec83e5022a40b4155834107a61f4c2c585e902965cf43be843d29ae27944e8844586a2527221ecf79127e10047ea434187ca045497783d301ba1f643e39825205a1bcc1558341087a5cf449188452362223446e844513ee27c42b298b92c8613d44f7956713d5111606b814f029a0a7c93f8e7b04be39fa21ec58b0f220f9408a83d3304a1f6437980f508790d061f2811507a6609437980f50f221f642c58341087b4d2c903434187ca04541e998250de240b43e9814d029627441dd834107460a3c21e89ab06f619ccb0e443d87760d3476b84011ed50d060a6974d31ae3eb208ac3e501ba1f642c9858b0cda0d04335879126da4d2c2b8843d2a5204544c48444822b0f0408a893510a511168df9207283660941bd83fb13d110f62c5866b07ca0d043ec866d055603743e39129087a0a7c85f9539068644ac1bd830d162910f62b8858b0f224d2c2c9936d0fb20aac3e9898f237e481c9209319283660941bd83f9161e1f147958641114610f422291f88e7b14ecc56466b86821f6433682ab01ba1f4c2c5866b252e4ac49a6851512c203446a88c210152238c875884510924404929873d14722cac7698b3894734a3454f473d91c62124929873d14ba0a7c7698e03164d1cf66b189af157d19ae1a0866d07ca03743ec87d30cd61cf489491df01ae0aac14f953922563a645918b65070635443ac829121d640fc3be96210c3a3d0a39ed4d70e7a2cac59c880f86a2416a39ec73d29922f9239ec7c7077a4a3442992a130ba0e3c39e985f29111cf690297d68cd70f9414783410cda1cf4a6b840910261f6c3358b2b16720d44723466b87ca0a3c1a0866d0b161f4c3f4873d29ae10241d280dd0b4a1f643e38d752432203c06888530efa460429a91b1254219ac2b796a90d8e5644a1d473d87ca0a3c1a0866d01ba035c51c8d63135e61940708c23074a58e4a6143418cda03743e983a306821cf44b09129147328e48efcb452a222d0a51cc7c7053e54e4072834316ca1e14bef49618b161f4c3f483e5051e1f6494b856d25624d3428a91811aa230843f096a28e7b162c3e983410e7a1fa6010800f0836258239ec3410cda535c1f287d307460a3c06e85a50fb2162c3f4854f0ade15b48fd880f0efa0f046ba866b01a208ec3638535086e001c006803f240e206c1fb9019030a28e4539466b8fb21f1c2c58d7524320344429853523624a84087838f012e07bc121814b2e7621ac903866b0e79203e14785a5101e477a8fdcb2b16720d44ac483f7077640f28efc6c107821f1c2c58d7524320344429853523624a84313810f071e025cc1e480f8bc21f643e996210c2e58740c381b316ea2c345be920516f51fa61a0866d07ca1f4c1d1828f01ba1f643ed87c70b1616fc8b580d11aa208048c08c69101e1bcc8fd87512c42) (q (ReplayFast.packedGroup 6 0x3de610495529ed71894a2b4f5fa2123d6605681f89eaf488c7414f41a03a0ae47fe4f3f878640f2788d5cf1fba081410482071ee641a4a728e109dfb07048e44ee3807a05ba76bc2ab055217ccaa24e7b9f3a40cc15e90669a5334a41608e7d041a3a42694cd291f7539b606685969c333a1473e82131cd935de74a95cf05820b147ad8903205535761ae80d70ad65c2269cd27503d9345e68b8213042a356268bcd770422357266fce19042637625cac2732b8e084c1088e2697174d342d3856d0b7646f403a85112d8e11a46748b899aa25eaca8a4b7d9e5a100c8134b7585d63e42588c9b3072a102a4b1c963260d03b607683951e35185e198863b0c2d03b607689f187ea3c6a4d5c5ed226d261654084ff14f5185e0c381890f3a5e5a23ec61708f9132e1a2902e81db26141458273081608b41cc821b162203b44ff84cb13e20f7c4d549f193e24dda4d5d85b1efe087c16182c12126459475844cbb23a2c32076c40b099626ac5ba8b7d17120eecaa580ed30b63ec41548d388997132c5c38b892a960aa4ae044cb8816132c5d783bb068a616a265d1e909960302588c98505163c7c4d989b50f2a27fc1ef89f1102d27feaa580ef026227fcbbf9126961f0374b2949b587860eec5c549b38f22037440b498587fe3c6a423c2b324ea01ea073c847239503060608b1501ce2c3a4c0c59d2a3213fca134951874e49fc8d9983281cf54e42b2983b161a2c440738b193196518c58e40e781ca16743e58981130a1e14627891f06a2236c46e88df0ea61d5c8688881111a46c48ea88d724a6034c06a94c70fce4d049d783bb071e0c54041868713b503064a88111018226d45d185a5077a039c6ba4917a5426172073c9b713661e142d283bd0f96039c68b87530eae4d5448b883b108a249c3f3928d10a62154950925930ba0e3c150868706a24ebc9a080d5298e0c5404189db80a626e6317937c936b254408880c10b3a0ef4073919b251a034442991012362475446d810f189e16743e5913312525e3c3f387510abe126c91c8b9c92a304440608b852e0e2e1a060c951136a2e140608b8b0f2226e45ba80dd102e0e94c3249b98182632c5c549b5822225441de89b92e0626d24dcc3bd0f96039c4dc928d23b6466c4298a1b01a24a841bb985d053a15c43ba82fb05fa0e5466d49b9a70e2e9a4dad86531962dea4a8c9db1dae337c2d28b95136a26e45c6919f2176034442d894123e22e9c3c88e7b17425b3c2c587d9269646fc2b88775317625449444e7ba176440444b8bc6972b47bc07383bd23360344c1d8b950f225b3c2c58e7a9daf2e140ab8b829d3309fc55e4cdf93b65c0c5c683bd2176214c950985d053a47542d2919f01a2337c8d44e7b8ae2630266fd6b32419276e66f8b7b0b3a4d5c4ed8b8099bf47741598b850b4a4d5c5c589db81ba276a5c4c7a3171239ec74c4b89971215b42d38b7519be2c325c4cb891dae358c5874ed7868a16943c2856b29953a6674c8b7a9cf739ec76b951117132c6ca898b889daf2c345bf920516e93a665c28ba52a4e2c5273dcb1916fa2e1c8ee8bae9ceb15d4a594ceb8b4a489c6754dfd9bb63d5c7e0820b1bf939969298db301a23b4a723ce091ece082c7e94e03856a0ae47c54dffa61a2dea6c2c3f50235359e1fb811a99f363b4c754af1842e2bc259fc3a907760f0459f4ca19bd2083c10b8f4097e32fc46509001056a3d62650c2c305723d325fdcdf5057237fa5f8d00d1e9e0af47fd4be38aee1e449824b618b4a4e525a2cd45250e4582519c4011df127ae02a84dd13d5289616f963a8063182c018842493d7023c05d4951a3ee15dc1be82e70f751d3e30381af2159152e2f08ca08a431d843a744af8a3a148425784a30a9524860018dcb1dd6082c764466d8ae21572319c61b03a619ea21ec1c12c110f96310823b225904563bd853081d7619c49840dd87ca1f643e9858b01d65cf406e879d07a25c84c4a855106e245aa06ec0eb12a203acb9e83e501ba61a40a8858b01ae28940a5815113ee15b4bf68e792ae65fba075c3e50b1604540758cf928b903ae06e80eb0b4a10f4a5492c2887b03740759129087a29aa08ac43d01d603742d287c7022a49c4422866d111a1d645b086328cdb035c2d28849109e21fc499916d258618ce8948b44822b03ac08a83e501ba1694319875124e2213cb6e443d81d604541f280dd25de19b4c34843d0c661d4455d80d7053e0d0c165887f286d19b606b92ef0b4a1654519829d21aa0084938945d109221fc336986915f519b63ac835d059510f6c3480d70b4a49c45f8866c81d703ac1f280dd0b1616fc21e83d325de27ac3c8982519f25174490857124ea326c9e08be516f60eec84549eb887a0f949778aa90b1627ac06e85a510824f0446e88df0ade46c48ea836124a6043490680d1155a2a8c28093bd2c1d27ae08a8aaa928f1404bcc960e887b296c2c587c70fa61f6406e83e5087a204c4f58946949b3be41fb901693d7037408a83a507ca169490c885323aa48343a88632928f169452d83a52432214c950838f074a2f8c5fd8138887b03ac21e8a4d14b6251c06e85a50fb21f4c2c589eb17f74ac40688d7493d70f944f58139081e0f924a3c3e506e2251a526c3c114b5251e9908946887b10f44f2c3bb07822caa21ec43d07ca49d4526813913ca) (ReplayFast.packedGroup 6 0x1e0499f88912542213449c96f11f4e2a9486b8aa69a03359c1cb83c3156132d620183f7203d327e64f8efd0662240c4d84c9f8f2a1ef43e189030aa261d24d8c795235a0ce2141c7df050507fe6b3840107320e5c3ef8cb503fe0a0e14a8bbb176e23cc4209587177107fe0ff82831a0226c41088c9e9a03100c1fb8399072e32ec8474c9f8506100c1fb8399143234bc64f8fe6850707fc1cc82831a02341c65d8ff504263d2a683c20504123e1a680c28303fe09341cc88f90fe21fd46808d06850707fc1cc8b95050623e4686c205042237ca0ffc1ff072e0fdc2018d29211d07fe65a81ff080635dc69c84031a2e34a41cc8d0d1ab635626bbc4031a2e34a46b38d551f8a099c8144d5ba2624c726accd8b1eb53556345872322cd34a668b87ef0fea100c1cc8d549a2f100c81384031a2e32c47dd4d1f9bfa347c10b97009a3f37441068de49a2f345c2018f5b1f8a08345be4d1b9a3e3d4a68bc3991975338636180a8996b100c20083f7196a33847ee8d172079338668d839919c2100c2008d29205645946bb4d299a36338465a83f71ab20b04694824d1d1245947fc4d299d6245946944d59996a0fdc7a5824d1efd346e65a840307ee1d446948d1b0586571268dc40108060fdc3a88d29196a3f7468bc24d201d344e6ee82071e911d363a6924a99c332d4201840107ee0e64ae78ce1208e09347e94ce186823dfc1a082b5207932d62008399072e07e40fd80190be60abc6a88d02992b32d46708c949a0b084caf5964b2569340ebf790e31cf1338e1098e07056a383a670cce10426344c15a8d1a99c3341415a8d02996b32d46718ce1042a335a671c2b5042e344a141c403073241245ca8ce31fcd07fe6b3839703fe0a0c5584c838fe2608a141c1ff1ace2a1c14181ff1ace10041cc87df19060a545ed8ffd0b3e4cbc06b93d71611320e200815501ae39ca141c3991ace07fc6c182831a2e004c817932319062a7268bc1ff1ace2a1a641c4010806356464183590b5e10040aa82151f3a3dba141c3971eca360c0ff8d6708020e646ad8097150e2a74c9d81550506085458286c31a2e06c47b74d5b872e3d946c181ff1ace10046d68a871ab335646ea81a71ab535660d281b11ab136b61cb91529b0707fc6b38d831b5a2a1a6fdcdfb1cde3a3415d8ffa9cdf0b0415a8e8a9bf73d3caf68e6e9b5b100c20083991bf629c47ad95cf201e35dc8b28dac9bf705541ac8f4e9bb30384af94d83872e07fc6b38ab099ef5bc4872964299bb1d44a504c9da6b22c324d8c3f719ba100c1cc8dd914323f9c7be41ff87ee07fc1e18f7e83ff26c4201840107320e5c3ef81ff052a29c45db88f30aca21045dc88df0f020d9446b96f7201d07fe4d8839714e607fc64e91730fde1fd420083991bf6069410281a719ee4c7c6c14dfb83fe32742018d0d0fe21fd4683d8230fea40fa64ec1ff0fde1fd420184010732341c64e8f55034a362e7e2820b1c01327664e8d559a1a432a64ec1a5042232748654d0793620e5c5394cdfa04e32c610b8e0083ff32c41e1840307ee0e640ff92fb19be02a46974cdf9efa085c80d41ff88060fdc1cc87d703fe08446838cdf011243aa0ffd01b042e083469781ff1f7d32c64d8840307ee0e641cb87f30fda3e141e18cb114e606940d5901b1b16085c98f8d2f99be37ea68fd01b041a3efa683c2131f1532c669782131a0d26c63e68403196203444d88d1f0fe245946aa8f85056a3a740f78e7a9f0b100c200902c9cf70e44448884d0212084410b8ffe9aab32c468f87f10fda1fcc4d884030732571c67195ae9a3f100c6aa8f5b0b5e355465889b11a3e100c1cb908b0fee1f543eb967f1cf60ae47b18e9d042a07fc6e94e7b9f0a07fcae54d55996226c468f82c31aaa39ea856c089230539ee73d85af215a1fda73dc40308020e5c3ea8e7b2cfe084c5f850ad88060e643f790cb207e53ea845cce30fde26c465884030732432c81f90499bbe3d6c1038f4aa07f1fbc1cc95ae9f3b1fbc7ce4e7b872e1f543f7967f1cf53e7620184010732432cad78f549a3f100c20083991ee6403c68f82051f3a3f747f3c7f50fde432a4d8ccb1080610041cc839714e226c47f391631ee6403c15e81a7206e364c80ac0c91ec93f9e7018dad1eb63d9c0d880c91af23d9601d80da9b5b0b0c0d2902a9a5340f47f3909293630e645388cb1080610041fb83970fe61fb48b295cf136240f40d28f7e936345945388f651ee6347c4d881a70682364c884803b2f56165a658c40308020e646948dad14e23d947b9900f196206440d38fab10be364a6d6cd29202a1fc420184011b5a035ca9f8e789b5b36b4ae382c11f3a37da817c019205d3d961ac8a709a530e5c1cc90150fe61fb481f8403080234a45388d77034a06c4671931f1af134a61cb8399202a1fcc3f687f1207e100c2008f65056a0b046948e190112028c00591071d3d34a60f782051a513d961cb8399202a1fcc3f687f1207e100c2008d771cf23e1c67182b704123d947a580cd2cd940fe2008f732fde347c88390b1205f002c051502d9f3a403a80ac4011d733ae47fecffd05860b1473c4ffd9d4e0b1c7b94fe785863dfa7bec211042a3df27ead6fb25193f06849903d0572411a7a0cf41200d3eee2018f5a9ce70d647394f9da0d2084c7b94f799ef23df47c5c2051fcd))) (q (ReplayFast.packedGroup 6 0x1b3cb194fc3b0be46ccbb14fc187764cfa7dfc28f073210327ddc39508113ee606e94149f630d5c1f84fa5841a409a74cce9907d93e7627580f49f3751644864f8f8b2a45727c5c513283911de1ca84769b8b0e5c1b4876f235a37127c2d80d26393df625982489ef3495c4934e05876638126e2c3690f2a4d6ca41876f29721ef420483390aee60ac6e24f6f86e203bc1e78795067261d490181030262649c207910731b921661e088589ec726cc1b687ea9ebf1a947964f578f965aa27a0d0c128ee47425d5c33f074e3e3c940853b0a725e8444b4b9f9e9e3d025cbcb9717561a9c5cf4b978d561a945cb8c5e9eab092411f97112cbd0cbe1ca9530865b0cb419797b49e9f446417a4f4dab1e4fd27a4c327064a5ed245bc3cd01664e82402d2930afe4fda24fc6df0f9216843518483100a22dc493849e98d71b843718c6a9e83563c7d2963b2e7517ee2f485fb16893cee2cd84832d793b462d492cc88533b442144f0b99d23bf6259934c9deb010cbed45738b3e15ca775ca711dcb36647bd81af21013b2e70b90851d8f083c7f24e8d86aa3afa702c349245506ce70281b29bd33a3480682bf1ff532866508fd91bd2082c7b74ebf96ee3e6c5f94e039c0640dc7b382c3209d374e6e98f4d042a3d8a757ce0514e13a4679882c71cd5380e7018f73057a41b2689d5ad2b512fc67aa8d1317e13a3e35e86c32a5e494402493092875344e15a82b91a253a1eb2094f50ff102ae003801101553a0e029862f2a793a06729824f1fc6097471e4e7fa02e370e6e18fe49cf732cc7398fc51f3e097c80f4e739ce63ec41268f949ce7092c1298fea9cdf39bc7e28e4504c23e7a737ce531c37093c7f24e059c3638141878e6f201e06447d54e6f832643fa70dcf731eb606c40cc8d79061e3cea70ace051ee63d6c0d88d789c0b38146c981a51b1d38160d5943e89c7107420f84e301e937f6044917321d61ff26fcd66716860efc5b44df186ee52526f7c73b0c621cfa6f5c5af0faa1d9c3fd4de59f56092c7ee4ddd9aa2006400485af253221342b7943a9bb7375c65d8f429ba30f041e18b689b93214c73b4dc3840e385a6ddcdf91b76370c1038e149b873f846ddc215041237aa6dcc019001602aa69cd73d1a7136de1628eca9b635cdc77c4bbb976e2eec9ac8b1e9b5f48fcc114dad9f8a084c7fa4d779e96341c7ad4d6787860eec61349af81ae26ba69cc353259134a60fc81fb002200642f585f303120abc1984cc38112330a68fc0031e15346e7bc8d1a9a2f49443df4c9dacb648e25c0c00317d22e0477a4be980063baa5c0c2051d91285e64e8b80912305fc1cc839703e222446c28a171dde1fd468b4a1783e222440bf87d30b7e0e647af8eee912307c4448817f07320e5c50b8be907ea3b9447c8d5b19763c7476382171b912fa60bf8399072e2fa447c8d179ab6327e65d8a55993e295476482111b95327e75f972d1b852fa60f8817f1ddd285e1e083c316792246c9483972ff6224450b83cf193e3044603958517d1327e1cb97fb142e0f3c1f991ab314a5fec0bf83972b122faa50bc17f0732327c5148a16993f0e5cbfd8ab0942f07c450b4bfb9bb6347a095c1f9288202440954a2d8f02629250bc3c31dc922460bf83970b5e1db42b888f3142e4a620ffc03d195653d43de417f82fe0e641cb81ff02a6359c141855f11222ac414f834301ae51fc6be82c891230e5c1cc81ff02fe223c9b88d3b2b0a2aa2141c5af26e2641cc9e417f87320e5c0ff937108020fdc141889102fe488c6d68fc1327a596c694417f873205fc5458399072e07fc9b8840107ee16bc426852f1206596a448c3990fbe05fc14a8283072e07fc6b3840107ee2f6c5e2859f193e34e45f0417f85060e641cb81ff26e205fc4818dad109b16bc29a417f83fe100c1cc8397145a05fc42687f11ed6035c680484d8806100406b8891040e3a2c74982b91d1905fe5168397073210040ff8d5b109a100c91183e502fe342c5fd82072b9d2fee1268bfa82ff07fc1cc817e945b0e5c1cc840103fe356c5168f6b02fe360a516c397073210040ff8d5b0806345c91183e51aee342c51682b91f9e362e10a8fb89a2f10042018d830fe2035c68b4d839b063a047ed82bf1f8d360e6c18e87056e3f426c1c2c5057239fa6bbcd5b1bce342c15c8a2c9a2f3a1473e82151b5d28b67e18df1042a3fca448c1ff080610041cc83971a2e08245168ea31d3636e415c8f6b112128b63f894e5145934066808207041e3a42680cdb1041236e2448ce931b760824a728eb4909b07fc201840107ee0e641cb8d5b1b0635dc42688911a0240f46db82b71ed638126c1cd5b080610041fb89031b5a36dc6e88d831b1537466e8903c9b6f356c81e8db71ba33fa41628e829b6f360c6804dada25a1794b3f4d8b840e083c74783e52035360e6c18207200e0b1480e4d83a07a0b1480e8e1b041253948464d77a07a3f2c15c82b71eae3fa26adc1fb03f2178cc8d4d39a86a49c2685cd0b1bdd34a61418d29026a56ac55d4d29878a297268bce8d1d1636c415c8f6b1d25224691183e51e8208244484d019d1e36dc10494e51d5d32d6c83852c9123411482e82b921192136103820f1e821fc480d428387320e5c6b3840105062a7c1cb8d6703fe0e641fb8401193e2ab49b88d01196a09e45588aab0f9a) (q (ReplayFast.packedGroup 6 0x9ec08144df88263aec26f427b8b4a169c2ba85c107c6467c9d592970a1e3aec747879501de6494c8c97b524be2a1c55883a906be09ec5e44ebb8b4e4a5c4d384130aea1e447b18ebb26960374bb998f30ec65aea8cfc41309be467c3e483ad2f8a48acbe1519f960a2f1ec6f8bc689bf169c2e0879121ee3aec06e89b3102a0474090865d09be165a75dc5a70f224d2c87b85750b821dd49ee8801302e17c431a812124153a3e4d385a51d1e1f24c2583ad2f8a5f0c55b8ab9127249ac29f93969d1f169c94b85a515862b841a480e50ad24b8c558877522c24fc40689941150d307e2db8ac1155e2bd456f878b0af122e61db8b0315821e2c1a491a487671e2c1d983492e691ba65b0883c86ab15a4a62410382061ba41aa932f01a2484a1aac3551d761f348f28aba8dd3040c93181030dd20edc60f8aa88207040c45c4951874e2544b8f983293bb54bc20d932f0eda16bc9378e8f26a1040e98583e302062bfa4b2d2e5243922e645c896513ba2b0cad5991915612776c74896595fe22e64b283e302820ea48fe88b92dad227e44f8abc92d3167c1d48565250925961f1896530aa2aea4b2cafd12ca2be41d3830315fa1f2c4b3896b0f2215c41f189dd06921dd49ee9319233e29fa4b2c96912ca1a82218c4310a65497e1d697c52f86226444683eb30ba0cf4b975213875a167c3e698ab021930162c6932486ab4cbcb9e80d10ae216643b685af076e4c8419e835524e623dc6024ebb8ae24d6a60fc7cd263d1ba6c8c86e924be3092374c3ad0b6e16943e4984b0dd227dc1f5921323ce225c44c80d10a7e23448d891d53176043c75d8495183d1ba62d2877507c60de49ee877f272e24e48d886e8a653035c1aa83b726435ccc909531f81ae4c3e1aa9213a3ce0fac2a38539261d1dae375876b2be1469690991a526f14c763ca836d0f814c36b889122a6174cbc0689392a5e70d7c97950c18ce60de486087c082071f4c2b885af0eda4cbca97932d0ff6106c172810293bb15c4bb9877113b94c161308fe4a5f709847d74a41913e2902903c4e501e92906c748abc93ef0d241af8b84885f10bc29949dd81ba50542b897730ec6481c4ee8a4113ee0a7c06b92eca5cb1f5c997876d0ae24a64b9e80c506a6494431a87ba9a9b1b3c6a64103ae7a03748ae8791245a20542b885c123221eec94c923d06fa040cc4d46f9aace1be491b512d829e566a2d8c571265e1db42d887d3265a44b49b587faa5ab03443a8976ea597448436952b581a20422952c6c51a924a061469630a4ff23dc55e526b8b6a508a92dc58d24b549965b3984b1685250e3ca8942a4c3027c57250d7842e371a374d2a123aa1ba2860c7931fa30a3486046e99fa2435c0b083a08dcb1b9437488eea4bb2aa44478aba9fa31f341d68fd10219495e3c594649fa303447e852458a0e4e328c3c55d230e610291dd84518e948e64478c08a45722348f9889924c1450e3df91430f8523de13f83b711ee5c7c1f6433f867e611a47bc6e1076e23da90ec5b1225a0e743fd520981ba45728fdd5b505ae2fea8fcc39b2a81458e42986cda3624a848b146bb8d9a1aea353c6a70d4a318a8f8c27f1601477e12f8de296d72f1c5b551db8a0e4c2a8ebc3af21a547260ee81c719e10cee167833a99e31e741ea8cf0a367153c2a891b29f7b4d2435c929a9c83390491d8fbc9f333e6472051bf807260440524ef584823bd41224e1983e238628d9c8170b2a04b28cfc29d0619460e8eb882aa3034904a0a516d81a2025c17ec69d05f9459e37a80bca2c7475486b50e3a3624a848ea90e2a26f03045d2513181822c6a7b1c5750f2203bc1ea99472e423d8a896c6cf25f535a61d78b532e3e35a25e4cbc924e143fe2d594170fa61dbca0188010fee0de48a050d38692434ca6f4d6984fe1a8c6b44e99909246c4929889929be3a62871c16121af6174c2988e29e770584b0646498c92614273bc137299d244641d883d23e646c498893d28ebb1f342db8f3a8d4303941a485a50f960e9c9408951112e2264440888d23aa61741c791330fce0a8c34386a10eba24442ef878d02fa0c524dcc78501ca16941b187cb25020e9c46a92a5112e226444d80d501a60a8c440888d2362475446b9253062a0e3ca6391330fce4d049d7805301061d5c34389b889a7134c9ed8e7689c3246c1ea80ef0f3a14442e7915d1f521654270920887570eac070921ca1ab06d49a150d18f320cd2860c67302c2587248bc917127142fe00398b488f30a3c587839508f11a363c8929f0d1942eeb0f851e9b8b0f3c6e2508d8b12164c3fd5019814a001c01c9018a11704e478d506d8ea24b2a82ec88d31a541461a690509f0b0a442618f8508f5411e31887c282170bec12280d10215278e1e789e29fab28a40014d5383e23f52320c6411aa5337666e84eea08b15d43f58791266200542f8814d001a052c3e1867d00ea078a483c64d0dbe241c2cd503f8b4a5d4a81ed01707fa41c2816c88d1f814076ada97b12829406e1bb89b2a01b1f34c51935ca00f0da45874ffd83de58fa7fdc69d29813fce1e78feb878641c27f4c59d0f964cca7c7d1b3267d246e7c7891a9fc70f04c2e4fe18f1662926bfc3991e352fa60f88be885fb35fc17e4fdbb1c621e27ecc20f07213f46b7782fa9f970d9482d4fbb851e3eea7e3c5b10732) (ReplayFast.packedGroup 6 0x22cc2d8971b01a21baa2d8c05f116616c23b8c3e3317e017a2afc05f0ee25c6c2af85b181722c0405c85b111ed1dc6068855f01721bae47b8b008abf017c05c855f01a25c6c2d8c0d71559157e02f96cb246a02e45748af315ba168c37593e725522302290c7790ff112064478c22888316f43cf844087df168c04f82772df10eae9d1958f04850d7e7c783ee80bf017c05c85210902017c3bc835f24c62104473929511ba46c42b2859f01720434bd492f32ec6034419e8bb12d062f821afc4810ee20c0c02f80b9075631cc1d687cd0abe0d7c5d185b117b21b141cd816125024b3a2d8cf8f2ec5157e05c805f18e61f341d68a3b147a0acc1f5932123ce225c44d80d101aa034c2a385390f0e2234929887701fe0e3c1c68c5500d207cc413448180be02e424085218a42498cad58c108a43017c05c8c732652301a240c05f0a422104934884111ce4a5446e8565017231f41d497a91f864bcc19e8be121c62ec202fc05f0ee2148405c859f108216c446d88dd11ce44048d892952442043497983a901a22c64bb1836b164e12040b086cd24422dba02fc3e30ee20eac07783d50f3a14842df814131b2463c09886f30176017c02e855d19e2157cc4f47718a4202e4c748abe8e330e6c94746e787c66152350c41d083e3e721edc4b121090eae1ed83ab1082236c4739101252a488405c8b6a875702e41ed8c6d07562d922d8c59f0172210446d88dd220246c408680d724422ce2240c7792d050f6e05c848123e225a405c83da890314841f180b9028247c442088e7252a120448d889e8a4302e457d445f8736431496743db98da611463943b581ae25421d8c7910ee21dd43b1879101ba5aea19fc3531a910cdec82914a830303c40c08336850f0c84c5041038b4a224a05cc10301720f8c2d387ac850352ac90c422b8f2215d494f88c88173040c05c822b0ae216bc3b6932f2a5e49bc97f841b00920a043ca935b0ee24c24a188d3885030f8c09d83e32f260f6a115c0b902060cfc9858281265e5cf4a97841b009235448ac876d0b5e15c4ab683e3050e0ec406887952d4a643c1f18c0b26420cf411543b1a65e5cf41d84287a65e03445b183e3133a0a1c1d8d32f2a5e012420d876d0b5e15c42df94170fa65eb42d880bf28161ae4a1d8ddd24922e2219fc10301720a0419f932f01a20ed41a4932f01a2484c4ee433f86924cbc068833f12124e1c93f433f96862cd419f8b68869354bc20d932f0eda16bc2b88791282e1f4cbd6934b0f761a2c8e1922d0a425cf42fe4281a6160a02143c8f716d10a06c8c828706920ec49338280876364b46134349a65e03445a183b316d10a1e3e9932f251e0b948ca40b9820602e4c8c83e3027a5b5a0abd5ab14b502e608180b902ae0d2438c827ba31a26ca0abc15704f615c41f18983133a26843c88fb92ee61dc45bc4157850e055a1a4caa915fa2aec1d8986482af055c13dca5d1756296a0abcb630d422d0a05cc10304f602e40ab98d510060d220abc0b91006260c22f88031306612c4c8898d2b9a1b9a05cc96502ae2bfc3ba857101720f8c3c893b10ee24bfc4b3890e92cb0f8c09e8a6f0eea15c405c83e30f222f8c9d8877127ba4bfc03d913f12ca243a13dc287148209ea484cc2730fa302a3b8c5710ee2199c3dd47198e32635407090b931ca2faa38cd6ad0e32619448449dd967a2eac5a4445f9c0a2d1a1a4c34908be1dfc9ee89f688bf5ab483c834988be27741a48c270f9263424eed07d2352309a4c1d26516d125960a597231305243e92096ce876b4e7c8d888dd2f360ed429d919a92132f948f78c0a8e333024c3e8c248b071c6448789090b06493a45cd5ab166d220ead58b308e07226491946a1966a035c5b386a10ea22d8444c8b528d432cd406b80e50b4a1a846b48b5c8d432cd491b8b570ad209fc88944dfb18e043222fd92d18490a1e1d58281b25a2af213dc10316ce266c4cf8b630d422d0a081c3e3020615d413d917d0b561db4997952f09be01241f38281134e5b2c94b92ff24de4dcc5a287bd0bd235bc143839d23a60a3438189dc87cf54bc3b68d190b5645f42e087952aee03bc87c934b07ce117c5a24281a65e54bc02480d107c6137c3b68d1922fa16ac2ba85c1050223cc1f3833d26e61eec3bf8883075a5cd2441cac315622bb407290c30b464aa444143e78eda36d44b24287a65e54bc024876d1a3216ac8be8575050e4dcc3dd87bd0f26229c1bc91d32e890a1ea97932f0eda36d46a684b10ff21fdc9b587d724a2464a140d32f01a234642d5917d0aea0a1c45c8281075a4cbca97804901a21db48be8bc9157a0d241f38899113646c4929810d29be168c2b48ae72f0a2b6a5e4c7cd26424794c91833d0dbe1ef455c850726e522e61d9895485034cbca9780490eda0f8c45c93730f761ef43c9878f06f2629c14048b9aa5e1db46da8d4d0962620c3fb90df27b90a1e99780d1160a2b0c1d38349050e0f9c44c889b2362494c08694df0b4615a4576978515c10a1e2d5917d0fbe0a1c1428a87052a0de46a68fd684f7040c1f185a704f6137c45c8bc9134e4eacc8c84ed0a1e2c2c5758aaf15ea1f3437592e697930f8c26f8b0b308a2c0a45cc8b90b4e4eac2878bc9161522e645c8b0a9793269c57585a30b4e4a5c56f8ac1183e0d243ba916127e20344ca08a8484f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8cb8d80d10ef21f7c91b82cd052a0a14b5c933b1136151c46b927d15c10b3644f806b07560ee43bc92370a8a03bc13f83ef1a3215b42dd805f07361b3c96785950faa1f5c4bd8ae10bfa0b34326863515ee1bfc371907e8a8b232456143ef9212017c2b58363113e0eacb8d80d100d60f8c1f783b32e262db21f7c3ab113e01ac1dc8b0487670ecc2d843b987660fba1d5c3e30b4e0eac73b83b900be15142bc9849156115e644f83b9254e232454f45458af20ee61d585a707c60ee473b453b8f0214ea1dcc05f0d1261241dc453b89061b7c27989112af2151499e92932e3a23021dcc0d700be15ac34483ab00d6227c1dc85a30a764a9c1d48e99021914ee02f83570b46035c2b5810d25c62f5442288492362151403288bf0f5622643218fb12c221c5c387933d15ed0ee62e9889f15da4a9c4648ab687570eac29d805f06c6227c2b683e3026e46bc1dc457980d62aaa29dc05f06c614ec405869a8a7715e4035889f0ada0f8c09b91af0a7515e602f83630d1215e402f868906c6174c035889f0ada169c05c83e30fa65cc495380bf0d660e045a297d3206e0a7c55a468980d61a249948b048d6715b42d3889f0ba213b402f835701720f8c32687b320ca226c1c092c12f39174e86c805f06c60f8c2b6889f07561bac03585d312122cf495d8c0c8773296c1dc8ab08ba70f8c2b6889f07561bac03585a700be04dc36d85d309da14ec34d91e314c2224c532469b87560f8c2b6889f0dd61a3c537453b94d214ec58243ab80be0d8c035889f0b4e017c05c83e307565cc495383810d362aac551864d20c91a6e05c83e3113e0eac953838100d6169cb98805f0ad6035c34490650c9a475c55a4689913e4a9c03583b515790eae1d5890915610eae02f83ab0af315e4c248ae08af3017c1d580d70c9a536c44d9232875701ac4848b04859b121422093d880d7017c1b183e3113e62fc1d592a70ada169c2e884ed2d9622cc94b805f0af22d842d1856b133a25e44be8ae115ee2ac424180d724e24b8c5ea88451092212cc9585410a8e037c071806b117e21fc46b88bb24d64f9c3e387cf0d1256545a28751059a1ebc303864708a24df404090e08af315b42d388b3252e1f7c3bc8f4f2e3614b4937928919fe35bc0fd86bd01520a549b58ca08757017c1b1856d0b4e227cb65930707c662fc45992971a3216ec02f80b916c61f4caca8b450ece1de4be998f307022d5c96e95b31aae1accb5d83a5023a048c1ce877f0f364a6c2cb869b0af2168c2b583ab15462ad407292e28757017c2b585a30ada169c2e896cb11664a5c5b58a9f245203449c780070756063439a828d3206194c5394b6b80be15ac2d180d7266a49c45ea922904e621140368a751572090c39c88bf03823a9258bc3eb162e5f1a2bccae3154a2adc56a85b50af12d8e1f1889f0ada169c45992970fbe2d845b187792e3614b49448cff1ade02a414a936b013e38425b1c99d15620ed45614b61933a2bb25aed3e11ce12d5e2b685a7274602946a88d468c1f00d43074b53832a455a578c3e31d1928ce1ff8a328a0700ac2814a41842a373a51ec7951f4528ee3028f0093ef020457849ddb26e336a017c217005d27163ce92a29343068cbe6499da57a017a113c22721591d3e014874e80631274018499785be591a4c8c02b1c85109e02284268917143424546f1921a017a05cc7a301711bb637886ed0de603d42fe44e7a82e1bb437884e701ea46e24c6c56b26e9260e3b6983692d30dd46d44965811e5a4a4a8c5892105232e2b588ca805f020401748d591aa017a48dc5a70ada092412080890fc1246685887e0913f227c484d2db00bd227e44f89091615243eab382f3246d0ee602f856b29aa0ee43a8988929d924261f198bf09b6227c4648ac08a770ee402f83573242431c8d380d1113614ec8b088d728a923de61c96989193169c2b6805f1376226cc26489fb1ce017a3d5c8d729b65c643d548938f66230a413d3711a751f8e974805e8e33017c1b1875901ae2d84675891927a90fbe3bc91e90b4e15b42dd87d328865ecc05f839b0daa502c890811d10310ece9a68779288612c46a242d985b20b6c8b0427f8ef65b8202fc0b907de2c2413f8abf0fc6017c7768aad2e3603441d943ef817209fc55f87e30fa60ebc4138ae9076a0fbc55687191531209e05c805f0fc64d3413f8abf0a222b742b483b523ae157c55647e380be09fc05c8abf132e2c1a3b8c2e50ee11eb661c8678886b036421a477185ce45822afc0d12e350ede8d891d5021a5c643f1427f8172157c583827f00be02e45e38b0084ff09fc6d5805e84ff017c2af80b9076e09fc6318bc718bd09fe05c855f160e0edc02f80b904fe2c021dbc771076e157c02f80b909b631f43d68c6489b703bc3ce83d522ba3ea42ca87db09b604ca3d6c3a900be02e42d28b090f3a0f5458988171a6a2bcc3e3926b2f850fb6be2885284ff0ea413f85a507da22648d891d5021a5c64b05476b8b4a1eb21dbc55f01720edc3b591f107da225c8f98b07138a2c023b5c0b915d2157c1db805f0b4e15b405c85d1252e143c5798b0715ba1f243b547ada362475495a91ba8dd704dc8d745b18ef23514b8d80d90b56510c73b943a8abf017c2d8855f0ada017c05c83e3026e46bc58445b18abe4a9c05c8b088abf02e402f856d0abe) (ReplayFast.packedGroup 6 0x52cc4598acf159a0fa6562889315910f8e06b9271108a212446892530a8255e21afd6e1090d03f60028099813205f207dc0fb01fa0d7c55443b597fe0ea6068976e86bf03ec07e835f07522d9c63a83b506e2174a1dacc750ba61e541e780ef066a0a7406b87cd076a0f0c1c692a112724d746378eb122ca50021dac5d3174a0d641e78f3f13fd0ea61af80fb01fa0ea21d9c0971ff90ebe1e192ec87532bfc1d4925c8757556484343a98ae2035c28d91b48717416c1c2c4051e350d7e07d80fd15fa2bfc1aac71d15f503f607e98af14b603f4c578a6d01fa62bc53785a714b20d7c534835514c24364b638a63062629921aac7c9269a13b42d28575070a299473a8a6306aa1a8c52e87e70f2a0dc449787c32606190ca4b43858f92035c0fa8cdd14b90d7e2d389a7252e0a3c5ae8a6106aa29741b894a1324a1d8c52b87c51c2903f6c8a8a5b322a29b4c8a939114d503ee07e80fb04ed0d2e4958b8c85ff13dc0fa4277800a2b2a07dc00501f62a820fac5690f160bfa07dc18302fa07d413b817d01f61f242d28005158e1a8c9dd87e681f7169c00280fb252e2b3207dc005159a1e542d380d7000a64949a58ac514ee2d141ac806d0ea21ba407d4277800a269c566935f2f8507d60be87c90b4a169c00281f504ee0c445598ac70d463de43f3431389e6127a188c005159909de2d381f5000a2acc56690d9158a15a413b42ff8dbe10e440242778f9216942d3800528fe20ec41e91f323aa1dac4fd87e7012e0ecc56441f5800a4a5c5598355158905f60028ad281fb001407e8c3f17de310438e8c3c81fb05f407e800517e61e045fa94b52f8503f60be81f5000a312406b84ef11c65f0c1e1884923e64e5c97692530a8e14e415c80fc83eb05f438e8183800a2b420bec00517ee31349c88c4a82bb472c4dd893a81c7223c5a140df8b622f6a061cc730902301a05ccdeb09b102664478ab280d75c146cc405f8b4a4732002c7e300be4acc0ae80990fa61f7c03580b9000a2c8c071830307c604ec06182ff01bd057603580b9000a2c8c2a28b6681c7038c37888e7252a001405c805f06c647f434183f081c7038c00280b900be15ac03583e31646266c4cf8b4304ee0ebc86983e901a21d440ae8b670b5e5b44298415d9372017a071c00500be0d8c04c95cd23f902660fa800582ba0012034c79f03050016061800500d2026403492a70009026605c83e307520262034c06b1576017c1b180e304ee0fc444d88d7112e223444082b30ad61e1407283af028a0d7c22f857d0b0201a420b854881c702e403580050566017c1b189c9139a0ea41f588971136220444688d708be01a45e080b907c64a9c04cc3d507dd01a61d4805f0ad60d8c3c280e513725ac41a58311062a180c3a0817d2de50016159805f06c601ac1c283a907d6225c44c889b111a46c49298313060624241af81f12de215145228a4715da15ec3e79311071631d408780d301aa0a943bc9237013221e462b800501c601a48c543138752017c035836307d6226c92988d7113246c444b838512120d7cb788c2715da15f42c08313131a315a1d3c101042e409a061c15d01850e1605c806b12122f6a06fce5522ba04ecc4e40c3874e037c1c283e301720e7406e806b01862cd45db83d527d207c41d495b51fbd030e06b83a907564b6406143a780be0d8c95b80b900be0d8c03583a718122edc3e5835e874f02e402f83630e32035c54d931106bf0ea41af438587c602e41ce8e4900bd0cee876856f2da60a120fac06b12122da2061c05f01ae030a06fc06b0752017c1b183eb112e226444d888d2362235c92989091816291452380d724e24744a9694db01f6042498885a301be038c3a8875b0eaa00941c78c5d03e607d491b937d0c8e315a17fc2b300be0d8c78782e305ce0b941678ecd1e6239ac78186110e82034c3af911d054902e605c815da566017a05cc15d00be4ba40358a67017201ac373421b81de0f543ce833a82bb24240358afe81870d8c1f58b171136151c92991d08173017c2b583632f5201ac0618abb00be01ac05c8785076a2aa41cd83848187017c1b1806b02ba30944fa89f90752169438c87cb255a2f9444b8899113622348d891d511ae494cc2e838f021a44cc06198070e8207cc0fa80d50eae21e443d800511de013c071862b0f06462c0c6960500ca019c3218645170a1af455e415d80be15ac1b1806b07c61e141da80e511aa5ffc1d380d101a6035444b889b162e220446b92530ea20c4418a814506964ebc14e81790346014c32180650d661b6c0b082ff03ce08cc10d8141199a333c7668dcd1dde232c0ae8083082e4efa36dc06b00be26dc4dc8ba48d7b058414681e68d6701ac02f8c0913be26e21c2c56b06c60f8c072984d075e225c44d8b1721a62204732875101a20c4479d83848d3754746024689a10e486c729434b8f0a0d2c3d84683875e09dc59045d3a47230922d8cbc1111e2eda2bcc6cd1271041608281328a8b0ea47e1445f8fa207d41c743ef874241c21dcc4f7120d0cee19d8cf087671a748ed43ab821a4bc4bce42cd8d021a0c840406b80be0fbcc24806a850b0d4c22f406b87c6227c1d5806b0766017c1b192eb14dd01ae02f889f00d60eac1dc828515da168c1f783632e36034408691b10e050a1644f806b07560ee402f83ef0ad6)) (q (ReplayFast.packedGroup 6 0xfa618580c3002a080c06b8ead1aa216bc1f48dfd2b350fa61018e1707d202de10190850ff2085c05b43e9ad0a3dec10583e8890f3c5486b8ec486ab382c7b4821720a90c2e061801506160d545544481807249e21aac203269a209c7bd83db1aa24f3470b809f042e082c1aa8aa5210a3f946a285150d224eb21edc203104e3dec9a68ce906aa385c78580a886ab027c10b83db15490c2e00a80c301ae3ab41858d5104064f3470b926115fe0d546da97791ef6085c105908507d304047f2430b9aa2080c8f4934d104e3dec9e6830b1f9a385c20282170416416c8428fe505861cccb4a84a50d22268c844430b8406209c7bd934d09da15b46a88005279a385c166821715a62b4486c88b3296642142d293e1158a2b3456484b12fd61b7c21c858281c700e4a0440c3802a080c06184d911220e72061c48109b205fc00a80c323d25e0c071836f07e6035c1018a33093e39acaa599371d9a05541088b151aba2e8a071c0151e1e0d7463987cd01c646dc5b240e3879e53c2061c0150902121c06b820309b216bc0618571265e1db4479828325320cf41bd80c50615030e06b83e9018615ac28897f50a36038cb3394ec8a3705fcaa5849e8a2305fc787430b98060fcc20089d1093e334476680c92d3a05547818edb06162e121d3c2031eb638041d38d5889b3037c00a449f9cd628cc69e80db1d9a01041088dcc892735449e6435586aa2bf2243c56d01be05fc983448182fa005220bc20311220e8a1f3d03d1e350f2e1e483ea876b0ad46fa42cd800a027c563417d84060e7206fc203074502de9118f7a802b037c00a8a9d1512001454680d7059a02dc5e09499220a105c5ec40b789020a5200ac0df0b72121c1f3817d002a02dc60392e10f9a4e1c9fd94670a7e2f944298845124e5e0c60485a5298e441448a87e7119a12543a883b4816f037ca4c83e6802b03ec00a80b70222124cbc18aae816f1f341e293fb10a6216c950894123d60e3c404840307ee094480f401581f60f2c1cc80151d5a300c6a88111016e394ca4c851a802b03ec1e585bb01a2169c2b6916119d24f3c1cc8111092600546cc80f9079a0faa00ac623083646f4234967300ea550400a919d0f3e1d12249c3c307c241c21e5d499181d05f628880df090e0f9c24980d7059a0f2c0be8571184a0f1426c8359174a541424f8c6e8797144406f848707ce124c29c80d7022237446ba921909b215ec429885b06b20d74950894117460e3c404828b04a20f2a29cc399293231c2288c0df09020f9a249c481092605f406b849f2b062c0c2d189a715d5124e28880d702223ab46a88c03016e394c249851b893e02cc58096cb15e514462b6839901ae124cac1849f0b4631dc4598c628927035c28843e79562121c06f83e7092605f463a912901bd124e06f848707ce035c0888c7306ba4e446e8853887cf124c28d83e72f062c2a1f3c0d702222c2c1cc8ead1aa2300c29d83a5016e394c1f3833d06b2102414583de8a770fac1ae8b0887cf09641f3451b8926035c6b18cdd1611124e249851b0a7605f61cc817c8a7726bc6164539a9da0fac2b5839918f9146e28d811107c2332c2b685a707d655cc82f451b86ba0d0c615449399966192243c0df090e124c0028bef090230fc28d80d7000a282c50383cd093e136461d833d28e1146e06b8005187a14461ae83cd09b303846ba94ed0af64d4a24fc0e1079a43342bd8d7489270444c5f448781be044400298bf188112061e69864882f5e0c54d43eba0b658d483843cba07a3bca166c0fd27922114988417daf0623cc997952f0eda0dec916886b29cd03f61e5977081f7519cbe140df81f603f40be80df166a302c5db83991fe60e642e089e117ca16bc16694d72a5e1db46b792e50ff50b3682d88f306a2301a06fc0fb01fa05f406f8b2316d20e64071978316ca15ac1ae905b06de2c543e682cd1ba241c2166d05b074a0fe418f931a81c7038c5b440df81f603f40be82cd17b6037c1e78feb079e05fc7b7920324022f642ca856b06ba0fac1b78a712bc20f0c96b985b03523dfa1f5c3cf2945037e07d80fd02fa037c166c2cd07320f3c83883c315fd0f9e1c59016859b0e6406b83e7059a3ab21f3c3e907320f9c1f58f1a87e3093c72943eb8732416c1fd8fea87d30d744d643e78732035c6138ead1bd642bc90b417d82fa15b4c588a5a82fb1f7c14a839901ae3ab40be9783059b54bc3b688f3245a01246b78d2129cd05f63ef8295073215b4c5880d71d5a300c53783e702fa15b4c588a6a82fb15b4c58839901ae3ab41ae838b20b6405c1b793231b320b345318a570b4606d40be42cd9166436416643e7873247a42b698b101ae3ab46f590af2082567c1ae878120b60fec1c1907114ba0d7482d904101ca0c2c9638faf0ea206f4a7340fd81fa0f8e0028aa081fb03ec13b80fd317d05f63d591c481fb0fac07e8005067a0f9c567934d09da15b42d580d7000a05f41f18acd07d22b1c2d1853b24e22b2442496c70f662b121f1c5b70ada0014b6588b315922b1c3e685a309060f8a1f7c4f30eb90fa6276856d0a22141c1f443ebb17e03f41f5835d000a0f9c56743eb8ada05f42db80d711e616ac0028ea71aa20fac3f08e11159e2b1c3e685a307c61254241849320d22b2483096c72d690fae9a684ed0ada23cc2d5800521b2) (q (ReplayFast.packedGroup 6 0x140d1819f20b63c6c2028acf15a62b2c2b1936912192636c4089079e3610140a048799a6232ac31287bc8a07442437f91852206241a226d4b1136506562c593ec82b305640ca821d052d065e0028c3a832b05647d78fe5052e08bc38e887882b305647d7884b210e4214044821d0152526c051848f1ef6011401c860d20e636640ca844f21021cd483d85030dd505660cb822f008650bc0ac8fae832f624c395872d210a3ebc7f28f7b210241ec10681970002113413090732b32394a4bec385310125e60308f76922f1f0c48ac57700f5244630d89128d2b1a5431d9609193606241e8879d00c6205c2c986932bcd242634986fa8d2b18c437f86fb1f2e1a549d98912920f18e42724485890a57fa482c905120e38d412f8e3c920f09ac1328f92920b393c7d682611fbd24064808f751ae606dc7b44901920206ac0d68d969203414c0d78d9091f7061c0c285e1000e05ca479ce511b4e085c71848efaf622052472d7b110311436aef850d2ff1235634b93fc919b15b45cf48c98ec646422bec0930af91dce65b816f02e60ddc3b987bc83f7080c0fd48ab8c3622aa460c5c1273922ee72a88e4915f18c430d867e81c7038c0f6489f807a322244dd2450a9a52ca44cc0430096131a44bc7bb0f2a0df243fc46726991c6631b87b90e311136226851e90871834afc8a2a90630f3c204476b84c221fc7294159a60a394a027cfe50067099483840018c02123c4258fe5028e1a1c0008f7b008608bc019818f2ca205bc886908920e610540278d99192e3ebc3178842809f068c0db8faf20b643a4168866a806700047bd822f10963f940198d99192e3ebc130876a806700047bd822f0086123c0198faf10963f94130942f1ca500ce032863b03760624886804f20e65faca28802b115e20c4037400190963f94343848f041a219c6cc8c971f5e065c64b8faf0c5e212c7f2820d0d0e18041308e5300aa558c26e907b0e221abc47d88ff10d2218447a8b5902b21954000803326723ab41a2987920b5219e300848f0e9e219443388ad1052514435790730e2212cc83d4893889220b4be7487f9e363aac43cc25f20e1212e34b88ec8caf18b46cc848f096e12ec83d90732fd61c34302865728a1174e48285d29087068482d8bcd05a2210c756444f9b32113c8394843a08244bc3a09490901745a42d8480584de1baa138c27120e11dae6798e528d131a2480b876b1f5e092c7f287e384464622344d017210e1a243eac03d00b206fc03947d180aa01da053c473014d1f3e09196968c233dec01b9085202e084c30686111f5e06445ac88671052323c843843b0f6727ac0ec461180b2073430847af84aa556472946eba882394a227d7eb28a25d1c227443b84963f920a1c1431fc908de11b80a8855b14ac75641d984aa394a053c72903b102160538084831702a4117821d1fca080c13985c31b32062c83d843b055a394c1328f1b207a0502156c0a9040608bc7bd8a2b10ce2254306821d1fca566478b9073210e0ab413185231f5e11248b4844f2101188e1f896090a7314e480b414384963eba053c6232102065ca3a8fae810b00e49b78fe5041a18343119081010a112423490730dd6050c8438867112a113a042c03926de3f9429180852bbe01dc729805925f5021601c936f1fca07141468faf014e098404246238e6a11cc29146118072322a28fc49717f113c62f0818888d713c4573443b9ef63664693818f1dca06540d587351f5e416c28f85230c6e11bc77f843b0c221572227c7072c310ab638287350e5a420484384512c31062e7bd8d991a4e113c839818b031e3b940ca81ab055a11ac2308faf20b618dc77f91450c230c9cb3a418b89da36640148a2b10ca219c41788950f5e178430c86232102422422987111342062c0378faf20b6013c30881888f5f36649fc84490ade01bc027805100a6394c7d7916923b2558a227cf7b0c1a36640148d27089e125c4c88bf9115a063c7728195035624044328faf20b6602c0af8637210e3bfc3958cb303120c64031993929cd1eae31082311a611e7e10c91028dd73c5c64b86ea8ed706fc64841d98c62076442144ff8ed613fcb0a47838b86148c83d849b0ed72b9c2808ad48ebf0974843475d84d2421a3adc5391fc91d5612d90708de3025c8428249093a1bc23a2c2671fc91c7614d914d07fa620407647198f6a44fa38bd073132241ea381c26b1ca502160428e528de3446483946eba5f6394a374c3790f851b9e26e90ee8db73aac78d46bd851e62da359c203014d1a6684e93848d13095c7d746838b5658ca323c6992f9518460c781dd03b6073c0e190811b323dec7d786072c025574811460384a23f922e9c2691fc901ae0ce8191033642040358f7a8b733aac72945b794c229ac3268a688b6309a472945a18416385a2c0c24b049e0944344457d815a08022bcc35107d5151e1b4905a8a8b1684bba4543a29244d229dd05b1ef662040d58c971b3114e612890868a37000c4f34511813e2baa26cc2f105de5cea267c0050b46169461a449faab656bc26143e9a3960efc48b43dba3960efc2bc43b98b6e233446089390a86133a05bc00514bd00561f4830b0186005410183db1aa24f3470b809f016e2aa45588aa52d0a1b0c9a690d91ef62aac258850715460844a978aa707722ab21edc3db1551) (ReplayFast.packedGroup 6 0x420439b850d0e9e366221dc7432c410eae64c830999360ba67408e4085c30174091968085bb048ca1042d18c6e161c031897884db00145634257837634c42f08c8084ab186c7bb405b80b6323400884f08433071c8b4872b2c46326c2c380f10d2a42fc10c879d07a2205c06e9919303908667cb86ff0a0a244a0a1c1c70b0e014e003917480633ebc018901700a600c40a19016806362dc7d79085006209cc10c908104463f9412a8707210e5564729826b07cd09560c7828b008a385c148827304aa3dec12b879f210e09b41f342579ca609bcada908684ab085c54b40458c02462405490f3210e123c0228039089d088e1118fae845f0004054422384e6097c1f34219b16e00c414582911f5e42140c781d303be3dec6cc876b1fca086470b819d0dd508668c48805210d076624786f08343386c80b404b8e52012a0ced87710ca20bc41b8217005227dc035907a832316bc32387fc814f010c81780db1ac902062cb80910e0101ae04097d101421124247852280b708bca4d404b8c621b9a018c04b1f5e06840189081202e067484287131501014e12a82570756394a018c04b1f5e068480b9085000a0b8402d8a71032200c46cc80532e0a01ac5c78377014e09144b281d8814f00145c783770812104453882230f9e39ba035c7150e1641ec053908680a700c46cc9085202e0b840d0805b14e23dec124805320f611cc21391bf20e6123c308405385c20ba4224846d0a3e41ca018c1a1202e016c842806b00a641ec12b90871222112423390730432385c31595f500610866170805b061229c2029c05300b60b8400287151742095c144908710e224444168893089201bc0139913108101ae842901705c2016c5388f7b048201ac515844910ca22b412b90870c62244c30c9073132241ec37381d88323421480b82e100b6349c340844903223664b44846d08ea41ec8398715092e147c5cd8f7b27a2593cba041918d021124842901705c2016c03588ab04ae421a035c053210a3dec0148ca51455016e0c8819b033201ac7bd8d9920b60acc30d8cc12d1e0b448448ead20821d0410c87a300b61124236860f20e50866340846d0431068680b90850e0a06843d182dd21021cfc39c862f0c02067412a86551ca623c444a886910ea11044f5843a8883405c0ce862f000a366465483030b023f94881820305110b7680b9085000a19c4170805b14e20b746cc844108961ebc122444ba02e0ba6aef81d885bb19c402d82e10e0a095c843872920f60a24438886f10c2208c88788d9145626447bd9073223221ac24787752ede176c17482dd249a32a202dcd270322066c0cc8f7b1b32416c01e87b90f6a01e402b805a8343405c84281a121021cfc39c819d0896130c3448e17042a29c43d982448987405c0ce90851ef6084c53887b30481112e38281a121021cfc80b819d0986366402984ed210a18046918d25000a19ec70b8025042a2a0c53f8e830512167c2b1844b10e2171c41188db11964ce233dc043202e09547298309285d130e6cc90850c02405c0028f7b04260d9e01491248343405c842800503420d9c6cc844104aa394c842901705c21ca483d86312ffa41cc261803d2ca9130e53890851ef6092428f84492bbd1106842901705c229c439d847304aa394c3e895df007a09221b3c2e114e21c140298257210e0a24438886114563dec45788931c2e0c26111843a85c3080c10a82131c2e32dc7bd41a1a02e06440cd819900d63dec6cc905b05d200f430d8cc1034237bcbfe867f043311d429941a19a4e11cc33f8de12c9e18d20cfc03d2c750566acb99008097012c0cf81591c2e3ebc8428219009606843d1819f000a056470b8faf210a3dec10b987714e2218c123888b05361c740769071080a416c1368309210e0d9c135869705660b0c16082b51ca604e44d990891d5a41042b8811f0df61bfc22082e0809706840cf800502b2385c84284c31ef6012c53b828f12fa21e2261c005042e1af453841a1833e05640d084c31c2e3ebc842821984e619ec10c8fe505362684076467b94e2443404f8a8114f61a940ca92f5150918ae02997ce89873ebc0cf81591c2e42147bd821714e2091cc3b885d10d2219445681a10986366438e907104da421c1358e5313d641ec24d965527a226145cc44c394e23dec3068faf00a60a6c38e80ed20e2101482d826d0612421c5a9933904d618ac8408e530cf61b9c30c8716834342140ac8e17033e06847bd8a830096267c483803d000a3ebc82d90590c4a2894698973f20820a3c7f2830704c23c6c5c18e531d560cc2025c7051c2e3ebc8428d99004a012c840860109320a3c88697eb1d0512660028a768097385c39a86db20f6012c83984c309311b6e002861b02e61af61478a768343085c35e8a70833f3ebc36d81a1131a26740cf8d9904e621e410c8fe51e360a6c4d0c25f2079067e0cf905b133b3c6c4cdc4050535068636d8faf134236644c68faf133e42040d0905b316e0a3c4bec3771dc51b6e4cd897d1f5e263436d8d99131a268c7d746db8296068c84087350e56186c68490872ad609bc36d8e529337266c4becfaf1342366414d897d133a42040d0838a933b186c455899c92fb25f414d49a1833e26824cdc98d1f5e266c6cc89a3933e42040d089a1920e416a4cfc72b0c362676b9f98929337)))) (q (q (ReplayFast.packedGroup 6 0x16fc4098080834f032c15441a1a372345a0cec03d02e9064630383668317001450340e981d25fda0acc41d083e481a0a1c011294d02ae01d93df2bd101865188074808b1874c144033ab86371a018c6cb1f7900060189085000a00040199115202e01140c781c1037e42046cc871300c21f8c70b8215051221c4437882d1066556472995b5004a405c84282152fa25ee422481d880c300cc01880450002445480b81bd210e0184208840904ba0b747294061806600c402281c12102421400091150e72405c3898310808b00c400090a5006200cc0009087008a394c89385eb2f95011688a803784ba405a019c001006600dc34b8f34806f011401b8033202e0004018908700c2534c12d825d20e2394c8a3805d05c210441bd836f06ea49d40c8818d2872539a030c0330002405c843825d0dd501167bd90850066405c1098001000a2a3412480890e0200cc0028f7b210a405c1098a8d049200c4843825b04ba41c472982e11e3500de7bd90850066405c1098001006242948438045006e29c4124825b04ba41c47298c9905c20c7c2084037808a42147bd90170426429484386850e1606940d381a920b63664840830f0c6e0dc418c97fd20e600dc030907b0e76125c8bc94e7222d0186239807a808b3dec8429017042642940028a8d0492421480b82130c1a0014843870b008a2e3c39c873b084e35848394045a02e069c0d4825480673dec00080310066018431d804505160a4445d9184808b421400080611096385c01881c51b32071c840818f008a55640ce8e5280c300c40e39081031e000484290870e0e02ac030828b028502ae01881c72102421484387070d0a063c0008005008a30ec0d08e17042e5694aaf848f08921e0a022c18f000a0a340228085151900ce0188001214a00047bd9085210e00cc0ac80ab21021c1c0c58a8083430874022418b851e29c40a1c045010902ae0188001210a349c8b486751966394c6cc80ab05a2178c476819d1c2d02ae147814314e2021610b8e16806700cc24c405b84060a4a019c0311ef6062c82d90871a4e00cc7728c8116b618f4192918705361cdc238807a806745a465682711ca500068428d270062016c38280010066405c389908103820c9a019c00100b61c147f290851a4e00c413981bb0066421c31d8c972c12366419381891ca6420404280ab034229c40768265207906860db838a810b06ec14d403383761c146938707064e4202000c05b0e0a3f94002908500623dec1068001202e090438a87130e162a3483d9081210e00cc0e584090342394c89d83d1312d00ce0028a8d14e206940d3905b1b320c3c1b8968880033dec02d8705210a00c4000818f038e07148408d990e0e1c44843907b316e0a2c1178e17033a394c26e8ed8800309cc7f290851ef608340188085006629c40768247207a1d14843863b043206248408001217d05667bd81ab0061021602d8705053500ce7f28031010a421cb04853b0066394a042cfe5210a016c01887071016420202dcfe5000a4214018808500b6063c0ac81bb037e06f480b8f711b32104420481a11ca6048c1708e17010600941288289210e21bc41980a109364ae483d415980b602148428fe500623dec1068061202e09040ac8bd70b3e094484381cd088201640e48409270a20c41e88b2526ae2f7a0e6c0051fca063c842820d0c1a073480b4159806242147f2808500b63dec1068061202e183429c825708820724208840902b20fc2220c1ed03420dbca0f8e5284af063c00281cd839a0d9c6cc406185160a4454b405b80b63f940188623202d016e03080851fca4214018805b04ae58247298a8108960994c2c40ab8406083c70b80010155095e01890851fca0214030805b210e095c22083850897349c82d8327210206dc44f8d98864f186c1688cb284af421c8428fe50406083c70b8043285e16c202dc687051e4434664825700b641cc8408d991c2e5e8c305820f093a22a2030d0851fca00c47bd820d00c2405c1208a71034e06a46cc9815210101867f290851ef608340428d270062113c843863b192e58240c4818700c211d4225853b1dca0dc4193981d0d29112e0428fe5210a3dec106844f210e00c464b84751b321a1c5388ba11086112c12344758e560a3c775444fa10a083401881ab088309cc53881ad81da099c81e41ab8716062e0d581ad04a902167f28005006202140c581bb03823dc454681a1048a394c29c8f370e7e2b320c5c085210a3f94343800500623dec1068a8d048e09040e381c5051a42046cc8c3b10ce062a042cfe50062021480b84412c120fc2220c0850eb6405a12ad08110be3662042c0851fca00c4220863b192e58240c481871ca6018c030825520b600ce793803284ab36640028d2708ea2e3c12a844e88eb3664002872b210206dc53b444188823f92227c1b7210111068438f1b04ce09a42dc9070810b42147f28687000a00c47bd820d151a091c12080850c76325c0c481871b32130c29d8f27089d02160028fe5210a3dec1068a8d0482091c306868700621104357848f010a11d482d4085810a0a6a261c843091e42fa23ac0051fca42147bd820d151a091c85f8185063e113e18c866a8897123c0c54085800a421401890bf0b0e420439b81ad010a062c5c64441a10e421410688ff10c209a472991690536) (q (ReplayFast.packedGroup 6 0x10e42d286a505fe160c45a8a5c85972c145818a690b4a0f14c638d7484bb2b7c57080fb14c107d6c8c830a822716a405a85750baa04dc08985a90aea174427090d903ea43fc1a441f5873e06b63b891948227044c2e180c2832335f41654113822602d4abb85a90aea174427694b321b200140d6825b15922b4ca908ab30ad21b7c21c87cd077e06420d6c9a706210646072878b101a24ec49e8549118a55fa089c5a9016a15d42e884ed2966269c86c80050306096c5648ad306221f240fa9919156502d6c5e80b503224bbc0d68af314d603849a6851516024bbc53590d902262b720d6c0b503224bbc07a85a921b216ec9a691e90ada1454200840302fe0fdc16e81ad01ba562c40b88192ca61e6c3cb87ad2562300c9f0825d008e10ecbd5835f0b2d09760f68c851146295c6b18a72835b4bbc07a8395035a2994c378a92835b4bbc9a6851523d20fdc1ca827f05c2169427690d9035a03846e4825d02262a3a0d6ca610b6e251452c84392ad61a940d642e194d261bc54b42dda3d205fc9778af514da038497791e902fe29b49a68515160643640898ade832302d40c882d182fe47a20c8c191016a47a409a8b09160e03ec5354191816a170c0c88293872e030a0c8c0b503222bdca4c991514c9064605a90d90b860b4421c934d23d213b428a8135002a0e541498b0514de064454e429384ae1f2445b829314d10b465709499322a298205ad8bd317e00146d580b50b52436412d8acf06222b242b4864d05a24a9cb988ab306a2039437183bb05ba613c55042dd8fa60e6ca2188a70532442c725906285a313dc21c85b50c9a15a40028ad30f02230c46b83610f62116c2a4857f2bb502d6c5e98bf000a2b3c05a8dab073e0ab400290d904b60c445648ab30c9a16d421c835110ae1dc468e42ad9f5228d476c821a816b16a42dd82ad1136141ca5985d70a9a04dc87a80b5011a3b4432e8dab13561f72156c00515a636ac0028ad1159e0c445648293b152166a144c7cd071d09964dd892d2a31097635285a5076d096e0028ac484b346f403d80752812015c47b4257a93229b2128c6a52cf508f61a88abc846f5afc85b422386ca0d3460c421387da4a320e5d00d1615070e3e69738836f0f1452f41ad8dba160a0c8c64d09a905366a280bb83da078c233863715ad02be3c292f680df1a8c2a2406b8bd617b43ee405d8c9a0a7c8184051a88a5f0a027ca7708b22b1201bc06d15b900a6c5b80019b32000405d803700521c9c39982910e620a3c843907b2102114c0288a71009e57f402e8fe51ef6082c1118e16809f421c72984cd009d014601b800100521cc4840828f052202ec6cc8ee5036e569c2a388fa809f29e42748a7c805300dc13980bb000200a4a078fe5009e58248b4805d210e3b940d68296809f000401b940f1fca394c3ae80290176000434590a50426013a014c037000200a4afe8fe5015e02ec0dd8f7b038e4204145818f00a2421c1938e1704162a5c54a870d0dc2099c54e907113b20f4c52c4051805202ec01b81c320b6071c840828b1b3200043459243283e095483d931308a6196436987bd20b2187c23d8adc8053394c05d8037000200a42e990868053394c01b80bb038e42040dd8f7b0c0e0a2c0c78d9900021a2c31d82550dfa22ec7f28029064a12141329861031900a60148001046e385c10595f710ca20dc417806a806f36640009017006e01440da81b121021c8c843825b07d501460a680bb00a2394c1499609210e405c03782dd0ea901be301901680a3053401b90171b321d7c0288705000a0004392872320f64204229806f105e21cc144824f040656d47f2414d8322421c168814c832305340c780370e0a405c05d8d99000a00043928723283e41ec840836f28de114c82d81ed0822095c1708e171b860a2443888f5221e196cbf8905920e603e4156414d806e405c6cc8e530ebe394c80b814d2102063c382800500021c9483d845303223f948b98e172fa220bc43990bd05110646729824f202d05360008723039500de80b80bb1b3200dc84081b503220534b0490870e1e2a020c8c0bb029a366401b9081202e000411e90870e1e06d400282511fca456c12b820303223dea11ed41f06de0974204414da02e394c3af90171ca602ec000868b0c76096412786fb047a41c201bc0bb029a421c01b82d1a02e000487d8602806f421c01b8e52839700dc843414da02e349c000814d039610246aa83d10d3216047f2423d9fca0f4434c414d8c2a0b440a64237896e08da037c0012f9e01bc70b8029047a3dea193c0010447195c05440bb81760c9c00095fd04463f92193c0bb1f5e405c000824b21f63f92192d07b1b32000425c80a90c3e385c839847b1d4102ee7d791771ca60004a07930480bb06ec893863f0bd6188411881730012582402e83250da61b64399938d01750c960dd82312b4e23ec1b4862102e6011c14b86c327010a4e208909b081909c63ce971484bb1a2c31d86fb07a2507a12bc22522b50956345917080b3320431e80590b0e2d6c1b88916845f2c1c55f8a6b0f96354a10ec3d31aaa0ba2071d1f701c508662358af8829b2f4c00b863722f6185433e8577029a1a2cb0b9251227d068633e85770341084e31d9139193507660158a3a839b01148c041c5800a310a083d02f020d06aeb0d92148353) (ReplayFast.packedGroup 6 0x37c2d2804d121e5abc0be8c4f032361b446e417d95b2193413c902082bf057c0268139080610040be809729162be20bec04f157a2c041a88e11201e0854834415f8d4a100cb8640df95f602febc68840816b1a941fb8403072a409c713820706ce3fd202ec39515d6017457586d715223d7c573405d95ce0e5402e8a9081630d4482b934080bb013409c840308020e5436b80a9009e1a94574965d156d013e1ca946923f64fba026c04d00ba013c05889b307ee47a2058c293009902561bb83d1312a5182026c04f00ba02d42dd804d0b561f4c1cc817f1b0a0edc4b195b931ed0136027805d25de027405a85bb269a47a42b685a707ee013406e8817103215643cb92b11aa2025426b97e10b2d02566a8851d3132165c06392991eca14ac23e877c809b01748f483f7080610042d3856d269a013c977809d016a16ec1ca84d905b21b5c05480bf009a142c12c814d07160254027805d23d210041fb82d9009a4d34201850b013a169c05a84d90b7615b412c814d071602fc1ca80a925de057c55e817d013a4d3402e91e9080610042d380b509b205341ca86d705b20fdc70480b105c20a52058c6811a5e0c147068e0f1baa53dc5cb409594d62a6455f83bd013e34ba026c04f013a01748f4840107ee0e5416c80b50152169c9a6851d009a025405f86d709b2100c977815f157a29a454b80df0161057e05f805d072a013c977815f02fb027c06f8a5882bf01741ca80bf2d8202d4054809d0dae389a06fc09f1516084c14a40bf816a01741ca80a9013a1b5c2d384d923d2100c200856d269a16ec05f850b04b2053434080df18be2f3c6288b9d31f61a9c3288e2281bf02d402e83950152027436b85a709b247a4201840115ce2bac5488a7b06ca094205fc0b515d2013c04e805d23d210041fb839505b202d405485a7269a147402680950dae13642018ae715d62a4455b835104a102c61de8d2e812b03d4a3496530f3a625419a83310b2616548ac95b51db2025202ec05d01be013c05891c701ba04dc8ae834880bb62fc058839d01be16ac02780dd013a001405a915d046e0e042b680bf02be5cc45a297d307c605f41888acf00ba2b120afc5ab01ba457400282372d8e0b743a883e302be05f456785a301ae49c40c1d2251da505f60028ab282bf00146198c150ad6035ca3f829f0321037e1cf80b18162013c0d68256816362fc8f4809d009e02d4058839b062502c602782d90ee24fbc2d3856d013a05f40c18311000a0994559409d83ca013c04e80dd0162594c06f83b7162603d405a85bb02bd0796058809d009e15d43c889b308823ee20afd1e90ada169c8e7891916ba17ec200840307ee19042f085e518724ac461081ed1aa2061cb5181e4816302c40028acf000a037c546804f013a037405a83f1073d02c60be800501be2a34027809d01ba2c4c05a87a3239e62fc8ae839f04b60e0411b82dd2fa6159c2d1800515422acc9388785053e03944228d0f253a2b2204ed1cf01be02741ca8295009e2c4c07a80b523d215b42d3840307ee5f0c45f8a91151e2a4c4a693e70c821b74634409d809e06b40028acf02fa62fc027800516262b2400280df151a0e6c0c1934d09da02d4267809d09420bcc674842121c222f442794c6813b120c2da804f000a037c546839b239e1dc416c93ef030615ac9a684ed0b4e02d426c91e9099e0acc04d809d12ba25645598ac50f961e141a880e5087216141dd852719b2345483a8caf0162207c42e815f2dca108c35488b082fb02d413640df82fa0b4416580de82fb05f4165c2cb072e0d7c02742cb8406013c05a82cb07410d7e10180b5269a47a42b685a709b202a420183f706bd112e10183a085971f4c91a82ca88830fdc1f993890e521f0a1f8c5ab0d8a1fdca0a917d09ce1cb400d800d0296053c0528242876f1f7c1cc82948717185ca344367ab6a23921afc35f1032239463487db0db22fea1afc7252b6a2fea193cedb04963be2189c7d30b5616ec2b69443017e502c36a937f023a4482165c56d0ef20b2a149c77505260c4a027c5c3009e030a189c775064d013e027877506260c9e2ba80b50b4e1dc49448c390f790c4e0278293a69a1dc46a284670f7901b61a6806d125651dc07f404f8626170c149804f160e013c58487c9016a2ba418985c3002a0e549628a988627013c12bc005159d013e00285c3002a013c1cb8ad30b860054027839b0fbe28b414a414dacca0532027c5c3002a02d4027839504ae2c2c54e986b15d9095e05a85c3002a013c1ca80a9062647a43b8813504ae0b8404f80fb14b10c4e57591e9026a03ec531404f8b86005400280b50b762b4c5638ad10f024d342b685a709b21dc4276832706220c4c03786a3159224b4497850b11ae4c0c12d85670c9a1ea4390875104e63514027825901750c9e9a684ed0f921e0405a8ac70a1e145c564982f04b50c963f8902685c302d470889e9269a1d443d38d4522c2644471242dd8b5616ec3f491610fee002c35c8b88859702fc5a2425d800a3112089c00516a102d62d480b50aea175408983f72ae6269c86c94b301ea100c822817f0b860c2c86c89a70b5215d42ea813502fe09742b495730ba213b4a59839505960b74c8c9657243221543ba836107521ef46a28d750c8610842d2845508722bd216eca6f14ca29b452c86df0f92))) (q (ReplayFast.packedGroup 6 0x16fc0118a1514262e4c98c98bb0a6214cc38c858b0c323a5c8e188170cfa5c8c09090f080470b3c8e980cf05ce1ee401186670ce262ec299841b086e003498c4023a3a61ee43c885bf0a6214cc2c4858b083618648e19415102e19f4878846700fa056c230812909ca43bc37e85f70046439c04b948a80cf04bc1178b9118921f2c0268c3d0446306407285650b3a283c50691ed1082035406988db11ba237c440888d2362475492983bb02f60c341c7845f298e44cc3f380ff062a0a8c041860900ce1e349be412f825e057cc8c804e82bf04bc0af81c70eea15c498e41c7845e013461e812f30aa0b2a0afc15f038e01345a58c3f025e0dac1d081610782458c90841c7809a057c1178c3d140e19bc3328a0b24824574097415f82be04bc1d0856502c20dac12c882b0f960a4c46e81c70d9a0e94198829d10b2297a165c22f189253245a7415f825e0dac10d91c903826464117815f18920a4c54642a187ee0fd45c0412f854204bc13242ad897e13fa097c12f0543013c1ba9194825f04bc1d042938f96167c42088db11ba22348d891d511c6531c89987e701a2025c3a882fc825f0e541178ad1072a2b3c3c883790eea457c2b890c1072a5d6402681410f82167c0b08841052623740ef91b10d9a24d44718c05074a2cfc068881d025e5dbc8098d9f01f23c22149c7cb0b3e210446d88dd111a46c48ea94c711c645b43f3422f800a1e8c027822f04cb013456541f38776236c46f8881111a235c929845f071e07cc11e422f800a08ba12cd48f022509469138ed2845f08bc3d1804f15a108be62788e7252a4abc11787a3009e313c46d9101242202da117c22f0f46013c128804d30a9095eb048fa884a31e8c0278ab2845f16cc2ce8c4f11b608dc46e91b111c6043c01688df24a6235c4468881123e1d5c3a987cb016a08bc1d2968730ba0e3c1508687010608f69a093af06a2276c057423788321494467422f8f46247c3a8804f009a050462788dd2362167411b822f025908de8d98c0483cb16740f28133045f15442ad93c1102d07962ca869a8307060c47141ada8fa44ca0bed5b50256156c477415f8406013c1d0415b8ade10c206fd6e7072102d6baa8c4e81630bc417782d71939017604b83950d3a085410b95c705e228cc80797d501f232ac6c7404f872a01740278a9b0b4602c405a85b31082236c46e91b123aa253c4a68a99123e1f2ca6387e7093a12544688ccd1a8210041fb8d1d0c821e9c30c8d4a816b013454a40b1809a2a5442088dd23aa546454b404f80ba013c0588b07009a2bec2b296f10f9633dc4228af3111a1bcca348fc1157d02c60278b07009e01740268b0113022bea027c05d0b4601342b5804f30d62bf44bb89752de233dc42491b115ea494c46e86f3264e51a427d8ac115be3b4c0ad848b01a20fd4ab2877b01bd013e026856b00ba013c57e8b0327e64394b78404f872a017424786d7013e02a402686ab1b9610042018139016a383c027823c80bb0e540588a9b0b4a01740268a951522253c4a68a991082247c3e588dd0ea246c48ea92370b5a531c47187e7151e025c068869d107e14d4ba78a71084210cc549837508ae190407c83f71e1d037e2b7842e816301741ca80df02be07940be8b0701620e941e883d3045d02c64b989710aca167c058864115e608dc0d68adc846f1afc2898f8b085a19a47c2417d921e05f41d283f307a20f4c9958f0f06a229720f2c15f009a2bf457d804d0f96259c4b581e507a646dc53341e58b5a0e542df86410d7e1dec219852d0a6a153c172849f10361ca4c7f415f87ee02c407a890f02be167c2b2817d160e25c45798add0c8206b627a85c711ba46c40d688e282fb15942cf80b101ea05f44ba8af515be190427a85c711ba46c408681ad81a206462d696ea82fb167c05880f5189e247c3e588dd0ea246c48ea85ad298e238c3f380d1042e083c29a8be7086619020afc3f7016203d41ca85bf009a259c32086bf0b5a1dec219852d0a6a153c177849f10361ca431440df809a316c5748aeb15ca313c3e588db11ba22348d891d5298e1f9c1078215071e0e941b385ff08063f12058c6f31f92410a02ec39500ba02c454d8a97072a013454a8a99121a247c46e88df23620d84929890f0b5a238c4a38a8e816302c402e80df009a0e545808b0315f224342b585a5123e1f2c46e88df236247541b0890f0b5a043c47187e715b6025c34e8003042a5d748848a330842131478784ed01f2117206fc0b100ba037c0268afd160e167c2b2884111ba237c8d8836124a6043448785ad15be1404326960f128e03e493b85c481bf169406f81911081037e35285a5009a2becba9892d125e243c46b930315b21934b618abb28d20f441b486dd0e36103a058c05d072a013420084030272037c54b890f072a2a6c0268a9515322a3c28083951082237c929836111ae23748d885650b5a243c48f8fe911c61d444a380b101a214d44e189c1177a10cc37b82ac81bf0fdc02e80df02fa057c34e804d15fa2c1c4bb89751082167c46e88e123624c0c08680d1121e16b4b228adf2ad61404baf417d81be2c0a0afc04d0272100c2008afd160e21042cf88dd11be46c4087810d012e0344027890f0b5a2b0456f83511b0d037e02e815f01be1a742d2804d15f221043e5975481bf100c1ca9501009a) (q (ReplayFast.packedGroup 6 0x210446e91d50aca1724a8c80de82fb008c4f1406f80de02fc0e5406f9606210446d888d0f96634c5824023809a01bc011839704ed01be0028023072e01bca4780b680df01bc2cf8023072e0e6c546825d108223748d8810f0ef20b349808ad280df01bc011839707362a34026814105320c4456981f104f205f476e406f84ca008c1cb839b00de2a32132d30b00450976011839707362a34089c7cd022501bec52900d0f02310a02ec77527e1008e02e804d15fa01bc02e8023161501be002806e84b35614560406f80ba01bc12c95851835096602e839515360964ac28a2d1851096602e839515360ddc8c9877f314901bec8c92d3160e017602e804d00462bfc037800500ba0992037c06f00ba0e540268a95009a28b457d41b1800a282a095c005182d01be002805d00de013409581b104ba0014546804d2396096449d828d24b20d2a12ed919182d09660028a8d0b4a01341df91cb127224ec8d892a123aa4964a6382892eea025c0f7869d048605841a54257b2322f02095c7c900ba013409580fd32322aea0d8c04d072a2a52095c05d00de013410183a114ce64641bb87c9009a4b143ba93f10f7a04ac338840307ee01ec55d83bf07b6417c80f8d9d05de06c4bb78a7a82570ddc10191ad025508f644691f302b50796bba860902b5017600281b30046017456941b38aca5e1c2ce882b11ba4754bba860911b647cc44687cb0b660acc11b815b87864b4422f93b92d0e1e1c3c4985680bb01741ca8023153a22840ad840100de0174201823d072a64640d9415b80ba0e54011815b03ca2ca4663932a83cb16749ab958510822c8446d91f33232514c0f2415b80ba0e540118a9d00ba01bc0ad88a1047b0e5454c4193ab0a2f0a0adc5c1072a0ddc0ad87750ae24fc43de89dd2cea29c4338911b00f636046bc81931b2506ce3ba857127e21ef44ee8eae830f061c0d941c583f22482095c12b2b7d065eae38b9519622df208bc203016223e45ca8cdf2b8d02c66ac8d0d20910176225859d0f96065c011805d0aca20ac46e91d50fce236c446948b041e08541c783a5146602c4b2b8a6e81bf0ea457640b18b3a1f2c2b2882b11ba47543f3950711b62234094875115da522c2e4820f01a202c406f405d889607140cb87cb0b3a01bc0118565105604a446e875123aa1f9c08b823d0806017211ec59d0f96159441588dd23aa1f9c11e83f500b9045e101837727e21ef48d6811708060fdc73d8105a88204140fc41c58896065c2b283cf01de1f2c2ce806f004620ac09488dd0ea247543f381170806071402ec59d0f96159441588dd23aa1f9c02e8b08847b080c7ea422f9be6085c7a541178406045a0e2c369040661d49f887bd13620b5c2c3801100a607e452083a6832f1f2c089c84120ba236a037c06f009a044c0118197187e48ec6374197809a044c0378395153631bc011900d18e901be0378023009a044c57f40d5800a2d2a037c04d0226071400281970742080c1178c3d000a01345028a090f920acc9ae83c3127224ec02f91b12542475446b925324b21d4c3ab88e3298e0e34144845f00de03540698083047a3f6cc03422f845e24e49ae422f800a01348d891d511c601bc06898bb18610716089804d038a2be20adc37701de0f3c0ad41c5872a044c026900d1529056e3ca833930ea0b6c0ad411380460714089822f000a3132117c1c502264d8c12e41c5822607140118c7b072a2a6c1178a2d18ed08be0118113038a31ec1bb9585322e2af20e2c02302260714585421bade204341d48c66838b0e548068a9a82b704c4c6e840e822f04ac001411382b6086c08b85651056236c8f981133232514c0e2421b82b6045c2ce935714d2044c08b815b072a646410d88a117b9086e08983cf01de045c0ad8395323216742b2882b11ba4754bba821b08062c0402ec565291601742e4421b82625104001415b822e15949b0882a822f008c5828005022e646408941178046045c1ca856517da5e1c41588dd11be47541b092532cde2f845e885c9121e16b44a38bca822f312c2b18841123e2fb42e488df186e0d84929890f0b5a251c6174113800a044c0ad81170435088eac28abc822f088c08b8abc8447045c80683950aca1dd42e48bed07522efa10dc3950046086c5ef87cb0aca4b14bc385c925aa318210dc395004616742b280bf10822fb4bc388dd17a21d448d883a9021907ce9ac8b4c82b7008c08981f302b62af20f9c21b2b0a16742b2884117da23740f98c148437311c2ce856510822fb446e8c3703e746c426f41e5a6b22c9a0e3c13b1e3d057e1b292f882b75614623412f8c9e334a089c113025e02fc55e412f8aca20ac3e5902d11b5044e0118113025e0e545e288a1178504be60e88a11831044e01181130aca20ac46d91f323962a72089c04d072a0f640a09282809f1d4c0f94023800a008cc65804e804708bc02680230226646461e41298b3a460a089c023045e044cc8c8c488227008cc8c822f0226523c5a741138b3a008c09783d50436210446e91b123aa48343a8825703c9019e2b8918680470134565802300ce306ca43811280cf008c0338565105623748ea91b10b3a1e44471920d2d9e03443a8858b232d008e01180670f221dd4067c5710f75008e011919500cd01f61a695b08047019c17382cf025e474c17187b90f22) (ReplayFast.packedGroup 6 0x1e2c1a6888724b201b48bf893b15be03fc7d385770ce2019423f8af48253009c02e804508ee4b4c583405d808a051402e836906ee04a4969819282a72a144958ac080bb011402e92d3028b04a454d97fb153904a601185c3025104ce82c905a825307c40008fe5301a07e2085c3d308110176022802700ba0f3c1e9810b07fa04a47878133060230ac1a68bb0826730b41a68bb28253017408583fd079e0114013800502262a6c167830128d63c3a085c05d07a601140138023021604a454d89cf1dd22f82094c05d02160f4c5848023008a0f3c1e98129185a2ecc1a682752009042e02e83cf008a09640858129804610440918df1297223e410e405d808a009c02e812902662a6c08d948317c104ce2cf884111ba46c40998b0702362c22099c301232a1dd410d4129804e011402e81290226064c1808a9a825301140898a9b1b8a2a6202ec02308110116011805d07a601141b482b324ea170c086c00116b63ebc8388253009d0176022884111be494c46b88dd23aa236c2b28369056649d41bb833d0046167c2d987cb046e44cc3f3804f07d618244da805d03662b0c86a93ae80bb01741dd8c2a80bb210411e88da808b009c011810d008a0f4ca364045804e043402e8044821b009c01185c3021a0f4c7dd813306ce00048388fe516b6263a086c027008a009c01185c30eea1ef4338833a808b210446e91d52362236c8f9888d0aca0acc2cf85b30f961724a45823722661f9c06887510c120b9c14e8391041e056c5848045153902fe47e83aa80df1f2c12e93b6808b0a3c2b180230b3e247c2e480bf0ea2034414e82e6804f01bc02283d30236009c581406f804e01bc1b48045157a0f4c011959280df009c2cf806f0f9615940948841291617243a888db11ba034444691b123aa0b9c08687e7053a3f6454b406f808a009c1e9802300de2af454083bb20a101be022806f19e104ce1e98cf1238228d2086d4c70f961f9c04b8ffa817f531c3e587e707660e42027c385202d009e05f8045004e0f4ca7f4027808a043442088df24a6235c46d888107a6046c011859f0266054c0bc80e5275e1e141a895251da6555c9a08027028a2a144a480d30c961f2c02741799082237c2b28a7515823bec5f68ab50df22ada0a9d593157d04ce42088df10da235c1e9811b06d233c40bc806f150a054c583406f8aca008c2e1806f0faa0002086c84111c24c0c1e980230f2260941bb87750f7e205c20486dd0d2611348d685770b16164c2ca82730c864504318891302661c7c37e861909ba0ab207cc8410aca1e14aab8751059902fe02283d302360cfc0dc83751082237c1a580f9017e0eec14c40f986962104470930311ba46c446d888d0b3e1e740778cf1066a0a7407c8a9b03e209e4b788391021a2bac3e380d12ace5e9cb948ade81f3210446d888d0aca008c3e585c900de61741c881bf0376093407c8d8883730cfc02283d3023606e442088dd23aa167c1a580bf2a4a0d4a05fca8b017e2b020dcc33f008a0f4c08d836919e205e442088dd23aa0d2c0dc8353950a40fc53841b99082237c43688d702a71e943278365289e03443a882e502a609f40dc434b953202fc583433fb196011219dc07b000103e607c9004859b237c46b83512682190c16641b78b4a233a05ac59d0169041e1d681b6810f021c083433180861dca197d01b16210a1610a8284862b008caf242b180460ac2057c351015d0c4e2d388cc861b008c20b40c38046030a182c87f22310c06011948085fb163c4a842fb80465fd217cc0232ed10bde3c788c885e7008c51b42f1809a3522177c023251d0b9e01182fa85cb008c18042e380460be2170c02305ed0b7601183a285b7008c1ce42d980460e7a16bc02330f50b4602697b2859f29c41488a8c859b008ca2442cb9f4207aa151c2031e210a660118e648527008c6d94289809a0cfa04ec09d2549068e0d18e82850b3d1c52042778b4e4ac2085d585157d01be01185c92f0e0344836404580de0114085426580461b3cb1891f88217042c111cabd2b0a2c12085c5c11b8a0da41e780ef312a042ca7f8223175a099463c410b960a371442088db23e622340854265949e167c41f826518b1088e42088db23e6514c5804191a18a0a142f1832e82171f341e198d327722f72022c06f1082237c46b9253008a4d8c0858191079e53fc1118a86821701149b1810b04ed01169b18b0900460ddca5c804512fe25ec4c142779082237c46b925303232b0cb6181911da509963b4833a8447167c3d2883f0323034443b8ae082170da41e7989501de210446e91b10046042c034859f004625fc54e96f1021a2bb4068877903220d4c3ff410b852e49ec543406f821609cc037826518f605f4111426580de042c139817d157a1594a318b0484bb24e48d892a123aa037e3e4802301be6172085c06f02162c0a0e5c377004603443ba8300821701bc58285650216008c95f83c32079042ea318abc81bf4684bba838f053a1d4434e81ef021501be037884111b647cc9ae8b0a80df01bc42088db11ba237c8f980df039609741328375004609dc1d282891cca438c5f04289a1c62f1213bc02329fe564c5e242658b3e2b0c5849525150d09762b286e128c64f1c55f41cb86d20f3c03780df1082236c8f9935d00462a7458494ff1f962a1a06fc77526c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac004804d0ada169c21a80d285a72974535812f14d10a962e1801484bb0ab408685c304ba0da400a425d855a043412e8821009a103409a82a5157e2b0c4858a5c854b01341dd82a4855b401c12e82ad02190b3e00d800d0296053cb3580a50d8e0902156c04d23d20fec15291e907f60ab49778a38855b01341e082a5a02201342dd818f0ada4d3417696751f5a066c6ca8469108d0a4e587838282b72aa457c815b15f50436086809b06d209ee5878014821b026c08683f30046063c00a80dd2d565f6455d410dac6a063c086425d831e0e0a12cc3bb184908de5d88b1924ae2e1a10dc1b720ee2b020c9ca6f14ba29b40c98a6a83ff12c47be41b7957a2c0c0cc8b04836b1d2c169419992560f244449410832724ac1e4925912764e620bdcb5b190d034e3f08f5481833db469b40b5b10e4c32032c79500c902be3458244813702bc04d802d03fd02be0168027013602d45a380eb16de0eec1a888412a66236c46f80d111020a4c057837502f502d61b4802301d6009c016809b16de167c2e181392c4e034a04dc193288e2432016c2590f96523c06080270b3e16cc0c98563123e544405a8c4f0b921d5c3a98b310d3e236c46e91b1298e00b404d8495093606dc293853f0a8254444c5898703322c3493a81b516560d4468e41b5aa222c3c167419986ca42cc32494dc8327009ca478a6b01d70184c6580dd2ca603ac10d8061319609ea075c061018203ac3e598cb01ba505436e8791046e50940c980270b3e56ac4209551166635c446d4193804e220a075d8cb13660e942b880eb0ea24cb419e83f307d503ae89997870e7a249a030d48f00c2009c1848b7280c3030403080eb2cae4caa075d3590f9615c42cf85b301d652fc8da8751226627a4bc389310a6e158491888d318a6124499340eba6b203ac2b295ab181a2fb460040eb86e21dd42b288410b92236c068819280c303040da806101d6009c2cf85652b560ab2030c0270b86008c3ba837732324fc4000905b0f7a44c4030830f2c5a0a3c7d78199149906d60da8237ab56009c5988981166d06d63ba83773232009c2b288410b92236c068888d23e60b9c14e985d04ba0eec5a441579d820adc7614147804e56ac59c410fb23201fc2b88db50eea0ddc91b87bd05ee46b431a89ed0629030642088db22024844060802714d9034e4e38b728183210446d910124220c042b185c901a216b448f87510a6a10cc3e580b50d3a522c04b9777028e5d3c06987530eae16cc42088db0b3e08dc37c88df24a6235cad5848f004e170c087829d054a06d441f80c124ea0b9c0ab41b5965e2d0401182e7275e4d041ba804f036a44c2152c149053a0c0c152887b054e26245978b33285a13d459e86e51e710a9e1b482e6828f0c042b1832f004e29b418085630b5a009c534891f10821be42e488df06662982087c5630b92167c48688dd2362043c01688e1260616cc46d8237111a247c3a987570f9602d4013985d0722051c041820f0d0e028441a883904ce093447588290d5e47843228b5509f20a9a199c36124a6251a197d4472f350c061978301291e009c5354301b19626cc1d2932b31960c040ff432f865e009c199948f16e10cce197802726b229aa197c32f06022c2a197d359004e0c04184c1ff2b0a64645a340eb8ae246d43a880eb22650c062b285c925aa5e1a167c9c716790b365e1947917c10ab6595936516790a9e4df892882f705ec58d425d878655349a78abc84b3008c2e18027211508f61e8832e843b223c52e421b804e1f9459d41ff804e56ac59d41e586a254ca0dcc2c31cb5055e01381568367009c45c419385ce223414e8fe282f317bc2fa86fb09c505b60a8814b05c5056e32787590665054e519804e828b56f4781412984e60ffc0274113ac265d82038c79324a9009ead58071000a009c5504071ab56009c03883d313660374b2994d7153e1114556410b8a9e1e5c8b54071ab5601c42b280270b3e2ac49b28a9e80e356ac03840ffab3637f47e64071804e01c442088db23e65e0c5589453155903e6a00867305225874312817703fe001c0c68d2a80e301c401395ab155d01c6013807101c756ac5584071ab561f2442088dd23aa236c8f9888d0b3e254c0f2913280cf2ac49ae8aaa80cb019c19c40618eea0bdc3de8cab062901761848e6e808b1f4c17740278046009c2e198b6804f009c02e829106ea008c07c8161008a540ca77817d0112099480c404580ba03e4011802705220dd4085804500ca01c46168061022501c603280f9004e017402280ff00c305841488375004619cc7e88ced00e217ac3c9806101c600241008ea881ff210446d91f328a6561461440658046009c02e829106ea042c0228b0b004e01741e780ef01f2011442088db111a47cc1ba806508ee01a40b082910046514c3e6989514a20f0c96886b50efe09041c9833481f3008c013805d05220dd408580ff311e05f40948ac301f22c22094c02306ea0a4420483a5311e167cac291f5157d03fe011802700ba0a441ba810b008a03fc585411381f231f207fc04502262a6a032c2a721a10176013805d13ae0194013805d008a03fc1e98b0a81ff0a3c07f8b0b12ee25d432040ff8046178c0b6806d8d8254c2032c06500ba275c0134065808a009c2cf8129074a0f3c8fa8b07150a1594560815301ca) (ReplayFast.packedGroup 6 0x594c2c58063071651a42a8832b0ba24ae402690710e063eba0c3d1cf134e013416781870335067e0328a85017e06640328a75026a084c52b4199817e04e40328193804e29fa0c3c5750cbe104c17b86b482bb008c1fb89b280cb02fc032804d00460fdc04d80e31366037e57d8aa927222bf204ac575147a594c5879469012a164c48980f51eda436a03ec04f2c59019603e80bf00ca04d42e1804f030e037c1858fcb14d61dd4a5040df80ca170c0c3807d03ea038406f8b0b25be2c1a06fc0df051e05741e0819281bf169402782a508120e9490c885323624a848ea80df03272c241b283ea830f01f405f8065026a013c23c83d12ca62c3ca348063312a0e2c2c585510656174495c8187032652843f5875105be25dc0e584ee832752941b28a6a830f417c7d5826b1c9905763e4815a81db1dd48c987bd0f26605a03ec0bf00ca04d42dd804f030e0a3c03e80ed0aea064a076c07d026a057203ec18707fa3b84076818707fa04d403e819905a629720c3c135033e15d40c38409265a3cac1d2875100fa2b041408a5c833f066482d419384a20d34b3a95b0830f15d40c989a7239e197c1898186832709440db834d04fa403a0aec15d032506661b2834d157d064e5838b0b0ad6086a0aec2510326067c0ae4065809e0c0417e8199079e03bc2e0806483330bf4013830915fa009c0cc8afe86130bf418083d301d90c0617e8301060f009c57d419983322aea180c04f1f950bf609c80be80c7594c3ed859328d21e742df89c52c1231fc31d918700c61bf42e784e485a70f0482f40edb19626ca05fc04f017e03b40d682d280df01bc58c42ed87da4862164cafd14ce6194554415b81c20f344cc90cf0f022c0205fc09b0592013c05f83d105da11e411e809b15f62bf41b2815b00463c12176c04d081509465608ac30f922af44cc8a5c817f47a402782ed01da094404d8b85174a2e9c4478a1b004602fc7828ed5060e0fa2128c2ed01da013c12883d3081d0b9e8d891d522661d4495582e685db0bb404d8aba85db013c1a68f0e85a7026c53f42c981863c6a0adc15b06b62aa2037cb1b163a1694037830a84a3026c89b41ad809a10420cfc785069d060e76d97251c5d059635c90c524a25e220aec199161104be0978c7080db178c0b2806c825f544c61241139ba23c7a086cc25135e2d9a071c09b002901761dd83c11685013e02e85c3009e0dd441080e302360052071c05d021a013e02e804d009e0cf4071811306d226d41f5411380ba0a94071c04f01c6401c53a40e380ba013419e830301c60dec1ba9275051620842b68113023662c46f582ab053e40e41df83bd16e2039406b957904a220ec41e857b0b46223443e839116be0b240f786cf2c79044e02e80e3021b4d34410837506f6170c086801481c70174027833d022616ac0718377025e15b4b8d98b101a2060c1df819f02ba2c620cfd4ed0ad62a0a0c1cbb110a22c72097c0e3008a044a071c05d02260c0c02680e2822701740278113054a0ddc2b685a7025e2ebc0ae8bb2825f013419e83cb06ee051c5d8411380ba013c977811306ee04bc58d8b19028f060c06891610ea206b2097c11306ee013c541805d077a47a42028113009e4a3442a925310a64a848d8804d1da603448b082eb1eae2a12089c05d0226406c1fd91ea82270c0c1c1410d8ada169cac587a1009a16ec97780dd102e20640858d512fc2165c32e82fd094a4a6c253816529a5017619e805d073204341ba92752b560054b1283ea821b01740278113021a0da453a410d821a4c4c00a80272b56285a089c04f14fe009ca438a56821b0e64071c07107050176027809b00ba0dd453f405d81360cf402e837b06de49d40718c252722308a071cafb0ad61e1457e85a52995017604d8b7b174a169449187cb108a213c446893325862e8c1b88dff170a0e3444783a520362e9a027c05d0732013c071812f033e017402780e3021a16ac1bb8369031e0cf41698b01157e0efc0a38a6b026a62c49c594cf08de211c01b81131b360fe413e8d8c828f1f3455f85ab09fa051c36f856915e65b1c56e42d380ba013c071819f067a0da41bb856b021a051cc8a82d2833f017402780e3021a0ddc1b4833d161215ac0a3991514dd051eb2b855f29d904be14786c505e233fc3eb82eb2a6104362d5837706d2063c08d8e5d1dbe0b441fc94cf05d65d22071c04f00ba275c027837706d2038c0868afb15f204bc55d410d804e4d6416940e380ba013c022837706d20cf457f819f1611013e02e8399009e01c62b885af0eda54bc9978deb0b321fec3fc92992e7a012486285910d9e50ec0628070809f038c139805d0732013a071c0e3021a2c2400a9359028d06ce91a86c50ada22cc0cdc3131235038e071810d0549038e0868293031e0e0c086805d07320cf409c80e30d8a3efc3fc831f0335038e07180150f02167c9a293670365038e07180148527009c00a419f960a5384ae8419b831e3be476d8db10336067c6b5410d80ba4c4c1a4818f05250176086805d04bb10148f4405d821a097402e85c3055b0ddc00a405d821a09742ba837106ee01340c792ef20361e4406e8f2b07f620549c492b900ba063c3808009295e603a12ec10d055a09741b482a484bb0974156810d16162b045838cd32932193c3298a6d16062b7c09a85d882d7)) (q (ReplayFast.packedGroup 6 0x59aa033c13500ba00c41cc804f00ce0f84204828b01da01c2033c76d05a100c6033805d006201a4032813526262c2453583cd01c2486442d89410f9a056c08c8809051e1b1457986dd30e5019e02e804f006201a403281352626019c147828b07fa16ac0cd856b06ca417c1e0809480cf01741cc804f006201a4204806f00ce16ec91a82cf013a01b40b181610ada3464b6588b3065a0a249c78b5d0cc20b2a033c56b00ca01a402e8031262604d40378399009e16ac033809506ba02d452d409594de29a437092d720d602542db40678ad601a402e8031262601bc1cc804f08120e9490c885b128202bc1ae8067016b05843bc826505ca246c9a68d450d964a1c23480ba815f486442d89412e2e53b42af8066812b5b1c37f406f809e01741cc806500624c4c034813503360d9480781b300de09f4a4c8a6880df09f45824069812a01a40278031079e625402e986301de4c4c1cc802718e628fc63686e1002a0f0c3bc87f9212259f412a833880d300c404a80b500ba4c4c57f8781009e0f3cc318af912d6625407780150ed24d7449d88d700de29fc145806902c20642018c031015e0304032813514b903060578095017f009c55d40af80620194057813514d601741cc804f101d02be0328139015e0c1a05ac065004e04e2057c065027202bc027802715fe0f24a75856b24a60a64a3f8aa8815f00c402e83992ff6046c1d2857914d50236032805d2ff604e2018c08d02220174027803107c2618c55e80af157d00c6046806500ba0e643e9944b0b560bc43649633157a01743658fc70732255455b803109a62ae46f586f4815f2b0ca70937a811b044402e8399009e023405783e129e6618c204905f05160d345d48bb10dc208da057c05d0fa60bbc4d78aac811b0444027808d07c2111204ac13900c90236032805d022204e44de82d080ff0c542f685f9034101be2b5815e80cb35fc02e4063af163db48b3405d80ca01bcc8c806f00ca018c145804f00ba06b409a94ff31960f82037c06500fe018c145805d00de53fc046856d0b4e4d3406592970a1e46f4196906e811b018c037806500ba0a2c02780f080df0174031806500de4d3406580d9018d01be02e806300ca058403f828b0ada169c05a806f02d60454057405d80ba026c57e406580ba2abc032804f00c60a2c0d6813500ba29b402e8065009e018c14580d3035a04d404a9925009a2c3c06b80c10aea28f43ca8409074a33d42dd92191616214c2d382f723624a843e68d2d071e042414e81ef012e0604b3582450bfa1aec891868b011a0ba204ac065009e018c14580d3035a04d42ba804d00ba02fc04a912b168d025602e809481a7019402e80630516013c069810301c6303c59d8b0f2932304a071c04f00c60a2c03280d302060174536805d19fa2c1a069c06500ba018c145804f155e0254026840908220e9409a8b4716de035c0728f40812b26bc560406581c62c3c071805d00c60254032809b021a302204ac05d009e025406983d32ae2026c6128c7104b2132a069c09b025e2d9a04ac05d0136302202ec0630516013c02e804d012a15b42d380d302c24d3407888b30196246c3978f4c81e34d34c8c81610ada16ec0b5806f21b209fca04814d02165a6407893c282170b94ab39665281201d407896988207013409a83cf080d037e2a1820081a7025402e85c304f5025602e8063051602540b0934d018e0364065806f021e02d2065d34d0b4e15b40b0804d051622cc94b891b0e5e25a205ac0d9009e018c1458d43026a4d342b68161009a16ec03790d904fe07fc05a8d44818f169c2b68161009a0a2c02782b119d2045400581ff26e659cc67640b582c20a2c02789692d32516cb3240af82c2013c17082b12ace032cb4c8968812b017402680630516013c2088409026a02541f080630516013c02684110826169c67a8575026a16ec06e879128065054bbe8a310f8657bc0578ce92e7a0cda057d34d009a109c05780b4817f0aacbe9874b0f7d025602e80630516013c0268411026a10241f0805d00c60a2c02780dd0ada169c9a68095021609dc67488150bca17b42f980b5239e22cc39485dc816b4d342b686fd2966142c88c806e812b169c2b680dd009a018c145804f082204d42dd8d51180653e4bf08597012a01b458991cf11662d14b2c848c812b4d342dd8095287259640c68b8b03c63c640f5843b08c502562d3856d009a16ec8b08d452aea031c2cb91490952128c48c824480df169c2b6804d00de0024069406f8b4e01342dd891b016a3d5202ec06f00ba018c145809500ca05f40714095813601bc02e8063009e04e411e8dd101c6058405f405d80c601bc04d805d012a01940b0804f1ace02fe0e580de812b018c02e828b009e02fa032c3d300c9017602e809b00de018c04a80650615025604d83d30615017604d805d059101be037806302c2013ca7f83a501be034404a40dfa5da13bc14e875105c502fe09c8d42812b0b841728751053a040a03ec29910a901be04d80de80cb53fc4d9406380ca2a14031828f009e06640c380bf033204d40cf806308f20194147804d00fa0e942e1804f05da01ba031c04f033e018c3ca81990aea1f0c05f85c3026a0254076830a83372a1c541949914ad018e03280bf033e06640318135150e2a0c54094ad14ad018e09a804f07a2) (q (ReplayFast.packedGroup 6 0x1b4429180f1052e19dca068d330062003c00e80a300a2041407840f987fe340a03ac031001e007405180f5083e17d420e81fd00ea353c7b6810309d501d62fa8031003a07f400780a300a2179c03a80f901e20a440b9810581ce03fe201892081f303e4399872709c503e6018896f001e17bc2f382f902ee03fc1bd867301f250f4a0440ff801e17bc00b80730312041439780fe820b005c2f78189001e01cc2718d5501ff228c4a540758bea00c400e81fd001e028c02885ef0bce005c1e7818d01fe040c0ac8cfb024601d46958173020a1c9c7a84105806203c41fa80e682071c9439680f081ff00c4007801d0146014407a85bd083e179c00b84e30d423af4284812700ea34ac0b980ff02060fd49d38bfa82070074a85873301cd03fe2fa85e705ba03f636c80e681e300c4028800f0bce038c5fd802302ed03b601882dc81d75ddc26085090da5039e2fa801d03fa0232071cdbb048a0142069c0f50836107cc5940c7800a257a05cc4b7233102361238e3b00a101863e9992e80bb5fa47664051800a2a3402e8051011a01844e580b901862f6c063801501a62a6c3e480e316461dd407e8bc1220a34b4068829d054d038e2d2806100a202e400a80c717b6038c5e091cb07d224e414e82e681c7018405c8015018e023402e8005151a1e541e780ef06721dd407181cb0ae244340e0931c81c7001454683cf018e01743ca80ef066a0a74030805101720ebc5ed40d3883635bc4c140c780c202e402e8005055a2a32030c005151a01740698571011a106c030876d0b5e031c011837703ee52e46b7925b02da15548909250818f0014546805d01a6009c02880c681a701a4c65834901d5023602e8005151a023405c952f01d502e605c8005151a632c02e40b980a201740028a8d0f2203745db8b0f2a462f044d78b22811b014402e85712a5e023405c8bdb06161dd4299852d01a22a6c02880d3220a2c8a069c58d00a22a6c0028a8d2406039c5e040b980ba54bc076408d80ba01440468139004e2f6c12b805d0eea15c429980d12a5e039c54d408d80ba54bc1858027153a296402e952f15360c2c0028a8d00d247bc545405d80ba023405c830b00a2023406980b900ba001454680e3176e2f64a938a9a8173034c046805d000a2a343ef829517b22edc078811b26260e945e08345053e551c7ae824f30b602e2078c08d00ba0052071cb0f1781034e046805101c5023602e8005151a009c034808d01a62c8458f834501e203fc4478b2881ff2c7c5908005151a046c1d2829f01720fccc2d90371c5a092c76b8fdc81e300145468069004e2c8471b8a9a81a702340028a8d00d2017406995371769034e7cd808d800a2a34034802700ba2f0c5dc8b270686550a02ec08d00a201745ec80270b3e2c9c07680450aca0b3202ec05101a6023402880f1178200145468b2306a21e14159805d110a6422078c005151a03c404d8027008a3e6cac28b2881e3009c48688db23e6023459080ed008a22745e240ed800a026c546408d80a20232072c0ef01c902360028a8d00d20234071c0d3164502360028a8d00d202345ec802329322f6c1e880e307820f9c1278fde81cb0f3c09840e38782001454693a9123a214c5ed91b1254247541e8811b1536238cc2e913301a20a743a882a6811b0014546808d079e03bc082408d800a2a340348b2303de2f640028a8d2b6a038c5ed83d10119038e1e281c327710386bfd801481a7009c54a405181a62964028829481a764540028a8c818300144ea40b5861a0304069800317023b2478e82910169034e0608031197629541ff82911a51030601883f5193e0a8205dc03119c101c60dc8e6280d301a4038836906de0dc405d80c102a600c413a8a9a817701c41b480310b864c4c05d8027018f56ac5dd40bb80e20da41b781290b5e00c46e080ff2b560c32038c09b018e009c03885c3027203840188023061a3c3c06983a5081e02ecabd8ecd1aa20b0c0fc8f310fe22fa2069c031300a034c6ad809d1f1a3bba069c0312af6034c6a881f8818f009c018809b2626331c063932b1651031e013809b2f06167c0189313198e47d40634071804e01c4070c5c32115032e13983fd300901c60188023013616bc6e0978302fe4c4c03880cb074a0fd408b8cbb01a73b34c0282051ddd01c62cf85c300e1032e01880230b5e37040bf830d1e3e3b3405ac15507bd01c65dd8a7100e2210405a8ec311ba0b1c95440c7964e4d645f040b594e215cc05a40c1804e2dfc58d9537175d02ee14181bb099102d60138dd9164d02be1618f30814f09d47a98f3d04be3cca04ec0a7015101be52a806f170102561078fc4811b5ec4bd3407fa21a0bd203ed371196901c61ac8365177101be04493cc80db3b3479682171b9901a63ef809a80cf30446068bfd23561712032c59f23fd01761e3807d251901663c99046809f16ac9c594cf0a3900c602e80312f060194033805d006201941cc804f00d21e54036828b07fa04e4077833900b20002036c06900ba01941cc804f106204e2034c05d0062013c034828f051601bc3b794b91be205b436586b9046201fa034c05d073200c4034943300e101a6032808d00ba00c41cc804f08120f840918d3700da01a403794b90d96260a037c05d073201c4018406d80ba00c41cc892500e101a600d800d014a) (ReplayFast.packedGroup 6 0x27fc154400f801e05920d0c00f0399067e00781aa8337003cab54199801e46020cbc00f0761064600786ba8317003c9284187801e3d120c0c00f241505f6007987082f3003c964416d801e5e420b5c00f25b9058e0078ce482c3003c673415f801e35b20adc00f0de90566007924082af003c3a44155801e1ada0a8c00f0bf90536268975b041a08ba036c7f100d904e62f496fe821f00c408741318062376c028412f81b60124c9e41299c0648b475c41278566005208fc00f0aba230408f90e680e301c409382c11b6d049e78682c71d85048e0918a0302ad048e7308e63056a396a038c0711cd1046e07682d88233036c1ac803b03da045e5bb8af11721045609e8f0f027a0512089cf5b201e0b0c81540af9e1e02bc7664111880600c407b8050821f3d44028410d801e540436985f70d16460200ec3f50062007402840fd8b423dea042cf7b010a421207cc0311ab5000e07c80310046356c084803100a2000c07e410b8216043415b82851cf904366c58de682173404104820f056e37d2082cd0b02160adc08241038206043481982bf20cd043608182c5056e412a085cfff1c0e081c7e740fd821203f4796410982fe03b2082cd011d09040e75a8e9b05723a8a07cc0f901ff00c4028889105b903e607f80f901fa008c01882dd1b720abc883874c81ff03f403640f981fa00c402880f9020603fc5fd410381fa03e40118031020648fc6814103806201441ff8401170103e601680f907fe041207cc1090062442408580f9021e043408181f901220b743f98596821b155c2aa83350219043e11397ee821b03f40188051198a154a07cc03122120134a2095b52c3e42ec07c8f828217040c01880fd00a20fcc1fa82dd0fe61fb4086810f022232ec01880511ba6042c73c4111806201441f983f52212089c64a8f58821f00c48848cd71eb104360868227021e044410b83b51bed04467ff82b52015043e1088ce2821b34146fd410b856e1c22084c0312f61041607e803100a2100452a4103806203f416e85af2f621fda07ec03111f200c402886d711221fc4a8b802301fa569c0818b0f0236361415583f30209040e08183ff0062008c07e95a70dae05fc02887f10fea36bc7a841038212040c01886d702fe013408980fd0062014436b87f10046569c448951707ea0414b3f8eb881fb042408180310dae1fc43fa8023009a014408583ff07e60dbc08d80fd1b5e37e450c410b80621b5c02888910fe2545c011810b055e59fc00596411d71042e01886d700a222443f881f11b060f947014109820600c408486d6820b00c4028893f247e0412084d7fb018504165f88d12820700c436b80512b56224207ec3e52e7503e610c8aef01f213e457240f995de2b8a06bc04d243d03065f4805081471b14028401f814600144ea80c10b86052c00f800d02a2159406d80d7004e167c4ca813b1cc2396c15a880681ef3bbc766820b1b9903d67db8263214d039e7668f03057a3cc2060c0e7014603040a58151001a007c06d804d2fd903c6052808c81d7292c51740e78146062a069c2411e860142051c0a301ce0fcc1ff80d300620144448814f0296423c07580f11eb63f1415e820d064a40aa078c14f02960e24adb40eb829e052c0a88f671fa6081480140e78146034c01880511122053c0a581511c061fc4073827307ea087c0758f671fa6083482640eb829e052c1a040e781a6028c01880511122052c0a88e030fe2053c15195cf1d3a0ad46838be681a703b405140c78d4a40ea051c031225a014204dd00f1fba08248344075ab4e05bc02180e280cf00c447c402d806232ea010c00517dd00761fe8032802f00c402883bf23960a7c49c81f12b41003e00b8027018e01a404d802d08360084068884d0ea2003caab8992801f007404d841b0042034442687790ea2146400b859f004e031c03485af0d92003c0168075135254dc033402181361464063801700d200b42b185af0d92003c010979b003a237c5278a231402235cb614021802e009c0638069005a07944c9401d818e005c034802d0ac6568c4ab4017805a026c2d780c70d923464524878100626294028400f8136344407a96cb0b5e16f4007801d014a005c01180d30fda028c01080e70062040a073c09b0046034c20f80f50b7a1fb47b080cd001e179c028817701620b6c07c830c8043005c011800f0042036a069c09b0836003c010951a802f005c051c5f5003a080200bc00f003a026c68880a50042005c05186c5011a038c14685212dd9028e007801d0136344405280510146041473f40a380a2003c00e809b1a22029405180f52d9600b42f3808d01c605cc0e7814112be0d8c68f40a38136344400785e70062014473f8105052205cc046409b818e028c04d803100a217d42f386d92bc6034c5218a270d56027c71340d38836013469d80e6814700c4007801d014603d420d841f0bea179c2d680ea80db00c402880f1080601b2016c07501ee294408480d3005a28fa069c109006203dc20d800f0bea00742f3804d1a76028c06980fc81ef01d407b85af00ea042403480270b3e1b244fe89a514a65dec92b84ed0dba138a082c5e709720412084c075000a2842082c73309c5040e0d880271d9d03c6018819700a101d6063841b001e17d400e85e70062028c4b7807503fa05e420983472a5e)))) (q (q (ReplayFast.packedGroup 6 0x72e57980b314d5045e071823301a5042e8588232820b63d404240fb822e3afa004c0fb021607b419e82270012008c11a802103de1fc40e597bd0209042e126869d03da008c11a802103de18940e5810a851b009c61e424d844e00246f681ed004608d40f78021051a0854126428d867a07d4010424d9c120adc6de41f39be6082471341ed83da1fc407d41ed81ca089c004981f004608d4685840119f106e60ea823e836f01141a441b386ae0d140138c168327009c565411785660d6408b418b809a050206ac0050042008c0268031031603543b68c3f30ca0e944d980c2831756ac0104189aa3e00820a2c1451e1d048e2df865d2829036e01182928147036c05181f282330f0c56940db81b604640db803105b200843f880ea81b7046406d803102460c5c17d932f05b1048e018812f0232064c0db81b30042048c146824d025b3d2c74482c71ff1033616a8747019a1bbc096412f8fe20b62091cf5b1d2a0b1c81541198232036c0c981b3004600c409192090525048e026813b1dde3be409d824b049a3b6c18f81c68233036c011801f00620e041be857103e61fc406b8123037254bc0c5804927ca1eea06dc0db0235044e0ac859681b7064c0db81b30042008c01887f11d72380cb3f922d0bda1e648c880210fe2380c75c80c90226008c0978c0301b615bc01d96af03da04640c48de4832316fc18b8321247a18d40c842958b7a5b7a147c4b5248d0a263a397c081d703ac7b38289209d0a368498f7f058e3ac2145ce911d990a261638e9e850b2b2c27c8ac885070174010421b9fa60af47fc40ff8d1e0086011804d043603fc010421ba91e086a140c04d0275086e01380ff0046001459640298052086c80b427f8c16453a111c18b0cd907ce01882d88347181422881a281c338246de82bf1c55030606080a700d2088a060c0050182038401381f28407080ca3d427d840644f2086c203021904e6101813880eb080c03a407f8406542a03ec20300fd0146101807c806300c402842778406407213ac203090109ae101836684cb080c2814259840635ea04ec2030139014e101805284af080c477425584063232043c203010d0946101922e8493080c198424784064f32122c203104d06460c880508487080c96542419dea014211fc2031dc508f61018e868477080c2a54239840649b211bc2031a7508d61018f6a8467080ca4d4231840640ba117c203197504061018100845b080c1794229840664da113c20331dd08961018f128443080ca05421f840650ba10dc2031a6108661019370842f080c7c842138406515a108c2032f61083e10194f4841b080cb2041ff84065a120fec20311f107e6101960283ef080c65e41f58406573a0f8c203288107be101922283cb080c91f41e3840644320e6c2032211072e1018902838b080c88f41c3840643aa0dcc6b900a106de11d805082ef080c0bb41b3846a01420d8c22d00a106b611c8050835708cc0284193845201420c2c22500a105f6110805082df080c0b7417384060a5a0b8c2030dad05961248050824f090c02841238d960142088c23f00a1043e10186d281f7080c16e40e584060b6a06bc6cf00a1003e9a685a70ada0134997876d2a5e37ac07280d70ff201243eb84b12876003c66a40e5809a35bc3bb8d4481c3029c18840c1800a311a053caf9024e029c555803100a22c0c4b68b0502fa28b458040bb80626242053caf9014e2c1407d8a68814f2be40538abd006201447f08b04814f04d40188051009a0394a20989c80e307541ba8203104e0002037c09f14f501b6016803100da01bc9118625194e2582037c03100de18840b9910d008e213201bc037150501be01687f880db00c45e6910d16ea2132016c02302fe01040368071008200b40bf80230062014405d806f197e3b040538a551fce3d42053c17f197e00c402888910152021c05382f31cb660643f887ed2cda2e0205dc03100a23b5c154902f1ea101be020817f0062014444880bb1de20af415d8ef71cbe1fc403740bb806201444488041005a05fc10897e902fe00c4028806f0fde1fd40538f511926432a053c17f00de1fbc01880510152021c8b98cb9095901be018806f00a101c60118b0f00d2030a036c03100a2569c4e9817119f1010603881ab00820ffc0188051112201b47014071814e1d1c2f981ab00820ffc0bf803100a2224401180711aa207f408840a7835601041ff817f006201444488023055e59fc00c80710fe20712020c0230062274c1ff817f00a2224481780a7008201c48838122816b00c406040a780620a5c018802313a63614016817f00a202ec05a80bb006240bc0298cc307ea05fc02881850a3500b60bf810f0062008c01683f50926274c0288165112100b6018810f01520bcc0bf802d0046274cbfd8051112203840d681932a960aa42498c831a363a7470c82bb014d02a601880a883270fcc0878023006203840288891009a40bc01889d300a20aa42498dfb04ea064a0d6c03100a50386011806901c105961ff81650245043e0bf8031021e0fd4514810f07fe05fc01183f502ca00c402881ab112206b43f88e02835b043c0bf803100a224840d5c03100464434c9f97271099043e0188023021e4434b938f911099043e0bf810f006201448858a54821f05fc08740a7830a029c4da4165aa96) (q (ReplayFast.packedGroup 6 0x134005807d000e013400580d302ca0224a0a87db0401002e2ba80190f22002c3e182eb1f7200642ba879100161f0c17585d121ee022c02580590529012e2ba879100161f0c00c82eb000e0134025806101c616fc06e891880c31e443e182eb012606a44d9404b803215d43c8800b0f860bac31290f7000e022c0348065009a16fc02580e30d2e1bf431c822300b301d44d9404b80320bac2ba85d121ee16fc25389b301ba0162005c0190c4a43dc2ba85d1000e022c0348065009a16fc0c0800b0cca19dc0cc81590096038c02190b100c21474253805980b2165a030d4b30149012e46a84d70351002e03080190c4a01a43db85750ba2001c00580650f2201343e28217048217b40cc914311aa012c86e4061803201a43128765009a15d4045800721ee01840a881810c62034409b40618302048c02cc11d026d002e0268682800f002c003857500ca02e43468069001d002e2ba8791253e0064034806529661a343b08186800f15d4032801900b20134003800b022202fc86c80610f6e022c06180050131030e2ba80590ba2019400c804d000e002c08880bf094a436403087b706f201940619825262e1c040a181e6818706a47dc40bf8d2216fc34687d30af902662df807b14ee228c7a4817a80c30134003800b022215d402c85d121ee1e44045806900ca16fc3e1920f00c2147425281a901320682030c0690aea1e443e185bf21b205b404980812829002e2ba805921ee1e4494f808b00d216fc00587c3241e01840ac80998c6a01d6090813680c3016400585750f221f0c032941523863ed202cc0650b1608aca0a400b80320bac00381850aea022c032804d21ee1744030958f0d1a436425884a5024a04dc87b80690f2215d42df811f01ba300c9459412800f15d43c8929f003201a4032804d0b7e04343e991c7262a505c8be876f0ec208840aa80b900b218e40fe807503da0dcc11e800700160a3c2ae811d01e5022e03480650f2215d4018815f01164a7c086408b806201a42ba827725de00643c8804d0b7e04c407181170c4a0a240fd98f5010e022c3e186650b52044a03ec15d00f90066a01880105a201a403287910aea01342df8099017e030c1bc81d70cca19bc1b9819902ba058491e82a9034e004c00c84470e0252cc078415d8d2e1a2c06940f18d1a034a061c0bf013220040ae80bf01322004032804d0fb6030c2ba858b0ba243dc3ed8595017e0264a01880105a201a4032804d0b7e204c1fd817101a203c20b8c3fb0b7e1a3430a8243201206449a3863482bb019402694151226450448885e300f903c603e83d70c360a1a068c5bf024201f431a861b0331030ec129141122201f205fd403100201940ee80bf0b16266c87b40bfa29a468a04cc8010cee198cc0b406980ca15d4026801f00d2436404c876f05a101a600f90ff00ca15d40268069000a256a04cc14f0296003400d868d01e101a600f85f7029e052c00d85f10bd200c41bb98c9021a067c123808c80cb473c6d587910b4e4d2c9da8b45003e065a00bc065004201344018069043a02fc00b8eed013101a69ac80c280cb019403480c3009a03440c98107a6b2297a068c06905b21f341d6932f01a20572032c065004e030a032c0690042041c0328a5f2d9229aa032c7cd00ca030a034c0690187200c061415da61e008204fc1d30f8500ae13c802a80cf08ec0ae840300ce02a4128824d0062027c1338aa500de02ec0b8426784760574201806701520acc12885c304f6093411d80a900ce0574201803104a2027c09a8a63135e3c1a128c03100021eaca49415d849a08ec0188297009a00840bf92610a2201a404f80271e0e298c8f78e3732760574c7d424d8476042401880a900ce39fc12682510476100c3d58733269a0002128c0310006019c11d80a904a20ff473f4251806209441108067015237cc71482671c390936033823b015200c412680a900ce02c401842518c42019c0548031016200c43108067047602a4126c403049908ee0338031015217fc6e641a78f72157418d81a6844b021c2564105ae9629b207ecf210061007605480fd003a00c4026810506aa101424341058062019c026949281fb00c402680a91f99007601898f5003a00c40268fcc816716ec2d380ac809f02141179830803b01bc3d18031009a041411d801d026a013cb578251044a521434880bd31ea0934c7a809f15c6298c07e80b31c7d013e018810531ea01bc026829919de013a14cd4930061013e19e804d02650076018833d020a63d40378171009a102c983804f0532153400e84eb2fce423430e8824803b57f400e429982e2088430e82d11f2d0416018804d020901be03791e880a300c42b685a7048a0dd4028428980620bac122406f80de0a240268dab052f00c4c7a81fd1cfd0a260268dab006263d40718289217a1ce2144cdab006263d40268165060a08da037c06f0e6a4d32037c405052236ac018804d239e0c4c037424d81fa37ca037c07b31ea24040378e16815b073410880ad303d0926acd8030844f187425d828880eb01d40f641238fb6048a0d1c2b313dd054e0a98f0e80fb3cd4069402b8056068a038c0710061014603e805083f7092401840618b5e01820f7c1fb006106d618e81b482d71f4c177801f02d656543a386ec833f008c0cf41ed9cfe04420b2cdd702c9) (ReplayFast.packedGroup 6 0x13400a801b00fb00c4122807d002b00c4118801531e9006e00d810e803b019c042400d801a0914018400d801a178c018804d003a00c403ec04d010901d600c901680db074ca3940698eda046a032c02122ca55ea031c52b0a5255b407340618896035202fc05f143e3e6202fca211439016691b80aa80a313c412a4037806e040a025d38311fd00de01b82091b0501260119154805b00b408d4027800a0a4c013828d27de04ac0d995d280230014008400f801e008200bd0b1002e049a007c0b701fe003a01bc0371bd100ae0239035019d00665ca801903e6012471490b51c2d00661398215040e42147fa8021001242a401580471b7e0062015c215210a008c10c909704e600248548021040e3fd40bb816f0bca186cbdf90a1209a0ae483481b9037a36840158fb680932e5413981f31c4e1a1470b80230042002410c8e2b1c3e182420a804b009205dc2f2861b2f7e3894704862d02920ae43a08e110bbe075445281d91abd012601080470091012e010802302de08a4024cdbf01c101163f987ed2292020201bc037058a0adc80040379d260ae474540338b7604fa00bc09121f900568a98f0a801f2acc0078ad1000e477452f400f800e297c559800f2a262b3a007c1b7001e2b2c5698107000f00540038ad2802b200c0078192800f064c00384db1565001e0c98007159e0c0c026801705a21d9c3bc82ab15420e04895400f95a6005400791c7159e526452f8033009100565698015156600dc8e540158b860054569804b06da0dac5678a772932297c2d3856d08b2096c94b96c7008a2b32025c0110b762b4c0258943159e52640998a5f01de15b49a68d450c6a119c02885a71871014633c8dab1689012e2e1801515a22b4c3a89919159e046402f400f95a604dc0a0800f009100de8f98036808b2b240228ad315960a142b293610b95011656986df0f9a01240228acf32322acc3c582ff077e096c86c8ac7090613cc2d193ff0a7a0ee2022cad30092166c8f9800f006f5f0c5684033806e0114569949914be003e011856d0ef25c6cc9e800f01b200cc56640379596064ca478a5e802f2b440a38acb0326481452f400f8326005c91b8ac70b461c144ad800f159e16bc1f796c71591005e0c98037002d01264018292802f005c3fc4037a2c23514024943b201a035a019d23528621fe200ec2033061006e34894928033413415f8eb68023005c569400b80160144008804d0262097400540118016019c6d5801900365b84008401b80ce36ac018801905a216a4005804d0baa175c2a784b700b2188400d881b217a00ca00dc0310b7e0fe405681ec8033019c6d5800b0c3a47a4008c0311cba0fec09c827d0335002e018804d0016153c00880670172466425881fd046e0a62008c0110016153c3ce879b0ab2156c9778031000e01342df801904b263d402980871b5616a486c9199031a09d486484a7118e055c204862503d205ca00cc03100160044059879d009a038c04681c523d20ff470b8ec720750046008800b0f3a1e5c2ac854f25de00c4003804d0b7e0c540d1813113ca00640e681f1015a454485e84eb0b5223cc00e81ca803300c4026808d20e263d41fe8d3e8023002c2a780110b521754018804d0b7e02b400c83fd1022038c85881168033004400592ef0a9e52cc05e8dab0f36001c02684090c6604cc0e58e52802300c4c7a804d002202cc07140118062004403781728023013401898f5000e074c09998fb1c2d002e026800b0bc607bc9778031000e004400d881701ba012c312861b0c4e05a401b98f5026663ec00c8b13017a072c6d34019803600c400585e303de004440b801901ba012c0b48172806f013486c819504ea36640998036809700c402698308037002c00c83fd0022178c0f780b480330044026800b0bc607bc06986250c4e3512008c00b001b1874b708066801700c4026800b003600340a5814f003e00446d58019017604e200cc04d0296053c01882590119004601880670d660232005c06f00164a441d280cb001616ac003804d2c66019c86c9731269200c40fe93130fa64bbc2df8011003208cc73f4019844a01fa008c0310022050c9c281eb00da08e40f6400b806201342df8059001610240988019217a204c071811731ea16a48584019809a205412b858b01ba038c02598f48017018400c92ef009a002c3ec881302b218ec0318904809715b49a684b305e9002e005804b006216a400c8059009a16fc40b83fd0062042c07e406190360ff48f4404b803200c402c804d0096023202cc10f04fa1f6c40a404b801643642d480190062013402583fd0bae12dcc18404b8062205c40d87d902b2058c31d817304ea07a2005c56d0015006601890bd04ad002e03392ef0062001c026800b07fa63d440b881b04d602343ec815902c6384c0ad80630c7600644cb8e172cc2031c2884019b1ea04ccc7d81cb1b46097c6d2400b806217542c5881531ea013401890bd00ce3c82003c04d0aea1e440328069000e002c018815f02e609dc1bd80592662483c08683fd011a501cc7a400b800e01a403285750536002c0259415003201a43c885a726961d8c0ad4059839e027a005c0650aea01a4003829b009647a409b85a70015012e3c887d90fb603740b086e8801715d403287910b7e468ca0a8121023a45ba003c5a7000e))) (q (ReplayFast.packedGroup 6 0x5c052848f09561ac4759804a8057006407240278b8200ca00fc0150036000c01181ad05ae539404d8015035a008ca7282d7046a00acb82800300420b1401b8027003e08247f8402780460054a7282d7035a08d400c801b00423a5401381f4806f008400a81ad0046539416b823500560b1415c80191d6e4134013c44b019263c4925401f804200540d6802329ca0b5c11a802b058a0ae410985e30bc20064001801f04121c4c7448fd308960324c7897ad02f2030200ac0190036005400180231be6384401382d7007a5c14700824b1bc606fcb1d87bd01f5009e00a801b1c2200840118ddf05820ad46de90151c11006600d80150006008c0108031004e384400c8ddf05860b0415a8e2b1b7a391c06491068033009c01882d7007a0062013c0310036000c0108023004e08d416b94e50426179411982311aa20abc01b402b80063fe485482092055009e0138003006200742018be8804f006c01380211d72012470140278fe203b200dc0270056006c01883ff080200ba00ec0031aee00746d6402f80063bbc01d8ecc803700bc00180230316006c3a386ef00da0e1c0ed81c91ce63be201dc2051df1006e013818b0056006c141402f8316008400d8027051600ae01196e2804f006c00a8021004600fc015802f004e33042f280e10dde01b41c3402f802a006c02b8dbd0042377c1638e2b005600fc3a386ef1c3a000c6f9802306fa0c648ef402d800600ba015c003004600b200dc0030046006c015803f070e00b601883ff037202c2015c01b004600ac1c0818b005a454c062803b01d224dcbfc83232ac24f82016c023003600ac1c381c900065a5c14081828057008c19e8003006210040dc8eef2c5e054a00dc003004601a400d803107fe0dec11f80b100b2079200dc0690076008c016802b22a6300c00d80c50ae21e443dd855d08ca01ca015c01500d20084011803f06fa1e5402090250056377a020c023202900fe00181db03aa00be0588060805b16fc00d40158006008c04b802d007e00c40518127005e076c00a818b1cce334402340158082000c04b803f014600b4093802f03b6005401880210046013409e8eef00ba1d1c377806d1e3e0dfc022c319266d01060018097007e028c0168127005e076c0118ee7005e0054026803f00620504066802d050500be01f8031005a0084017818b028900be01f8031009a050400a802d00c900560018097007e028c0168127006200bc011804103b600541c34041807e00c40168021031602ba01fc02d0006025c0a680b1005e00fc09780450416062c766403f812e00b400180b1029a00fc0ed8021004603b43f88eb9202a380a017c02d012e000c01780b103be00fe02d804101d900be0168097000600c4051812703be00bc395829a805f000c04b80a3005a049c0ef802f00aa018c01f846d00ed018e0018097014600b409380630e6a1c1401791691c4201ec7fa8ff71fde3fb43058079301501ee05180971c42028c03e80f50d0e01ea03ed09904c63eca03dc60b0d5e01e647f910f11d1018e0018097014600b409381df00620a6a017c003012e028c016812700c619d403c802f1fee09bc7ca4079800638fc72c82631c7100be0018097014600b4093803103be0a6c39a8705005e09a484f402f8d0e126c1348f890c1a444401740638146000c7fa90a704d2395a030c0a3024d01160018f4b0042008c10d8ff9025a0b0c7ee8e67036a033a00ac915002900b603082d7007a008c0168175008a17846408326808b025c16b803d00320112030c03d012e0b5c00c8031000a000c0268193027a3bba016c09705ae00f400c8003005a3bbc022c031031500b616b8097037e00f400c80451f3e0984722825f203e00b477c40198046083400c40458496081c0df8003049e39cc71c8edb005b00c40269094804f07540ce401d800635dc6838fa48033000c00c9027012a3802001c003023600c40108023009a007403087d3241200b402294150702009a022c003023600740118061241200b42e0817d00421c046a8804501d5018606d801d8006046c0188023009a04ec0308d512fc216bc00e83dd1946037a00ec11b0b5e0072030c04d000600c409d8188805b000c0be803100465f4c030838100c500762df80de8013007485190a10e164082001c1fd00120734072981f045e08440488003052200b2001c403000608b424484c5259a10ac257400981ca07f4011811b02fe16bc03c80a900121fdc0e18d512e762952004c079023602a40bf800914a901e608d817f045e008c08d85af14aa073410c8899098e02240fc407383c201e2036c0231366006a031c021004604a2030c031003606dc08d4057804238246ef82bb1b7900560118014808f00ec018807300f6015c21f879100350076bf190270e0e1c4c814401b81b6006c023801d265e046a023c04d02760084023932f00c20a2a023c04d02763b340c785710042008c0318f232a5e112c05180d508523cb4073849d22aa373200ec04d0276008c69e804701923c0c00e820f01a900760108f3100da0ae477c8f0f06e606f476d82532d99006e026813b023615c401080230eda16bca97956d10d6039a00ac8970f7900362d3856d003600349e7807d00ce12c42978d51002a00c4122804d0202524a00dc031048a01346d58015003900360188245001a) (q (ReplayFast.packedGroup 5 0x78c00082370061000e00080030062003cc7a4003801a000c1fe89f0800700140008003006207f4011400580160002001c0310042073400685c30b762084056801b0b9a04d400280a704ca00240e08003011e110a007cefd046d00360188001004e003400e816902ce0a440dd80b30032000400f81350062009405e98bd00ce003a00cc001003e04d400685bb0062087c04398f50b52042c05d80010b52002c06085bb0062090c00c806b1212226c0828c6b1cb1000e001805e804f000c038402580062412011c0031cfd008600180e2803f000c205401d8006102200dc0030821006600c80308003000c003803100023dc411780748003001c00d801d000600c40078043043e00047298fe503a2014c02892fa803b000c00d80f9006209cc0fb81690051006e0018007009e00c2003c03103fa000c1244005800a01bc00398be802f050400b401980065d4200bc0031e35005600198308027000c042400f9d96000e00181090316000e0018eef002a373401080230236003c0188be901ee081c3f881ff02a63cc41628e6a801f046c0018eef01ca004c717824f1df206c41308edb001e00460028006801f008c00880dd00420134007879d04e2205c194811480271f7c0018eef002a373400b81b11df200444f980131ad606c477c80a31e5a1f7c01280031dde013400c848f09363c94a9a816b2f5900663438083014220e4414824b0d623b6c300843d1e51005e0518f2d002635ac0018eef002a37340168ecd002e3cbc00c848f0c2623fc4309877031e5824b914019802a37340268f171e4a126c136401784c63b6c8b48f29035e1c1c356401580460054018823122a6005c0118015006208c48a998f5080610040bf809d0042008c00e8eb91a0612f411340178062000c010802317d25394abd83ff005d00560018023009a050400a8017035a53945f4401780063bbc0108023009a0a2cabd805d0e8e033437781c700da01141c04015809a05040098021004635448aa8247215606ac0d6848f2db23b3407384290a563c8a009c0210046006c00c8015003e004c0c591550289004e0098019004d004e010801f0036340c75c802b014600540018023002e3f747b990690d0e441c08d80130fda00cc0c792fc802f00ac051801f0042005c7c382c11d6d005e00c803705b2007c73c8015005606ac7ad80031e96008400d8eb91a06028c01c87df0fe61fb47368017014a123c2558f81006a182c13f88ff221e093c2128e3308924f8a01bc01f0042006c75c8015005606ac00182c11d2a3a240d2868702361fb4019c60d0042007c00d8d031d7200ac0518015035600e43ef87f31cda) (ReplayFast.packedGroup 1 0xc00098bf00020042001c0170003001c0008031002a00c411780070062004c000c0310006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37363 : (runProg 6 (evenMask 217) (s37363,get4 s37363 0) p37363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h87 h93 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s37363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3210 u128 128),Z7641,(R u1 Z3 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4512,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1663,Z5631,Z1663,Z1663⟩,⟨(R u49 Z2523 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1212,(R (R Z4795 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1889,Z5960,Z1889,Z1889⟩,⟨Z2679,Z7217,Z2679,Z2679⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3816,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1359,(R (R Z4898 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2066,(R (R Z6448 u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2838 u87 87),(R Z7349 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z970,Z4189,Z970,Z970⟩,⟨(R Z1462 u76 76),Z5351,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2307 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3005 43),(R (R Z7473 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z7681 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1126,Z4616,Z1126,Z1126⟩,⟨Z1731,Z5691,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R (R Z7845 u64 64) u128 128),(R Z270 u8 8)⟩,⟨(R u29 Z1266 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1965,Z6092,Z1965,Z1965⟩,⟨Z2745,(R Z7248 u30 30),Z2745,Z2745⟩⟩,⟨⟨Z756,Z3863,Z756,Z756⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R Z2100 u72 72),(R Z6592 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2866 u64 64),(R Z7379 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z998,Z4236,Z998,Z998⟩,⟨(R (R Z1569 u78 78) u93 93),Z5408,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2337 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,Z7512,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1143,Z4702,Z1143,Z1143⟩,⟨(R u107 Z1827 107),Z5782,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z7109 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),Z3682,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1321,(R (R Z4847 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1991,(R Z6244 u16 16),Z1991,Z1991⟩,⟨Z2773,(R Z7296 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z3886,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1415,Z5249,Z1415,Z1415⟩,⟨(R u43 Z2218 43),(R (R Z6649 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),Z7413,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1019,Z4334,Z1019,Z1019⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5449,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3102,Z7574,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R (R Z7753 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u23 Z1160 23),(R (R Z4775 u8 8) u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1866,Z5834,Z1866,Z1866⟩,⟨Z2661,(R Z7177 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3761,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1343,(R (R Z4875 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2041,Z6336,Z2041,Z2041⟩,⟨(R u23 Z2796 23),(R Z7322 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z920,(R (R Z4016 u8 8) u72 72),Z920,Z920⟩,⟨Z1431,Z5296,Z1431,Z1431⟩,⟨(R u43 Z2247 43),Z6740,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,Z7436,Z2973,Z2973⟩⟩,⟨⟨Z1035,Z4452,Z1035,Z1035⟩,⟨(R (R Z1624 u87 87) u93 93),Z5507,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),Z6956,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),(R Z7601 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z7647,(R u65 Z20 65)⟩,⟨Z1099,Z4571,Z1099,Z1099⟩,⟨(R Z1673 u128 128),Z5645,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1227 u8 8),(R (R Z4800 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z1925 109),(R Z5996 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z3827,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1365,(R (R Z4902 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2078,Z6476,Z2078,Z2078⟩,⟨Z2843,(R Z7356 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z985 u87 87),Z4202,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u29 Z1477 29),Z5361,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z6820 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R Z7487 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R (R Z7686 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1130,Z4636,Z1130,Z1130⟩,⟨(R Z1756 u42 42),Z5705,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2574,(R (R Z7035 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3635,(R (R Z7851 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1301 u93 93),(R (R Z4833 u8 8) u72 72),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1975,Z6116,Z1975,Z1975⟩,⟨Z2751,(R Z7257 u30 30),Z2751,Z2751⟩⟩,⟨⟨Z767,Z3874,Z767,Z767⟩,⟨Z1397,Z5221,Z1397,Z1397⟩,⟨(R u106 Z2199 106),Z6604,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨Z2872,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z1002,Z4252,Z1002,Z1002⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5412,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2357 109),Z6898,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3073 u64 64),Z7526,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R (R Z7726 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1147,Z4708,Z1147,Z1147⟩,⟨Z1837,Z5786,Z1837,Z1837⟩,⟨Z2637,(R Z7128 u30 30),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1328 u30 30),(R (R Z4861 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z1995,(R Z6280 u16 16),Z1995,Z1995⟩,⟨Z2777,(R Z7303 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z3987 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u12 Z1419 12),Z5257,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2225 43),Z6677,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2930 113),Z7421,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1023,Z4349,Z1023,Z1023⟩,⟨(R u23 Z1590 23),Z5478,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6924 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),(R Z7579 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3498,(R (R Z7765 u64 64) u128 128),(R u12 Z150 12)⟩,⟨(R u23 Z1164 23),(R (R Z4780 u8 8) u72 72),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1876,Z5850,Z1876,Z1876⟩,⟨Z2666,(R Z7186 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z551 107),Z3765,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1347,(R (R Z4880 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2047,Z6364,Z2047,Z2047⟩,⟨Z2804,(R Z7327 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z924,(R (R Z4031 u8 8) u72 72),Z924,Z924⟩,⟨Z1440,Z5306,Z1440,Z1440⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6775 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2979,(R Z7444 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z1039,Z4468,Z1039,Z1039⟩,⟨(R (R Z1647 u30 30) u64 64),Z5595,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z6961,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3183 u30 30),Z7610,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3250,(R Z7652 u30 30),(R u65 Z24 65)⟩,⟨Z1107,Z4580,Z1107,Z1107⟩,⟨(R Z1677 u128 128),Z5651,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R (R Z7816 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1245,(R (R Z4805 u8 8) u72 72),Z1245,Z1245⟩,⟨Z1947,Z6032,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z7234,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z724,Z3842,Z724,Z724⟩,⟨Z1383,Z5198,Z1383,Z1383⟩,⟨Z2086,Z6504,Z2086,Z2086⟩,⟨Z2852,(R (R Z7362 u16 16) u30 30),Z2852,Z2852⟩⟩,⟨⟨Z990,Z4207,Z990,Z990⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5379,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2320 109),(R Z6839 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),Z7491,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z7692,(R u1 Z42 1)⟩,⟨Z1134,Z4664,Z1134,Z1134⟩,⟨(R u106 Z1772 106),Z5763,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2602 113),(R Z7073 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z319 23),Z3653,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R Z1306 u93 93),(R (R Z4837 u8 8) u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z1981,(R Z6136 u30 30),Z1981,Z1981⟩,⟨Z2759,(R (R Z7271 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,⟨Z1407,Z5239,Z1407,Z1407⟩,⟨(R u106 (R Z2204 u105 105) 106),Z6620,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2879,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z1006,Z4288,Z1006,Z1006⟩,⟨Z1578,Z5416,Z1578,Z1578⟩,⟨(R u109 Z2363 109),Z6905,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3077 u64 64),(R (R Z7545 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R Z7733 u30 30),(R u1 Z89 1)⟩,⟨(R u23 Z1152 23),Z4724,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1853,Z5793,Z1853,Z1853⟩,⟨Z2647,(R Z7141 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨Z1335,(R (R Z4866 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2018,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2781,(R Z7308 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3998 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u12 Z1423 12),Z5275,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2230 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z7425 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z1027,Z4422,Z1027,Z1027⟩,⟨Z1605,Z5487,Z1605,Z1605⟩,⟨(R Z2482 u128 128),Z6934,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7586,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z177,Z3547,(R (R (R Z7775 u30 30) u64 64) u128 128),Z177⟩,⟨(R u23 Z1168 23),(R (R Z4784 u8 8) u72 72),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1881,Z5866,Z1881,Z1881⟩,⟨Z2671,Z7191,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z558 107),Z3793,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1351,(R (R Z4885 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2051,(R (R Z6400 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2818,(R Z7332 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z931,(R (R Z4038 u8 8) u72 72),Z931,Z931⟩,⟨Z1446,Z5311,Z1446,Z1446⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6783,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u106 Z2986 106),Z7451,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z4486,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5613,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z6969,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3202,(R (R Z7626 u64 64) u128 128),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3261 u128 128),Z7661,(R u65 Z28 65)⟩,⟨Z1122,Z4596,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5669,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),Z7012,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3615,(R (R Z7831 u64 64) u128 128),(R u14 Z255 14)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z4810 u8 8) u72 72),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7239 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z749 u16 16),Z3859,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1388,Z5205,Z1388,Z1388⟩,⟨Z2096,Z6552,Z2096,Z2096⟩,⟨(R Z2861 u64 64),(R (R Z7368 u16 16) u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z994,Z4228,Z994,Z994⟩,⟨Z1560,Z5392,Z1560,Z1560⟩,⟨Z2329,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3041 107),(R Z7503 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R Z7697 u30 30),(R u65 Z62 65)⟩,⟨Z1138,Z4696,Z1138,Z1138⟩,⟨(R u43 Z1789 43),Z5772,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3672,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1311,(R (R Z4842 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1987,Z6160,Z1987,Z1987⟩,⟨Z2769,(R (R Z7292 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z3882,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1411,Z5244,Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z6629,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),Z7406,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z1011,Z4296,Z1011,Z1011⟩,⟨Z1582,Z5440,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6913,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3098,Z7567,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R Z7739 u30 30),(R u65 Z117 65)⟩,⟨(R u23 Z1156 23),(R (R Z4769 u8 8) u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1861,Z5813,Z1861,Z1861⟩,⟨Z2652,(R (R Z7171 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u106 Z505 106),Z3756,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1339,(R (R Z4871 u8 8) u72 72),Z1339,Z1339⟩,⟨Z2028,Z6309,Z2028,Z2028⟩,⟨Z2785,(R Z7316 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z905,(R (R Z4009 u8 8) u72 72),Z905,Z905⟩,⟨(R u12 Z1427 12),Z5281,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2238 107),Z6716,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,Z7432,Z2959,Z2959⟩⟩,⟨⟨Z1031,Z4440,Z1031,Z1031⟩,⟨(R (R Z1620 u87 87) u93 93),Z5500,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),Z6938,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3143 109),Z7593,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3560,(R Z7784 u30 30),(R Z191 u76 76)⟩,⟨(R u23 Z1205 23),(R (R Z4790 u8 8) u72 72),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1885,Z5870,Z1885,Z1885⟩,⟨Z2675,(R (R Z7201 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u12 Z579 12),Z3800,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1355,(R (R Z4894 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2057,Z6420,Z2057,Z2057⟩,⟨Z2834,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z936,(R (R Z4045 u8 8) u72 72),Z936,Z936⟩,⟨Z1454,Z5344,Z1454,Z1454⟩,⟨(R u45 Z2298 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2991 106),(R Z7459 u30 30),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z4495,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1656,Z5617,Z1656,Z1656⟩,⟨(R u113 Z2518 113),(R Z6973 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R (R Z7642 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1095,Z4564,Z1095,Z1095⟩,⟨Z1665,Z5633,Z1665,Z1665⟩,⟨(R u49 Z2524 49),(R Z6983 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3574,(R Z7791 u30 30),(R u1 Z200 1)⟩,⟨Z1214,(R (R Z4796 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u45 Z1892 45),Z5972,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2680,Z7219,Z2680,Z2680⟩⟩,⟨⟨(R u109 Z657 109),Z3817,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1360,(R (R Z4899 u8 8) u72 72),Z1360,Z1360⟩,⟨(R Z2072 u8 8),Z6452,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2839 u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z971,Z4190,Z971,Z971⟩,⟨(R Z1463 u76 76),Z5353,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2309 45),Z6808,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3007 43),(R (R Z7478 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,Z7682,(R u65 Z34 65)⟩,⟨Z1127,Z4620,Z1127,Z1127⟩,⟨Z1743,Z5699,Z1743,Z1743⟩,⟨(R u113 Z2556 113),Z7027,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3620,(R (R Z7847 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1267 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1970,(R (R Z6100 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2748,Z7253,Z2748,Z2748⟩⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,⟨Z1393,Z5217,Z1393,Z1393⟩,⟨(R Z2101 u72 72),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2867,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z999,Z4240,Z999,Z999⟩,⟨(R (R Z1570 u78 78) u93 93),Z5409,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6887,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3052,(R Z7513 u30 30),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,Z7707,(R u65 Z67 65)⟩,⟨Z1144,Z4704,Z1144,Z1144⟩,⟨(R u107 Z1828 107),Z5783,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7114,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3683,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R (R Z4848 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1992,(R Z6248 u16 16),Z1992,Z1992⟩,⟨Z2774,(R Z7297 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u12 Z1416 12),Z5253,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u43 Z2222 43),Z6656,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R Z7414 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1020,Z4336,Z1020,Z1020⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5451,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨Z2435,(R Z6920 u16 16),Z2435,Z2435⟩,⟨(R Z3103 u128 128),Z7576,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,Z7760,(R u65 Z130 65)⟩,⟨(R u23 Z1161 23),(R (R Z4776 u8 8) u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1869,Z5835,Z1869,Z1869⟩,⟨Z2662,(R Z7178 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3762,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1344,(R (R Z4876 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2043,(R (R Z6348 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u23 Z2797 23),(R (R Z7323 u16 16) u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z921,(R (R Z4020 u8 8) u72 72),Z921,Z921⟩,⟨(R u12 Z1432 12),Z5303,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 Z2248 43),(R Z6766 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u106 Z2975 106),Z7440,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z1036,Z4456,Z1036,Z1036⟩,⟨Z1625,Z5588,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7602 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3236 u64 64),Z7648,(R u65 Z21 65)⟩,⟨Z1101,Z4572,Z1101,Z1101⟩,⟨(R Z1674 u128 128),Z5646,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),(R Z6992 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R (R Z7811 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1238,(R (R Z4801 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u109 Z1930 109),Z6000,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z7227,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3829,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1371,(R (R Z4903 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2080,Z6484,Z2080,Z2080⟩,⟨Z2844,(R Z7358 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z986,Z4203,Z986,Z986⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5362,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u109 Z2316 109),Z6821,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),(R (R Z7488 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R (R Z7687 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1131,Z4640,Z1131,Z1131⟩,⟨(R u106 Z1768 106),Z5706,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨Z2575,(R (R Z7036 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3637,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1302 u93 93),(R (R Z4834 u8 8) u72 72),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨Z2754,(R Z7263 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,⟨Z1400,Z5235,Z1400,Z1400⟩,⟨(R u106 Z2201 106),Z6608,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2873,(R Z7393 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z1003,Z4262,Z1003,Z1003⟩,⟨(R u29 Z1575 29),Z5413,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2358 109),(R Z6901 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3074 u64 64),(R (R Z7530 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,Z7728,(R u65 Z71 65)⟩,⟨(R u23 Z1149 23),Z4712,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1847,Z5787,Z1847,Z1847⟩,⟨Z2639,Z7132,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u30 30),(R (R Z4863 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z1996,(R Z6284 u16 16),Z1996,Z1996⟩,⟨Z2778,(R Z7305 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3988 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1420,Z5272,Z1420,Z1420⟩,⟨(R u107 Z2227 107),(R (R Z6685 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1024,Z4350,Z1024,Z1024⟩,⟨Z1591,Z5480,Z1591,Z1591⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6928 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7580,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3501,(R (R Z7767 u64 64) u128 128),(R u12 Z156 12)⟩,⟨(R u23 Z1165 23),(R (R Z4781 u8 8) u72 72),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1877,Z5852,Z1877,Z1877⟩,⟨Z2667,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z554 107),Z3769,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1348,(R (R Z4881 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2048,(R Z6368 u30 30),Z2048,Z2048⟩,⟨(R u23 Z2807 23),(R Z7328 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z926,(R (R Z4032 u8 8) u72 72),Z926,Z926⟩,⟨Z1441,Z5307,Z1441,Z1441⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2983,Z7445,Z2983,Z2983⟩⟩,⟨⟨Z1040,Z4478,Z1040,Z1040⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5597,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6962 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7611 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3252,(R Z7656 u30 30),(R u65 Z25 65)⟩,⟨Z1108,Z4582,Z1108,Z1108⟩,⟨Z1678,Z5652,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z7001 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3596,(R (R Z7817 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z4806 u8 8) u72 72),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1950,(R Z6040 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2718 113),Z7236,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3847,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1384,Z5199,Z1384,Z1384⟩,⟨Z2087,Z6520,Z2087,Z2087⟩,⟨Z2853,(R (R Z7365 u16 16) u30 30),Z2853,Z2853⟩⟩,⟨⟨Z991,Z4208,Z991,Z991⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5380,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2325 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R Z7492 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,Z7693,(R u1 Z43 1)⟩,⟨Z1135,Z4666,Z1135,Z1135⟩,⟨(R u106 Z1774 106),Z5765,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2603 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3654,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1307,(R (R Z4839 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1982,Z6140,Z1982,Z1982⟩,⟨Z2762,(R (R Z7277 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z776,Z3879,Z776,Z776⟩,⟨Z1408,Z5240,Z1408,Z1408⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6624,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z2882,Z7399,Z2882,Z2882⟩⟩,⟨⟨Z1007,Z4293,Z1007,Z1007⟩,⟨Z1579,Z5417,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6906,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7551 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R Z7736 u30 30),(R u1 Z91 1)⟩,⟨(R u23 Z1153 23),Z4728,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1856,Z5795,Z1856,Z1856⟩,⟨Z2648,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3735,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1336,(R (R Z4867 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2020,Z6296,Z2020,Z2020⟩,⟨Z2782,(R Z7310 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z883,(R (R Z3999 u8 8) u72 72),Z883,Z883⟩,⟨Z1424,Z5276,Z1424,Z1424⟩,⟨(R u107 Z2235 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,Z7426,Z2947,Z2947⟩⟩,⟨⟨Z1028,Z4424,Z1028,Z1028⟩,⟨Z1608,Z5489,Z1608,Z1608⟩,⟨Z2483,Z6935,Z2483,Z2483⟩,⟨(R u109 Z3134 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3550,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1201,(R (R Z4786 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1882,Z5867,Z1882,Z1882⟩,⟨Z2672,Z7192,Z2672,Z2672⟩⟩,⟨⟨(R Z559 u76 76),Z3794,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1352,(R (R Z4886 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2052,Z6401,Z2052,Z2052⟩,⟨Z2821,(R (R Z7334 u16 16) u30 30),Z2821,Z2821⟩⟩,⟨⟨Z932,(R (R Z4040 u8 8) u72 72),Z932,Z932⟩,⟨Z1448,Z5312,Z1448,Z1448⟩,⟨(R u107 Z2273 107),(R Z6784 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2987,(R (R Z7452 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z4488,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1652,Z5614,Z1652,Z1652⟩,⟨(R u113 Z2515 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3203,Z7628,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3262 u128 128),Z7663,(R u65 Z29 65)⟩,⟨Z1123,Z4604,Z1123,Z1123⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5670,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7014,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3616,(R (R Z7836 u64 64) u128 128),(R u14 Z256 14)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4811 u8 8) u72 72),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z1959,Z6056,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z7244,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z752,Z3860,Z752,Z752⟩,⟨Z1389,Z5206,Z1389,Z1389⟩,⟨(R Z2097 u72 72),Z6556,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2862 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z995,Z4233,Z995,Z995⟩,⟨Z1563,Z5393,Z1563,Z1563⟩,⟨(R u45 Z2331 45),Z6858,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),Z7507,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7701 u30 30),(R u65 Z63 65)⟩,⟨Z1139,Z4697,Z1139,Z1139⟩,⟨(R u107 Z1815 107),Z5779,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7097,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3675,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1315,(R (R Z4844 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1988,(R (R Z6168 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2770,(R Z7293 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z3883,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6632,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1016,Z4318,Z1016,Z1016⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5442,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6915,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3099 u128 128),Z7568,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u23 Z1157 23),(R (R Z4771 u8 8) u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1862,Z5830,Z1862,Z1862⟩,⟨Z2653,(R Z7173 u16 16),Z2653,Z2653⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3758,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1340,(R (R Z4872 u8 8) u72 72),Z1340,Z1340⟩,⟨Z2029,Z6312,Z2029,Z2029⟩,⟨Z2786,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z906,(R (R Z4010 u8 8) u72 72),Z906,Z906⟩,⟨Z1428,Z5282,Z1428,Z1428⟩,⟨(R u107 Z2240 107),Z6721,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2961,(R (R Z7433 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨Z1032,Z4444,Z1032,Z1032⟩,⟨(R Z1621 u93 93),Z5502,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2490 49),Z6942,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3145 109),Z7595,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3561,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1206 23),(R (R Z4791 u8 8) u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1886,Z5871,Z1886,Z1886⟩,⟨Z2676,Z7204,Z2676,Z2676⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3810,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1356,(R (R Z4895 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2060,Z6428,Z2060,Z2060⟩,⟨(R Z2835 u87 87),(R Z7343 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z4046 u8 8) u72 72),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1457,Z5347,Z1457,Z1457⟩,⟨(R u45 Z2300 45),Z6794,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2992 106),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z4496,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1657,Z5620,Z1657,Z1657⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),Z7633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3232 u64 64),(R Z7643 u30 30),(R u1 Z18 1)⟩,⟨Z1096,Z4569,Z1096,Z1096⟩,⟨Z1668,Z5643,Z1668,Z1668⟩,⟨(R u49 Z2525 49),Z6984,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1216,(R (R Z4797 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u109 Z1918 109),Z5984,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7223,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3823,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1361,(R (R Z4900 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2076,Z6456,Z2076,Z2076⟩,⟨Z2840,(R (R Z7353 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R Z983 u87 87),Z4191,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1464 u76 76),Z5358,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u43 Z3009 43),Z7484,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z7683,(R u1 Z36 1)⟩,⟨Z1128,Z4624,Z1128,Z1128⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3632,(R (R Z7848 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1278,(R (R Z4830 u8 8) u72 72),Z1278,Z1278⟩,⟨Z1972,(R Z6108 u16 16),Z1972,Z1972⟩,⟨Z2749,Z7255,Z2749,Z2749⟩⟩,⟨⟨Z762,Z3868,Z762,Z762⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2869,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z1000,Z4244,Z1000,Z1000⟩,⟨Z1572,Z5410,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6888,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3056,Z7517,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z7708,(R u65 Z68 65)⟩,⟨Z1145,Z4705,Z1145,Z1145⟩,⟨(R u107 Z1830 107),Z5784,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R (R Z7117 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z4859 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1993,(R Z6264 u16 16),Z1993,Z1993⟩,⟨Z2775,(R (R Z7298 u16 16) u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3982 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1417,Z5255,Z1417,Z1417⟩,⟨(R u43 Z2223 43),Z6664,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),Z7415,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1021,Z4340,Z1021,Z1021⟩,⟨(R u29 Z1588 29),Z5453,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2456 u64 64),(R Z6922 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R (R Z7762 u64 64) u128 128),Z141⟩,⟨(R u23 Z1162 23),(R (R Z4777 u8 8) u72 72),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1873,Z5836,Z1873,Z1873⟩,⟨Z2663,(R (R Z7179 u16 16) u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3763,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1345,(R (R Z4878 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2044,Z6352,Z2044,Z2044⟩,⟨Z2801,(R Z7324 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z922,(R (R Z4029 u8 8) u72 72),Z922,Z922⟩,⟨(R u12 Z1433 12),Z5304,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6767 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2976,Z7442,Z2976,Z2976⟩⟩,⟨⟨Z1037,Z4458,Z1037,Z1037⟩,⟨Z1630,Z5593,Z1630,Z1630⟩,⟨(R u113 Z2508 113),Z6959,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,Z7650,(R u65 Z22 65)⟩,⟨Z1102,Z4577,Z1102,Z1102⟩,⟨(R Z1675 u128 128),Z5649,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2529 49),Z6996,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3589,Z7813,(R u65 Z231 65)⟩,⟨Z1240,(R (R Z4803 u8 8) u72 72),Z1240,Z1240⟩,⟨Z1939,Z6012,Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z7228,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z3830,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1381,Z5195,Z1381,Z1381⟩,⟨Z2081,(R (R Z6492 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2846,(R Z7360 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z988 u87 87),Z4205,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5377,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2317 109),Z6824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3019 43),Z7489,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7688 u30 30),(R u1 Z40 1)⟩,⟨Z1132,Z4644,Z1132,Z1132⟩,⟨Z1769,Z5707,Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7055 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3639,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1304,(R (R Z4835 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1979,Z6124,Z1979,Z1979⟩,⟨Z2756,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z773,Z3876,Z773,Z773⟩,⟨Z1403,Z5237,Z1403,Z1403⟩,⟨(R u106 (R Z2202 u105 105) 106),Z6612,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2876,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z1004,Z4266,Z1004,Z1004⟩,⟨(R u29 Z1576 29),Z5414,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6902,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3075 u64 64),(R Z7531 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3456,(R (R Z7729 u64 64) u128 128),Z87⟩,⟨(R u23 Z1150 23),Z4716,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1849,Z5788,Z1849,Z1849⟩,⟨Z2645,(R (R Z7136 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z449 65),Z3719,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1333 u30 30),(R (R Z4864 u8 8) u72 72),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2006,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2006,Z2006⟩,⟨Z2779,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3990 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u12 Z1421 12),Z5273,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2228 107),Z6692,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z7423,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1025,Z4351,Z1025,Z1025⟩,⟨(R u23 Z1592 23),Z5483,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2476,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2476,Z2476⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7583,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3510,(R (R Z7768 u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R u23 Z1166 23),(R (R Z4782 u8 8) u72 72),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨Z2668,Z7189,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z556 107),Z3773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1349,(R (R Z4882 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2049,Z6372,Z2049,Z2049⟩,⟨Z2815,(R Z7330 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z927,(R (R Z4034 u8 8) u72 72),Z927,Z927⟩,⟨Z1443,Z5309,Z1443,Z1443⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6779,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u106 Z2984 106),Z7448,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z1041,Z4480,Z1041,Z1041⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5609,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z6963,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3191,(R (R Z7617 u64 64) u128 128),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3258 u128 128),(R Z7657 u30 30),(R u65 Z26 65)⟩,⟨Z1111,Z4584,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5664,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7005 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3613,(R (R Z7822 u64 64) u128 128),Z244⟩,⟨(R Z1249 u87 87),(R (R Z4808 u8 8) u72 72),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z1953,Z6044,Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3854,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨Z2089,Z6537,Z2089,Z2089⟩,⟨Z2856,(R (R Z7366 u16 16) u30 30),Z2856,Z2856⟩⟩,⟨⟨Z992,Z4214,Z992,Z992⟩,⟨Z1556,Z5381,Z1556,Z1556⟩,⟨(R u109 Z2327 109),(R Z6848 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3035 107),(R (R Z7500 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7695,(R u1 Z44 1)⟩,⟨Z1136,Z4668,Z1136,Z1136⟩,⟨(R u106 Z1775 106),Z5766,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2604 113),(R Z7086 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3656,Z344,Z344⟩,⟨Z1309,(R (R Z4840 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1983,Z6144,Z1983,Z1983⟩,⟨Z2764,Z7288,Z2764,Z2764⟩⟩,⟨⟨Z813,Z3880,Z813,Z813⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z6625 u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2885,Z7400,Z2885,Z2885⟩⟩,⟨⟨Z1008,Z4294,Z1008,Z1008⟩,⟨(R u23 Z1580 23),Z5431,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6907,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3087,Z7561,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R Z7737 u30 30),(R u65 Z115 65)⟩,⟨(R u23 Z1154 23),Z4732,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1858,Z5808,Z1858,Z1858⟩,⟨Z2650,Z7167,Z2650,Z2650⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3737,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1337,(R (R Z4868 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2021,Z6300,Z2021,Z2021⟩,⟨Z2783,(R (R Z7311 u16 16) u30 30),Z2783,Z2783⟩⟩,⟨⟨Z894,(R (R Z4002 u8 8) u72 72),Z894,Z894⟩,⟨(R u12 Z1425 12),Z5278,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2236 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2950,Z7429,Z2950,Z2950⟩⟩,⟨⟨Z1029,Z4430,Z1029,Z1029⟩,⟨Z1617,Z5491,Z1617,Z1617⟩,⟨(R Z2484 u128 128),Z6936,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3137 109),(R Z7588 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3551,(R Z7782 u30 30),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1202 23),(R (R Z4787 u8 8) u72 72),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1883,Z5868,Z1883,Z1883⟩,⟨Z2673,(R Z7193 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u12 Z568 12),Z3795,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1353,(R (R Z4887 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2054,Z6404,Z2054,Z2054⟩,⟨Z2827,(R Z7339 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z933,(R (R Z4042 u8 8) u72 72),Z933,Z933⟩,⟨Z1450,Z5340,Z1450,Z1450⟩,⟨(R u107 Z2274 107),Z6788,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u106 Z2988 106),(R Z7456 u30 30),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z4493,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1653,Z5615,Z1653,Z1653⟩,⟨(R u113 Z2516 113),Z6971,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3204,(R (R Z7629 u64 64) u128 128),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3263,Z7665,(R u65 Z30 65)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5671,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3617,(R (R Z7839 u64 64) u128 128),(R u14 Z265 14)⟩,⟨Z1254,(R (R Z4812 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1962,Z6064,Z1962,Z1962⟩,⟨Z2734,Z7246,Z2734,Z2734⟩⟩,⟨⟨Z753,Z3861,Z753,Z753⟩,⟨Z1390,Z5207,Z1390,Z1390⟩,⟨(R Z2098 u72 72),(R (R Z6565 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2863,(R Z7373 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z996,Z4234,Z996,Z996⟩,⟨(R (R Z1566 u78 78) u93 93),Z5394,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3044 107),Z7508,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7702 u30 30),(R u65 Z64 65)⟩,⟨Z1140,Z4699,Z1140,Z1140⟩,⟨(R u107 Z1818 107),Z5780,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7098 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3679,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1316,(R (R Z4845 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1989,Z6204,Z1989,Z1989⟩,⟨Z2771,(R Z7294 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z3884,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1413,Z5246,Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6636,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u128 128),Z7411,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1017,Z4320,Z1017,Z1017⟩,⟨(R u29 Z1584 29),Z5445,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3100 u128 128),(R Z7569 u30 30),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7744,(R u65 Z126 65)⟩,⟨(R u23 Z1158 23),(R (R Z4772 u8 8) u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1863,Z5831,Z1863,Z1863⟩,⟨Z2654,(R Z7175 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,⟨Z1341,(R (R Z4873 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2032,Z6320,Z2032,Z2032⟩,⟨Z2787,(R Z7320 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z907,(R (R Z4011 u8 8) u72 72),Z907,Z907⟩,⟨(R u12 Z1429 12),Z5287,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6727,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z2970 u42 42),Z7434,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z1033,Z4450,Z1033,Z1033⟩,⟨(R (R Z1622 u87 87) u93 93),Z5503,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2495 49),Z6944,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u93 93),(R (R Z7596 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3564,(R Z7787 u30 30),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1208 23),(R (R Z4792 u8 8) u72 72),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1887,Z5872,Z1887,Z1887⟩,⟨Z2677,Z7215,Z2677,Z2677⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3811,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1357,(R (R Z4896 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2061,Z6436,Z2061,Z2061⟩,⟨(R Z2836 u87 87),(R (R Z7344 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z954 23),(R (R Z4047 u8 8) u72 72),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1460 u76 76),Z5349,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2304 45),Z6796,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2994,Z7464,Z2994,Z2994⟩⟩,⟨⟨(R Z1091 u87 87),Z4504,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1659,Z5624,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),Z7635,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),Z7644,(R u65 Z19 65)⟩,⟨Z1098,Z4570,Z1098,Z1098⟩,⟨Z1672,Z5644,Z1672,Z1672⟩,⟨(R u49 Z2526 49),Z6988,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1219,(R (R Z4798 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u109 Z1924 109),Z5992,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z7225,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3826,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1362,(R (R Z4901 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2077,Z6464,Z2077,Z2077⟩,⟨Z2841,(R Z7354 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z984 u87 87),Z4201,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1465 u76 76),Z5360,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2313 109),Z6819,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3011 43),(R (R Z7485 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R (R Z7684 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1129,Z4632,Z1129,Z1129⟩,⟨(R Z1755 u42 42),Z5701,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2558 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3633,(R (R Z7850 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1284,(R (R Z4831 u8 8) u72 72),Z1284,Z1284⟩,⟨Z1973,Z6112,Z1973,Z1973⟩,⟨Z2750,(R (R Z7256 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z764,Z3873,Z764,Z764⟩,⟨Z1395,Z5219,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2870,(R Z7388 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z1001,Z4248,Z1001,Z1001⟩,⟨(R u29 Z1573 29),Z5411,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6892 u30 30),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3067,Z7523,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R (R Z7711 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1146,Z4707,Z1146,Z1146⟩,⟨Z1833,Z5785,Z1833,Z1833⟩,⟨Z2636,(R Z7119 u30 30),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z437 65),Z3686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,(R (R Z4860 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1994,(R Z6272 u16 16),Z1994,Z1994⟩,⟨Z2776,(R Z7299 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3984 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1418,Z5256,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7419,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1022,Z4344,Z1022,Z1022⟩,⟨(R u23 Z1589 23),Z5476,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2457 u16 16),(R (R Z6923 u16 16) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3105,Z7578,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3496,Z7764,(R u12 Z149 12)⟩,⟨(R u23 Z1163 23),(R (R Z4779 u8 8) u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1875,Z5837,Z1875,Z1875⟩,⟨Z2665,(R Z7184 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u43 Z531 43),Z3764,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1346,(R (R Z4879 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2046,Z6356,Z2046,Z2046⟩,⟨(R u23 Z2802 23),(R Z7325 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z923,(R (R Z4030 u8 8) u72 72),Z923,Z923⟩,⟨Z1435,Z5305,Z1435,Z1435⟩,⟨(R u43 Z2250 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u106 Z2978 106),(R (R Z7443 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z1038,Z4460,Z1038,Z1038⟩,⟨(R (R Z1646 u16 16) u30 30),Z5594,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2509 113),Z6960,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7608,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3248,(R (R Z7651 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1105,Z4579,Z1105,Z1105⟩,⟨(R Z1676 u128 128),Z5650,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2530 49),Z6997,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R (R Z7814 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1242,(R (R Z4804 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1943,Z6020,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7230,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z3831,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1382,Z5196,Z1382,Z1382⟩,⟨Z2083,Z6493,Z2083,Z2083⟩,⟨Z2847,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z989,Z4206,Z989,Z989⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5378,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2319 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z7490,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z7689,(R u1 Z41 1)⟩,⟨Z1133,Z4656,Z1133,Z1133⟩,⟨(R u106 Z1771 106),Z5760,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u49 Z2579 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R Z1305 u93 93),(R (R Z4836 u8 8) u72 72),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1980,Z6129,Z1980,Z1980⟩,⟨Z2757,Z7268,Z2757,Z2757⟩⟩,⟨⟨Z774,Z3877,Z774,Z774⟩,⟨Z1404,Z5238,Z1404,Z1404⟩,⟨(R u106 (R Z2203 u105 105) 106),Z6616,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨Z2878,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z1005,Z4284,Z1005,Z1005⟩,⟨(R u23 Z1577 23),Z5415,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6904,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3076,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R (R Z7732 u64 64) u128 128),Z88⟩,⟨(R u23 Z1151 23),Z4720,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1850,Z5792,Z1850,Z1850⟩,⟨Z2646,(R Z7137 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R Z455 u105 105),Z3722,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1334,(R (R Z4865 u8 8) u72 72),Z1334,Z1334⟩,⟨Z2017,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2017,Z2017⟩,⟨Z2780,(R Z7307 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3992 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1422,Z5274,Z1422,Z1422⟩,⟨(R u107 Z2229 107),(R (R Z6697 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2942 u105 105),Z7424,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z1026,Z4366,Z1026,Z1026⟩,⟨Z1604,Z5485,Z1604,Z1604⟩,⟨Z2479,Z6933,Z2479,Z2479⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R Z7772 u30 30),(R Z164 u8 8)⟩,⟨(R u23 Z1167 23),(R (R Z4783 u8 8) u72 72),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1880,Z5864,Z1880,Z1880⟩,⟨Z2669,Z7190,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1350,(R (R Z4884 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2050,Z6388,Z2050,Z2050⟩,⟨Z2816,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z930,(R (R Z4036 u8 8) u72 72),Z930,Z930⟩,⟨Z1444,Z5310,Z1444,Z1444⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6781,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z2985,Z7449,Z2985,Z2985⟩⟩,⟨⟨Z1042,Z4482,Z1042,Z1042⟩,⟨(R (R Z1650 u16 16) u64 64),Z5612,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6967,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3193,(R (R Z7622 u64 64) u128 128),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3260 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5667,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3614,(R (R Z7829 u64 64) u128 128),Z247⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z4809 u8 8) u72 72),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1955,Z6048,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7238,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3858,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1387,Z5204,Z1387,Z1387⟩,⟨Z2092,Z6540,Z2092,Z2092⟩,⟨Z2859,(R (R Z7367 u16 16) u30 30),Z2859,Z2859⟩⟩,⟨⟨Z993,Z4220,Z993,Z993⟩,⟨Z1558,Z5382,Z1558,Z1558⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6851 u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u107 Z3037 107),Z7502,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R (R Z7696 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨Z1780,Z5767,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7091,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3671,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1310,(R (R Z4841 u8 8) u72 72),Z1310,Z1310⟩,⟨Z1985,Z6148,Z1985,Z1985⟩,⟨Z2768,(R (R Z7289 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z3881,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1410,Z5243,Z1410,Z1410⟩,⟨(R u43 Z2210 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2887 u128 128),Z7401,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z1009,Z4295,Z1009,Z1009⟩,⟨(R u23 Z1581 23),Z5438,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6909,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3093,(R (R Z7563 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R Z7738 u30 30),(R u65 Z116 65)⟩,⟨(R u23 Z1155 23),(R (R Z4768 u8 8) u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨Z2651,(R (R Z7169 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3739,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1338,(R (R Z4869 u8 8) u72 72),Z1338,Z1338⟩,⟨Z2025,Z6304,Z2025,Z2025⟩,⟨Z2784,(R Z7312 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z904,(R (R Z4004 u8 8) u72 72),Z904,Z904⟩,⟨Z1426,Z5280,Z1426,Z1426⟩,⟨(R u107 Z2237 107),(R Z6715 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2957,Z7430,Z2957,Z2957⟩⟩,⟨⟨Z1030,Z4436,Z1030,Z1030⟩,⟨(R (R Z1619 u87 87) u93 93),Z5499,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2485 u128 128),(R Z6937 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3139 109),Z7592,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3553,(R Z7783 u30 30),(R Z190 u72 72)⟩,⟨(R u23 Z1203 23),(R (R Z4789 u8 8) u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1884,Z5869,Z1884,Z1884⟩,⟨Z2674,Z7200,Z2674,Z2674⟩⟩,⟨⟨(R u12 Z573 12),Z3799,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1354,(R (R Z4888 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2055,Z6412,Z2055,Z2055⟩,⟨Z2830,(R Z7341 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z934,(R (R Z4044 u8 8) u72 72),Z934,Z934⟩,⟨Z1452,Z5342,Z1452,Z1452⟩,⟨(R u107 Z2276 107),Z6789,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u106 Z2989 106),(R Z7457 u30 30),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z1078,Z4494,Z1078,Z1078⟩,⟨Z1654,Z5616,Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z6972,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3205 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R (R Z7666 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1125,Z4612,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5682,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3618,(R (R Z7841 u64 64) u128 128),(R u14 Z267 14)⟩,⟨(R u29 Z1255 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1964,Z6072,Z1964,Z1964⟩,⟨Z2742,(R (R Z7247 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R Z2099 u72 72),(R (R Z6568 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2865 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z997,Z4235,Z997,Z997⟩,⟨(R (R Z1568 u78 78) u93 93),Z5395,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3045 107),(R (R Z7511 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R Z7703 u30 30),(R u65 Z65 65)⟩,⟨Z1142,Z4700,Z1142,Z1142⟩,⟨(R u107 Z1819 107),Z5781,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3680,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1317,(R (R Z4846 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1990,(R Z6236 u16 16),Z1990,Z1990⟩,⟨Z2772,(R Z7295 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z3885,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1414,Z5248,Z1414,Z1414⟩,⟨(R u43 Z2217 43),Z6644,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2892 u128 128),Z7412,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1018,Z4322,Z1018,Z1018⟩,⟨(R u29 Z1585 29),Z5446,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3101 u128 128),Z7570,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R (R Z7747 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u23 Z1159 23),(R (R Z4774 u8 8) u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1864,Z5832,Z1864,Z1864⟩,⟨Z2659,(R Z7176 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3760,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1342,(R (R Z4874 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2034,Z6332,Z2034,Z2034⟩,⟨Z2795,(R Z7321 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z908,(R (R Z4012 u8 8) u72 72),Z908,Z908⟩,⟨(R u12 Z1430 12),Z5291,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2242,(R (R Z6730 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z2971 u42 42),(R Z7435 u30 30),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z1034,Z4451,Z1034,Z1034⟩,⟨(R Z1623 u87 87),Z5505,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2505 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R Z7597 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z194,Z3566,(R Z7788 u30 30),Z194⟩,⟨(R u23 Z1210 23),(R (R Z4794 u8 8) u72 72),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨Z2678,Z7216,Z2678,Z2678⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3813,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1358,(R (R Z4897 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2063,Z6440,Z2063,Z2063⟩,⟨(R Z2837 u87 87),(R Z7345 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z960,(R (R Z4048 u8 8) u72 72),Z960,Z960⟩,⟨Z1461,Z5350,Z1461,Z1461⟩,⟨(R u45 Z2306 45),Z6801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R (R Z7467 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z1093 u93 93),Z4508,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1662,Z5627,Z1662,Z1662⟩,⟨Z2522,Z6980,Z2522,Z2522⟩,⟨Z3209,Z7639,Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37363 ok37363)
