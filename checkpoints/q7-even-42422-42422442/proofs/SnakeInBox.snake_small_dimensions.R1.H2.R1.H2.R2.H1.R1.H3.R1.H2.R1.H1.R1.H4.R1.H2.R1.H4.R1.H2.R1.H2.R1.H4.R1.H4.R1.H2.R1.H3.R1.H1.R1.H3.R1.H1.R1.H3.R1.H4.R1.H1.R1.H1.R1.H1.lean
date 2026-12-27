import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 1008911880453030032) (lf 138551887888456) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 46734412161093) (lf 8707908114877520871436) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 129754720993336) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 864790090139303988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 1044938477575929876) (lf 59928820162573) (lf 59928820162573)) (lf 15906726061)) (node (node (lf 9731956871) (lf 123158389325908) (lf 9731956871) (lf 9731956871)) (node (lf 133602810945683) (lf 950360688390766642) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085524113) (lf 1062939679261065252) (lf 123709085524113) (lf 123709085524113)) (lf 206715166064696)) (node (node (lf 10268893319) (lf 8265069170114444247064) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 6051198665889813790732) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1044938479052324906) (lf 1827019) (lf 1827019)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 103363622862862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 129755526299716) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 900827137522073616) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 918839882737614912) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 11007164452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911055)) (node (node (lf 26939175837705) (lf 113259361976336) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 13959323728) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 882808892064038948) (lf 680007) (lf 680007)) (lf 1711436586065756252)) (node (node (lf 119307817394325) (lf 98967321215016) (lf 119307817394325) (lf 119307817394325)) (node (lf 11585104751532957843482) (lf 6567779557548658819084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 1098976173398310960) (lf 15101305037) (lf 15101305037)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 864777995511398430) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 738671705970737172) (lf 57729259970569) (lf 57729259970569)) (lf 1908841)) (node (node (lf 7453250302387237781643) (lf 1597498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 122608164110348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297806) (lf 1310768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219)) (node (node (lf 936828446616682632) (lf 109961363914776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 1098966279136378888) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002143725928598) (lf 828753594659766310) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087)) (node (node (lf 10671579283) (lf 11543412780) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 7231889365801174908940) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 936856480001851440) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 918826688598081576) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 855765297221992468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987)) (node (node (lf 112711552835717) (lf 17047249022) (lf 112711552835717) (lf 112711552835717)) (node (lf 130854635749518) (lf 122608164306980) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573325) (lf 8560036937906308562980) (lf 123709085573325) (lf 123709085573325)) (lf 139104664576181)) (node (node (lf 10182981044251920580612) (lf 7084360455804573614104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1396146674166186006) (lf 97865662087176) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 761931) (lf 1062942977795948586) (lf 761931) (lf 761931)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 13825065018) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926222979120) (lf 97865930522636) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925349) (lf 104465550524466) (lf 1925349) (lf 1925349)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 123158993305676) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 134149814779916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 13960183888) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 1008905279020630068) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344237589254090412032012) (lf 107762072190996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980484301)) (node (node (lf 13892722831) (lf 1144052856904466556) (lf 13892722831) (lf 13892722831)) (node (lf 1089970077883973778) (lf 1099000916571226162) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 846774597486788644) (lf 696403) (lf 696403)) (lf 8389615675)) (node (node (lf 31337759301653) (lf 94568603549726) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 6789068428839538032652) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 104465013653546) (lf 1728667) (lf 1728667)) (lf 3293461))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 8264898036627138740254) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 8707691943194918322190) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 13087473688) (lf 5033287691) (lf 5033287691)) (node (lf 103915460059301) (lf 1144019866924777536) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 801734202898137130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958095)) (node (node (lf 10035389090457605734408) (lf 139647641436176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 630578717843881992) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996333166321254422) (lf 1098981674178215972) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 139105067245805)) (node (node (lf 119309428072601) (lf 112161460944936) (lf 119309428072601) (lf 119309428072601)) (node (lf 139101174472877) (lf 8707601870102859120652) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 936849882931986480) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 1008893184392724510) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877768) (lf 7010501419716539875348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257833)) (node (node (lf 9887652990688889487364) (lf 13691543628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040419495) (lf 1004392886789505044) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 134153036365940) (lf 44535523156041) (lf 44535523156041)) (lf 16846315699)) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 846766899026231304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729173) (lf 8560118003799113007142) (lf 729173) (lf 729173)) (lf 14093884496544365527102)) (node (node (lf 10551960965571011592206) (lf 12080070708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 93467883945996) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 1099008059235991600) (lf 123709622460577) (lf 123709622460577)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 8264952087519248678956) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 6789203541226405904404) (lf 5302231115) (lf 5302231115)) (lf 15772246187)) (node (node (lf 918828891648401546) (lf 1135014319085289502) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416572945) (lf 1098994318561935396) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 6789167521225479897124) (lf 14027448521) (lf 14027448521)) (lf 138554908754100)) (node (node (lf 99516071190661) (lf 9297969744653746339864) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 104462731952136) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 846774597889441834) (lf 680011) (lf 680011)) (lf 3211529)) (node (node (lf 123705863954585) (lf 17046683706) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 9002839847275296391180) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925351) (lf 134152364916786) (lf 1925351) (lf 1925351)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 123159127523406) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 936836692953399310) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 16376103028) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 9372080995515052818484) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 765702107344224292) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965)) (node (node (lf 13892837519) (lf 86871082516496) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579221) (lf 1099000916973879352) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 97867541135396) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 84628054252196339615170568) (lf 109961766567966) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864792845361676440) (lf 738678309214519308) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 8707908131370195288106) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473689))) (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 9371720695450234617886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 134149948997646) (lf 44535120453701) (lf 44535120453701)) (lf 6912794663)) (node (node (lf 10403029131) (lf 13087522846) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884139) (lf 1004379691844468744) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 1044928582776586282) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040927441)) (node (node (lf 88520417992841) (lf 7379562399781945344016) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 76974940848136) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 107763145932836) (lf 1777815) (lf 1777815)) (lf 139104664527037)) (node (node (lf 7969822190145161576596) (lf 138549740404776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551351550124) (lf 747674507178983436) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843423) (lf 12348489776) (lf 1843423) (lf 1843423)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 7379562412976084877352) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 765693303735009300) (lf 128106595131529) (lf 128106595131529)) (lf 15638012073)) (node (node (lf 9887797121270128132100) (lf 1597524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819161231) (lf 14966587440) (lf 12819161231) (lf 12819161231)) (node (lf 44535523123217) (lf 13154648132) (lf 44535523123217) (lf 44535523123217)) (lf 7852679253)) (node (node (lf 12013707411) (lf 8264852997332330070040) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8560036922513145774088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 104464745218086) (lf 6510288921) (lf 6510288921)) (lf 1148555359906676926)) (node (node (lf 86441664369572064459407374) (lf 113261777895476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 1044912086343614476) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 846777896961245234) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 900818886352912436) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 9002812830075578630164) (lf 13893214411) (lf 13893214411)) (lf 13429788191944845590604)) (node (node (lf 43432789811215) (lf 900827139937992756) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381414416) (lf 1044957720237375526) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027448465) (lf 9002776810074652622884) (lf 14027448465) (lf 14027448465)) (lf 17114783987)) (node (node (lf 98966046916740) (lf 83568521330712) (lf 98966046916740) (lf 98966046916740)) (node (lf 532537) (lf 127552476479496) (lf 532537) (lf 532537)) (node (lf 614427) (lf 97867943788586) (lf 614427) (lf 614427)) (lf 3178765)) (node (node (lf 106113677861009) (lf 12885590080) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115624272032) (lf 1062952875548573708) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925315) (lf 9002866893062316474424) (lf 1925315) (lf 1925315)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 16912449620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 90169483231246) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 134153170223166) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 1144019866924613690) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 103365100175396) (lf 130306155323533) (lf 130306155323533)) (lf 1648378493627318350)) (node (node (lf 26939175854093) (lf 9664151568) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 1540191) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 8707691955289546227748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1144052860663513322)) (node (node (lf 84122774184073) (lf 123155906297886) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532782744) (lf 1098966279404814348) (lf 105565532782744) (lf 105565532782744)) (node (lf 8389402717) (lf 828760191729549360) (lf 8389402717) (lf 8389402717)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 9297969747952281223198) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 1062937482922655764) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831)) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 1004380791624548364) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 97867272699952) (lf 113813078204559) (lf 113813078204559)) (lf 130857723298000)) (node (node (lf 114908697043081) (lf 94568200896536) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 81372987424776) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827015) (lf 134151425392676) (lf 1827015) (lf 1827015)) (lf 1139548161054703804)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 765688905688498188) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 129754989428784) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 900812290088566824) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 93468420816916) (lf 128107668906121) (lf 128107668906121)) (lf 7315742795)) (node (node (lf 112711552835723) (lf 16912769148) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465014505614) (lf 950357388916310052) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750395921) (lf 16375873652) (lf 53331750395921) (lf 53331750395921)) (lf 7852564565)) (node (node (lf 1220629) (lf 7379454317788934766616) (lf 1220629) (lf 1220629)) (node (lf 3825524759) (lf 8707628889501600137224) (lf 3825524759) (lf 3825524759)) (node (lf 15101272265) (lf 828755793683021866) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 87421577519247) (lf 139650057355316) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441187619047669808) (lf 6789203536828359393292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 855787295239290930) (lf 876647) (lf 876647)) (lf 3424567))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 828755251310133384) (lf 1008905279020417076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634004080183119200394) (lf 7674674278363839266836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110016824868412175078228012)) (node (node (lf 87420906365067) (lf 1008916280780783688) (lf 87420906365067) (lf 87420906365067)) (node (lf 3959857203) (lf 14966816816) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 103365099257892) (lf 15101206733) (lf 15101206733)) (lf 206715971502168)) (node (node (lf 204823) (lf 8265042148516679974936) (lf 204823) (lf 204823)) (node (lf 35737953542169) (lf 6789041407241773760524) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 101166478721066) (lf 1810643) (lf 1810643)) (lf 3326221)) (node (node (lf 864779649745617040) (lf 112163608428616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 104463000387596) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 114361557975096) (lf 1597603) (lf 1597603)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 127552744914956) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 134152767569976) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 9298023803242437673012) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1098981673104474132) (lf 51132458639373) (lf 51132458639373)) (lf 16980484325)) (node (node (lf 113809185431687) (lf 138551552344148) (lf 113809185431687) (lf 113809185431687)) (node (lf 98968060313746) (lf 1004403883919212594) (lf 98968060313746) (lf 98968060313746)) (node (lf 14027399313) (lf 1098968476816900132) (lf 14027399313) (lf 14027399313)) (lf 1693417238545760312)) (node (node (lf 10671546515) (lf 9371873814539030609944) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 6272559594774731063308) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 1062952877561839658) (lf 2056415) (lf 2056415)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 756691602709479454) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893181639) (lf 9529851918) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 134153572876356) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 8265069192104676802624) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 765703206855852070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958119)) (node (node (lf 44531361882121) (lf 9664364560) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716797751741530132) (lf 720652915320127496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 679959) (lf 936852087592583204) (lf 679959) (lf 679959)) (lf 1711436586065690716)) (node (node (lf 101715094446217) (lf 11274764328) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124557991190806554) (lf 6789140486433576091660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 11945787440) (lf 16980386013) (lf 16980386013)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 9298023791147809767454) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 6567779561946705330196) (lf 57729796874249) (lf 57729796874249)) (lf 7047028777)) (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 9395920908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092566125265038) (lf 855781796473192498) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577896691)) (node (node (lf 936836693155233932) (lf 112160387203096) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702859460773) (lf 10738532360) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 103365233475622) (lf 1777753) (lf 1777753)) (lf 1720444884832075870)) (node (node (lf 10671579275) (lf 123156845821996) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 8560054939110678544396) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 1062957271447273520) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 7379508371979579588652) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 1062930883168043028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943819)) (node (node (lf 774698310208405636) (lf 918841536971112478) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 1004407181514620964) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 91270471270436) (lf 14027448525) (lf 14027448525)) (lf 139104664461493)) (node (node (lf 83418980840614172431630340) (lf 7527082313574408159256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1396149973103722518) (lf 7674674271766769500168) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1007709) (lf 1098971775351783466) (lf 1007709) (lf 1007709)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 688186) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421881) (lf 846777894411108364) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 127555295051826) (lf 1990885) (lf 1990885)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 138552156323916) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 81373390077966) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 15570796648) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 1144013269855010868) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947084) (lf 9003074038853966594068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484269)) (node (node (lf 10671480971) (lf 83572547584016) (lf 10671480971) (lf 10671480971)) (node (lf 133052920774802) (lf 14966734898) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728707) (lf 7010564478907416199204) (lf 1728707) (lf 1728707)) (lf 8523833459)) (node (node (lf 31337759285257) (lf 98966650126366) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 8707529812508821061644) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 8707746001783609655338) (lf 2056395) (lf 2056395)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 9297915704756752678942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 101164599672846) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 134155988795496) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885902347) (lf 810737553325326360) (lf 2885902347) (lf 2885902347)) (node (lf 95119232770189) (lf 9371954901322555981888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 828755800662409258) (lf 1695823) (lf 1695823)) (lf 17114718415)) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 846753704886501384) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 12617809956) (lf 1777875) (lf 1777875)) (lf 139105067245757)) (node (node (lf 119309428007049) (lf 113260972589096) (lf 119309428007049) (lf 119309428007049)) (node (lf 139100905971885) (lf 9002749775282748817420) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 1044936275599491120) (lf 778319) (lf 778319)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1134993975838146590) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 8707601874500905631764) (lf 128107132035271) (lf 128107132035271)) (lf 15638241481)) (node (node (lf 9887797105876965343236) (lf 13691805772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 116009483894820) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 1540256) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 8560027915313891016712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 8707691956389057855526) (lf 5973385241) (lf 5973385241)) (lf 140204310388927)) (node (node (lf 10551960982613777399830) (lf 105565196386356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 828739301008605196) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 15838576688) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326257))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 1144008871808286764) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 846774596413046804) (lf 7181279307) (lf 7181279307)) (lf 9224444023324234301610)) (node (node (lf 918828891447050372) (lf 1144021518340046878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 1099000915631702052) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858284177) (lf 846770199440212004) (lf 114912858284177) (lf 114912858284177)) (lf 134706416615604)) (node (node (lf 810731505810817156) (lf 9371756720948718764056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466997) (lf 7674728314962298044424) (lf 466997) (lf 466997)) (node (lf 1007699) (lf 7010564482205951082538) (lf 1007699) (lf 1007699)) (lf 3227913)) (node (node (lf 106113677910161) (lf 109964048269376) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194305118368) (lf 101164465455116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 1062952878501363768) (lf 1990887) (lf 1990887)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 138552290541646) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 10738581518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 114361960628286) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 105558753935418) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 90170691289124) (lf 130306155323589) (lf 130306155323589)) (lf 9298226494919463764140)) (node (node (lf 7600770206283894702214) (lf 92368640737296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864371) (lf 14966784056) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 846777896021721124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599019)) (node (node (lf 10330573028832560988168) (lf 112160789856286) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565532881064) (lf 765699906978791436) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 9003074050948594499626) (lf 1810525) (lf 1810525)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7379508364282998194206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 738678309751390228) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463)) (node (node (lf 11476770955) (lf 11275624488) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 1004392885984198664) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 1062942981286101034) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906709713)) (node (node (lf 114908697059465) (lf 9372080975723843518480) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 720654014831771656) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 127554355527716) (lf 1728711) (lf 1728711)) (lf 139104664395965)) (node (node (lf 7969822186296669536392) (lf 139649252048936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551150149804) (lf 8560036924712169029644) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827023) (lf 107764756545584) (lf 1827023) (lf 1827023)) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 8265006128515753967656) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 6567806583544469602324) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583335) (lf 1310803) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412305) (lf 13959954512) (lf 53331750412305) (lf 53331750412305)) (lf 68727329415253)) (node (node (lf 12013723795) (lf 9371657641756916432920) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 91268592222216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729161) (lf 127554489745446) (lf 729161) (lf 729161)) (lf 1148553160883421374)) (node (node (lf 88521357615247) (lf 12080283700) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650863194270) (lf 1062926485121531916) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 8707691962986127622194) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522869))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 918833285130829876) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 97866467393556) (lf 13758980235) (lf 13758980235)) (lf 13429788191944845590572)) (node (node (lf 9961376916589078724614) (lf 918841538447507508) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381381648) (lf 122608164356138) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085556937) (lf 93469494558756) (lf 123709085556937) (lf 123709085556937)) (lf 17114783975)) (node (node (lf 98966248267908) (lf 1008889885857628184) (lf 98966248267908) (lf 98966248267908)) (node (lf 3825541145) (lf 129751499767816) (lf 3825541145) (lf 3825541145)) (node (lf 1007643) (lf 846777896424374314) (lf 1007643) (lf 1007643)) (lf 3195149)) (node (node (lf 123705863905425) (lf 123158187999296) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115490054304) (lf 1098981672567603212) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925283) (lf 104465953177656) (lf 1925283) (lf 1925283)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 17046683732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 846770197963816974) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 9002947964452679057476) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 123151745450042) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 855774099891798052) (lf 130305886822541) (lf 130305886822541)) (lf 17114718443)) (node (node (lf 44531361898509) (lf 105562780467216) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 1827004) (lf 31339638464533) (lf 31339638464533)) (node (lf 778329) (lf 9002839860469435924516) (lf 778329) (lf 778329)) (lf 2072701)) (node (node (lf 101715094462601) (lf 138549069316126) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845361676440) (lf 10738565132) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820749) (lf 103366038798384) (lf 6241820749) (lf 6241820749)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 864777994169171998) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 1098966279941685268) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015)) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 116009215295500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532717199) (lf 101165807632432) (lf 131405532717199) (lf 131405532717199)) (lf 15973843152)) (node (node (lf 114909770817677) (lf 98966247473176) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702859493557) (lf 765699906710355976) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023623) (lf 765703199339659302) (lf 2023623) (lf 2023623)) (lf 1139548161054572732)) (node (node (lf 2080595987) (lf 109962706092076) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 6567806579146423091212) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 134153036005424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 8265042157312772997160) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 801722100888240148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763)) (node (node (lf 95117487743109) (lf 16912449603) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782310) (lf 1004400584444756004) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750363153) (lf 747687701318516772) (lf 53331750363153) (lf 53331750363153)) (lf 7852433461)) (node (node (lf 46730922074117) (lf 7527046284777389129752) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228276263) (lf 103363220209672) (lf 4228276263) (lf 4228276263)) (node (lf 15101272217) (lf 103365501911082) (lf 15101272217) (lf 15101272217)) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 12885426234) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028280) (lf 7010564465713276665868) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 1098981675117740082) (lf 843843) (lf 843843)) (lf 3506487))) (node (node (node (lf 79791760605869320014209028) (lf 3506553) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962468516) (lf 7379562419573154644020) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 8707691946493453205524) (lf 1679437) (lf 1679437)) (lf 13429788191944442740780)) (node (node (lf 9731956875) (lf 1135017070347386952) (lf 9731956875) (lf 9731956875)) (node (lf 3959840787) (lf 116011227922480) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 855774093315014692) (lf 123709085556881) (lf 123709085556881)) (lf 206715971502136)) (node (node (lf 253975) (lf 9371846792941266337816) (lf 253975) (lf 253975)) (node (lf 4362543157) (lf 7674485122781442850828) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 855787294702420010) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 1008894837821472912) (lf 113263120072776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 8707745985290935238668) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 127555697705016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 319523) (lf 113263388508236) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9003074034455920082956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 12752224318) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 32438613270539) (lf 8265060178308352278580) (lf 32438613270539) (lf 32438613270539)) (node (lf 59928551661581) (lf 12617678868) (lf 59928551661581) (lf 59928551661581)) (lf 15906676941)) (node (node (lf 10671497359) (lf 1135030264486920288) (lf 10671497359) (lf 10671497359)) (node (lf 133052988022946) (lf 1062972119552196658) (lf 133052988022946) (lf 133052988022946)) (node (lf 15101206673) (lf 11006246948) (lf 15101206673) (lf 15101206673)) (lf 2056315)) (node (node (lf 10671546503) (lf 1008889885857841176) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 666609713886167052) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 1098981674580869162) (lf 1728715) (lf 1728715)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 7379454321087469649950) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 97866064740366) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 129756331606096) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 1008911876090396736) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 11141382182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718415)) (node (node (lf 44533509398541) (lf 123154966773776) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716797751741415444) (lf 6124949611188743929864) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778263) (lf 1044938478649671716) (lf 778263) (lf 778263)) (lf 14020088513050675347548)) (node (node (lf 119307280490633) (lf 105564391079976) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557138605) (lf 846766899294666764) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353229) (lf 103366441500720) (lf 16980353229) (lf 16980353229)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9371810767442782191646) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 6789140490831622602772) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282128667113555558440)) (node (node (lf 42332338626571) (lf 13087801408) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819194023) (lf 9396019212) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 11946688562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 936836693155233928) (lf 113259898847256) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702859460757) (lf 6125057697579801018376) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 1044926379994775590) (lf 6510288981) (lf 6510288981)) (lf 1720444884831944766)) (node (node (lf 86871821664394) (lf 138550008840236) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341883) (lf 8707628891700623392780) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 13153894448) (lf 123709890961569) (lf 123709890961569)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 7527082324569524437036) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 1098959680723877908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787)) (node (node (lf 918813498284261508) (lf 107212987596830) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 1044957720103157796) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858316945) (lf 765702099828031524) (lf 114912858316945) (lf 114912858316945)) (lf 138554908754148)) (node (node (lf 10182981059645083369476) (lf 810731501447970840) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 101164197019656) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 11408900138) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 88521357598865) (lf 15033172026) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691421857) (lf 7674674273965792755724) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876163) (lf 9003074055346641010738) (lf 1876163) (lf 1876163)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 139651667968076) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 765699907113009166) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 15839232108) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 9298167918430513791028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082829) (lf 129752305074196) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301)) (node (node (lf 113810124955787) (lf 684626312090026000) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 1062972119954849848) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 8707664933691781955620) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 10330428896601853558792) (lf 10603675678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 9002677717688710758412) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 107763548586026) (lf 1663131) (lf 1663131)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 9371702681051725103134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 12617629710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 134156257230956) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 10603487262) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 1135030259721961556) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 103365502828586) (lf 44535523139655) (lf 44535523139655)) (lf 16040960233)) (node (node (lf 88520417992845) (lf 7527028265980833103888) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996995749) (lf 8559919828922833928200) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 8707718976887310499876) (lf 1777863) (lf 1777863)) (lf 139105067180221)) (node (node (lf 6789122479188201341064) (lf 11274977320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565801316524) (lf 90169349013516) (lf 105565801316524) (lf 105565801316524)) (node (lf 1040479) (lf 1062950674377408560) (lf 1040479) (lf 1040479)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 7084360464600666636328) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9002749779680795328532) (lf 128107132035269) (lf 128107132035269)) (lf 15638241449)) (node (node (lf 81000834017446539126980612) (lf 13826023502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583339) (lf 122606553661476) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 12751994942) (lf 44535523155985) (lf 44535523155985)) (lf 2007157)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 90169080578056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 101166210285606) (lf 6510288969) (lf 6510288969)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399822) (lf 109963242962996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 103363488645132) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 15972810800) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195187))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 900814489111822380) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 7010564470111323176980) (lf 5167996939) (lf 5167996939)) (lf 1941613)) (node (node (lf 918828891648401540) (lf 810742501865848876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414440) (lf 14966620196) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206735) (lf 7010528450110397169700) (lf 15101206735) (lf 15101206735)) (lf 1135041812513980596)) (node (node (lf 83572884127876) (lf 900803493190123544) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543145) (lf 107761266884616) (lf 4362543145) (lf 4362543145)) (node (lf 679963) (lf 8707664936990316838954) (lf 679963) (lf 679963)) (lf 3293449)) (node (node (lf 123705863954577) (lf 112163071557696) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115624304824) (lf 882808890453426188) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 1098981675520393272) (lf 1892547) (lf 1892547)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 139651802185806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 738668407435853838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 127556100358206) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 1008911876090232890) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 801730904363253796) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1540179) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 7010591500505180471332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 10330573028832560971784) (lf 113260301500446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532881048) (lf 87970325856268) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 129753781469226) (lf 6510321749) (lf 6510321749)) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 810734799982854174) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 765699907515662356) (lf 40136939708425) (lf 40136939708425)) (lf 16577798375)) (node (node (lf 13624254603) (lf 13087604776) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 1004393985495842824) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 1098971778305130538) (lf 131405666967695) (lf 131405666967695)) (lf 130857723298000)) (node (node (lf 114909770817679) (lf 86871619387416) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573461) (lf 78074452492296) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 9003074047650059616292) (lf 2023635) (lf 2023635)) (lf 139104127525053)) (node (node (lf 7969822190145161576584) (lf 98967589650476) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 8707610877302113878028) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 114361826410544) (lf 2089183) (lf 2089183)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 7527172394363048755240) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 8707628896098669903892) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939)) (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 1004393987374891044) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 15570567272) (lf 53331750395977) (lf 53331750395977)) (lf 8389566549)) (node (node (lf 12013756563) (lf 6641584554839210524696) (lf 12013756563) (lf 12013756563)) (node (lf 3825623079) (lf 765686706665242632) (lf 3825623079) (lf 3825623079)) (node (lf 5973286937) (lf 129753513033766) (lf 5973286937) (lf 5973286937)) (lf 9408965512754617893054)) (node (node (lf 105014166282391) (lf 123157382692916) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 1098955282677366796) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 9002839868166017318962) (lf 843877) (lf 843877)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 927840484519788596) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 846777894947979284) (lf 15772278987) (lf 15772278987)) (lf 13429720636300764741676)) (node (node (lf 9961593089371192508422) (lf 107214463991860) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11215908654132547092496) (lf 122607492284464) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027432137) (lf 801730896981262372) (lf 14027432137) (lf 14027432137)) (lf 139654554599654)) (node (node (lf 1237015) (lf 1143997876692008984) (lf 1237015) (lf 1237015)) (node (lf 466985) (lf 134149546344456) (lf 466985) (lf 466985)) (node (lf 104576584825608356753915930) (lf 7010591503803715354666) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244301)) (node (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 12617613324) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8707746009480191049784) (lf 1990851) (lf 1990851)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912811079) (lf 93468018163726) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 114362363281476) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 10939924496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 139646433132602) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 1062939682751217700) (lf 130306960629901) (lf 130306960629901)) (lf 1958123)) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 14161526846) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 101166076067876) (lf 729159) (lf 729159)) (lf 14020088513050675347548)) (node (node (lf 88520954912905) (lf 139648580960286) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 6272631652368769122316) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 855781789896425520) (lf 8389369941) (lf 8389369941)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 86867056214046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57730333745221) (lf 10738630676) (lf 57730333745221) (lf 57730333745221)) (lf 16577781927)) (node (node (lf 11476885643) (lf 13087703092) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674276) (lf 122606285062156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 129753110380592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15973810384)) (node (node (lf 114909770817673) (lf 10201022488) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973625493) (lf 87970057420808) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630359) (lf 846770199574429734) (lf 1630359) (lf 1630359)) (lf 1139548160517701820)) (node (node (lf 3959676955) (lf 112161729380396) (lf 3959676955) (lf 3959676955)) (node (lf 4362592287) (lf 6789167508031340363788) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1540144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 9371846801737359360040) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 828743699055116308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960491)) (node (node (lf 112709673787525) (lf 16913031292) (lf 112709673787525) (lf 112709673787525)) (node (lf 130853293572238) (lf 950360687451242532) (lf 130853293572238) (lf 130853293572238)) (node (lf 12396576851988690042896) (lf 6789149506826970382372) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 68727329169461)) (node (node (lf 46732801155093) (lf 774702704428941336) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228177943) (lf 1044909887320358920) (lf 4228177943) (lf 4228177943)) (node (lf 14564270233) (lf 882798990016774186) (lf 14564270233) (lf 14564270233)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 13422362682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 8707664920497642422284) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 12617924658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 7527136372163099492404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 9002839851673342902292) (lf 59928820162629) (lf 59928820162629)) (lf 16980484331)) (node (node (lf 113809185431691) (lf 1008918479804039244) (lf 113809185431691) (lf 113809185431691)) (node (lf 7718002739) (lf 127558314950704) (lf 7718002739) (lf 7718002739)) (node (lf 14027432081) (lf 882795691481890852) (lf 14027432081) (lf 14027432081)) (lf 206715971371064)) (node (node (lf 10268893331) (lf 8265060162915189489688) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 78074720927756) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 882808892466692138) (lf 2056413) (lf 2056413)) (lf 3293455)) (node (node (lf 1008911880453079192) (lf 13422461000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 107761535320076) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8781713129760258621496) (lf 1876069) (lf 1876069)) (lf 3293511))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 13690896460) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 129751768203276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 13154877508) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 58827831877675) (lf 9371864822732938641460) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947140) (lf 104463537258516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906676909)) (node (node (lf 113810124972175) (lf 1144037463741677664) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089970077883973778) (lf 1098994319501459506) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8265082710607389065360) (lf 6789203550022498926628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523849851)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 6567707499954620760076) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 12617859114) (lf 2056403) (lf 2056403)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 756691604454309918) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 7674674275065304383502) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 134154378182736) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 1135012667535818816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 93469226172458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089199)) (node (node (lf 44533509398537) (lf 138548129792016) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447603) (lf 6272523563778688778248) (lf 103916265447603) (lf 103916265447603)) (node (lf 581655) (lf 1062952877159186468) (lf 581655) (lf 581655)) (lf 1711436585663037532)) (node (node (lf 101715631349897) (lf 109962437656616) (lf 101715631349897) (lf 101715631349897)) (node (lf 139101174472885) (lf 7010501415318493364236) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553499295948) (lf 855785088431358000) (lf 138553499295948) (lf 138553499295948)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 8265060166213724373022) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 846766899831537684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257865)) (node (node (lf 42334217707533) (lf 13423370312) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983951) (lf 950349691261059092) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 12349341752) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 936836693155217544) (lf 10201235480) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322458773) (lf 738665108900970504) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 11140464678) (lf 5973385289) (lf 5973385289)) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 9002776796880513089548) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890896033) (lf 15570108464) (lf 123709890896033) (lf 123709890896033)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 810742496564248620) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9932505108) (lf 1663051) (lf 1663051)) (lf 16846250155)) (node (node (lf 7527046280383705464964) (lf 1008913529518686238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 1062972118612672548) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 6567806592340562624548) (lf 123709085573321) (lf 123709085573321)) (lf 1135041812513980596)) (node (node (lf 99516071190675) (lf 8264952076524132401176) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 12617580552) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 6789203553321033809962) (lf 778315) (lf 778315)) (lf 3178761)) (node (node (lf 106113677910169) (lf 16912449594) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389089) (lf 8707691942095406694412) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876131) (lf 129754318340146) (lf 1876131) (lf 1876131)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 13825114190) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 87970460073998) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 15973449838) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 9371954894725486215220) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 134150351650836) (lf 112713566560397) (lf 112713566560397)) (lf 130307497500845)) (node (node (lf 10671480967) (lf 9371630615761105649680) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 1098994319904112696) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 9002812838871671652388) (lf 1728659) (lf 1728659)) (lf 17114833147)) (node (node (lf 10330573028832560988180) (lf 105563719991326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 81373255860236) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 114360618450986) (lf 2056347) (lf 2056347)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 774706001218994206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 7674728318260832927758) (lf 1646665) (lf 1646665)) (lf 7449927719)) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1144037459110920276) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 882798996190953514) (lf 61028331806735) (lf 61028331806735)) (lf 16040960209)) (node (node (lf 114908697059469) (lf 7600833256674315042832) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460787) (lf 8707493781512778776584) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023641) (lf 104464611000356) (lf 2023641) (lf 2023641)) (lf 139104664527069)) (node (node (lf 7969714099905612644488) (lf 123156577386536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351550132) (lf 6272640659568023879692) (lf 138551351550132) (lf 138551351550132)) (node (lf 778271) (lf 1098979471933243440) (lf 778271) (lf 778271)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 810740297540993064) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 90169885884436) (lf 114912455598217) (lf 114912455598217)) (lf 128108474212521)) (node (node (lf 9887797121270329483274) (lf 1335380) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040419471) (lf 122606956314666) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 936856485370658884) (lf 53331750412361) (lf 53331750412361)) (lf 8389566579)) (node (node (lf 10403094675) (lf 711652309645639704) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 747672308155727880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794713) (lf 12617826342) (lf 794713) (lf 794713)) (lf 1148555360443547838)) (node (node (lf 10551960982613777367054) (lf 112162266251316) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 882782497342357516) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 16375513136) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227955))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 1008900880974118956) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 8707664924895688933396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68726792233005)) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 1369121227708629008) (lf 122606686961702) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573265) (lf 8707628904894762926116) (lf 123709085573265) (lf 123709085573265)) (lf 138554908639412)) (node (node (lf 98966248267922) (lf 918817891968040984) (lf 98966248267922) (lf 98966248267922)) (node (lf 4362543129) (lf 114358336749576) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 9002812842170206535722) (lf 1007691) (lf 1007691)) (lf 3326217)) (node (node (lf 123708011454623) (lf 113262583201856) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624304800) (lf 1044938477039058956) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990891) (lf 12617973816) (lf 1990891) (lf 1990891)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 15033172052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 846766899428884494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 129755123646526) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 1135012667535654970) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 828752502127525924) (lf 121510062301325) (lf 121510062301325)) (lf 1648386740300103782)) (node (node (lf 9346855575561) (lf 98965710602256) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 1728700) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8560118002699601379364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 88520954929301) (lf 10603888670) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716906541208) (lf 1062937482385784844) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321741) (lf 134151828045866) (lf 6510321741) (lf 6510321741)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 8264952079822667284510) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 87970862727188) (lf 57729259986953) (lf 57729259986953)) (lf 15638257863)) (node (node (lf 10403045515) (lf 11544059948) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 122604673695752) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717255) (lf 11409817642) (lf 131405532717255) (lf 131405532717255)) (lf 15973843176)) (node (node (lf 88520417976457) (lf 92369177608216) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916265447589) (lf 7674512142180183867400) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728663) (lf 129753378816036) (lf 1728663) (lf 1728663)) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 11543199788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592315) (lf 91268860657676) (lf 4362592315) (lf 4362592315)) (node (lf 1826975) (lf 127555966140464) (lf 1826975) (lf 1826975)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128485) (lf 7600959370658021179432) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 9002776801278559600660) (lf 128107132035209) (lf 128107132035209)) (lf 8255283307)) (node (node (lf 112709673787531) (lf 15033983072) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583311) (lf 122606552743972) (lf 16040583311) (lf 16040583311)) (node (lf 44535388905489) (lf 15839002732) (lf 44535388905489) (lf 44535388905489)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 7084306412609045069848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228325415) (lf 846770197561163784) (lf 4228325415) (lf 4228325415)) (node (lf 729113) (lf 801734195516145706) (lf 729113) (lf 729113)) (lf 3162371)) (node (node (lf 105014166282383) (lf 138550545711156) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 9395634188) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 101167015591986) (lf 876645) (lf 876645)) (lf 3408183))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 98961684119604) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 7010591491709087449108) (lf 13893197963) (lf 13893197963)) (lf 13429788191944845393964)) (node (node (lf 9961593097067841052678) (lf 918844288233209928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1466419) (lf 122607894986800) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 828752495148138532) (lf 114912724066449) (lf 114912724066449)) (lf 7852597305)) (node (node (lf 2080579607) (lf 900803493995544600) (lf 2080579607) (lf 2080579607)) (node (lf 466969) (lf 720654015100207116) (lf 466969) (lf 466969)) (node (lf 1827037) (lf 8707691958588081111082) (lf 1827037) (lf 1827037)) (lf 3293453)) (node (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (node (lf 614467) (lf 8707718963693170966540) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 107764488110136) (lf 1990819) (lf 1990819)) (lf 3260741)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912860231) (lf 828740400520232974) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 127556503011396) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 13087408144) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 1144037459110920250) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 1098968479770247204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439)) (node (node (lf 44533509398543) (lf 112159850332176) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 14966833214) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 855787294299766820) (lf 729111) (lf 729111)) (lf 1711436586065756268)) (node (node (lf 101715631349909) (lf 94569274638376) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 738667307924226060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 1062947375842476080) (lf 8389369933) (lf 8389369933)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1144001175226892318) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 6272631656766815633428) (lf 48933166948361) (lf 48933166948361)) (lf 15503777959)) (node (node (lf 13624500363) (lf 1335354) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 1004392886252634124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 134151156957232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15839592656)) (node (node (lf 720655664502898824) (lf 105563317338136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025317) (lf 882793497022201864) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023575) (lf 8707628905994274553894) (lf 2023575) (lf 2023575)) (lf 1139544861982818492)) (node (node (lf 3959644171) (lf 113261241024556) (lf 3959644171) (lf 3959644171)) (node (lf 8523358271) (lf 846770197829599244) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 12751192112) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 7600977385056530694184) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 103364025516052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059)) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (node (lf 130854635782286) (lf 1004403882979688484) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858317001) (lf 846768000416923684) (lf 114912858317001) (lf 114912858317001)) (lf 112434676543674628493180980)) (node (node (lf 10182836929063844724740) (lf 8264916047727113371672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1396149973103820822) (lf 9127198728) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 778333) (lf 1044928579018031146) (lf 778333) (lf 778333)) (lf 3285391)) (node (node (lf 8191210140627843104910) (lf 13690830906) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 9002812825677532119052) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 8707718984583891894322) (lf 1892581) (lf 1892581)) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 7600923348458071916596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 101165002326036) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093)) (node (node (lf 87420906365063) (lf 1135019269370642508) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319405306755432466) (lf 1826864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101206729) (lf 1044925280483147812) (lf 15101206729) (lf 15101206729)) (lf 1693417238545760312)) (node (node (lf 10671562903) (lf 9371864807339775852568) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 720657313635139596) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 936852087995236394) (lf 1810587) (lf 1810587)) (lf 3440913)) (node (node (lf 1008911880453079184) (lf 123158724870216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 114358605185036) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9003074058645175894072) (lf 7315726437) (lf 7315726437)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p28226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c71d86db1dad3c4e2d485990e0e3c4a7c7c18f1d8e1bf27c6c88710e93e2e3848f898dae1c8272ace5503953d9e2da8f669f0f142436a85169d9f072c76883de87bb3b3c1ee4f85811e39b27c1c5b11ead3e0673488749eff021403e80249efb1b6c37e4f7b837a3de276cc5a90a9e166476c4f7986be0e7c3eb87e1910e1f823eac8910fa93dde37e8eab9d561f527bacf0910e5209e44888270a513dce37886f30bf53dc61de8ed39da63cba7b7c2f706bd3db62b98f009ed716c427f85590b951fbe3f887ee902f21ac40b4f698d1213f42524f678e1e1d3a7b2c06d03253d8e35387509ec30dc41ed4f418b5e0f247a04f5f8dae1bf2723c36b1c8d3d761d3838b07e53d6e2d885050ba53d2e2d68f4a9eb316a438683c51e253d5e28285d09eab0edc1ed4f538b46173a7a8c4f109853d3e3838f009e9b168427c85ca9e970f143a24ccf8802333a7a4c61904593d063838f411c713d1e2a684db0b793bf677e8177108e072c3d0c7f10f413d162d084fb0b991f6643c87d89e8721043c7c8790f1d3c464488f109e83394c7804f3f8e1a3cea421c7e70fda224442287971086072c2b285be9e7b3b4c0e54f3b877e3bee77d8f049d9f3b3c4474f398d4a12f279bc5b5079e07742c7874e9e6b05e41e18f349e2b3c543cb4f358aa216a40de8f2903953cce38b87150bf53cc6021816b003603aa365c50d0e2a1b2a797c17b1dd53cb642288429e5705e40c74f299cb2063a793c1771dd5027e2da83d10d4e1d4a04ec09d0012027a792c5b507a21d3a791c36f07b53c8617c8ddc9e3f1a9c3a64f1d8e121c8278dc2f91bb11a6e34d869f0bf53c662d48e3b107a22443cb8e389e2f16b47894f15912220f2788c5ad1e213c4e2df883d11223c4644787449e1f070c07c81da9dbf152c2848ede8fbb1fc43ee4f0d9c760f6c770c843108a1fb240fcee1103d3c2e41e8f099122223a783c5a50d121cf2782c5ad077e1d12781c83d1c753c062d683c90e893bfe1e08eda9dfb15442df4efb911e224477cc7e707b53bde1e085991db53bd60de87091de716bc0bd82f907860e7c3f088870f32072a778c3bf1db53bbe21184629ddb221c4424eeb8b5e0ee40de81ca9dd3208c422888b0e413b9e40f8801910e2002772c7211cce38ea771c8851dc3221c4494edf8a2e063c76ec81f110e1e3276dc5ad0e0e3b34442888711261d1276cc7210b7e399e73388848f3f21143cf4ed78dfa3b56421884510f53b4e1ed8ed18f2e3b3e44887e69d9b1c1c3904ecb8386077210cc03904311ebe1c28557032518fe03a87af10fe1d9a31ec63f0c7a1502032c20d0c7e019275fc20f1d7d3b2602180ea9d8f21ec762c8450f253b0e3e282ee9d83083c05982af05213afe32f80b305660a42076c7310c361a4a074c0e9001603b219ac21106693af632e8eba9ce314b42978e70866b054419a83089d77029c1454eb987ea1214204432b84220cac18447f990761fe224ece9f0f451246248849d0b213ade021816a9d6b0fd4288840690c71e9443182ec9d6705441814e33842238ca758c0a302320322757c6810bf50196032823c9cdf012c7374ead8f8e215643888548ee722043b94eab912221ca3abc757000d3aa6438885e9d4f3a64179441787f2126c20b4ea587ea1834288840890df082c024834104651e560c987658eca1e523b0c58b0949059636f81650e7f1d8443747398e7215f439f486d87f2105a3fbc3f508121b7c3fb886710d93a8e431885c8ebf05343fb875f0f0e0ddc0b14ea18416011415a822a8eb3196c10387589d031dcc431c8810f891d6605284850eb11ee61058e808eb319d442d87590f720a2a3b1c76310c53a7e43f87ae9d3b082c026862504611ece3dc87590f860d9c176475d8eba1eca427c5dd0ec6213a74dc65b05113a663d7887f0f853a161058e848f7722043dd4e978f9a1dc274ac3f9009a1894209478987f2013431284148ec31d843c447cd90fe1ee2254c7b111021f32251c4a90af6128a749c0d11d2321843bbc83b0eed3a3e3ba8e8d90e21fd2184c6c506113a2e105804d0c4a08ba744c85f0f4f21c43d34e878cd202fc1484e858c461b14184800d0465212e3ae884b0bb93a0e33a87b910fe216a740c303060a00342f182329cff081c02a82369cfb22443cb4e7b8a521e6c43c882a990334941908c809cf3014431682369cef02fc2c84e758d8a18543724e7390ee21e43f54e718b6217243a6858b097920164358804969709341208b4a9cbf16cc72f430b84220c2a232c1c30049117e232852d08bd39be1fc8621082d198e33186610b2139b62ae81b49cd720fc734c887103d399e443883e9ccb11a42444e6383ea263a292c5250e8939862d9842308e2137c25f4e5f8846130a279c5b109e616842e54e5d8b5e155c0bb8385039e396e0c98e598f2e22443c54e578b5e06f438681cd1cab1d14729c79f108a22620dbc6690b2106b60db85310359394605e82909c9f196c3394e4d8c52197434c4e4b86f60f6a724c367076e391e17c835e9c8b14ec2978e4381261182720c2f9064538fe2ab83770df938f61de8e388abf02341c9451b8a12146c2af85169c7716a42a285950b7d38e60bd81ca9c6f165c2d484d90b7715442dd4e35816202d42c845f38be6178402482329c6705441834e3184060862717c04301c9) (ReplayFast.packedGroup 6 0x1c343a244bb8cc612ec23c504186ee1c0281fc423097d40be200902ea07b05e41bb8192a077106c25950398082104281bc0910ca2051c0a2845f008e1c7605780ea8d731d0c37c871d0d2a190433686b8a06b0424260503382120512818c6a9098140be2ca86d51c7639ae7358512a05b1cb42c8502b901a2082814c5151cd220fc2de4801888a2004243502786ee063a812c7070e89408e2c684c4a02b3e0428950138b461742377c47109791ba637785e30dd13fde36a859d1fdb3e6428b4fab8a96142436a859d1c7e21cc43a88271cd210d428945718ae212ca7d1c18302ad3d4621b88269e8f20dc7f64f39816603aa3c0c7570f013b9633282909d771b5471f4eb9809a18941194e9b9cfa20f417f4e798e1e1d32731c469096115be243856f0e45395e02584129c83185c2074b4b8f561ddc069489186e6404a443c5ab202922062cc8ee4908716a442147f78c1a1fda3afc3130ebd21fe2ae8ff690f306f47d1487786e23eaa438c54f1eb121ae14f875890d30d9c7204867878e395a432c4e91e7121762d98f5090b316a47a342198c220862426c2051d7521263048eb8908b092c5a5483b84a239e23f8c2071d35170e0f48e62839b16bc0e642ff8b52170a104c20905fd08de10282368517081c145428d840e0a32144c207051110161fa8404880f0fd4203440987ea102228cc5090a3112ce2d584b28a2f142428b45138a12144a2e0c5a90b811d162d6874483a316bc0e841c98b5e07220e7c5af039d1d0e2d687428e9316b43a444b18b5612c210dc2030435085e10182168fa71fc43e9482f908a20ba3fec8450ff9001e43880068f0b21c43c2476b90e21daa3f9c8810fe51e0e44087828f4b22043d2483991022172406c86b1019201e43c8806906f21e443b482b910e20aa405c887101520b6448882c8fbf22443ef47e58fca21a241ac7e510b11fee3f287fa884320ec210481b9076206a3bec83b0ef91db641d876c8f0f219c3c345dd90fe17723abc87f0ead20ce43f88648ef721fc3bd45dd90921772418c84d0bb915d641b8574905f20e42ba482d906615d2415c8350ae914a64168528905320c42944807905614a23fec82f0a511d6e414852888df201c23744218ffa1082003c75b000d3e6e38681bd1f3540860bd81cb8b5e072a80fc5510b7b16a42de501d80360c1a80dc17f03b91d1e2d687469c7b16bc71e4f458b623d1280cc70f1ec53b2e2db8ecaa02f07dc7c14eb384223aca7a9c5b51ea53a9601b8ea49d7b081c75e430984220c22742c3331d0908ce10582328463082c118440f87f2103a20ac3f9082939461078e5082af143c0ab422d841608b2117c20b045d08ae105822a847b083411e45d18b6217422e7c5b10b9d17362d885cc8b9716c42e5447987fa11e2208c3f90821104e1fc8412897f16cc25f45d38b62174a216c3fb08590a461078290898316cc26044bd8b6612f2261c5b3098513162d984c48eab16d43aa474d8b6a1d323a8c5b50ea10c1e108830686070844181430584220c120f0c5b703c1076e2db81da83bb16dc0ee41df8b6e077a3a7c5b50e9d1d4e2da87528d971bc43654e87841e3a1a279c55909e5078e2db81e2a02b07242b884b2a02705e42ddc5510b52064c7a185ba8f2b15443ca8e3aa02311c425247958f2a211a807cf750df9403601d8094a01704f404e48858b321c1c442500982f20d8a803c67d1ee5401631a86529a270c7c1908d12a0071f843cc4f0f8b6e3c3a800c06907fe1172754c1791dbd1fd633a8ea90fe93ffe445880f908a203a7fec82311153d362d88f4c9ff7106c73284471003200440540f981f203fc01245bf8b5216fa7fcc5a91dae16fa7fbc503011e06bc29e8462910b153c4424ff58e123b627d1c1771f451e4e2ab838700e2190c3c981929fe707a40d84ff18a921b54442c6fd10ea221c44287209fdf21d437c4fed8aae1c027f5c5af02ee072a7a4c20b1e913fa638987110bf5200e43c88029fc71a0c7f14fe78fd60f6a7f2c5a31ead3f8e33e85fa9fc3168c7b54fbd8e1e3ef27efc70f1e3d3f763878fcc9fb71b84371869a9fb31c0478888729faf16c47a94fcd8b6a1a9c7e64f1f8b6a3c7a3e7c8710f9d3f563448738911f22444478f4b8e1a3d2a7e9c1e502fe16dc082814503b601f404281c108c93f460f2817f0b6e041c27881db0b1a1aa42604f578b6207b47ab4fcf8b6a1a943a6853b02123d4278bc54f0e1a0f1c78b4fcd87a21d427e5c5b70afe0f440ee4fc990221ffa7e3c0dd0049145628485149f8b16dc2d1855b03d2173a7d2c5b10b9e172c28281f89d9f16bc76747939f4a1e4a3cbc8910f2e38e277ec5af1df93f0e0478fc18a0605127dfc06b032538e62d783c91c713ef61da8f629f77190c7dcc3750e013ede1c981ac9e73108c79c4fb58aba023c0a38145015e03ac02380431f67117429e81ae9f63319c0cf8db0904721144114811912220420cac03b01c506360ca851f03193d8e2da8f629f5f1e3c3f54fad8a3e0d8a037c6430aa601bc20d84d108913eae1df83da9f53169434487369f4f169439b4fa5908a21ec3804e5f89d2397a7d1c7091f353cf62d78f3c9f433b347cfc6fd1f1b3e344424f9d877205dc1ed8ed11dd53e6e1e38e558b5a39527c7c5571f1d3e667c086fc9f2f1c1c7cac6d71db13e4e23885909f23)) (q (ReplayFast.packedGroup 6 0x30ee3748c3aa2df0e3c1c4916f0a12152483b911b139e24ec4e6859b080205e48bf85a313ae1b542898e6910ea38fa8bfd077139a174480b9121098e245c4e8806d0b56106c41387ff088d45f636a8f98a2f71a9c35b511b8b42446a8bcc55922ef14042e950538b56106c829517588d220aa8b9c68b0e7145c627d85d0a2df0e244e950758aae41d28b6c4010daa388a8b5c4011f333e642894e4782f6391a863c15d218d45a63cf87daa2cf0e3c1c4816ea2cb1b5c7fa4e478786391a607c599181d458e1e683ee9dd33ba428b51618cde1c8a8afc6510a06117a8aec5310b9d303e36b8c0e910b1b5c442515b8b3221c28acc68b0585454e8a9915b22b2356a8adc29505422efa8acc29b1799454e67c915319d5455e14a82a31b05455614e8db8a2a70a5c5d251518bd61baa8a7c049229b188c1194cc38786330a8a3c54f228d1d962848519103a209473488270eca21d40c884370dfd452e34582bc9e5305dc7948feaa1eb012c436451b80da16ea28cc5090a3614648a581910f161d94413887d21e9452e21a8441104e21cc37f51498ac616fa8a3c5490aae2612229c59b0a2d112e229844b0a8118d631b86350a81450e8a184bea28b153c2ab855312f1450e16b84bca283202c24550ed8c2a43b289fc207052a086289ece111bba0c5c695513b9e2216f289cc61f056e08ca754c59b1d5144de0bc8e46a26b3d0c2df51338a9244c62cd86db1fd914562008514a25f3ff4766512d8e0e1b5c780512b8dae403e383900f0e8944a637e91279daa16f2892c0f11665431e2ce90c6a2471004815512189da174288fc5650ac639523eec7dd113544762a48ff6a23713e42e85119878a391a88bc5590b9d3e7e71f8f759eea3d2a447c88f1105303e7cf8f8a8f771eec3e24b778daa152437e4b3396ee2ccc0908c0e90870ef40bd884307b544563c7903ca2271b8c39c51118ec619d282ccfe10b4613e434490591e0d3c46788883ca21f3c5487941738b4a1a2424f416f82e600340b743238a2e20943e98322a18f05e436e90c6a21b1b543904e599cb241e2237c84b08dd43b63098738a1a70444262495d937225740fb81ef122a262449c89c10a96434c7f089bb00da43b2885c41b137e442627691078d521af2869c9c50daa16742a5898902ee24541bb8edf02ba26d486989b6a20b1c1c78050d386ee05dc1e190790f3620dc3c787d90dfe40f47df90d306c619040349101133d431e1b48ede9e6b15ec2e5495d937225748634a6f86fe3e424aec9c3138216544ae8989136e21c47ee89c692bb24e44ae89c113860ddc45c88b7038e07ec08a8a6f0e1e26dc83c8f351cfa057441e89b521e60e9c2638f07137a132c4df86a50e9a401c35d510389c61aea880c23504fd3efe1c38fbea1a70d941c490d30325436636690d8a1ff38ec7b6cf6d107943f627184c0a1f70ff42c850f98daa3b6287bc6a70ea543d621986fea1e716542de50f18d4a12f2877cf151c7543b681e878b21d739f483c89b6a1d3394c3a350e78daa4112872ce7d20f1438e799874ca1c338ec86fc3c3037a20f473e90208f2f05dc0ae8369031e3b7c3c585650f2d38e63ed87d90f3e225471c50dd808a08ca781c23904f129be4e08a6f1e05436e86a8e3aa1b320dc71f50d78c361baa537cf091cfa29bc71c89c6a1ab3b5471f4ed79dae38ea863d0c71381434e035899ea1a301ac1c385baa18f431c4e250cf90621fe420250cd9d1e1012865c0f103910d86420878f107a1f540bc818f032605640348360a18f431c49c50c99dda1674390506f837a41ba863c9c3218b38ec42088371d750d861a6827f05ee08d41b04a6f922a07ac4c4495f84aa36c24aec95f12ba1544537495f8a9615144af4f8f82f23e3a448c06b1121430e3fd87aca18337142888c66a17f1874209410d838604340ed50bd885a150285dc6e91c2142e60bd8f9aa16f03c481d502b8b3639948158512a16342c428950b59dda1d6a859c709105942c67348fee8ffb1ff443d50af82f63d3c856c807112941ee83d81c8a1571b5c70850a98c42103a853c17b039142963d0887ca14721ec850cf2d0b7d30460788c10a13f02bc071509d906e1bf284dc423097942661b586fca12f3cb42e050078d06401a84ac52f0a7e06ba849c68909fa1afa848c0470821423e29f81b09cc7106c73150298b2a151426a84012051423620a861d0949422e085810f0049422627184712061421e32186f8a10b1aa442e5083811a06b2840c6510a06117c140804b20ff18944364e75869239d41a9507d82fe06d283dc527096541e61e181bd204141de2ac84ff0ba541d6036903ca0e714ec262507181e2219a837c3c71fd541b60238412a0d71aa425e50698f1e221a833c53f03b940fe274903ea0cb149c0c94f258e1e3c92831c05b012d418640b879ca0bf057476f505d9fd2164282dc0410076128a82cc58b094a415e24f80470829415602180e29dbb3b740c64f6d9cfa3c2471ccf6d1c71414e294880508913e3e1bf86db02ba3e3a828c6290caa17fc32286751072214a35cc707100e1ff444a888910f61ae2827c7070e853c067808f751c7d4136284846308be10641ff875b1cd2144a763d03d1d8e4102825c01b02d541263b2889a9dcf3b9c2895047900e221e3cd8815110d411681e8ec71c7d410e7b9874c8cc7) (ReplayFast.packedGroup 6 0x485632e82ef24271eec145520f80aa483a908c2ef1d020332907c62d1d330bbc74c8236a41b17542ec8674a41701d4904c7fb0edd481e052828aa2df0f2c8b74f458ab607cc7a24e9b81e2134c74d81cca40b106c26784b2a2df07ac8b7519f807604ac8cf520386360c4467a5201a4020c6c1888d0ca403346418a8dd2a3ff30f4650831b198d41762d2905ca3fb114430b8041082947ee047887f035e192c29e886d08b947e62a684cf0b7902de0a780b70049465e2a69196a3ef153417f51f5979a33e41538db8a3e7010430b8451082547c6155804501d546c615691ae969f06441f64b45969e095c126826316892d3e8d8825d048e2d3a8f7d1ef1b7946c68d88b46a3df34ac1508bf4a3db00340724d259b02349414a8db6a3d71a9428386bea3d3091c1268cf8a3cf007c00880eaa3cb187c11751e387120fb28f0c39d1b0d477e0f381dca21f15148875127a24e1bfa8eec4e10b95476e0fa8fd6a3b3188c11651d79232031c4ef51d5808a08aa8e9c191072d47460598ee4a39f199476051cd85f2375a6bacd15052a35d28e5c29505320a5c6838dd30a362f628e4ce3520a920966d18db106260c441878dcf18ce453c68247d38416083c6794325904a1f4c1924d3599e234d414c8d02a38f2eac69a82a51a05471618b8c8ea38734145d682a51a6d47061ce8cb6a37f331c8dec30f194146ee6f9830f1a5d46e67438665236f39442c851b599e60c5c1518d970e6236526c4cd891b7e0a5414c82971a5e385c28d8bf8a367449c38051b184a2336a6eac3c31bc131c66388dd51b3e0a546864dd585320a7467a4d0f803605c2638cd6d1aae0a8c6734c439baa31c4687831f188531c618e831b18e137566ea8c690642341a6f1cdd71bd21bdc6f151af8c3e08b28d6c04302e146ae2cc91a98a9e16fa8d3c52f013d46963a887530de63cca8d1c5970b7946861e780f88ad315a4403519f815e03928cec0b301c9466e2a884db00da0bfc7a1903c896b1afc25a86b6a3330834105827c89d3138c274511f82f6153c1e4911f1edb3db42df5141a28220fa8cbc5990b7946563ce88170f3616bc078841b100e15a425951938aae063a89cc6c521b7186c3734ff9860a1b24363874e9f1f140c32884629daf11dc01244658986130429e858d03c503e68c380f9030b461c0f081df030a11924b2c0fb02020092418c08700fe009228dc045227106467c78191071225944ea44e98d4a11c435e84bd0c92193429d90e288d7136c28d442189d21a9435e40538ad211a423588271062014c2104ebb8aa216fa4b2c9650712436a4b2c9651c76210441b8ebb1ff23e3c1c489d692d302440a249678c8a20d43d6496587123fe47c78191071e0d944b3896512d2451c36a8ed6a2ff07ac8bf4ff987120e3c7c78ff91275464632886bca31f1c3489d4ff99f1e06441c48ff913a943be24f858b1f513fe61c48ff921b73e3c4e94ff9a1b61b347c783891ff227642ca887113913fe68c783cf131643bc7fc518f917a22ec3878f670ea21bc48c790070e71463e1f489c9060a3334662835b073a32941648cb699db0a8c6764ff9a0f227227c7cf8f1ff20d947c8518d8bde1baa8afc09122bd3fe67fc83e323170f9c665518982f644627fcc38f128e05e47fc8a1b13c644667a587dd22313fe67fc8f670de20e244f1830505f233141f48ddc9ff30e3c0c891471f1e0d9450c86d70b323fe28c3c1c1030607728c2d0c30809460e28181469f4707047d15175878605ec72381bd0fb61e7c0e84f8f83220e3c4a481911f1e285a8b8d16913c943a632280750eda215a81bc503206d42ae01d80e48f2f1a2c39e4191a1d20d941c7819103de42ac3cb8935132e26742ab81790db605742d68edf0eca166c4c884f313251e5e8b491710f2e24f28b8c6db13c51e5e2ab817b0b5e45c40ae87971dbe1d942cd8a0309e628328b8c9e322d3391c8b49078a15743a41b28389071e06441f483e703de45c437490ab1336252c50c85af0aae05e436d815d1dbe1d942cd8a0109e6282a874c389071e06441f381f703de24ec4c58179122e45d434a86a713b20f2487481cf01e21aa44e8517593a614242d7918513b21d4c3a8852f0a762724382870f1e9a460c83c81bd13ae273c4e887990b3a45d28c2d0b91391460e27686a5097a46062c58750a2e3168c7b3870f0de2435e39d90d70e7945be08281dea2d716848b84fed8a923fb24bbc5490aa625da0c8c19122de0e3c1b289470a921b6c83b911b1282250c2cd916aa2ff0f2c8b3c10503c1445661d85cf220b14bc2988f369d531ff43804c3b8afe15f41e790670f1b0f3c3a74191a2de0e240c8878d0af615fc2d186e914321b5c83b89fd2236281c61d84190836283c2768ea91246135c7134c3ba0ee27f488d8a071876248c28285d30a5a3aa450784c91c4d3aa625f84bd020e1a944cb9105143530ee83b89fd2236281c26b8c3b141e13b47134c3b93fa01b426b84691876205425980ef01e2265c1e581de9877155c88a478da0ee27f488d8a070aae17442e790172242131c2988923141e01b420d84690f1a12cc88a88148f1b03bc07889970a330f2c0f04191a23641dc8b783650db605740c88ea913f106468b7815d0db6155c8b3838906ca30ec2d19017224205e48bf806d03221e347348518a2ff155c49085ab0ec9))) (q (q (ReplayFast.packedGroup 6 0x3a1c2c853158cbe0a42989c20b041e0aea988c3c307922a7a987c23b0bf54c3671f90a5a14a41e27c3c5491f0d4c2e11c827ca61303c4259530780b60252982c5e10bde1b92981c621008e21b2980c17721954bfe9008c7b18960c3c63750b38b5e42ca97ec4cb234542060489080a5f70dac89552f98c3e08ca97bc0b301cd4bd63118230a5e713c426052f186ee20dc3ec8e3f06be1b3417b834c84331a9410c52ef879a381272cce5925254bb6387873ca5d713c481ac6a920694ba626b841b2589410e70183e919b11c0e321859b08021c0a210c0b905c1086610c84210b1611d432590429cd7153c2cb86db1cd54b5e96b8882a5cf0a5465044bb897643da8b0c70922c147ae8f586b6a5cb0f3487b52e3878e198a970c66f018e122a96fc3cd07d94b7638684d922754b6e21180fca5b3100470e4e6b89aa100473585bca5af3c24812513186fe44c296ac4d923453dde1b58f76a31b17848c652d38aae064c38080690c8209fa968c5971d754b3e1e3918ea59b3e3437d52cb82ee3e6a51fc3bf076e28fa964c3db1e7a1fa42b992c79dda3e22777c55909ce3bba962c46901e2072483084b2a57f0f0495f92bd9cfa3c2495e52c1877a05dc1c290451c7e21cc43e8e7d0fde4b02961c3c11e7a15cc77d52c1839e04741ef52bf870a3be295ec3c125771d142b98fea954f155c1c2870095072a0c36b86d515012a0e54186db154d4ae614885e104654ade1fd850b0a814ad695a84cb13f5035606a80db00494ad626484d514211c0e2a487029a6b37dc700848517d5114e69a845305460a546c944539b920a746b14325864a114a959cbd50a222e126aecd5d054a0a5c6c54d5d9b860a7c6ae52b18bc217a432952af8a5614dc0d8508f8a5e423a819c4f12065387e20086431c3d4ab65b48e1504ba34ba955cb8b17020a8c5c252a99d0e0b7c354869d08f14a3e2888c5ea517023c947928aa54f118c22e861710d94a9602d803b01313df62a48f7ca547224c3f0839ea02b14242cd882a9dcf233c468802480f73b9c222407980f2000403d4703a02a1c0a859c1bd21653dde7bb8e46a5430e34841529f843a4a761a983490d8a0c2a94dc181010606ba7ccc5530b36100436d8f98a5330eec94c515d83be07842bf915ca533166c76dc6d51db54a5e2cf840122f944c62ab815d226125a62818968a52b16b478488270ad61d122e6c4ef0b9a14b429884bf0b1a076a28ac59b0a29487e153921ea41f093490751d7a3ae26da779c1bd1de54a4e2ab8fbea08b155c822502f8a9a40ba763c5571d8d02ee2bd80ba91031b7444052258aae4a4a51dc3bf147547c614b9206a3bf0e948f151dd863e48928aac29522a941062ab9040a07b155c81e51db8b4247728a7c17f23bd25de05991f090cb155c4bb42198b6a2192101c203043121260198848a22b156c8ed4f3383de44521a3c347229d3b5e38683bb0e89130e26184c108563b5a25dc6f30de23ccc34d8750817702ec25d5271a4e20d4a949c3770dfd4a461e69018a51f17b42f28b450ca53ba636e8ee8a51b0e2c1f5527d821212fa63ec3a507e531361e683f096bb310c63e830f18992d462c7873c968b140c93e4845968a2d744228ce104aa2d42945c3f907f61574230528987520fca823c41b01e2411a943c011003e038c075928589fa05ca941d2811aee0a8c6ac5281852a0a746d64e438aba0fe41fd86511c8549fe271817387f20ff40b951418b2e132c234914121e549f61fc83fb011e157422e527b89e2464a93cc3f907fa169434484a6a3f715748fd527797962f9c14c8bbca3270ff41fd90f0a21f1a2c1d5873896bb2d145ae8cff048a35120e5d10f03953aae0ae8c688e4f3aac7234477870a464a07ec0fd08ee12fa330c6330cc217ea38fc71f0ac61c9a93ac55b1ea5429e41e8e7d214d49ce2b185731df93dd62ab8f75208149c61a486c50dc92b8657c8ae115e53c0e26789ea882f011c30e841680ff01fc781526f8d461a742fd526d85a609fa74cc0551d3120ee102883aa4d704e40715269841e0a442f8802495c30a5457051e5801e03aa568c04523c92b3e5668ad1052a2b3a933c619008a08ba932caf7054a2c32931c6c10411497e572899f1582497c570526184ae0a844cf525f85422be292ec1bd1fd5496e30c8275007e08ba55bc26f156d49663b687aaa4370a5c90d52579336287488f8a20a4ab278c1e28a1aa4a718ec11e52518d5a0b6a927c45701312bf631c823c95df017c02d82dc95ab28ec54c8a4490d718244354ab78c72017c11e4ab58cb60a2a559cab315de2adc1228ad695672ad4120824b15652ad655a825515a92bc632a867495cb2bf45728ad504ae2bc2572c24d04822b9257ecad715fa091c577524d827a1af224ec49d2479492e3bb80c894770f241e28a3aa493014491c4a9987862a62923c0a7051549162218644a487197414552418c52191291fc12705dd48f602a9238a477015411b52398c5e08da91bc0550c5a08da91ac83d21e715148794f118b321c1c78885c0a46716c42db81fea46301d43b587c6a45f08dc916c645245720d43db5213814e484c17552298062085a913c55b0b9d489618d8d28a44700cc2028e8f019548860168e30a43f182c90c921d9d1219d24b3c62912cd486e052921492cf18144b39219806238c290bc44f1d29) (ReplayFast.packedGroup 6 0x5440248170a6ab0b4409f532d81aa04fa991c2a719794af613f82790c9a08ca731c8731cc621ea8fdc625082940d626384cf141a28542389034a1471f943db50a1a1421fb27e3cfd90e02158c851496f87720f044f447af809208aa2b5c38502ee154c2d792bd07823954439878b1fd615ac38087af265a1e6a4aad32312dd0e0e1bd8383070a25527e0d39302033e0c03040fb811e140c7e091fb028e03ec0808fc71f6947ee0478fc10202140c0a384f726aa036c0b391faa72f153c9cb539982f60ef40e74ee19dc238ea9cbc7e70fda398e7848f2d1cc54e5609f814701de131c2595393a69e0f7a7bbc5490db63dda9c5c6a70d1213f435d4f838b463e0a9bfcf530a5e3d9a924c24b24914dbe4ec815d143513de27b936ea10b278426589dea05f3ea419d8f069f671c3c7d447fd82124212030c20913ea40bc3fe8f4527164e4c1048fb313d601849bf89ca80c313f446288c30daa16742d7817b0862190432189a5011a0e349508147028a09fc3ed816701ae018401244318a92142437c90b110e621ec4138f2d086216f2864c70921913ece81784fd0ffa3d149c582092726023c2ae85490daa16742d78fb2a72708244f852f393de042497953918d1a0b0a817d02f0ffa4e3e2ad8f5aa09b106c2648446a05f4e2c10487fd13da16642a785af13e240bc36a8503011e15747d9c17b209a3ecc328837513491ff63fe8209127d4e36030823c94f729ec7dd8a4c8ffb1ff410489f4a70f155c1bb8ea8a52f3d6c2e8852f0afa3c7a555c53b0a5e194455547fda70e4e2c88d8377270e4e2c2828209270e4e2c4f6855702ee16bc2cf89f10daa4a5c3fe89eaa71708244f9538985260ec29c3c20913ea08240c3938713b540be4f8902f13d54e1e0de893f270b0f0c77e5383a6ca21ea7d9c55d0b32153c88e917d225205641ff84c71f654dfe28486d70b32153c2d7937ea70302340a346fb86fa1bea9bfc36b02f64264894917d10e610c4413536b8cbe394240fd025103e3e1a9b2cf2d235545264b2813ea00719b493b829f054a35627fac6d51fe93ba62ce8ee89dfb166477e43a1a0060e827c6c5490b3a1b5499c8f8d1e394276281845c9f77154c7dd508d89fa051a769c34104f10f761ee8ed69d9f286450084011415398e8a487448d9f0dc40de86ce84134db41044e3d86e23b4a664d08d09411f6e044816903591b3e1de817b1d9d082610489e6895342741ed42099cc608241efd36d13c90826664830d26da153c9b288470fde210441b883d0faa39f41b883bd02f61f6c9b58e3d06c61c041ef81cf0d9e06ec02a862d049a08242548236a6fb13f40a1471f8e3e20fa9bcd37926da25ba9bcc3851f3a277a9afc7ef10ed398e731855b0ba64db4263850509da13fc4f0891926be277299fc59d0daa3bfa960c6d52671398e88d933f0b5e250c1c281770aae281c2ce86d521ce4b047d5891f1cc627e23fec5590ff94cfe2d79379070a05dc2ab8f9d20ee277499f89e2a6f727f42648a0e9cc7156428087fc953f100454f8e62a6f341dc4a0894708021b5466890a919b14dde9b6893ca6eb148435284ed0af615f425e853b0e99398e2648e62a6e720f49b38e549f0f16747c346fb8c861bea9b8c59d1e394bce23892f2a6df037c0a3536d86e23dc29b4c2711d411f6e0bd835f0fb63cb43cf9368a6d74ce4439887b1cfa3cb49b4ce3d26cf15942df53658b3216fa9b1c7e50f594d862cc91298a9e44a29afc0f10aa60ef40bd9195039d4b2636b837b07b61fac41b935d2592159479e535d8a3e1bf284ed09d1e794d6e1ea83af199515be2cf856ea6b31aa435b53578a061afa725ccc1168609546504cc9a6ae392c37483d5075e274c36b8cc8a6af2864725c6e907aa0ebc72586d51991392e4eb85490db6392c4f35355811e03540a3535387060ba41ef534f8a9e0dc44214a9f953e4d3a9a8c401269f15242cd851290fb21f43f783da98472f5c5af811718454d3615592f6881f1874207534b884613ac953509d8a3e42729a4cde1190e0c5469753478dc61b842fd44458aa6166c20085130dee1112725c3b906f6392c84ed09d0fd542c62a490b0a68b1d743ba534386f63cfa9a0c845133d19a633484788a4703c4234859f0b5e06f41dc8709039a07243cc85231055200620d8800a16f135c23490b6a67f3eac873471f9dda1c7a996c437100d400636b932c8ffb14242ab90010dfa10643fe504580da4112800c5570dfa21d443d8e691d8a144c8008192a67b1dcc3b452c78fd60f7a738d2c710e9148635284ed224239c42e541c98b5e11a407884cd258a0724290882b0f313ba60ae8ee8a6770a54695533986e21bf299bc37102f63cf28b0c469202938fe2cf916088ef0e1441b878f0fb2410471f84770f5e0d7c1b186c1029a4cda31fc83b00a218fa99bc209095220ea99ac5570fce1fac3ea88370f1e0d7c71f8319031d2aae0488462953f205c4104a9595562a541e08a9e95570ee41e38aaaa5e71a9497946e78bce17dc3735333808a4bd2998c3851f394cbe31e823ca56f17b42fa86f5256d4cb636a8a8aa657177c87a5329858a09ea8c1c08f23054c9e0c883f2a0ff013483f53258d5e1d32991c40112e14c860368b428aeb201c2ba531f8c864c7638683c71fb14c6e19e804904614aee73e8f0925754c6602492f8a62f)) (q (ReplayFast.packedGroup 6 0x190443d453983e23e141c58231210a0af434581f11f0a0e2c1189085057a4a2c436808f0aba06bc0b8814f02a213dc87a801b0a1e4d2c0ac83650b72169c37483ef076a140c34092a708be11e42fd85390c82164436587050dd2153c89e8fd915163fdc548508583e24d841598503213a3f0a43dc54f0e0221ec79693a9274a421488e8c0f13a54ea62a791a32751427635d82d707dd21b60f8808f09ee15742f3800f004221b49d6838b213a05c40d7509d811e157484e53ad811e1574736909d8a7a42729d5c8c1078622c292cd259040546ce2a791b2a753282c90489cea74b282c2658a12a6c307c48c152098dae4d8270ac603088201e49048404836b079c0bf83cf03ba163c7b140b7836a06c402d803d016d35466df8d51049a092c1208e1516d234bc9d1c03f26e71864118531da10602344378278a613143c0b852db87960fc2816c73520594aee0bf81e70a314a963628304a53705fc8bf40dd81f23dfc06e8146a4fb06f40bd83c303a149ce0278029022e01d2922c5ff0c5a491291ac603107610143f987b0a1e3069c04a506189a641825d2d0f11749108621082909fab0e9c7ea51f783ea2572333c667052147d62a782fea3a7155c1c286fca32b0cb41549091060e006c95c5175867e4bd287ec257243143ee02f82670135345e67b8d17049a3372622cc450632346a878d0f123ea0a845f850f1854e0a8c5e64ba59a4e2e948fa4781a4de1ada0b0c78102c1439e0bf81e71cd910c64088e7d086117062cb84d90b8142be6478e03063634e22e6c1070b9a07b42bd857f097e425e29e81da89cb1aa427250958ada0742848c00d00160aa414885ef060d421e2208404a0f70ab497c50738d2a2a7a607c54f181d3c5683c8f15235541862cc85c0839b134c0e7883d039941768e98394947f0ef451f45cd83da173205dc58d01753d8e1e68f629557140c55545158a8e145281fc12b2549159e2ae929a80a7159c02946b98b5a1ae23b2c5550ec93fee2a990869f5705e47d54825861a20927e0c4d123293ede2a490e69f2716b48574f8f89923fea7afc3cd1ec61a9c87b87170d761a147b946eda0e61d4a199c3330d8a1bb272acf0925c515860bd8e548a3b134c7c79234839b03c42698f5f05fe15942b0851d039a41849844f8f89a6073a7b4c4db23ed3d7e26985c1039e20f275dc6850d7d2e961528ba49d5301241194e638a1e143418348438aa20dbc4214b6b8f161e3c73e88411d7615947f54aa58aa205dc1e48f6d24e6159472a4aa392ca0502550d097113115c6310849e839f204473e80f1039e0734293857092c30ddc1b589609503153c7314a7fa4e605dc2a792bb26e513ae27592da94fb16647c5450b8a1643ea53dc68909ea127a529c50d0dd5139608484e512d311c4260487f8db642623edc37b1ebd1bee1bf888489c7194422d44df88e243f2256c5b31f25123e3f9885286c341041bb864106c110de23884df213510c6078907a885312b4415442788e2138c87844238ca23a2a206c4f121e1102e09d86be820310a442e40d788461ff2030cfc1020210dc0308f4513e50186080806101ad040e2d28f6881f71b6c8798ed50df5035e7e0843709fa051407780d7139645d44ed40d781f6154c08084371e8a3f042d780d7011a040c5528a5302f6142432183751d52106420d8aa309ca11c493e41038202035c030c061086e03ec7e0808d0b5e27c49d189a502f6165443986431e1210c44ed86cd1e963ecc4fb40d79f82040421b8f4513e610dc27e8147086e037406b8fc100c2040427e817301f6154c2d789f1118605ec28485950816059c0128145020627bc20d8cd323f1102e7e0810100c210dc3ed89f701f6154c95081ad134a0d94321931d13b503ee21b810100c213f40b993a5011e157407d8a7b22be25a43288f8f27024664206840b091e21fc2998539084a109c05b905c94f7157404783931f6e3e1429e817d08ba10340b847db8e1e3ecc9d0902f068a06b207dc101274a1574047903f00c210dc27e81731f82230c07d4467871a1f6a21bc0611f0610dc7e089f2886f3f0421b8aa1086e16e42338fc109aa165c735854f0b7a20f43ea8e47152510de2dc8467085e42542a781011f8216bc53e8a8109aa165c2849029080205ec2de8159107a21044138837083629ec53f808d21060d94380843709e22dac8488146a74f190c1be87009ca7394c0e853a59f8227aa550c36b1f222a8284acfc113e6119c2a981011f82425495089ed09aa468c420883727473eec4d2509582b227b481489f0a07f05f40b381ae88cf3f044f88549212a27dc4f885af13d627b44f989db0b3606f438692cf1e96132c44989ef202a0424233903ea12b01847e081011fbe14bc29d89eb011e140c231845d212a192c87a53a18e1e3c1a7edc70f1f663f6c3a6539581864e529cec00f004205aa414c41b10514b4616a827e9e0714bc7ef44e9812213da080c06102023f049ce8f8313e613a488f89f699a7201c42044e99f0627cc27e88c5118613a48498cd313de194478141019f824b444fb8101223e27ca968c1011f8227b449f89f325a220f473e8fc100c2276c7de925c9f9f1c3c7e74a9987922a62526ca4d12ae0df44b04a4d86fe0e1c526539f927e27dc0bb8f9b13b54e767e08399198e24fc1c389a4a73732841208ca4a727) (ReplayFast.packedGroup 6 0x19b4149909b194e3cd40228cad0dee1b7c745822b196232bc1a083370882098c61a8cab035a062c4ac46f7852648bc648866d21363cd40228cad277a32d43039263167647ec43783410c3218946588caf279e1fe442b93cd0ded4f3e017908708f605c400d8ec8a3f748bc648866d21363cd40229263167630d403b91fb195d058e6518269278501de015823f052648bc648866d21363cd40228cad277a32d4303851102c61fe43fd88570ede4f34655818b0ebe01dc6548441065a32c430c90dca79b08fc1328273194632c431693cb888219120b1c02b052648bc648866d21363cd40228cad277a32d43038eb51d4a11043378cb10c3209cc1198cab061a0cb40c581631951498e9178c91052600fc92d8cb1195a4ef465a926304e21bda931c293007e4ef465a925b196208ac19b86f6a45f0a8c14e8ca680bb01740cd8094981b091c3168055245d01e60a6926280ef01dc03c804f022a427c60653c98526188c86e93c7a1363cd2020c041217d1bde37b8caaa78b336466a86f7198d2e4e9e28b93052a2e429e2c2a1052e32429e0d3c11736330414b8cb6a7871bdc65853c1852603a29dfc32d0d920c1a9dec34322994eb62888037266b0534360831902c9426e84d82a5053e329a84dccb3052e32f279acb95172e0a645c944779e6a11da7f3c1f300c13d1e7a38fe69dbb0f6c3f5878f1db93cd60bc93349dd70ee40de93ac89cf15642738f352135149644987990e1a149477550c3a186080a9cac3a90f2d399620d8469272a3992970c46925c14eee2a4900f8daa403a9dcd0d52351460635586eda3021bb29dbc3a507d54ed601d80972767004c07253b183de3f5a891c5530daa448a9d7c3b507e121ee0bf81e51e1e21ec7bf4f27811a06ca768c3d91da23c9a9d6c37902ba3ca2963c78f258d4ea63748e029cc311a4859881c886f10dc16b8e60a74b06f477e50878c06421a7b2c62f0cba3d92426ce9f0f9a39fc2ec884ca6cb190c8d9475587a204443aa858b0b1e131429e81e29db7167476d4e6d812639b29b0d153057626e28dbd08b0596461a8abce870cbe46da525c30f1bc928e65258a38946728cc2008a3483a305ec1e1855301e206f47e081d09473455c51c4a4b8dae1b6c5254b3d972a045c59e535f9d1e03428abc6d51469349e6938c92a2ab0a7c6724d27994e0a6c5ca4cf9841a083c16e4ceb99d6455c8aa8d5a99d733e4693829919d5396e035854b1cb649729abc1c303b5344e70886f71c1531d66898c749bdb37b418c8c749a27344c6f651138d06444a047c07d011e066c85e534b83d2376a57ec26d15f94cae30582a724314a9e2a88f12a5470f2c1f74f37879e079c0bf914f03c23cdc29780b6a5171c341e282f925463d2a92ccdbf07c636c2923d35f108d42563838f3b86e23cea40cc5af102a206440387a121293f2e0f4817f1f96489a8e0c70722e546863f78f54a2ef45dc7aac3711ea93c862cc855121423c828bbd3650fd9060616b86bc810706040418e6ca04f05e4813517386de3cea82cc3851df515c627c86890b461cf439c90590b1615c2899c3851e7d1a1634285faa23b03640708024a19f0fd486750f58c2e1052871c65b248d427623e843b0809376e2ad85d289bb12bc26e4c9f862a0c6464f449d8d1a128a031c065047a018c2a0445188a22ab210dc49d043534a631782411d313426156925a98d731ac6238d2906323422635cddb18d60c5c6414ddb86420c546ed44598356116404e50858c1e0c8401a821aa10300bc92c80749fef1edc3e08f65846e00141454f2b8b1e078a790c36f1ea93b761b78f2a95671a947b990e2955b185c32945018a0215642e54a9183e6489a546c5551ec92a161e79018948f06f438682f91ef121ee09981c18382076a2e6c1f5244d145676e851489df13bc2e6473f999a470466246df856a499a0b1c14d0a221b040b1873f0dbd1fde28886c10fed21b6436831b062a375a436cc7f061e31ca2b3c14d02bd091612282551a8d14e661e8315198913de6958c85062a3772212cb670882381a0a9c87b071e4a2c1c5842510da07c404784f70aba4d8406d8a910ace05640b880150a72054c8bc8a851512166c5468a3701f20ed45234a8d90f60e2c0a9842503e2023c27b886d26c2036c548838f2516159c0ac917914f22a14544859b0aba05c400a85390786291e1b2911d1fda354454686cd07c645ca0a9c1f122f2109404784f7141207c49b0887b071621b41c7928b0ace056404784250aba054c5234567811e15742b381af02fa0352523d17901b60d9427b8aad148e03e41f18ab2955b45e406d91a115660ea45564ab39e4244cc54d4aada2662ab45244a47948e44cc54d9189155d2ab65568ef515352a462ae81f1071e45dc4d7415386063acc0a981ae948f291c8998a488a7308f4995853894c3053c0e2487b90da07c40478e6d02fa0604530928b10f529860f8808f035a13dc840442583e2023c27b8425032242040d6442583e221b49458425030205f443dc0d523051b2e2ca8597140d10960f8842501b6460a29cc065047a18e42304425884a1a1c9ab864b084b07c47c2838b06ca023c2ae81af09ee43d41188539084a118422e86410c72131c9848635156646cc2ca859714c114e60f88f850716023c27b855d035e43d49a5815906ca14e41d4850308be)))) (q (q (q (ReplayFast.packedGroup 6 0x17d42f2850502e6324445488d1070a403c46e86e50daa389c711937108724b32807c5b127b105ce0b9850511c23b5c44c879f1e8a23747f288b1192241bc4544f458022008c00f801925323b9a0b9c1150022008c00f80191e8a22a42aa88cb11c205cc1c283bb11ba403c77353db87763b6a9eccfe50b461c3c65a53d5918e233446293d511ad4f5e6c38dbd053238329eac4cf0a9a468417f449d89fa037c24e53d3812a11729e8c3c522753fbe3908eed1fdd16d62da85a30e1e3f1465a44e387f20fec2ac84ff09c533261fc801107fa007c2d084f309f2332424f868d01c54b160de817725894f3e38785b50b4a32d2980c1bd260131161e78f7a98870da417c8dd296bb2d746218313062e3112475c3c3078a23aa550caa11e954f360f392daa79306f445853c3a1be4bf2864c3cb229d07260bb81c89e8b232c7a2889e9de31b7477849098e1a1c2448447918022008c00f80191dce227c46588c702f20dbc2a58a8d00da10043c8880520993c660de8f189dd3152c774417389f205ca68dcb770daa432443a4b5d98862d7418883151a354e8e13a93a2a763161c2c18540a73315dc2bc8634a6ff33041268ca49d13195430586731d1248825decba3177a0a745f34b518afe2d4282fc37f20bd4d5e2d085caa58f04ec0744eaf8d0e3aba94ac5a30b95498e3f287c0868301241a0822a8667188c199520185960fb28f8c27122e911be32d91f0883b106c20e846e96470464591510b97962e8c14a8bbc9f93106c2008469209a3f242594f0b8e1a1d1478591a89ccb16ac3ad4b21964220aa3adc4c9083614242cd84010eb6209c294880b0ffe205c73250758d1a1aea772d20118f5070e1e580638b6e04148b7917f1dca16240e185310a7e018c2f4863b05220b7a772c10522de0b6417081c31dc93d4e107820d020a0f2c16c466184a6351a256c5a50959185e1e289b682eb3d4c29089c51386271c0ba8617136a45fc4dc9343136d185e4e3854f02ea1a2445b88b90b4a185c81787370e7a1b341d389c1137226dc2ca83bb1dae1c3489d90591126225449c8e69106e3e1428986f9087226ea30bc4fd0d1216942c58711093e1afc35d86170cc11f761e287dc82eb05fc49c907502ea44644db5075936a0ddc2a890750d9a1bf44398f091e9626da83ac6891f521ce438289b7074e0f1482c89b88fbb1f747a54f538a42270c4e389b7137a165c2a7870d078a44ec26584d5137e035c4dd4521938a3d4c7f285209f4b059c012908b26ad1e2e0bc9133077e11dc43b4521938a3d4c2d18fc50a4226e4799926327623f042a19121127227044df89c7136e05e428485ab083642b47a54521922a3f1449c855702f23f8429089bb138e01b483a83bf1d8e1e2c94a864122153d4e4e28f531f4a26247a989c5258e04540fc855b1e9a26e42ad85a30b964dfc27689bea6ff3f844dd80f127321e7440b90b713794b1e7a992c7127207cc48a52c79372061c4c492c7257e271a963cf03138911de3f5837108ed498e4e28fa5a22a328a781c5a31e063e927a9c9c51f063d4c4e25075927241d448a4f539ea6446c9319291138d498e0748b9b131242e48eb4f5393723d4c1e98a3f19993d4e7818f529b570444844451580da1452293c2431b55111672a8f3f1f361ffc40e8527088944de0bb92c28fbb1f7489b4f5182f241047a8903ca3434684423522f8b42156c27c85ca8e030dc4380522d8ab607cc7ad4e3982f638e41b151fb9db6248a865c17f213704140ed50878e1a3cea1eec3bb07b93f0683b89ba9ccb41340348e648adb3f04403856d219514561bc8514a0d3209c40e9350a0a703c4268841b02ee41a4546404b809640e40d64e5d8b42173267cccf9273114862d18521137e3f844dd8915127201b47ee8939122a0f540fc898926fe03c41da8e5c99f305ec7e04017802e00740898cf880f7151c20084c9083601ea7dfc4d90395293e0bd8a4e9f1f0d0c8ec4a4786d2291a724c7d51c913dee0f583f09e6b07c41f94f1b805e421a75dc64b1d7535269638a8c9a83352412b8d40882310047c7404b8096104228ac15d0a29291e1e48179148d3bae2a88eb582f23efa73fc33f072d027e1e78f63013e163c8334ddb8f3e41e23c6c1e103be14fc2c7878c996b007c01181c50a1532c62f58652995f05e48294cab9ff63e049a84ca9a35e476439c4ca387aa2572648c1f31bb530d61db8f1a9677152c7754a4f85f23dea3afc73d06761cda36fc3270609189630b906c8bbf18b4322922b1cfd0cde128816280ef01dc14c8cc082c718b42208609245a20ea03bccad0c4a32ac0b18caf0c1248bc648866d05260cdc9e485df04e209cc59d909b196201dc79a86df2799177e65a8337045608b4004800d009200fc2ef85e30c3230d459d8cb10a221d7c5278251047a328a312c62519591b7e4298c35008a47ea312d22f1922058c65786090dbe10bc312866d0526426c79a8045277a32d486e861927851bde01b8eb48c4b1bdc1a080371869058e3128cab245e3244026829302c632d49de8cac8c4b48bc648804d0526189411983371959058e9178c9105263a2c0b1922f19220134149862504660d54654832d195947ee3f993ce8def0d041a18c35196a1bdc75a475f86320c1c65446f7868632d4288832d066e32a43af8caa8dbf498c59d922f1922) (ReplayFast.packedGroup 6 0x206630891850405204e3058e30865f0cbc0aa83088f1b0a8c1528b908eab367468582a117b51c6618a83191a71149e8608dce84b734641528ba2849f096c2938d170492093c67f425b8e323504129825b1a891c6666e8cdb04c23382293c241048e149a376c5a5076517c632f80ec8bdb327c2d3d1c5189d007e107800b003e02e40c24589845a08ac2f081df80160a4201ac3cb03be00d229bc963150e3dd4539444b97122e341898b8686b7182c91041df83220fc2045c38907e100d601a81df01720a4432f82cf011641dc195d2b10d6d076626692e0811700d40ef80b90522197c2f785e90bc20f2c8c3810f24d2199c1678e871ec60fc435d86b7011616dc195853703b21644329839709ea0e9c2d3432b8b6e07742c486530dea112a045c17f0ca6157404581ae83bf0f2c01a85b703be15fc2c4858f23720b8210bc133124d00d61d282b105520abc1498ca50796461c01a832b042e0f54120835b062a0f2c8c3830319890cae61b8c93062a0c8418d8cb9197e0cac65d403599820f5410b8241006a0d6e5bf8c3910c64caa10bcc9b06b60c0c64a4035848200d443182168b6b290c36a8a408ad30f4435581110dd91566355817f07a204443aa81e30a76408a28cc38d1e4d128636a89228907087473a445d8a9214242d5841b20d1116e2d185d1252a156c0fc44318a5e39e21fcc1e9244d006600c88c0870f05fc44b42b98e0e43e20dac1f722f105ce2ce8ef080330ae400c88d6822707ac9514019822605cc1fc801107fa006445481b50b26165c2cc85191196237444f927914f64a1c46380970752389a0dac113115205cc46681b5113e134c80f883d1cfa4c04458887111c22a1446e90c511a106d645483f9036a231c8af88b5070e10c49e488b11e2e238494888dd27563bf2218c5030a9e0fe41fd848322fe10c429888e1078a116c3208fd8886307ac28183f907fa0fec1e78c3b220a1e3422e845b0256190425091b30996232a0dac1b511c247e441e8e7d1ec6163c8b793c911624eac7f541b5899e2a82089c173119a044c5a284310a9e231c26781b511c21464967929b116114662cb859911964a1446e41b5968a231c2a781f1036a00642f688b12756146407786a7079a3134170838f047914660bd841b0b5649f440c879b0ad24812285c70d27a1138e1c58c4c88630ae446b411389c60ae4285843111fa2294466801f0032044c47380f10a32219c48345198bea17949e7890512021b9436a8c308a17233444f84e30a320ed42ac90190786142a2acc8eb0a334f242a78e9b1161142e4748ff511c9138e0b981e7013e05fc2db80110bda179400c93cd071e0e2c11892b7047a15740d586530a1510c615c88cd0862235c2a793c288630ae446b84310aba004400f88cd08d205cc2d580230032153c97e883f116216dc24184e30372405477344e38b6a12ce1e7914e89071c3438488e1150a2372218c47b057205cc466801f0032141c25981e72792044c4588011003e11ec072846907f2227c26680f108622dec617883d0906231c42c88d6896711ec15c8507119a0fe400f801911a212cc0e381130ab2229445084cb199d12ce45884b302e600442f685e50032138c95192db1eba0ea41c781ab0466194c11e850b908a22d2259c1730572234446688bd08f6141c45184cd08d216ac2f885f50b4e22c448487190b6e05fc28581b9202a204c28c82b902e6233407784b3279a106c1b2838b11f223ec60788f0917b027c45848a387f2229445084cb25b115662668c1089c705cc2db817f150a4ada15cc173057207d488d9077119605cc88a8c91118d0ae60b988cd0bea179415c84e303ee45e48b585051f06174c3728531119615648bf88e48ab3231c1fc84c90802386c36a88dc89c722a427180110032025c66482b902e6156445181ef1161228e0088019012e0fe4011801f118e3b9c44f840100da2cfa2acc8e311ee228c0f79320857305cc46682b903ee138c66488a9119605dc0de88c725d2227a15cc2b9002241dc0e388cd003e00642ac8113012e449444f4559857205cc83b88650022008c0b6911b119a17d42f280190a0a3e0c0a181470dca026c0c883f103020c2c13a834f0ab10ae6008802302e605b483b911b0bea007c2f685e523ce03942828f830dca23fc15c82b5074a1afc183865303222d7445e48ff82e600442f685e500324c9c1f7865301361af416b814491eb05dc72d48f3a2a64d023adc52f25c915662d5817b0ab23bd447f89030eb623ea2acc5ab11ea23cc3ad88f082e705cc4628f5b11a20edc2ac8e43168a22d444f8ee126a53d6e7ad83f90022008c1fd801f0032235c27f8fe108b6237477386410b3a152438491678daa3fba7adc55d1eb615660088023003e00644548ee7070a0edc78644e387f200441fd80190ab2138c27f93d29eb70fe400883fb0032235c454855909c613fc1c2845d012a3e7445881ed1eb53d160f2817f1e893e160bf8f84a01f4dc4444883726713d161e89166912f07948b3479182f24e1a2dac17f256d05ce46288cd27aa231c0b9841b0022007c00c889f1992134407288cb08d216d44708ed71e8a225c46e8817216e12cc45880ef1f8a025c4548c2300da046459845b59992403c2da87911151403e64888ca9c4f01b45b34c9191ba0fe42fa85e511a21b948b6417387f2)) (q (ReplayFast.packedGroup 6 0x1ee22f9c3a7075217cc3f1c305060617bc00d82908be73c9c1d38e4513b227a41f483e507521f8c4748ab90cce0a447d38f5b13b227a44e385f312ee0be47898c43054a112c5ec831f17bd2ae64ec89e900162ae4119861905f2378a55ccf5b13b12ac62bb85830e6d23a63f183a9074e39144ec89e907d20f9498a800b25f23d6a3f1c3a91d0e3c9c1d38e4513b2271c1f4821316ba390c15082a31ee23afc4749315001602e43f1930903e2067481689291562047455c4f719496374c18b8dfe9e4f0e9c72289d913d20ea44e383e907ca1cc47938f7105464a946214f7193b227a41f483e5254a3c4a7afcd590636314414e8c629ab34a046ac4f27874e0ea41f283e91c8a1cc44ec89e9138e4a941b582f918863c4c7ad82a5229a01145ec4f1385f236747938d9898870be46ef8c431e253d6e17c8d071a163c9e1b48f13878625340f3899c9dfb315462882a3187d3bce02390f497ef1aa48814ba797ee0a8c5d34ef1a3860a8c1508c069dab3b548fa443188623f5a6e8c01b23d9321e92c8d2f1ba20c7418d8e19066a321a765d14f0afe0fe2514c38b03220272513c1f1010a06b2511cecb1452289c5114ee1878a3c4a513cff5144d3b2e4d18f15135d3aae33787249d4b0e9496f4e9b83e2023498e82790c3209fa06ec4fd03e205fc1e591871d960372729c4bd097e1a540778e530e9134060d981ad02fe07fa5e9cb7f1a02358414d8bd29d03167438383851fe123363c788cd02b2240273acbe11a220a6c6b84e51861e0c4c69c4a8782de2a1c1a54e4587ca40624abce51262d193e3278e4486db0db44ab4e5b977a0a7c1538ce89c87390c72d8da1061e340a72dc31d062633d2721cdaf19ee0c5c6cc46df8d8a1b7a718c3e91981111e2aa88030f1e41942234e278c1200cc202495786ee0dc44ab4e1b8c0a09747184e1584a218fa6f6c5a5094918fe014863e8f770a6408e88f90f760bba6edd19f16cd37666dc8ccc9ba34964697830f1bc1349e70291e11bb90b6e106820f05b52a0e68e83111a211f8e005904a8967349c6e884b31392279436bc54f0dae4e0c84c44b38fc637444ea84b31e2a349a3f1c4b31dea349a259c58f0fc62a0c2598dd11a4e262c8b28998950737445418d27127645944a44dd18fc62a0c693857d1e66173449a893b1dea24f23f1c7e31396349c36b870f075e42ea664c36919912a0e54181871a4e1c3c82e837713a61b549d44a838e1e1ba45418d2706fe1b5c8218e109b7337cc1f48e0495071f8c387818702de2a0c6d6c15d13e135160de93849a4f1c3c6938d450e2a0c144f382f912960da40b7905d1d5628626add1691335351638787e313ea163c259899b13ce349c3828ef299070c6c6854a838dd20ebc5418c829a4f1c3c4eb4d178a761d4a66ed05d07e122061db8e048fc71f8c38783d5075e27241b883b71ee238141e8898a8fd30c4464247e39a4e22043f1870506f64b2436b83db0fd23bb47c4859d1a2e33726a0cf7f035d349e387935a9a2f265c0f48ed9142d30d64c381e9135d22061da870f07aa0ebc38a8305186a220267fd39d09ed33be0bf81e903b922061de898d06ce1c5418283b50e1e0f541d7858f110207740bf816f072a1ba46f68dd091031f8c3828cff19de22044f24cef8e0a33ba67fc1e913c61f8c863893c99df3e5454d4ce185aa353a347c50103f1088611082bb057a1a3c0724cdd8e1e0d9c1ea83af1bde0f541ca47e38e1e0f541d7871513ce0c141db82f91bb21f8c1e8899a8fc71c3c4f382f9076e1c140de839f1bb61f8a66dc02b2669333e270847120ae4042664c2f91ba1326e09080d299233a041774c75845e002c98a4c478caa121433a4757849a48da2edc055040a3a7c3ab85db247530ee08c920e8bb309ec127899e851717641454c3984c20bb2066c46f1d2e0332618c36f00e530be01f827121e130463fc886110ae48343224bff8c0a091c31686448def144475286f709aa285a483c441120d2f6e09082ee979b013c08e80749753010c9844b9d8c5e48f48518698972707940a140f58f6a1df407a4b919b722f3414f8d5a9713400c93b82971aed2e1e8018dac96ff2dfc15082a5052e33ba5bfcb7f17520a545e24b7f85320a8c5ce4a4b863a292a5bdcb7b17fa38742408e20897316cc29984b90b212dee5bd8e2508fe301a5bdc47d090a2ffa5a2cc7523ba311c18e8c82967f116c0ff4ad18c2a1baa550c029024601d2543c15102d929ee21c8818949b4acc5e74a41a216290467b829719d12906150829b1ab1258e5c98d2692131b549a848e791ce3d7a483c02f246924160178e148fef0c643fb49038a9e3f1a471c8e31fb5231e2ce88c6903300e440c49018aae409a0ecc59f03b123fe30693ac80f7166c03d48fd8c12427247dc2a121f9228e30888a291f30a648714079863201e222cc27708b11bde30686f691ef00fc87d432d865a4242478c5a32241082638d82088177161405d48eb807e47c2474c2b126d519a615b8ad0817f02fc33448e7a3260062472d27b0031238e93f801880a70fdc02948cd82f24bc2463c54922f922f62a993a6915316e495a48a581be4e4243fc54910fd0e0e1c18a4c8f2f168c3cb48a380721022450c27b034e09f244fccc71982097c44f8ab71685227e6608cc70492329244bc03b016649aa431c27322e9) (ReplayFast.packedGroup 6 0x50c281819114fd0da63c68cec85c30da41f188a50be60b840c883698be60e9c45283f105960da41668b1d0d761adc27e925b12ee04fa1b4ca3106d222942f983a714621f8c6b38731149213f45578cbb16a2346477282a11e622f9a5a8c8a50be60e9c51887e3155e0a8c64b4aaf936e0da48e64a9b845e47ba53fc2911d7e0f9c009800b0172026c09f4a498d760b3c8e7814292e72e944ae49538b7a254c42049718322194a4b6c2cd07d9253e0598290914b0ea43458b5122de253c1d49291114a0ed41f7905d07521a2c39c91130dc20cfc8ac813b12aa1aea452c94f06ca0ea434587390d9a06441cb91130dc20cfc45289550d761adc26385050a0613c4320914712da29fc4b88a49214a1bfa4b6c6cb224d25561078bf092a325444b9494f87521a2c1f683f303ee07ac16686bb09fa140c278894e92a345a44a84953906e48924a7c3a90d161ce41f682cd0d6e190435d84c725220ed43668283228e253c53f86cb0b7a20f441f88411cfa39a441b851312a648944aa896c92a741e49128f0b12a529fe4ff8a7f130201ec4be494f92e2451c4a78aaf149228f638683a0929f1b2c2de883d1cfa41e49dc894e92e32a6c51e89708437184410d4a778d7618cc35f4a758276102c31986ba94e734f414a8d42897f0fec25f801891db084467f88ec94e329cc53a807b14e128d651a8a7697e72a0437e4bf18d5200649374a9d803a479253fc9e517e2285a51eca9d14fe28f25f8ca111332287c0de906f0e1a1e645048bb38b564582596cdbb17e60a5c6c24b25964a09341258b2c964b2c941318bb2977f2ca45d8825117a12e466d28c5f0622366a57cc141059e1aea579c29717e92b0657c8af3052e2b025c0cb9117022efc14b8bf0977f360c5c0c2a505322efa58ec51b197a4be257dc01b001a03aa55fcefd17022afc6204ad78e622a2a520c2a714820a4c5ae8afb1cc62c7456b4afb863a2bea67bce4b133d33c618b8319189d33b64cf8cc1194a33a41268f4919a933a69cd8cc099bb3a841158cbd807e04fa5cbcd6505463652195ccf3161a3412170c2e11d82473c75f8b9685c332cc0a182e10a06002c98a82910d3a0caa659c0b9059e4c545cb829085c3050c09f85030136004c02f82910d3a0b8225fc4f1097d327694892db13ca287c4cc8a471291312e007802102e12b9e2818fb495af2b9c6814a6b95ae312a518cc9d146229ac1d38cec993b4a441d389d89907366468382a31ba5061684581849897356467b4bd38b2231dc5304b9584560d045134a8b80ee2e545458cbc975700ec0754b978d761adc28192b0972b01dc6594a8b852a3272544c70d1a2928d651a8a8b1e2e2a223c6cb950f1a32741508b96972b324c9918b9494d70f2c53583a70be633725bfc5f312c50a9e5bf82a694d70f2c88a83a713aa05fc2f981e1150a28c41d389d91e9622647968a6b22fe044448b84d313a129ae87989d294630e9c4e44a2f94620f141e48a2e946328c45354b9f98a20a945c14b8b9ac62f1c1528d9297130c7c5f54b85970a0a5c14f8c62970b2e1414c8b8a94df29bc1968232970f2e245c34b0d852a0a6469b4b05852a0a845e44af799063412153cbd315ee0a9c8aa4af7973e0a745dc4af5853a372a56bd28315ad2b9e5d5829719e12b5e67482991a312afe77e829918952a0e56b8ae7157d21b64368a83189d2b9e57382a3160a0c3c5864ae795ee0c3c57a4ad7a4ca35ac57382a515ad35ae18782a71609359e0b78b5c9a5b1c4480e8666946328c417c8dd49a2b0f1c1d046358c6a194a687c3a702dd18f631e8635049d342e6858d0f18ba0c546cc4d0f86360c3c62d4d0b99ee480c6204cfb803600340714c839aca0a6c5eb4c6198c2367263bc00b1a1d315e0598ec898930c4c56c4c3f975a341414b8cf2974f067401e816a97030a0c14a8f5e84b7096c67b4b1f854a346258ec31d063e31045648b8122ae0a5c61f4afb8636319415082a3052a2e346458ebf18ad2b8e8578ae3063a0c7c6274ae398fe0c8468e4a6f8bc2178c80e82908be70e9c5378303001a006c1d487e30f723acc95285f307d20f9457189b513920f146418d751b4d2b8e1b58ae3078a0f244db898d148207ac0714ae39be231dc1908d1494df17cc53783c518921cc439587330be629bc1f283a9074e36e458f8b1d19062bec5718347174d2c7e4da82f91bc12c7662487310e561ccc1f283a9074e2c746c48b1f1c2e255c15282a30bc22fe486e8d2e989317cc53783e5078a31246dc43a1837a0e8483c4c49874e29bc2f983c51892320a676d0b91315320e1bb893b222a079c4ea911f13153186685875505460a546ef8ebf1ad521be30c886e98930f9470c8db906263782537c3a713920dac53783e51b7129be2f983a7079226340f381ef127a27944e48a6f13c52e9e63083111b392b8e6248d6719f62b8c69682a519062e9c74380b319da16426b3c30f1b3a0a8c6ef4ceda39207ac5304c83853233b2636c62321b931266248c8318d9312618783111891310e4128d79052a0a6414b8d1d1c02146c5f548e984d23d222f9ce4507d20f941d483a7138e27a42f988e9188625344ec82f91e260da48e58d6698870e9c72289d9188627a26f1c03f0455310e0f38ab9a2d22672474c3a71d6639141f483a713b23c9c4748a1b0db642ba474c3a70752))) (q (q (ReplayFast.packedGroup 6 0x11a42cb8179091620243ea83628b03014c0ef808701760c041238b5b005a349411d860519d61a0c84981150d7a0cf412e8a73097b18ec11e834d8012004c075433d885e110c220906d1b810976028862d21d1091e0298d25047633ac3419093026e04e409583ef0d7a0b4c5398ca70c0a30842f785df085e10e48368db28477091c12e823b14e50c064cf8301067a371c123825d1a8e08ee11d8b5e867b095c12a824116e208ec6a943019a663414131824d169a338c11dc13702720fbc16986bc84473a9c91b40bb83be064405d40c195f60c1a05dc3f301820fb2043c053010e454c0ef80ba818309ec14082d3249902ee1ea895d07e606444cf8ca119aa095c660408780a60f5405d8b8112ba077c05d80870d6e188c0608233007e0fbc098c2d7027d02ee25e932703be424c0438623018208cc005803f0cfa02ec3978729001a014c0f581c5026102ee2c0847909e21af405d81408263188c1ea895d0dd6143456085908183021c31184bd0416077c02983d50712478c37083f312ba2e0433e80c117e21992060c131261d021e25e81df21261ce4043804d217e3ae4281809123220e249688140810f1ce40439319067a0fcc02983d512022572043c4bd03220fb4043813100a60f541f9895d165a07dc0f587390d06082c948823b05a208e47f48fe30e76164c06082230f7222b45c88db3251e28d2111c20b04460d34180802482630fec1fe801909e2450a043c3f30e7212f410581df04fe1994098808725f20d3431384bf87fa12fa313c3f302621ce434180530c4e20c4060873b0e220c2a060c57b0afe0302313c30117e112f66549113045e00fc0048e8b03be014c1ea8115097a08f4313866b1b7a229414b8d8116ae1d546be48a596562fb45f787558882180c13186451d5a0bca335c3d512ba4d541f744bd83be32a4889822f007e3a2c1ea84bd133e25749bf8cd4897b014c08a88ad17ae36cc5ad8d431b6e0f9e2208e1483bf014c0ef84bd24b61d54452866b05c20f9c0a08b810e264942335c8e903be12f43aa820b21da014c4a89267008a04b4943864904d23fa478380eb016a19ac39c86ad05b919ae1058fe9268e1b8433e8bf10cd525464528053120322b46de471384d21c4a474c4bd114a43b402988e921ba36f457987b91ae634f41aa8d68915b2bcc6c348a583be12f46518755a4b60fcc17081468e2718e49c646619af236c46158d4d05ea21343e142598e26096455b82431b6209046a6424384861982389cd1d1a0a097c1248b4d0db32adc67144bd80a60f5425e83f30a162572315c2591a3a341412f8b4c84b309645b2825316bd096612c895e8bdf35fc14a8db4897b014c28584bc8b5318e455b938d0289142e6c3933b1b7912f61ea8191133e25746748ab71c9509b61fd83fd097a00620efc0530d66077c09d813907e60b841368ceb19ed09b60ef813b07e604bc358805304da0b72170c27324cd077e35987390a06014c5c081df07e60b841398e7e85c30fcc876819112e2267c31c8ce883bf1acc0298b811945014e17085f30a1622941ea895d00a6102c35b896d1749014e029850b05c2229408192c723a21aea029c2e10be643b432088a507aa257428587390d9a07dc36c805302062e9492d8af90a0613c42f781df0bd225c42d48377130a25f44c0807b12f116a66d28be3054a37aa170c50b114a16a431583a722260e2439c86e11966255435d86b70a060b82315d05d0b533e0c02985a907e5142e45281030cfa1c4c3158a7f05220e9c076800b20f61f8c285462b8e26229433e92910d061b64029820f0be607dc0f583ed076a3afc148800b003605b416682c50c564a7411786650d6609d45514713a0ba0e241d38ebf114a29fc1ea895d0d064c540058a9a8db30fec1fe801909e241aa332c6bd027a09fa315c2830fc618ac4f28cc912a118ae51b8a8f147a29e22d4cc9d1461142e6b38a3085c34ac4148894f0026002c1f783f3028604fc1668503013609dc35b405380a616a433e82e10a0625042a684c7114a040c28545a980a6229449c8103252225342d486830c5629fc14883a7146203b400580b3127a1f8c17c8233078a1d541f18d668c57014c948894d03d6447c49a45a9914a040c17080530a0625042a684c70a174a444a689430b2e142c49e42e1914a040c35d82cf05c2050c0a280b317550b862f98972820713f43448e870d76474408140538cca07ac17086892522254c33281eb05c21c4c948866d02f215442cb8053223e16a42de883d1cfa41e44f445a989aa132c50180d71429014e4cb8509115a165c2a885a90db20ddc8d486d10f2a20f441f8841104e202c41b878f20823d44480862b1322014c28880d7090e132c4ca471385c24a44344866503d61c4c4a9c993223e2832389c59727710b8633282e10aa2229439c86cd12e6131c27e84f102762abc00c8ba512da1adc32085ef03be1c4c39e859312a5077e39c8623041e17ec32481df045d17be2f786e103be45324b6c739163a1b8482e896c963b1ce4311895492e722941ea86bb0d7e0b3c8e8814124b625ca332c2e1114a0fbc53f8665059a1aea332c3f30a062c7405982910bc217a433289710d6d2c7627e84c70e721b341f98aaf174a0cfc654827311d61adc167813e955f15444de90d5234529fe1f783f3114a19f475f82910172) (ReplayFast.packedGroup 6 0x7c47ae91af0fc6258a0aac0270e6a1cb41d48053020607c47ae91af0cfa1a240768063133e0bdc0ef8ae3035a0f8c73183050d8e0c0c2f58015003605f40aa823d108a2b940d58541011e40b425c92a883bf0ea4344840f14ca299c70f8a62835b014c1d48027020607c47ae91af10da058e1f190192536102a013c05302060ea40f88f5d05be1adc01391cf0b120b241b44087974233d41528d0c804f0b7c35b808709fa014c08183a903e23d740d683e3004e04bc1a6925305b1009e02981f11eba0ea404382df0d6e06b41f1901909e2040c1ea81150e36108409f82d5082e28c41538eb923b208ac3dc802702c6077c11d8b8b044635746ab8d6118a212143fb4417933e354442287b9082d10860cd8085035604cc11581e1054e26d42058e63060a4a9436385eb1562023a0d6c10303e22e541f881ad05a604e415385d885bf014c0f88f5d0752040c7a480870d62018c17b8a310a060b7c245853716ba0f8c9588cb308422adc09f453789160bdc51881f11eba0ea40818f490e561ccc30a8537255e2a0c95889568a6f0f8c95886530c721082245c10325623b0216fc05303e23d741d481031e92018c17b85031462021c35882a718e204bc24583e305bd140e3f192a504fe0a9a17bc1f11eba0ea40818f4905ee0f8c80c929b136a102c18285e31961102e5179348810f014c08183a900c607c47ae86bf14ee29247a486530bc6185420583e3203216a41828087133e354420bd29b145e26d2205cf5d07523d2417b83051462122c63842f784b2267a081c1f1071e420a05dc5a50ca62ab430a90ee80c7014c0f8918300c6037c7ae85031d7643740818689212619442d48a8b19d9021e20b8a3080c7014c0f8815315cd014e03183a900a6452c105868b0582036c39c8087027629d409686bb097e02ec97a869d268d02ee03183a900a6452c105868b0582021c53a87390c4604b425f8fe9272a164c06d840b10c604ec35d864103d607dc36680df05260f5408a823f043a194413492a502de198405d9291228a1aa429b8a3514e21be48588873146639544ec40bb8fd23772043c0630752014c8a5868b0e720b0406d9289032245d2031c05300c60e9c2f98087017628c417b8ca1198a4a9475984bd99b20c8461e42f78be646fc17b85f307c61cfc4db44539ca2347418b8e02867b0cf4229829b187d114e61f8317052a2f5219ecc3f062e2f1c15083171ac502ee031808700a62dfc05d80631462021c1d3833d04fe114c3448f3103222d72229c063074e0cf413f80bb1462021c029845318e20c4c0c88a6a867b018c04385f300a62b5a05dc0631462021c1d38053067a1cc49528c7101760e5c245ca6b06222afa19ec063074e05bc0318a31010e0e9c029833d04fe0e5c5ae441788a633c4638427f84fe0c1219ec2a70e6a1cb41cb8a4085a3339c6b7832118a509fe1818711003600347d480ea8177343c031408780c617cc1d3805307aa045475c87b9010e02ec7c78f49045646bc66e8341007e1adc16a8ced1462058c0ef8b8b0476088c6ab831918a108ee5928bb882c72e1411d824705322ca45d88bcf17a22efc0b14247980a0c645ee423b852e0a7c6cf83191b9102ee0c880ba83bf077c6ae8033044635846af8b551a761824220825c84470a946c88d3f0bde2d620efcbc517862c9c5d78163178102ee03183a71d72021c2f9805307e202ec01f8049028e423409f81df0d660b4413f41df8be608ec61e8cd717362d0c6638cd1090a062c4ad40bb80c60e9c75c915f010e17cc029811504664be430c86b70d7e02ec47b81330be6077c11d822319a908ee2f993c68447304c9078ca483bf17cc66040bb827e0b5495e408780c60e9c2f980451d42437428d86190d6e1afc09c819107e20b4c95e406383be021c03180450446444c117838907e604ec09b80ba84474be48a6873881771afc35e851b071249b48f140638476018c0ef80870176424c123833d0d7a088c25e8844867b04ec649424780a608ec0318ce503be021c05d830119d61a0c3368d250186424c1118b47048e131c282850309e204ec097906d07e60fbc60a8cfd06ca0ed430184410bbe122a123c0630476077c04380bb0602088c5a3805319d61a0c3368d250186424c35e833d192607dc354841708be295452d8a5722822962111c1371925018e02981df2126021c05d83011a4a33ac341823b048e0f5408a82231692098c2f78cdf00c604ec64c40638d7a0b4c20b901900c6347c22f85808bdf098c753883a844734941ea8115026e04e409583ef0d7a305c1698cdf23d2088a123c42f20da348421c84411a4604e45a4423b80a6077c04380bb060233ac3418d25212608ec14a8247085e41b46be8439088235fc09c8b56848f077c04380bb060208ec14a80531a4a33ac12385030d7a17bc53982d307de04dc313c41708bd17be12b8605022a2ffc4288e9f246e306c0958b57005a0972123c1df00a6021c05d83011a4a08ec12b82950c0a33ac3419093022a41b46be8039048e1af42f78a7304ba2ffc5ab885102563a7c91b8c1a8bdf0b4c80c80631af6160652e83c91449091e09d8cac8477077c029808701760c04692860519d61a0c33680c32126045411d824716b600b42c084c70a0a140c278813b20da0fcc1f78365076a36cc220825d0917296c52b895914aa)) (q (ReplayFast.packedGroup 6 0x102c5428a1b24aa05e41bb8a8122321bf44e986cd1fa9102e4cb90b906f34a4450d436989663d8a19ec1e707524a8a180c4fd0d1a12748fe86be81f313f427280191ea607ac07c810502610bde57c82be85bf4d3c4cb42d1874a0fb214dd39710ed09fe27e8fd284f719fc342425383fe332a121c4c50031085627a8eba83bf0ddc96941d586de0efc2a883db22e6158c85041af9e863baa0d6c1ed1eae14142bf85d30a62426a0d5cf6b0afa3f320cdc0f102ee16bc2aa84d1083606662b6888683030f0438383791df50406417888b1f15036e2ad81e902fe06ba047d0c3114501f62788107097e023c7e8807d03d606040cc819b0356036c0d686a9020e13c408084bf098211d40ea85fb03be1b1427b41df872a2d120eac5e30c360c1c63541ad841e051c0d6813722a60aec47641ad801e13c48cc81410d5a137c373868b01d5036e2788107097e06040cc81ab01b63f4403e81eb072906ae105851b1062050206dc199020e06047e8808f097e13c40d5820d1062050414086ad08ca130c06d82c50a1626d20d5c27b04f2190403488311d8e22aa0cdc16b174e010c0a041018d4204020ccc07d03021aa408384f10b6e11942608e5f10ba1af40ea85850a5a184c31a418189e21aa435d41478422082c63541439b5a24fa098c1450076050a05fc6cb0b7d023e04783ad075e1aa405f40c198ba36bc18c8d98817f1a2c27886ba8177396c6bb8bbd05363462047c1eb00fb1aa408384f1098221742c6909680c72bec8d640278182014c0f88027011e01f435980bb028e3afc79a838f00c61a0c329868b1eba46bc0428365222a142c4cf80bf227a0602060c05303e2023c03e86b30176051c0138f35071e018c34186530bd61a2c0428f5d018102fe3419150817701f402980271e6a0e3c031808f0d06194c31b85eb200a07c47ae819b03564e649d890d680fb023c3458053004e3cd41c781f11eba46bc03e80bb017e30246e78d3924c238aa05fc027011e1a2c05f80531e6a0e3c0f88f5d222a018c1b28085133e04c40c0ca6914ca298c26a859726c904c602981f11eba018c0138f35071e023c34591af00fa02fc4cf913d0db63acc640864314d902fe05d808f0d16014c0138f35071e07c47ae91af23dd02ee047868b00a6009c79a838f03e23d748d78ebf026101f6047805303e23d7434191510176014c0f88f5d00c6009c79a808f0d161a0c1c791af25221abc3548215071e07c41f78181059a050c0a2830100fa066c0d58ae1085a294c2a040bb811e1ca4397868b00a6009c79a838f03e23d748d7867d0d06021435e84f1003202ec1078ebf052202fc2fd8013017a143411e925f0b2102ee35e8053004e3cd4047868b071e07c47ae91af01764e3411e807d027e04c6285830081770b74097813311e5023e02980271e6a07c41f7873901761afc35b84f1033206b42bb857903be090c047813084871d2c10ac6c30de9077e013873900a607c47ae8f35231a0fbc05d86b7071e4ccc0ef8301059a452a0efc293129e33aa0d6c05303e23d7401383ef1e6a02ec35f84f103321adc39c838f0e7a4bb42c385830e221bd416b808f027e4ccc05d86b700a607c401383ef0d7e13c439e8f3503324bb416b85870b061c4437a808f027e0b341c78ceb22960c02047c1ab011d066635186b68177009c39c80531e6a0e3c0f880631eba43b48a88652810b014c0138f35071e018c27e90930d1229dc05d402780c6014c01384fd21261a2453b80850d120e3c05d40858752009c849868900a607c427e8a770d76018c1f881990175009e01383a900c6014c0f88f5d0e3606b40ef8215010a2a2c62b878c847708ec04382a3149508ee1878313238d085602981f103be0fc40d6802707523d744378b950d6e06661698e9a810b07c41f8818707aa0454042823f011a3a6c140864d1cae06646988d371a0a2d3430482f5005e1f1c3e2876b107201cc727804f19e60b2c60c419983320bd43e387a704062db41ad8e208333372c5af860b06b63a243d68dcd0ec60b247278d64810b07c41f883b5133e18ac042807d0332069498482150476496457f82430c7a08f211dc2150c56094c12082571a9a2adc6fd42158c563474682826104921b6469941df804e0ea402981f11eba0f8c1c781a320320d0475981df133e4a6c4da8a2f16d2321c12a8d2e83bf014c0f8802707520e3c1a081a3035a077c76480b31515077e09f8cb3054d06b601383a900a607c47ae867d01da4c6463b82911d923acc0d68a31067a39d20d6c05303e2009c1d48f5d18ee3b240d681a3028e1acc75983e320320e3c98c8a31133e4ab494d8a2e835b19f41d480ed00a607c47ae8027263228c40b1ceb302ab114c6eb8d11063a37a2013c0270d12018c33e83a901da014c08181f11eba46bc0aa8ec104fe06b44cf82f703be058c5ae41ad8752040c0f88f5d235e28c42f68103235e07c416881ad052a316c1908da0835b46bc64a4155804e19f434483a901da014c08181f11eba46bc0aa8a31035a2d741f19019042a040c0f8929b0bda31844d183c5198628b210ac3a900a6040c0f88f5d004e46bc0aa8a310cfa1a2407681ad042a0b7c11d8ac715b20c6457442df95b62b2418c8aea847705541d48053020607c47ae8027235e088e33e872d0e6a255c4b141ad82aa009c1d480530206) (ReplayFast.packedGroup 6 0x4eec4d845cb929a4eec4a540f99c16095c695404b81f24dd400c804b079a3d8c9728dbd10c60fbc1f6857d096614bc0fa81f706ca0e247b585cb20162d9c36c825504c634ac30c8e0a8db3244c49b89ab20a6269a025d375132a264c02589350db2244426683cd1ec638240bc83ed096613fc1c489910f26261a36cc50503ee382483b84c91321012e1ea91150b861b6483b838b1156012c70340f993ca03e44cc48ab9326264420089968ad727a44ee90590ae615aa452c3d315323812451ca4507a628ec70248878fba262a43bc40113b921d650f899921722792434c96f1531218e25d8211041e349c45f485d923603c44f748459386282449280e9018e2fd2421c9e5106342e450f482f8dba384240ac6d508391be61bb86f8900730b46ed8bf48bc30b2c70244a59d2e490a20ace87093e129402384150bc23b023fbc70722cd007e00f93148fd30d0c9828a8b1d821e323e8c55b0eb51ee654986d5152d1d6e0bf8ff28eab092c671474b85422c7a39fc29314620eca39ec04b17f91cee7fe89088e5f05448d640b7816e078237cc6f91bdd1ca61b58dee8df3462c70246f581be4df2377c3c90ac101c6377892b00e224c2377c06d00d62942373c1ef19951b6651c90ba8d970ef479e46c78c822a9a086c179070a0432362d13910d91a8e6d183151a091a8606f908c8d3b1fbc7b0469b89da116a34cc70f1f9a3c0a347c5490daa140a180c1ed07a204148ae42f78d1a0c0406f82f687f321d499c41db83b60fe2080c70902011a161ed8e7323a518de1e186368d070f2471c467f8c5e1a6233ec5771fa519ae2ff8af086db0f541b6466584a249122bbc3fb0aed05a61c581688cc300b470d45f1890a389a158c2b10be1194e01788fc8c7b07dc8b5463b8c0a23ea20ec05313e10fde1fb841c8c6f1c245274635899a4b12311c605181914961e385248c37132489145fb841e46da2f7cb33167a047459145ed82322cd22ecc3d1097517067d185c08b0b11a42c245c182fe07947878d408aef17942fa85768b6f0f443538105069d16a61fd83fd0485161e7f487968b0b132481d40fd87a628fc702407d81fa01f22c1c1e5219511c623881b088cf151c2648fc8841b1c1c7744145a542059c1c6808d08ce08348198145003225922c0c6a909c115e60e0807c8aef2fc41fe90d3003115b63c484a28aab0b1413c45378b42333a270c4e10ddd145e3be80f2841b083410582788a0744bc28b44f58756148224bc13b05850f5e70283d71bdd123603684d116dd05b6297853102d90d3e3a987510a7e3caa0bec48d092e164200ac01502fa42f20eec2bd26660b020b6c74f0b1e0772010c211001e0084105816d069d139635580190d350c8e17c886906461f4428f8e4883b715fc0ed44df944628aa260c6911f4d11de27d935686f30dbc76e433d87f215fc67741c985f231a2086c47707b502160b380d52291020e347911680a7014c086899713c6020c5038085143244545428027142e286c92a89230b2e153c96e408580a604344cb89e303ce233c4688083140e167c3848085142e153c8b289d307163cdc50d92552276136426a89231f0a27f2042c053021a02144cb410d93c6014c0869115142e020c50385971e2e0de2086c9e31432072449184c1021a0cf450d410d821a014a260d0df098107264f18a19067a072450d44c383e24e3a260c0530106281c0fa85c1142d12fe1318fb88973467415e448b9d5e1aea0b4c169144d072602981f1021b3d8c626838b096502161e58eca80df3b8c971405380a602140f7907713fa020c50383cb021a4b6c8ae8a0f26f60644077810508d226b4491903b102a200c037408593c6072404283788393278c4cb81bd14321c240418a070b3e251c029848b12460724507937510f2286a245c9971432251c0bb80530106281c0fb90170a0a41dc2e9857b0afa14b42458f631435122e0de87090b3e16bc1e390251ca6224c507937b08d22c8223ac6870c961afa232c009276504360f783cb0222457205fc78f1d69014e4f18083140e285c05f8a1900a6248c08685c088a71a1c8bd410d907a39f4784810d085b3d2c50d410d950a0432210c225050102fe50b9147128e278c05f916513a502fe0418a070b3e35144cb80bf1c7e27041d292a303d621c44918a1b09b222441e78b4f135902fe4458f2d017d105e83f8e0687d70f2c1f6408393c6020c72e80832236020c0f7808514360fac041440b89f2239a1f5c75b1e9906c635f849f1de61292041c47b0106285a086d079132d03e61e192ee81bb0f2c1f54085928e4b2c4cb4083940e278c04189f1010a03747ee91771431037604182df13e102160428947010627c450d870d1e0a2264796879f1e5e265c06e892323ea134c6d58a0e81bb233c468827e810b020c4f88f21143202144cb91331fba286a042c083108627c2041c0f9010a28643848599119e234420589970a9e45944e9838b1e6e0e2c0f3817f1436495489d80dd1246134c26d8a0f13fa04342ae90e7010606c401e81671dcd037646788d101b9102e0428f1514310cf60de8f4081f3251c467833d081603e4491919b13fa13d447340f9879e03e2205c0851432286c92a92a6867b251c0428a191a8a265a042c0851246102c5428417128e079c19e925513820f2c96d8dbf03220b944d644178aa2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc81f492d9a5636f401d85b90272254497b892c92a316e409c82b3125b361c4bc844f8d66382c3028257125a10bc22792411c0e214c3d2913e925b1acc70582570a0e01042558e071c9a4d8c89f467f9a5618145b3804f1b7a09540168e07084a2f3484087670ede142c74f88350eae49042efcd4f0592383a23ec42f04aa00b435686511c1e267c1598d87242a0bbc002923081eb1e8c00282b30f9a03d222ac60504aa25f2085cd2b0c0a2d9c6de8255005a1abc707861d1c0e1094920885110a6215c74f87a50eda080c5e6850b144a30b201bc405006e321202ec23f00762c5c58d8139269a361c0858e0b049a09846a78def00be017404c8455265d042e32d813908ae28cc283903f00be1ac42558c2d1a9e383c47c92630cfd039e2dc80e70d7e382470691f304ea381c23e86bb125a134c3548a5e81cf36f401d8e0d0272485c7038609269a361c9eb810b085e115c0738e0b185a23e42ef87bd0f9a353c42a87c300be332c92082ed185e383c16983d6821704e4706850709562544616935904ea28cc358805f021528ce01d8139249d28be74a88a51c0e00bc905865281cf383470585ff008a02bc09780e70556361c32d8a2d1a9e0b5435b4a2d8c5a191441a8ff694574924851867e944f48fc7044a25a49227c61638d4e92df49246a788f3023a0bba312ce0d1c12194c70386250d7d23f601487770eda23f4064496d8052089499e8bcc90971db4064800500e91b466c38207014a25bc2cb86af1c1e197431492430f7a2154746884b2482101c13086d1225124066de8bf51c1204944b682931202496c70586bd11da0b3c0518c2c92db11fc092803312e6034c2eb86030ee2382c3e68d09240e361a2f8c42f0c6218242f882a512be1fe44b9896f0232218470480a5185a25b46c349859c1e0d3c6c349818c76095c4bec7ad106a49044bcc6af1c1d25ce019812508fe4334069496f80664d7c202496d88ae0b3c705866b1c1d259613188550ed6490403a8bcd1c1e23be028869399c230b2323c42f16ce04844af8e0d0c3e082c01983ff1c12117c23f80d30eea1dc474687cd080a175c3068e11240e361c32f82ad0d26191c32888ef268e46c24afc033054a12142f88e8f01a5256e5fa8dbd024200cc69591ef04aa080c84087ab000a492a07ad2431b0d0156051875700aa03d20b0c1330131052610283f50a9a10cc200882700ae05240b049578066218c4ab87750ee23a343e6895b1c16180c21c840492b71ab46848e0f12b3361c052924291d334ac101863b11d1255e092886301a5254e70686091b7a0a9401980130b72141c4a88c2d1d621de43b18c470d52383a4a8c03f00b612d413a8098929f04f466549319c1200a409082a50c12121406987750ef23a343b18f1b188e382c495c6b11c1d23f60028aa091f70f0470248f784c6048490d8d8700521104301924104ba215c6a7876d24e623ce1638c2c91db10e423f8603244523a61208e0b11cf2adc6a7461d8c3a41b2452c4430876382c3128e06825b30b40968cca90c7120423f8e0d0082381a422c13719951e4e09d8cca8d33030c70682c3090a0432318c481090a38242e5c44f1c0d0db6489893700da269a091c48102450d3e1678c2c844b028c08b80c88247048c48f410d9d2a381a085ce0f1a9e19545ce40598c62016411b40718a8e3992025ce6926a1004e02580130f2601c204ec5cb128d01c666581ef03d236f4086809d03ae38142bf8ccb03de07a46de810d013a044400c81d71c0a042c43186a71f9a12cc038864d044a1adc34380e90cce2fd49b083b723ad01c61b68071127d0276616809d1232246c48582e9226624a2174c3d10d4e0d3a086cdbd199607a40f78f6b09fe15f47048fcd100603e649489190d32246a04ec11d02320432009c01313ca012c66581eb03ca27cc4a485b70139004e4f2804b124a36f44018e090026332c0eb8e05021e044428380f9076e27ca07cc9251b7a079c1f6894901f20b660c889ae81f301ac5b38457185e03e2009cdbd108a24940258c2d023a04646658b6717ea00ec0728013003602cc16c89f304020ba40d3819d135e37bc1b3929f13a90b660f383cb012a0fb413582d88f3b483c6a7479383da332a34cd133121515fe2bf83b7077e27a22bfc9db078a27da0edc57f0afa0f44833874e821b2d9c9da8bf481fb05fc0ed409da266287a025c04b01fa1e4c04e937500321a9c3ce8699114a0db466581f90a0a1af43268863076a38f4086893c914b276c49f89f5102a4c323ced375245a1e749ba936d1232277c4f083bd06e213340e78ef88f3b246c42e89ed13b627bc93e84cd0f3a382440b84ff216e27aa3c9c0fd00960f7c4f940fd8096266404e9375132a26344c783b70d4e264c1b88def01fa0f6c3f388110f261a644cd88a39a36265a3c9d22d034e24445b384cd1c1213fc4c88585023a36f207ed0770862265c45588c71335027607e88a5114501c604e807116cd0db61b683991bdd18d64418e3e8097012c58a8b1919961e4c0fa81f711ce36f447488031c1213fc2768635217224f44ee89e102ee155c8234635929a28344f48a151406106c31a48e992522464965890a91cf07dc0fa8993126a24446de88031c1213fc2768991132a01b45b393b517ea046423389969007049408f812710051e4e02588748db3) (ReplayFast.packedGroup 6 0x3824480842f12ad01066de805d000e34ac05a8e0901722fd48f780310216381c8f980411c1610bc31d825712ce1eac3d68e0f0eee20d47588bff0d25042e69580311006017423f80d301d71dd43d388e8817336f405a8e09100634ac02e80070026467c01d8c2d0172382c3028257019210bc08580e901d60244275812282170a4c1598d87014e0bbc3e387c310aa1f34145864481933824705805d000e004c0208e07087227e488388a88173017405a8e091a5636f40038013108a136407440b59a5636f402e8007002624b45fa80b5085e115c7058605130102d6695801300ba001c4968bf5006247bc6de85b90082381c47487ab0f4a1acc35787770f8a382c7078eb104ae30b4099844f1b0e332c16582ed07aa0f5c03cc1a7040101765b3805d00f22fd405a8e09019202e483f845e81732d9c02e807917ea02d40038dbd02160504086812d115a02e498a412d816a38246de810d16ce017403c8bf50192191c2118e06821b2d9c02e807917ea36f40908029000e0a4c15680af1b0e1dc405287cd2486239a085ce091b7a048448f847f082d032674a8e0708fe10ec4fc40b596ce36f402e807917ea039c70580070d5e383c47b8416815f0a4c15680c9014a361a03cc05d1b7a2d9c0038977056e01143348d870e3a30b403c80af1c1202d431340d7937a132c4df40b58d5a09a47078d4f0cba12bc51540af80ba001c15b879301d101e602e8007056e011407580b501d22d9c00987931c1222944fc92eb115101766de8b671a56095402e811500f210bc0578e0901ae2fd48f7895b11fa381c3d592192452183c1868e111cde4a9427b40d796ce017403c80af085e34ac6de80d71c16117c023810b05263ce4285410b84aa00b4085866081af02bc7048dbd1a5609540038013021a0a4c2858a9d15f60d348f380b3004a011c8af80d7024726a426589aa821b045423e8d2a82171eac3b6897c815f10bc08a8dbd1a5609540168007015e2fd48f7895b1c0e113470586050c7625943d58775109502be6de8d2b04aa00b40978c2d179a1d9c3b4876f1d3e1e9441a86b31c16181433087572482177c285407980ba04545b38dbd1a56095403c8e09015e2fd48f781410216382c221863b11fa1eaa085d1ef17ea04546de8d2b04aa042c47e87c905dd042e0038613022a0954016801309aa133c21d88c9119626a406989bd140a381c3ba87770d021a2c08386491cae1e9c3e48ab31416264c642908505ea3bdc50640af80f238245b38013114a27e4454910700f238245b388a51b7a34ac02e8115000e1ab470780af01eb3afc28540af800e187470382551376080c07a908080f301745b38dbd1a5600b4003807917ea47bc0738e0b015e18ea073c6b3000d01e608a861d025e30b4359867f1c1501765b38dbd1a560954003805d17ea47bc09089151226039c217895b1c0e01e470488fd0f5618ec3288e0a80f310bc226807881cf004c48f8597000e19b448e84d50a9a38242de883f0d661a2c4058eed1c16249c220856e80bb34ac6de8b67000e03a4149805d085e039c704880308fa189a073cd2b1b7a1acc03cce0b08aa198202ecdbd16ce001c02e8e091006229448e405d8d66042c7054007800e2fd470680131b7a0a9403c8e0909021aec35f805d23e6381c3048973099e1aa4502405d800e2fd47068dbd054a01e47048481137a0b0c35f86190d76017408a8b67028200a416a80d31a9e1dd41258e8d1352194c10f86510826381a03cc05d00f2253c5b34079898e017408a800717ea38346de82a501ce0434217895f1c0e1134705826300f225b4616410d800e2fd470689310219039e5fa80291c1a36f41528d2b04aa4cac057c7ab0eee08946168079826a332a02ecdbd000e2fd4706805d1c12200c240891e80bb01745b38dbd000e2fd470680790586485c70385f112a501e602e8b67000e2fd47068dbd054a004c2dc8915137a04642428631185a381c28391f3096901760038bf51c1a36f415280290242048c48f89151c12121434c82c11c0e10bc2268e0b0bfe098c12e8d4f05921ada003c007108a001c8cf803b1b7a383400985b901d2039405980b5057a039c02e8e091006247c26590311241001e6de8e0d16ce18944bb80451b0e4f5c05780071c16098c3dd812c800f38346de801316ce18944bb8d8727ae01140578793022a081c30c8253047e092c12f93731a9e37bc186833f06524c6c70887391bba32140a6802b12de30b402788f9014e1ef43e687cf0f0a001c3e1807902be236c79082f092df0b5435d42539c1a36f45b3862512ee361c9eb8045015e1e4c70481150f7630b435d82d51a9e014451782ef085e1f1c3e1876b0f9a01d40018ab4815f004c2dc80e5014202bc616811d009e23e43df87cd0efa1f0c07981c705e20f54129462596ce36f47068d2b005a0954151835b0f561fe43b6896f0f2636f4312842f12fb2f34096496f96ce38346de8d2b054609541ad87ad106a1eac3b687f9005a03a415e80b301ca011c70386531c1225bc70786b11c1610945ff8bcd0d2525be5b382a304aa0d6c3d287c50f463a7c4b748f391e6353a26cc2b31b0e0a4c8f98e0709b2239e3568e0e89b325f421784d90482239a26cd13f10321e9426c8ec292fb00ec4a8823f0482026402f8d4e92a344fc3d18e9f0f9a3d9475e8d4f185a)) (q (ReplayFast.packedGroup 6 0x1547048127005e2fd445680511c16098c2218073185a0b1c31f8d4e80e700a40519273267a032a028cb67000e36f4009802d00ba0a4c02a8e09005e2fd401488ad024e11ec58a8b190c8201d46a780510496024470782cf185a028c06587750eba1dac02c879100e502461258051000e00bc5fa8029024e11ec92487b10f6a3a7c3b9876d0f86032c55082f3014610ec6168e0705963a2c13983d680eb187c1348c74805f049c23d849b0cd2381c11f802f087601d47058603120a09746a782651bde344c0c58347190901d6017823f05c209a46f78d4f00a201d43b487f3080a183470883551d0a377202ac979000e12645fa84931c0e23dc02a405d805a004c5b38dbd000e11ec02e8e09024e02445fa802901a61dd43b8875d0ed61f3405580ad1c16098c2218aa112da23ba056c02d000e004c6de8b6700ba02445fa802908f6382409380d30eea1d743b887cd0d5a02ae5fa8b671b7a383c9248d4f12b2383c6de8b671c12049c15682c7185a05044b484af125d02465b3805d1c12049c003847b09360adc3348e070876024422f89ba812300bc11f82691a9e014403a87670ed23a7c3f984050baa08da02ec00708f6124c24c8e0717ea00bc09080d30eea3a3478d80558d66382a016c01316ce36f4003847b1c1a00b45fa8029054a048406987750ee21de43bb875d0ed61f343b187c908de361c02a86bb17ea0a94014800708f6048406987790ec61dc43ba875d0f9a11bc6c3920d0592353c125923b069d015623d82a500aa383c3bd812100520b3c616804f01460b246a7824b0bb601cc17580f302f206ec1b786ca80ab2bc4924866b0c12353c7058e070c7209a42268aac805b38340098b671b7a00b414993d70122382402a82c9059a353c02e8e0b107648ac332405d9c0a01746a7405596ce02447048127000e11ec707865500aa3a2c11f80ab1c1617fc221924110a2215c74f881b2492137447940ab847e049c17082691a9e49245158e9f095e1f0c61682f305960f5a048cb67000e11ec24a8e0700aa383c16482cd1a9e38144838e0b00bb0b841ab8dee80ab381c3048b67000e11ec02a8e0b04c6109478d848f2481015632a802f0c120fd4003847b0c32499c17090dd04d237bc1868d4f040a492431787b10f6e213c41c87830fe61f94338840508121a5c38d86d3087e167470885030666062c2b38ddc805b383401680550d761afc0098b671b7a499c170823f015247446c387bb05ae30b202acdbd16ce00b470481271c1a004c00380df0556361c35d86bf00aa30b402788f9014e1eec3df87cd04961df43e186a71a9e03cc178892905a623ea02ac01316ce36f416a8d4f0496244c13982d700a900b6706801316ce36f4003847b092a381c304805d005a382c131842518223c6a016cdbd1c1a00b470784951c0e00bc022926705c208fc1348def1a9e01448e88d870cb6024405482d7185a484c4268767186102a66de83d707da26e2048c115023a427c616405d800e1254703860900262d9c23d82ab1b0e196c02e8e0b0fea3c6a02ec013000e36f45b3802d125501566de83d707da246a020c65b0c121e8c3d587ad0f9a1fe43b18ab50fe2102433c8359015602b42ce87090ae900b624a8e070c1211ec578885b10be3a7c3e68e8d24923c6c6a78e0b04d2499c1558d8711f21c4c616401396ce36f4003847b1a5600b412a801300822fd48f7812101a61ddc3e48bda808336f46958255005a11ec24c849b1c12381c093861108762064202850b0ff61dbc5e68075185a01444f8401396ce36f46958255005a001c23d8e0d0546204c3d587770026326c5fa40139b7a383469582a316ce00b412a88130f4a1f14513800708f636f47068d2b0c160a8c5b3802d04aa204c3d6876315e2383c3d287c50f561fe43d1877b0f9a2c5458c84c7092a381c202843f086a004c0208c2d023a013c47c8d870592353c16682eb1c0a0d741de852901e603dc40b80a9096101066958dbd05462d9c12a899f005a204c3d187cd059e0b546c382790cb6064414489b905ae2202009c00708f636f47068d2b0c160a8c016825510261eb43b18af11c1e1e943e282bd01be0b3c616811d059a0bac4408918800f010402a801300ba001c048842f1202105a048c05517ea004c70480b51c16010402e8e9510c6381c21c89f880ab004c05a804100ba001c15b8669019202440744013816a382c02e8041007e001c30f8013162a2c6426392171c0e180c05c8bf50066015421780af0d5e08bc707823f04ce18a43228d4f10a2214c74f87f32472016420380570a8a334c87940af80aa10bc02e8041242e381c00380b917ea00cc05a8e0b0c060fd42638dbd00260a4c15686d080ab01744a780070082187c05786af1c1e36f402e803f045e099c6a780b51c1609c411f80b917ea004c2dc85070956031490d80551b0e30b490082cb07ae246a062c01300ba010401f80070c3e02bc11782671a9e09c405c8bf5242e381c05a8e0b1b7a2c5458c8119199630b48318187033a321406288ad018e0b9c90089ec818b00cc4dd89bd1ed203140a4883c815f001c02e804101722fd41568d87014a0a4c90b8e07006602d470580130b721abc70792430f7e1f043bb87e5015e393408a84ab0a0d02e615b813901d102d60208dbd00ba001c92d91f305260adc7038bf501ce) (ReplayFast.packedGroup 6 0x25e4ce8095a66227a2048c385144244dc4cd408f93da24244f540758ab6036c19c907c80e71674886405f9252249c4858e81124501762ce86d50a923e82022c6ab0032083c022405b99f6071202cc1830381015e8038e7880ab19dc2eb867a80a315f43b040078bea0ff42728006809b05f40724045859a12ea020c6c9061500e6270852d23b500de51189b08063011402684a6805b033c00180d2802707a407e400787f6090a002c60b243a0d6a000c00708f636f4009802d000a38240188037007e187c01c8e0b00820a4c117823f04ce09c46a780011c0e126c5fa88ad024a0b3c61687571d3e1f0c17982cd07ad0006316860308720002020cdbd000a382401c8e0b006e00c40168013000e11ec0208bf5024a01446c380a5019e1ddc3e482ef047e09346a7805f24a5014630f803f055a0b3c1178c2d04ce1e72020c47b093619a4703823f04ce180c21c8d4f0c5a0006322885110a63a7c3f982370002101201bc031000a382401680071a5600e4705803723de142c16482cf0936353c6168e070872188a01bcd2b1b7a00e47058257000a3824016800708f600da01cc02d0d5a00c6002802d002600c4149803924b61af201cc0f523dd00c60028e0f00621af40028e09005a004c6de800708f6342492d8d87056e19745fa9207024a029402887be80630014704802d1b7a001c23d8d2b0062382c12b803780822fd424d8a7b1c0d00c669580051c1236f47078031185a047c01c8d291a9d00c60028e091b7a383c0168013000e11ec01c8d4f048200c45fa849b006e381c6c38819085e2542018c031024a324406940378566267c16582770151001601680131b7a001c23d84930932381c5fa8033000a00fc30f8037052622b492d822f1c16099c6a780551c1e0b3c61680a30232015c3ab405580260014016861f007e00dc149822f04ce353c11f800709322fd42498e07006636f423d8055185a028c08c923d00af4d14065405580260014016861f007e00dc149822f04e237bc1338d4f000e12646de88ad05960d5c7024037805a25e401680050c3e004c01f800709322fd42498e07006636f423d80371b0e197c156822f047e09c40548291059602846168119242100de05284a501a10016016800709322fd42498e07002636f48f780eb000a383c0168007093247bc5fa84931c0e00cc6de847b1d62034461680a5006d00160168007093247bc6958bf50926381c01980131b7a11ec47487a30f563a7c3bb8eb101a230b400280a51b0e0b1c6a78241247101463bb80ce806f0b3c6c3402d80a21afc70680511c1617fc6de802d0026001c23d803717ea0a9402a8e0f00ae353c126862d005e361c1678c3b185901567068007002600b4028803717ea01546de82a51c1611ec32a86290cd6216c43087631d3e1f3441987770f9601646a7824d0eae3d9434b82ed185a361c1df85e080b300fc003847b00be099c02c8099185a045405180ce80ab004c6de85f10b9500de7068e0b08f6125401b80550bfe36f423d80571a9e0934316802f1b0e0aac02d8271133d016e15582cd0151015e02f826724a500de7038e0d1c1636f458a8b191c1e00dc6a78055049a0814314865507ea17fc828866b087a10cc42d87631d3e20cc2ee87cb046e1a5c38582ed077e015c8568744806f04e401f8e0d1b7a017c1338099012a10bc01b80558526225c9eb40378bfe4144335826110be37bc74681a3006d01460168013000e09d402880550c661ac422884a280ab383c35d8e0d1b7a01445fa8013005a496c1498275007e001c23d845700aa353c3178059185a028c08c8e99019e09243bc8def0ec623ac57886071c21016602d816080ab115c02f84fd01310146009802d24b60a4c13a86191c1a36f4003847b01be0aac6c3865b156e353c02a86b11c1201441248def11d64c6c22c8e11190a4d5c30391fd0cea381c42f8e8d0ded01467068dbd002600b402a86b11c12496c01f8275000e037c55b8d4f05264e8c23d891300a21aa43538c2d199626ac02d903f260e0b5c61784d309e638141688a9518690156016801324b60aac13a86bb00262bbc5194041824a00c45a5863a805f196c8888ff6805b38346de802d1c12001c69582a30c1611ec0178d4f048201047078051185a0b3c6c3865b0cea216c42f87cd0f4e2ad4001881280a3047c74c82ef1d464832020c2410546182c578885b10be3a7c3d392390002204a017ce0d1b7a34ac151860b000e11ec01782d5059230b46c3865b1d0623e2017c6bb005b38346de8d2b000e11ec0168bf5005e353c01c8e0b04ae487c32a865b1c1e0b246c3402f806236f4151860b000e11ec12088130f461eac3d687cd0eee1d8c237802e80732adc009402f9d622bc44c2402d9c1a36f469582a30c16004c003847b162a2c6401d84950272381c01c802d1c16095c4098819011e1e8c3d487ad085e3a7c3c387630cd619ec33a8e0f0e36167432d86570cb21b546c3910d1c220b3c441888b0dd230b44168823061a1d5c7c38d4f0296057c02f8187012d00b669580391c1a36f4151860b162a2c64320802d1a9e09044098819011e1e8c3d685471d3e1d8c5788e0f005e361c15e899f00b209dc0208dee805f131c0348b151632016422487ff104e0d741668e04805b017c1378a32802736f4003847b16ce004c016805d0526))) (q (q (ReplayFast.packedGroup 6 0x2b402889432596277a056c051141a014450380891416264c02e81ef06ca4b6a044c08913ee02b407380891f8a057c4ed40e780a202b404489ed13b627d420e859b0e1a2054766817d110639544c740b58cde3024603930501d902664c8898b0aa602d2044c0ad01e6022404c8fc5133a27a44348fc51c7a267204cc051141a280c50d854914421b544848e6907f1022607980890e3602644f1934307ba274c17384f4813302b47e281150d363f142ad8fd701ce4a54263871b024e14841d581610132272483889d0824f166c17380c707ba26344f089dd078211a40e7840110121222073c71b00a2039c4ef83ab031a0f72073c9930132273a044c0f3015a01440738089024e278c4cb83bb1c79049e0938a011336279c26b8444811302b41d7805101ce03cc08a833d002601d41da81b11432234404441b180d203bc76d8a0108ce044450940f39fc203cc50d854914421b5480789e881e73f84056805101ce03cc84a8a1881e702b407981c1024f166c36a92991dfe2632079c4ff2695039e2ad8a0b140e028436a868f00ba3bfc0ac83650eb6264a056c0e7127e02b407380f30756049a079c0e7015a03cc028811501d226e4063841d1fc227ac0c5c06d08022cc481c8bfc815b039c05640f381ce01444f640e781ce2534843893c81cf0e14028818b036203cc1c281c91fc2039c28a8a1b1e7e278a0e4c9d91e7e27220d8c051070a03cc38d83ab0a42031c173811501d20f845f587eb06760ce41938c09171e2f8447f8fe101ce01b426b8446831702a41c280af031506662d7817b1cf641e20cac41b0aa616bc0bd819880a348bc02840f1906e1c02075c55301e233e204cc37b078221f47be4051813245ac0fb81ed00a2034e49f9377126901460698195013211dc297916b03da07dc27d84f3075a1a4406f84a300a21e242608621040a03ac20e8509036103ae07581c8840b037c3488e79008a0afa0e4c9e91436267459d89d881a702640ca916b03ee11dc2a1852f03da13cc069841d13b6263c4f5850902ee06c47b383b524ba1e8497985af105106c68b581ed03ee263c0bb85af09e627ac4ed84770a8621a44fb925d0e1a1e6c3d088071136106c3a481b113dd034e23b852f22d607dc27983850392034c7ce88bf11c5034e1c280d2839311dc297916b03da26344578f3f11c626720c0c1c9083a265c4e98181143507262ce86d5015605dc82f89d91d02272a055c98f015626720d8c6950071065604c916b03ee13cc27d83b1093a1e2417b418d85ce14820c2ca3f15a904a677a89d8813302643548038813304a404c890b128a06144a688a708150616279894109a2446c27c81ef07ca384c49a83c71279050e0bc87648253006404c85a109e6446c7a684f903de0fa42f983e50a5e04a40a1874f0ea6162c38a84b30d3e06c40a5827a8287014c28485f30aae050c4888927124224a40bb859d0daa106c35c41438be6050c5098995142a21e44f0414387d20ddc2688df8825317cc0f78a011322277443c92e5140502ee1b78179076e352204cc0990b4213cc34484f908e2026427c8f4d0b4213cc09489eb127e246c4f784d106ee246c49f89eb00da1a240c280bb02de272c0a1818c81770eac4dc84150175061634481b08253446c04c84f9167e3d342978129127a421c792894c825302647a6852f070a04a444e891901b6248c4718fb302de0e54952891702ba0722094c099223613e459f8f4d0a5e3c941c284f301ce04a479f818513c504a60368f4d09f21a2450a84d102520eac0b7936f031b2cdc63c84590d7d04a603684f90d121c6c2d084f3075a148420a82e7017637b424f80c307fe04a4223877e8177162c239875f16c6065405d418589e60e1407384f9030a15fc1ed418580da0e1434487e70fd63c2441b878f151a06349ae8aa70d9a14443208fa9088e1ad438284d10d2a1d0c50a40998132446c7a691a703f1026604c80ad93ea061449f40999e9a14b42c080ad09f213cc102809914062534494848d14290816500894b124e123450940ad9e9a14c488d81f909f21684279806907621a3482d81b10d76418c2c6869503c60ed405482050e8e226c3f783db070a02b2102c94d1f6e286a050c59d0141062620d81892169080e6fa8c291bfa352c68c8be70066086a0e2c74b05462e8a048c091129505ce4a38173127507064f39087144106ee1c28d1a812f025c4a6418b93d2346c50d408982fe07a48128edb1136233c49187ef26a626b41c6808901023e943e8418593b627dc40a8f9e82fb01cc4458889104620dc7c381590fa20d945bb416183d226344ce93431315057e85c898e829b0174029414b8bce17dc372802082930dac4c5414186d6275a09cd2cb13cd04d68678512825f2d045cc8121197d04b649f812793ee272c3ee89da82471f744a5410d9fce263a05dc56d0175042e8c3818481fb15cc1de933681ef24d485c893c81eb041409f40f3941a3cfc4ef40eb870a3cfc95f898c81cf280c79f89dc81b724a479f891881a721a47ce856a81a31064363846280eb07a403a40cf87924bea065c9f50e0e1b54780898e81931cec76640c59c7e3ffc0ec40b98b36104205ac7071ce21f6a057c78b0159026604c80ad928e4f6c49e40ab926a3a044cb40a994421e2c4a540a38e7638fa050c59f140d0266383857f20b1) (ReplayFast.packedGroup 6 0x1449ba90770132265c4cd8995132222ac2cd85490daa11a426489090c3601ec54f881d1042190434a8811100a20342c2904d090e045c33689110a0a1ad204cc0130602004c799907726ea01d4056809913ea24fc20e881513de27ac0bc845c815b3f2c0094099815a004c0ed80988147004c05181f703da07cc78180a303ee07b44c781f3126a266c4cb81bb1319028e051871b0756148402883a700ea004c05c891108b6031c4cb8549098e22bc458870f0b464dd47f08995115640ac36687370d5e015a05ccfdd0025028e03a8013014602e42e180bb131e263448883a513124dd406289948177004c79989db127e0ddc68d841c8173028c05c898d06e2228a05cc1e9015b02b42be8fcd002502b605c80751ed60dc40568946817302e41c280751ed602b449140b9870a01d47b58179015a27f44f18a8d1f5e3d52056c8c71a3621da051c013124e266c4f38f3303d227d44a580990b8a171c50c8509076e05e44fa83850aae0f6c3f588370f1e1c04546903d0c8228040348eef01a2284c2d588068133004c03a8a191296249c9ba8f6b14262804174806d01de119a03ac0990026014405183a724ea27b403a8051014602b47f2891e815b014404c85a3222e27e4009927512860e9c05689ec8147014404c8a0b0026028c4c9820913da0e944de8a070daa0e940288cd9260a03b43f440b58daa004c626907714520cec09740a3940e3ccc4f68f8d13bd0266028809903e607b40fb807513d9026600980510146026479981f5123e264c4a1819b26ea2812054c2e70d9d026602880a9013102be1a182a68133028c028891f13da264c0f48943013202b6028871b075614844ef82e7017502660288a0700a2282c04c89ec8147004c02880a313f202ae7b1857d1ed5028e0518051015327b49b689de814701445038051132601440f489f913da250c0518fe11415028e02880998376277a04bc4690a120e9448c8915216618d204ac547017102469a1893c811327ec29189dc8107135c26689fa80df17b459840618e0e1c344f3405f9c82103c35a401380be022402880130be628c402991151f06247c898890a8027017c009808900a2014c374806100de2884800922d027101be0fb8053015248b40798a0a80c324a448b892701920834485405f80260224028808300de017c2d18a910a02018450689d9143644c44a6406180c227b44e5841d226224fa030c37100c202441e08efb258615cc0bb84a912761b6c4a34091931626447cc899680c3264c95f894280bf01440448013010601bc02f86e9014202440309001133a3f9c09c4091821a025a030c09122f2018404c409183e606040b9405f8122017a041c013011206b4037c91b122e0dec06d4013811201440098083074e0e9404a806f036a07dc1ea841d015228344f489c70146280a054c3d5083a1b5405087071d9a017444183651e124ebc3a2406f923e24444948915123201bc71f4095924e266c51089e7259648b44a540838106004c0448095245a2444494891b267e248a04ac0830e36004c0558097015e02544a64097927e27dc065841c8107004c0448051010602442d18a911232247c48889291246246c0de870d0a4a2ecc34d89208123249c7f3899a8107004c02f8083273e263a041c0970b46020c06983851e7e26341e0856a80eb4de44c9405f812227d2009c08900a202a4050805f07aa0e9420e80ad07164d2c00980750fa204cc0ac868f125102b60f7808900a202b40da84ef0daa02d407389e914063c747fe935081cf1b54383805d1d9a0d944418f090e8a0ed47bd40b58daa15242848a0d128627e450285ad0d1e01740c48ecc815b1524028891f125224543fb805d0cde19041b293c519ae0ac49e0405f8152022402f934b067a004c03a83b5026647ec494405f81521c6c04481ad00be246a054c089015a02a41d381ad124d02b67e2934b0026085c03a40a9811202a47f280f8815302a44fa4089811202b488a80b50dd2014c07386d503ea3362064c6d50b9a164c2ad805d0d1e3b341b2815911061d6c7848f4f029102d60288089015a17342c9805301ce050c08a83a501d21b540fa9115016a049c0648fc082871b5450689df111e3b32073c089015a07d4029911501ce1ba44eb86db19b1039e88a8051141604541d2838b01d2148406381f5222a41dc767873c815b022408a8051015a039c38d83a70752168c2f98fd7202605bc074852100a6445c2a184c71462031c36d81431282100481588f11289050e51886db06fe05741928b8d04261cc495540e78112014c07380ad024e1ba451086d5027305bc4a6936f191d049e044811500a20e9451080e9138e1b5405a40e78112014c056808907aa15242cd80e7024e1ba4079870700ba1b5439087f71106222c3208f09101e208c82789090a261a5431484031b9e098432286bd221220d427f89fb0f96076461c4127822a01441d280e9024e1b5405a893910f226da093c1391295039e056859b0112039c07986d50d1e049c0f7893502ba262a093c6e919b103ce4eb91311295039e2cd83d5022a01441d280e901ce1c1c36a87211116208c48480b512ba3f0205ac051018e02d2073c11501d2252c4cd852103de031c83b818b140102b60288a07011202b42d18a310be6445c36d8943141a27e41bf815d0b5a050a056c051141a)) (q (ReplayFast.packedGroup 6 0x3cec4f94065a0664bac3fe81090d520234743806505b9020e047801313ca028c383808f0105028e04780a30192032e1c593cc81930e9400989c3002627940098949124a0f2c1bb83c524b20b944d78389016f0ddc1e28df28147023c00989e5011e028c38380838026266404192e2813705fc05b901a813313c43fe8109206604c4215809a811f0264047802b13d1026684a8707011e0264063c2b900a5023e8bb808f0056456c7fa8aa88107020c44940a3874a028a062c38b25b502ee57b8b05187d02d62a88ee0815f07544a540a383860e241e58f7a81430ee417183811da1025e6318dc30a223722039c2cf057d01a61b88f0c8057004c0158097143a00ac04b899b269e01a2015c01300562874015807300262792039c0690056004c1b88d1b142d00ae034830d00e6279c1e8802b0ab20e1c509892709a646848fa402b8a9e252c1c283b702f23c341bc868507b61f9c3f587d5106e1e3c1af8701207a1b0417d860100560592039c0690a9e46ac420883700e64b044f14073a356211c3f78f5500d301a4039801313e501ce03489f500d201cc4ed40978146025c4c691770141028e04b934f0143028400983de8143004c4cc40998f723b6204bc069012e276c8d5883f1dda20f473e85991e3a41e42da4073a35620fc776870900e6107204bc01300d227ca036c4fd20e901a61d2806900da27141d288b711720e2c00989c3136e3cdc78a89888113331c660889f04c23352036c08900d20e2c4f3809700da249a04bc8d911ba3cdc4cd83c30026287483c8e7d107a237446c80530b2a147442c8a1304322802044c0690112004c05789e48113023c1c5806d002623541c588d71e6e2664384892521ca220c626808900a6282405086d51d55022600988d711aa0f9425d8089042a28440e889fe81073bb4041406d83e23132034c3a500d227141d280131386023c4db4069812e01b44cd894b0b6e266c04f8927002628741f488dd13360f3c46c84bb0ad2014c509817906ee165426990d10b7626c4034864d084101b6036801301322522036c0b900d9020e039805280db004c04b89990b6e004c04b8999013e285c2ce86d50a12004c492809713320f3c4f287090aae01b4392888b11123b1441188370a260ffc87b852f0a7605e41bb903d244a2a34034864108c227fa036c3e90026249404b8999079e235c336866f141202240418a1113fe1344036917b0c8232ba04bc013012e25244a58099811e24f204bc01302ee025c0518a1d13ce15440de85af1ec60f3404c870500a6284c1e190790a12165405a81ca8147004c05189e50173431402940a3812e1c24051801311a623542ab88e50e1206f40bb85af079a026425d8053142217f41bb83c3074241e47bc85090daa167476f8287050a1e6417e819902b639a45d9882b07ee107c09a4097838e004c0fd809713ce249c626836507120f0c02988f51361025e0e3801303f605dc05c89e5123246ac420878f2526025c4d140b9838e004c0fd8d45038e2494626805306ca0e241e188f5144502d63cc8429033102be7b18705014743e4029407780ee335a04cc1092301025e1c48c4c811f3fd402940898d4a345c2134083842a052c25d407b97d636c41528e0080eb1c0c4cf4021a02e15f47b140179816309418a8c188027005c0098369004101468b4898e8043004c00b83ad075e168c2598f1f0de21a2c39b86a715a21ada00bc0130132071c00b8021074e49d47814021802e00840098505252d008600b809900ea004c028937520ee008420e807b09c601d400b907700264dd404c8021083a014403d808901060e9407480b48107166c04b892080f7166c28489f513de276c730808e8043005c83b801326ea02641ea8209015d005e04c81c7002600841d3801703e63c0a02bc7311b95005e03a809900264dd40108fe1074e071c0fc845b0756014407480831fbe14fc2e485b10b461c3c65a871b0a420c3480c86a7002e1cdc3af86e306860d1485481b3076a14d435b82a7200a2adc74382cb047e16440dc90211cfa1f9c1b88203038a0f6200bc6a7002e015a010c07b03ee07cc0108099002601d4028850526ea1a9c35e86bb0c8219b405185af10ca02e44f5893f083a3eac76340b98b3e02e407e8722817303c444440a39432284c5008ecf10ca166c23484c910010086280857d0a0a004c9ba80190d4e0ec478f86bb08ea1bc455586810dca3dcc1cc802080f7004c0519375013201d403d83d5074a07d47b18705083a25742cd80890cde1b54392888b101e208c484891d03b227ea044ca13124e28040cd894a80f70264051801326ea01d41d880af00f6020e42e808280f7004c9ba8099038e1a9c00b801900ea022478f87510de61bc41da8eaf0d6e01ec2b99336811301d404c801326ea167c0e386a7002e1c1405c86b700f719040448921123a248c250807a8113167c04485531fde1b5450781d113c502e600986a726ea006433686870e46469444683b50d3902be4fa8a13124e03ac5004083923627ac4f780830329028e04c81c71ed615f427f801326ea00647b186a707623c7c37986f1002e122a04cc0a30132168c2e88505014602647eb852b00261c3c1d585b10b4610c48dc852f0ba20144074871b07561484009870f0b464c940578736815b0f440ed816d0b9d026605180750026) (ReplayFast.packedGroup 6 0x252449d9165127903961c789a3136226848b289ae815308fc08783a90252072c34580fd1fc20394084810d221e1c4451481ad067e004405487810c72062a0e5c1290716043c1d483650d16043488786cd067e1b848a5805312aa1aec35b84c70c824a440e581f31f3e07744f241f3929207762ca91b28397287c49481cb129904a611f83970252043c1d48365222a07740f3815d0d161ce436681f903e626620fcc1f90a9e0f145f941dd821e445409483a9047e0d941f783b507960574345873903ba1b3414182cd0d6e1904101899913aa287c0de8e4705f21c343eb87e10745080e2a786ff10e63c2433181f9957227620f9d16913a90626418899882bb27a44f2911f131904a6948810e81cb0074007820b041e4c4c072868d057903e649a8637127502ae094899c8147221c4ce404180260f349ba80ab1ec61a9c97280190e2a0b6c8d2852f0de63abc1148f4d0d6e0b0c0ae80a30086003402080f8821f043c1b28189071607e40978203076a014c0bd81f28407080c0bdc17b133a244405f893482f742e4494894d02f63962101c93d13d226342ab806107921a0c7ec824d1b7d07e6087818900264dd400c83cd01563d8c35392e514521c5c38a82db0a5e1bcc7b98eaf1e9a08a435b82c30316119457e4189821e08fc097801306ca0e5c2e681f50afa0fbc02986e91ec60ed40c441f393ce4eec4f44189831220bc4f38f771335078e1e291190a3e44aa05fcf4b0aae02fc44a41df943e076e1e281d9a776014a087c10f13ca28741b28d1b00a5070649e89e90df62722087c1c1071605f408781d91442249c4a58f4b20923baa0ecc1c1021e0e2c0e2c17d039e16648ad81c4839f05f48ad892883971654448410f83820e2c1e68069047e3d8c35383ef21ee163c38a82db03f614fc37981e301a61764087938d1d5e08a40c5900d058506ee2cc91650375048e510812313ad019649d806513b107164a68551226a3baa0bec93d123205f44f341c186d20d940d881c11442275c7a58895106e21fc02941c1836216642a78c0f1eb227620ddc87113b106c64f386d7139106be4f389e9110a27220c6c999143a279477a89d4831706340c582450ea906b68ba815c833736fc5b4812117f106565ba8b6d0a222ce20c6c18b169a09045a9418b96be0914682418993ae4eec4ec41838db226ca0c0c5e3060d05f60d791aa82ef1b5c4ec41738a9e16fc8d585650ac61bbc510416d943e25248968a1c80e7024c880406d81be1a3427e849d00da1bd49c08e9d00e50596034928c800f17940034161a1c2014a0afc4d5232d057625c82c282b738c46de414ba37a3312085c3cb021502c60588135846a04d2083c65b1d060a3203ec4f1020e14f40c1807c820f041c78785788293192c229411380d2044a0a1d03d2082050c1288d46828712fc81e40b182f2077a050c841106e028202dc0b100b504e6034929c826b0ddc804413386e22582098c0690e7d04be00986e6824f004c1f9411780d21bb2086c06922250426009857081fb004c3cb40f980d20d42079c069069503c6034834881db01a41d940e780d20eb206dc069075d034e2fc857681a301a45d440cb8526310a064c069119902be03484828153004c2c340158a1e0052015c02b24e1028e30a8970814301a41b0408f82220064845408380d2089c1a98043057501a6009802b074e0eac03489f3138627940478083014626641dc8fdf0a5e14fc0bd837120f21b3c3cd82e705c61f6449289af06c60e340468519046a3b4a041c08f002601a40158083141227941d589c3074e27cc4a480a3133207f41dc80a102ee26bc1c28ed105ce24947e79037142227fc0388a16814700ac7ee808f802600ac03489e5143e1c341d380a28107004c015806913ca0eac4e183a713e6020c3878fcd2716266405489248107004c015806913ca0eac4e183a713e6287c041892505ce0f72041c013005601a44f28a1f0e1a0e9c4f983bb11aa235c041827f133206f42b040838056004c03489e5143e1c341d389f3077641644a440698056023c38780831f7a3f3403482de811f020c01583a70afe023c14d89e8811f020c7aa87e70fda3c247968e3b0859020e01583a70026276c047891b015e1074064898f03fe06f406589f72032020c1da89ed02f63efa065c02b074e03244c7841d0b2a3c5c4ed40c9805610742ca8545074e276c7ee80c8815f00ac1d3808f1236276c46188c5127e02bc065898f1fbe406480383b520f239f420e883d0a3a38dc4f78bf713d9032e7ee802a811f00ac20e85950a8a0e9c4ed808f0b7d03267ac89f6811f20f473e808f20f2263a047c02b1fba00ac1d389db13ee03244f68597011d0326015938b015f00ac1d389f713b610742ca808f8afe3c2a041c02b0e1e3ecc8178345211e3f7a032c5511eb100ae0418013143a0194041802b14410196032808313ce3b5c44c8f2d1c762862032c083015e019488f8a4280cb02bc041806513ce249c4cd83c71e2e07344338597142603bc8448a0a80cb020c1d280af011e004c0f889e71336153c9718895113220dc796879f00ca284c93e92fd01de282c7e184fd140205147dd8036815f020c4fa80cb011f023c04180ae811f020c4fa8083011e279c0bc83c51f360ddc4cd83cb1bb1023e4a58083811e004c0158a1f0e0e023c00980830147)))) (q (q (q (ReplayFast.packedGroup 6 0x79c88a815d00de26742a78f590b2a014a037c06d03ce00ac88a929102ba0ea401083ed076a3c64029406d80424a240154061984601bc08e812116f900ae041802b13ce0184036821d004202544a5855706ee05e463e91df03de0ed44cd81bd24ba3ca43cd81590fb23dbc0784095810601b401081f518f9020e0158a1d00da018401080950106252a04ac02b00da01a40108c7d03ce4b7c92b40838aae025471d805280db00ac036808313ce004c04c8122810700840fa812680db00ac02989d7143a05047c840658246279a015c06100ca004c01083ed00da31f40f781f500a60264015815901061b342ce809c810708745438083007a1552015c21d027200ac057801b001a4ca4110409d813a05e41bb8ede813b253440f8935078624f2036c06500c2008400983f303de07d4036809d00ca0084009872880db01b4032409d93b224ec04e83c91315028640f859d13b20dac36e8fec813b409444a88370f1e1f64058406580d60184032821d004202740508a1f13ca25241e28f4b02f20ddc7cf88950d9a1f647b780f281430274035806500c2008406380a0813b01ac03280bf02ba06240358065017e166405b809c817f01a401081e701b902de438815c813b01ac0328069004202dc06e809c816f079c04e40a181422532032c06b00ca287c4ea80a986d6078c4f24089a5ae29f2032c06b01520184010808900ca079c05b40658b3201940d840b782ee16640bf8e6d1f2e27244e6854f078a136c8c7409d813a267205ac109038102a60358061004202a4039c999143e27547a783c9019e05b41b588950aa61f644ff8fad0ca201ca054c06b0b321b5c2a789d91eda262a044c089124902862ab91ab012b210486c80a0811324648b289168097012c029406180c226c40308089015207d40f7893700da26cc04a89a28153018403589b3135e166443889a280db004c04c406b80423a941b4406180c2004c044806d07ca01a4010806b030e02a409180b5016e287a05ac1870b3201968b28064815305f44f2406d80c201a4009808900da02a40f3810e815326644cd898b013745944c6406d811201841f2802100d601a4009809b015228844eb83c706fa3762035c06100d20da2030c09900d602240f781f5004201b405a83ed00c20ed43a288950f1e03dc75a854b00a502d60bd89e880db244449490b9123101ae04c806d016a01b404c80bf038a252c035817906e61e5402940bf839e249a036c0990112079c0368999133a266c2cc8871131901b6044809903ce210c036815c813b288478a89e88133008496f4089813a02244d780bf0112026449b89b1136615442cc8f59134502fe0448021006e0f3c1f840b9934626c48b289a0816b25244f28925017e287a044c021011102ae01083cd276d026e04d89e4815302a450f89d5078e0df46f940a98b32459478b89d8813727241be81ae8133027404c809b09be26bc4d889a322ca03144d0409b8132008405488d91336287446e892725760f2c08893b70136284c4eb855d09a6014c07d8a0081530dd405483b507960f340ec899c81530dd40548021276e31340dd80fc815300844f2898d07964edc0d84099804202640e38127006d026604c809d8042049a04cc1c7004231340ae806d143a287c988807186ea0762036d0df02e500860c880208083063409491651ab500861b2804100da008401381b5134e014c0fb801313621b5431e89a9202e14141f7857b0afa174c1da852d0a5e060c206874d20e626aa010c09d071601040368365004e014c0fb8013015218f483b83ef076a00840558a0b140205e40388099142502ae36a93bb141a280c05a89088153014c0fb894b0daa18f483b89431956250204ec06d072e130c020406d8082009c020806d022601b41c580a9015602744a58a1d14422a944cd409d86ca077c04e83651a8a076c4ce409d87160d944a683c5013902ae0368037071602a4055894b143a266c2ab907907861e6c5b588370fb204d40a140ab80d2010405588d711aa0f3435384bb0d0e0fbc11484970d7502ae1c580b902c224d2051c12301f2028c0c589d4814703e405185991e2e02aa036c06d072d04262cc916513b23c5c4c540fd93aa078c50f40e5831a153c0728c0f144246244cd40e593b2262c98f89cc80db010494d80a9031a0394020815300da275c500899b0e4e22f2036c04103e20d942cc9165139a190c8d984d500da273a05acf811ff502a64f389e50152014c1c590c5127902a64f289e7072e2724020836502a607c44ee920909aa01b44ef40418322010204ad2cb130d010605489a3116622d405a8013029201040d680fd1fc21a2c887810d1fd2269c1b6833f00a6042453b9159135213b40618095135506b605480b5035a268a020c0a9016a268c1b281ad008226cc1e2818300a5010602080b4835b0e5c0a4c365071644544d089b11dea261c79981e3136502d605482d9032202d2094c6d713cd02d609480a91226268c05a83a90d161ce43668149150a3e7c4d94149a61a261a05ac9a3116622d40bc8365136200dc2cc846b134e052405a89b282930f3c0a484ba825304a405481ad135e0e3c4a441ad87521a2c39c86cd03220d9449b89a3071626842a786fd10e61f547848e471e96261c54289b2825302a40948389071624da0c5c7dd143d04a6072810f9296) (ReplayFast.packedGroup 6 0x8c635400f801e01ac1f18065004200e4518820f04163624036806f1a0a359418b829d00ae373a037c20f041646d41ce88be80db083c10582111a2235c414a8da280d701940078021007228c4105821102aa1cc410780cb104a31c41878b0d0fa50196007801d804203b2007c20f0416008401c8ceb001e22ec2fb90db0039008e2fb85e70dd500766258146801f009c0108039041e082c007801d01c6454a00ccdb11af20a647004011a51606e486440078022034c00388e11162447c46b4011803213b40324007800e17d42fc85e509ca004401185f9011e16a2003c06b11ae22c446081bd003217e4355800704da03bc26390a723e901ae9ba801880cb1aa4136405f8a9e0edc7aa82f90fce1fb43ef8f2d00ca16fa02ec539194100e601c89b900ba0edc4db40398072271c30b805c807300e402f898903d601741da81c301160da202fc06b00bb01bc01c805d004e017c07683f280bf017402f89c30072009c4e286d700ba26d40c8838b00d901be02e803907aa07c44ae406d80ba00e402f89c30386262401389c512724e944db405f8072009c4e2801303ee446c4e08fc107e626f436a8365032201d202ec05d1386017c01c85050026382202fc9b700ba270c01c805f131207b42778fc1137e132488d89bc80bf26e401c8fe7266224e202ec9b700ba131c4dc8039116e039c9a7898900be3c8433e893880bf00e49a7898906e2153c4e2806d138e017c54086631e16240c37e8939112a165430081790f1e1f640c9835f19b6063a036c0391f9e4e8406b405d80ba154417f88470fde3c8c4dc40658aca158c1cf405d937201744e3893900ca4d3c4c440659e8a00e202ec9b900721d0402e898903aa24e4788805f83ca05d202ed0ff138100e64e08039138601744c48e3b21d620f202ec039138627042ca805d138e21c44db405d8072017c02e806507aa1564100405f80be271c02e806d0ad22622036c9b7122a00e44e18ad300be271c2a7805d20f2066473e8419107a109c96a89bc80bf00e44e1854f00ba24544db8f4b078a226479692d5199a3da44de8437137500e648a805d0d5213b401c84e7137a26ec4e084d70802017c70e405d922a26fc02e806d137201bc4c4807109e603ac4dd407180da26e448a806f131226fc02e8521137a148c4db406f80ba148403689b900de07a449c80712382271a038c05d00de07a449c891500e206ac4dd40719382148436a904480df017403689b90a4202b44e389c1223626f494c89b680db0174097805d002626fc03691631f82106c4c48521138e27042a985091f2501b61ea91f700bb26fc48a89c300ba26240e6806b878626da02ec9c300ba26fc48a84d300d5019603289b880d7270c4db806b138e3d2c44c8f2d23e901ae4dc809f00cb079c4ae405d937e24544e184d300ba271c92391f480bb24544df89c300ba26244db8fdd138a4684830405d877a0732025c04b0232047c5f2404b984e04945bc40419942330414a8cb680571e340158a8a806f0a7c6b2402b81664152010c0410056044c04c806b10ea01040158113009600ac013899b13ce010401083c3006e01bc4a540378056009c025899b13ce0f0c46e88d90082026401081f102a602ac5008a210cc6225444c88370f3e3eec93e803701de0874081808d00fe059c996404b80960104034802107da0ed48d5883d108239f4064806c8097012c3838041005607c40b283b5004e02642cc854f2276131c0a28071006d012e020802b03e202ac013809902a605a42cc802111c2237c501854f013a16f442088371f7600dc10e8103011a01fc0424041808202644ea8041013200ac0138a1d0096010404c80948097010404c804b00ba266452389e480bb01ac0208099143d012e025804101322522025c05d0056008405180410132009c03940418056009c02089d70b32010403589d90e0e0104041893b0aa201740158aa5131607ac03e89d113920f1489d84cf0996012a020c02b004e0104035808300c9010601580830082028404d81eb004205dc9d7854f011244ac1bf893c8143010404181c7016901060158027013200846228040810700ac0f8805d011a1a840418153020605644e689cf2052014a041c02b004e01740f8808d02a61a840418a01141639ac02940838056009c02e81f1011a1a840a980a3010602a405083b5070e0f144c640a180560174051810302b2028402940a9810646241b581ae814700ac0f880211899027626a903480bb017404c802b004e28744d789d500d60df40a68a1e80bb00ac013806b013a4a6c0328053017205dc1ba805c813b00ac013809900d600dc1ba854f013a028c0a980e4813b279c4e489e9019e263204cc02b004207dc09340958056009c50e8021188a02a450f4083944227644f48a03141a16647c58e6702bd01b6036893c80df153c064879b10824d9c810406da0f224d2025c9cd09d2273a015c02b0752008404183ed076a01b40f7806f009624d401583a90df1020e036806f00560ea401083eb03f5012e037802b252200ac1d4802101060fb41da86f90056071c1d480950d163f8439c80f70d9a0ea44ba897b20f202643cc804b12fd02668b4896b0d2213cc39c897b0dc6074429b8982812b243485c890e8107071c0fd806c80df01bc03681e7005644544cc9291108501be015929100da)) (q (ReplayFast.packedGroup 6 0x1f409a8c0717ea01a4081806b01ae3024070808717fa02fc2f18619232a300c5f0831317d603cc1328145166101f615282971c1a3654081806b1c5a01f4024832d029901f61528e0d00d2035c710806b1c5a040c14b8d95017e01f42f18619232a38a46f383131c0203cc1328b7300fe3552043c1030092021a070c10300d201f40708087865a03ea039c07325fe096c04382a506224aaa039c2a105462f9c187807281bf037c18f83111b41037e632831318b502f607e831f170a314203dc1030db6014a032c06517be0c445f44065863e0c645ec400d80d2035c0358103017a01945c28299048e2fec602831f170e03cc597800d176a092c03d8c0104e6037a006c2650019019603580bd00d2035c0818bc517162e0c18c831f17762e1c079800d04e6099403240bd82060a5c152830d1b26054c62a80f90bc6038405e8b87062638cc6b640bd81ae362c07980bd16b1054e18680d71b160c7c18c8d771ada03cc5ac800d017b08fc13982651b2201ec69f4045808a1d32054c0bd1ced01660548058821f3a3442440d98206004c4d789a5134626b42ca80d8808f011c087414d9bce0c64646414b9252004648c8103029624443ee890b00224d0c48d414b92324624081414980262492027c8f9023a013c28b87be80ff04841f340678a5a14c4033400d80fa01fc0068180828f002c83d4143820a016208dc15b19750216042809481cb0a9c02d402f853200ba06ec24d145903661b383228097012c5e58c1f023636a204bc0e5012d01ae035808386d6040a03dc83b0f6e20d43168603279501ae035806901da037401f80d900f6099413980831b96051c03480ed01ba00fc06c806b00f60994139808301ae371c0a18dc4828f01a407680dd007e0364035807b04ca09cc5af8083828e020c5b9414780d2035c0a38c070242355471483e71c41051e1528c0317fa0a940a2c337176d050e19b8d46826b2f2414c8c0680f701a4076807b00d71cc40234065853201ac0328bc3066e2c9a079c27101e5041e0098134800719d4083885f00061e9c40940639f4e018a0a0c141063a0c3c584414195d60c4c56d413f96220c5c56f41398296331a09ac19d040104c61c98395034609f2097c86d020504a60898102824f261c08489a4813f398c04f412380d2048a092c0690725048e0108394822f1a8c6334111833e04fa02bc0571a2204446f44113897a3282088c32118e502ae05581051725008e010802301b5043e01080da821b04244f940e980d203a2085c069072904260818013269e45c2081c103002601a44ea4103820601a44e583d501b60dc403481c900d227242a780691eaa1fac3f688371e5a4ce42df86cd0b2e3ecc4e741038262008207ac09b0e9d02ae0f280ab01e903f65c58dc9053e2f5207dcbe1171e0c6460440b59c761b7438f40858526021201cc0b500710086010803881f30a4c75440f7898200e2079c2931bc5018e149806281e30a4c69640ef852621ba076c29318d903ae1498cfa81d30a4c3f140e78526455a072c2932629038e149889681c30a4c1a040df85263d2206ec293277903661498f8e81af0a4c75c40d58526199a069c29325f1033e14993188147028c01c40cb85264ae2064c2931049031e1498e86818b087c01c40bf852608ca05cc2b5007102de15780388163038401c4097855a00e204ac2a90071022e14780388113036401c407f852608b203ec293045501c6149829080b70afc01c4047852603b201ac29301cd00ae06f8038801301a42f98035004e00242f98069004200e4038802b159a2b2c64a804704461e32023c5f315962b3401080391462007c02d8047022e30cc64f87310e564c5c5454071804200e43f1830319f6258a015c5f3146201c465c8317062a32fc61b8731005501c60108039146200242f982a10a7217cc010803900561cb439a804712c62af455d9156808f17cc015872d004200e400f805b01a23afc567849080570084015803880870be448c4035804200e48d791d50b124f1a00fc021004e03a2004c0350be6007c004802100d2003c0588043008e4754398809500a500d62f9801f0012008403491d500e10026034800f00423b0405980b1038617a482a8009047a00d200fc021007228c4034801f1d1646bc116822b0f5e47642c485e3001a014c1838089012e01fc03e824706320a5c5c5401f8be6022c01080390f1a00841e5801e811717cc0454007800e170205ac007223902c6003810a815f001c2ec40ad800e12ea055c00710f502a600385fa8147001c06a40a1800e3fa204dc0071ee500960038024812b026c04a401d804e007204fc09f15ba2c3c18b8b00813f027c6248ae8813f0c3c18e8b06813b2c4c576830f1615022e010808a8137008401c80530a4e0a5469c8d310a22313a04ccc0917fa14445c740959b2e31642888d8c8117258c01c408981122e2c0328511173d022614c829f1499020e59882a516bd01d603a80831ba60c646ff408580d229ba041c075063e0c446f2407f9b3e2f7414b8d6c80fb2e1462a4075991631bc1898c7a80e7021c6cf82a117b901c6545803880df0084153803880db390c11d8c830e962fa418b8ba280d734ec1528bae80cb35745e040238d1600e2007c023001e230a011c8bf0046017c45d40578e32169a011c20b042222ec46a80131896) (ReplayFast.packedGroup 6 0x1cc489c40458016008401f804a80170084034800b006f03b428d807b006700246cb8e2d0532373a005c00b004e0082005c0250066040c571800b02a900ce3988046804b0094019803700420fa4020402780120cac0138b96806f00dc034855f008901060048040808b009401b813702560454019800900d232dc6508c1319820e6c14a826b04ee32949078cd4806f00940368045006600dc0818069254a0172022c04500b601b6009807880b7040c01b80250066044a022c025006600dc09b8128806701a49b44025802a01140198025034e2e6a016c009005901160048069004203cc05d4037834601a401b8394807b04dc083403780d20d94004802107d203cc65b92e7023500ce0048271005b02ec09740158012030c0168023002a016a00bc017020500b60618015001202ea00ac0c300d200fc9d1804b004601141188e9d0bfa00b400a8115006e01b40198b7a806f04540528e291c4223b47128033827a00f200ac02d00e6196c03880a5007e01a402282310bfa3a74061804b00420054019803680e7030c01f804b004201c40838069008a4bd401181031c5a323418f8015006d01c60168069018600fc0258023008a3a7411885fd007901b632d80c0807b335c3ac8cd0805b00fc03480451d3a4bd4061804b004600240818d9500da365c6c6802d001201a401f804525ea365c6b280c3009600840818115023232dc60e9307020e069c62c831f006d00b6016803d0eea1b74087406d8012030c01f804b0046365423d8481090a363c90b8d8c809701a4069801e808b030c1388083006d00ce01f806907064bd40ce8045006612147498674808b040c711831f191100de00480691b6235e414b802300b638049d18dfb006e3a744358df6806f38042ff865b047e099c6a6862d01ba00bc217847b1d2a34d2018c10317122e3a013c00906562c3457a401f801201f46e5803717ad0036293819502420262004c00d001200840348393001a01b40048095000a093c164801e801b009c0068009012a02dc0108069001e012c2bf8031000a09dc039804500e217ba039c00d00120254018800504ee012c01080270afe02dc0f2814b00c201c6165819a80630034004804b02fe025400f803105922282025c04b004e002401082830179012e013804a80db0024010802700fe040a018c2cf059a0782013c6a700d2011c38780090e9a1bc41828751001a025405b8021001e040c0138393006209dc04583d10596026c030861500ea044402b403180d2011c387800d0012008401383930e9a1bc41828751012a040c162813111420172013c009012a008c00286b6801b0024034800d012a0084081839502de21b200fc00900461ada006c009012a008403492a5072a04b2004c035001a01a400f8009008e009c0a38096804f003408187350e62027c07380e9010d00260c88008803f1cb4023401b80d2003c25980f4801b00240c880470be6002403483f1001a169400f80270062006c036830901e21cda036c10300d231dc0394031808e003403480d500e246347d3402780d2011c2d2801f239e0b1413c80e30d75007e06380d70062129c05980ca801b011c2f983f1059600240638069001e004c00f802707960b3407486b70d76193432486510142141c2d984c50a6601b4077800c80db011c081806900da01cc3998bd281032d8418a8b38809b016c02686be80cb0cc49c9400d80d6040c03280850019000e305865b00050166009810d1331012602480e48023040c0a48011016a24ca02ad28b0aca3c2a025c109020626349a1899c808b02ac0a5403d817e0152015c1030026285c02f89e2804b01a41cd4015834e09c41c8400b80d21cba004c009008d00160098103004203840968335000a03e400a819d001618ac09340158206038400a812c8017040c0708047025a0cd404e872b0e66008c034802500164c24048402581c200140238a610026040c010812d066a03e4012819d03fe09e40d08197013a1cac3998615004601a4375918d0a1a1b0c2c885410056016c02282c5030a46ec6f0402b805604ec23c84b70d7500960818015866a04e2002c0e100d205bc01e80e1004a03440818047025a0cd404e87330e5638d430a80690dd646b42f586c3029e001413c808d034a024c2568014800b038401280d1008e04b43998103066a02743958069235a053c01e823f1c6a02dc011826f0b060dac7178d1d1c0235e45b2847b0cb60012012c025007b038409686cd02b2008412c80d8804b04bc09a810301c2011c0968335013a1cac3998023004201a40078279007a4c24048804b004a02040b5404b807a004c0818641029e03ec02c836b0afe06741008df3027a012a09ac103008e04b403480210c2a1bac3618f25058a0dac2bf8df2825f008c02d412d81c2040c034816281fb040c1bd89a481f71cac399861500d2003c0228535036e026a07cc1fd0271038608180df95c604bc03492a4811b023485540c18cea02fe748802c817b27dc4ed8a89131d014602889da8153279450f934313e5024671a80a900b5012e1da8069001e040c1e982cb06d6012c0a5867d025a3d1c048894c813f040c034809e80eb2444084891a80cb01d403282a501be0302006c06b02062e1c00680bc80e701cc685406580ca112a043c141027e2c0a03fc9a513464d0c4d9407d9de2))) (q (q (ReplayFast.packedGroup 5 0xdac7d88beb16ca375c0908042802f074c0bf8069001e067c0928157018a023a00ac009196e000c5cd810300d2011c00a802100ee258c14b8731019e046c66c831f1879005601a8003173600140058b43198204840118cd70052002465b801508f6121483f8cd0802b02940664005805a000e0058009003200140018035008e008c38d8cb7168632847258cd706b6182c3d687631c9d001601a80b88007006400981ff00d2003c0138003000a18540574005804a006400981ff00d20054092800b000a006c013800f254a3e8c9858038802b001400c8013002a002c0188d00800b006401386cd004a00540058159033e0014315828101b1000e00d847b004a008c00c8015001600240818017033e00143158281134a03f44d98d791a3a38049a18002802f00640a58027002a004c0ff817f0016040c01881b3005e075c36f8117002e04740408b4c8063009400d80b10112009c011801924660054004810300d214ac0d486e910da0014395832f009900be0138019002607fc034802f254a3e8a017c019004e01a408183090065006e0138019002607fc00a810300d23744017830910da06a400d814b006200ce2bf93488063075c018401b804a008c0138069002a1ba400c872b005e3744184810310da4c0c8c6801303fe04941e880130e9e006c327861523d500c608180130152002c0bf81b306ca153c366810300d20c2408b80170dfa047c76a402f9ba201a48d6402780d2009c6e891ad0206015c0138dd100d20c0a013c01901b6009400a810300d203dc3888027033e38cc0aa4027820601a41828056804b00d400cc0190be6011a00ac015003201a400a802101d63adc1f485f3006e040c03480270d8a2b8a00cc021001201a403b851b0081005600480690026080400a80190172146c03b4019820601a41ca91fe802b01a40b7400b80160054017803d003200ec012810300d205c40a88138805f0064081802501bd006600a8025001201a405c851b0032005405c80690a3603b40198103063e00fc0178069002a146c05c80ed001600940818c670062032201fc103002a02e4034851b01da00cc18f8313001632346f38031a71205449df8062805f040c00a80b900d2146c0768033063e0c4c004829918b201946b840158016009400a8009020601a45618ac517922fac022803f27462f5c0258c030046301c0178bb704ce4bd46048031070606745cd402f8bfe196c130862d0f663fdc0178ab505121d8c23681bf0ce6167c0804045802a00945f5810300d22eb418d830f171e2f840a88ba71735002e0128015001201a4081802100162fac0228bad00de0c741878c091cea) (ReplayFast.packedGroup 3 0x567008b651af204146d88c2b014e013a008c069004600841ca8583029e0042009c0050042040c1b5800d000601a463f839503ca30f2008c00900d246b40248170801b0034002898d0042040c4c7805f00b100360028021020604240284005806a0074001c00b001201a40078003002a001401083e50be602ec00f806b01ae033c30f866d015a014c0068010800b004c00281030152040c1b580050afe005c786802a802f15fc08189db00aa27da002c0030026002c081800500c2246c48c805f1249001600a8013040207fc002803500d2075c7fc801700d212cc3a7852f002a004c7fc80030402002c0818d0102b2)) (q (ReplayFast.packedGroup 2 0xc0068005005a01a40078fa30146004c010800704720492003c01102b2005c001800d000a00b4034800f1f46028c07f80130042002c03380070215005e001800d00d2005c0a18302802f000c002800d0026008403481e50729004e008815901c10046081836b002600340e380050046000c00580090022) (ReplayFast.packedGroup 1 0x1000a001c001800d001201a400780b901550026002800d038e008c010800300160024034801102660052008c0050245001e0088159002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28226 : (runProg 6 (evenMask 217) (s28226,get4 s28226 0) p28226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h30 h60 h64 h78 h87 h88 h91 h93 h106 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s28226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u78 78),(R (R Z5163 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1742,Z7027,Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R Z1041 u88 88),(R Z5611 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1959,(R Z7260 u30 30),Z1959,Z1959⟩,(R u120 Z2764 120)⟩,⟨⟨(R u87 Z332 87),(R Z4676 u106 106),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1290,Z6494,Z1290,Z1290⟩,⟨Z2093,(R Z7430 u88 88),Z2093,Z2093⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u107 Z547 107),Z5037,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,Z6902,Z1430,Z1430⟩,⟨(R u109 Z2319 109),(R Z7600 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R (R Z5192 u14 14) u78 78),Z922,Z922⟩,⟨Z1807,(R (R Z7109 u30 30) u88 88),Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z4016,Z194,Z194⟩,⟨Z1107,(R Z5762 u106 106),Z1107,Z1107⟩,⟨Z1991,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1991,Z1991⟩,(R u120 Z2819 120)⟩,⟨⟨Z365,(R (R Z4761 u14 14) u78 78),Z365,Z365⟩,⟨Z1327,(R (R Z6669 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u43 Z2216 43),(R Z7454 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z604,(R (R Z5075 u14 14) u78 78),Z604,Z604⟩,⟨(R Z1490 u30 30),Z6935,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2357 109),(R Z7641 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R Z5271 u106 106),Z990,Z990⟩,⟨Z1853,(R Z7190 u88 88),Z1853,Z1853⟩,Z2628⟩,⟨⟨Z244,(R (R (R Z4148 u14 14) u78 78) u93 93),Z244,Z244⟩,⟨(R Z1145 u88 88),(R Z6068 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2046,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2046,Z2046⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z402 u88 88),(R (R Z4912 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1350,(R Z6777 u16 16),Z1350,Z1350⟩,⟨(R u107 Z2241 107),(R Z7502 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5096 u14 14) u78 78) u106 106),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z6964,Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7667 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R Z5391 u106 106),Z1007,Z1007⟩,⟨Z1887,(R Z7230 u88 88),Z1887,Z1887⟩,(R u113 Z2718 113)⟩,⟨⟨Z292,(R (R Z4188 u14 14) u78 78),Z292,Z292⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6316 u30 30),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2077,Z7406,Z2077,Z2077⟩,Z2979⟩,⟨⟨(R Z481 u14 14),Z4981,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z6838 u64 64) u128 128),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2299 45),(R Z7574 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3326⟩,⟨⟨Z775,(R (R (R Z5141 u14 14) u78 78) u93 93),Z775,Z775⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6991 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5167 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z7036 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,⟨(R Z1064 u23 23),(R Z5638 u106 106),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1965,(R (R Z7277 u64 64) u128 128),Z1965,Z1965⟩,(R u120 Z2774 120)⟩,⟨⟨(R u87 Z336 87),Z4732,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1305 u93 93),Z6528,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7435 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z568,(R (R Z5058 u14 14) u78 78),Z568,Z568⟩,⟨Z1450,Z6907,Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5203,Z927,Z927⟩,⟨(R u107 Z1827 107),Z7133,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4052 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1126,(R Z5778 u106 106),Z1126,Z1126⟩,⟨Z1995,(R Z7321 u16 16),Z1995,Z1995⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z4767 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1335,(R Z6719 u88 88),Z1335,Z1335⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7459 u30 30),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3189⟩,⟨⟨Z610,(R (R Z5080 u14 14) u78 78),Z610,Z610⟩,⟨Z1560,Z6942,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7646 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R Z5298 u106 106),Z994,Z994⟩,⟨Z1862,Z7194,Z1862,Z1862⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z268 u14 14),(R (R Z4158 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1187 87),Z6176,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R (R Z7368 u16 16) u30 30),Z2050,Z2050⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4916 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z6784 u30 30),Z1354,Z1354⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7526,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5116 u14 14) u78 78) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z6970 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2479,(R Z7683 u88 88),Z2479,Z2479⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1019,Z5438,Z1019,Z1019⟩,⟨(R u45 Z1892 45),Z7238,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1218,Z6342,Z1218,Z1218⟩,⟨(R u120 Z2081 120),Z7413,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z499,Z4989,Z499,Z499⟩,⟨(R u27 Z1416 27),(R (R Z6862 u64 64) u128 128),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2306 45),(R Z7579 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩,⟨⟨Z810,(R (R (R Z5147 u14 14) u78 78) u93 93),Z810,Z810⟩,⟨Z1663,Z6999,Z1663,Z1663⟩,⟨(R u113 Z2511 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5173 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1779 u106 106),(R Z7062 u16 16),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2532 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨(R Z1093 u93 93),Z5652,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1979,(R Z7294 u16 16),Z1979,Z1979⟩,Z2780⟩,⟨⟨(R u87 Z346 87),(R (R Z4751 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1310,Z6564,Z1310,Z1310⟩,⟨Z2175,(R (R Z7443 u64 64) u128 128),Z2175,Z2175⟩,(R u109 Z3137 109)⟩,⟨⟨Z589,(R (R Z5064 u14 14) u78 78),Z589,Z589⟩,⟨(R Z1460 u91 91),(R Z6917 u16 16),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2328 109),Z7623,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z5221,Z933,Z933⟩,⟨Z1838,(R (R Z7172 u64 64) u128 128),Z1838,Z1838⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z4124 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,Z5956,Z1130,Z1130⟩,⟨Z2017,(R Z7327 u16 16),Z2017,Z2017⟩,(R u120 Z2872 120)⟩,⟨⟨Z384,Z4859,Z384,Z384⟩,⟨Z1341,(R (R Z6730 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3202⟩,⟨⟨Z614,(R (R Z5086 u14 14) u78 78),Z614,Z614⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6947 u88 88),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z5373,Z999,Z999⟩,⟨Z1879,(R Z7215 u88 88),Z1879,Z1879⟩,(R u120 Z2673 120)⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4168 u14 14) u78 78) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1191 87),(R (R Z6248 u16 16) u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2056,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2056,Z2056⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z440 65),Z4932,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z6801,Z1358,Z1358⟩,⟨(R u43 Z2249 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z750,(R (R Z5120 u14 14) u78 78),Z750,Z750⟩,⟨(R u87 Z1618 87),(R Z6977 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2485 u128 128),(R Z7688 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1029,(R Z5599 u93 93),Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z7246,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2755 u56 56)⟩,⟨⟨Z309,Z4436,Z309,Z309⟩,⟨(R (R Z1225 u23 23) u56 56),Z6384,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2085 120),Z7421,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5006 u93 93) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6877 u64 64) u128 128),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2310 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3372⟩,⟨⟨Z820,(R (R (R Z5151 u14 14) u78 78) u106 106),Z820,Z820⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z7005 u30 30),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2516 113),Z7746,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R (R (R Z5181 u14 14) u78 78) u106 106),Z906,Z906⟩,⟨Z1784,(R (R Z7081 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨Z1099,(R Z5716 u93 93),Z1099,Z1099⟩,⟨Z1985,(R (R Z7298 u16 16) u30 30),Z1985,Z1985⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z356,(R (R (R Z4757 u14 14) u78 78) u93 93),Z356,Z356⟩,⟨Z1317,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1317,Z1317⟩,⟨Z2179,Z7449,Z2179,Z2179⟩,(R Z3153 u93 93)⟩,⟨⟨Z593,(R (R Z5068 u14 14) u78 78),Z593,Z593⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6930 u16 16),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2332 45),(R Z7633 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z968 87),Z5245,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R Z7184 u16 16),Z1849,Z1849⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z6032,Z1141,Z1141⟩,⟨Z2035,(R (R Z7332 u16 16) u88 88),Z2035,Z2035⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z392,(R (R Z4906 u14 14) u78 78),Z392,Z392⟩,⟨Z1345,(R (R Z6763 u64 64) u128 128),Z1345,Z1345⟩,⟨(R u107 Z2235 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3206 u128 128)⟩,⟨⟨Z618,(R (R Z5092 u14 14) u78 78),Z618,Z618⟩,⟨Z1575,(R Z6959 u88 88),Z1575,Z1575⟩,⟨Z2435,(R (R Z7656 u30 30) u88 88),Z2435,Z2435⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R Z5384 u106 106),Z1003,Z1003⟩,⟨Z1883,(R (R Z7226 u64 64) u128 128),Z1883,Z1883⟩,(R u49 Z2687 49)⟩,⟨⟨Z283,(R (R Z4182 u14 14) u78 78),Z283,Z283⟩,⟨(R (R u87 Z1195 87) u88 88),Z6306,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2064,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2064,Z2064⟩,(R u60 Z2960 60)⟩,⟨⟨Z459,Z4943,Z459,Z459⟩,⟨(R u27 Z1368 27),Z6814,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2273 107),(R Z7568 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3318⟩,⟨⟨Z761,(R (R Z5126 u14 14) u78 78),Z761,Z761⟩,⟨(R (R Z1646 u16 16) u30 30),Z6982,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2495 49),(R Z7697 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3575⟩⟩,⟨⟨⟨Z166,Z3861,Z166,Z166⟩,⟨(R Z1036 u88 88),(R Z5603 u93 93),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1939,Z7251,Z1939,Z1939⟩,Z2759⟩,⟨⟨Z328,Z4604,Z328,Z328⟩,⟨(R u27 Z1255 27),(R (R Z6460 u30 30) u88 88),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u120 Z2089 120),(R (R Z7425 u30 30) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5024,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1425,Z6891,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3380⟩,⟨⟨(R Z824 u78 78),(R (R Z5157 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7015 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5164 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1748,(R (R Z7030 u64 64) u128 128),Z1748,Z1748⟩,⟨(R u49 Z2525 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1042,Z5615,Z1042,Z1042⟩,⟨Z1961,(R Z7263 u30 30),Z1961,Z1961⟩,(R u120 Z2771 120)⟩,⟨⟨Z333,(R Z4688 u106 106),Z333,Z333⟩,⟨(R (R Z1301 u91 91) u93 93),Z6496,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u120 Z2094 120),(R Z7432 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 Z551 107),Z5041,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1431 60),Z6904,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2320 109),(R Z7601 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z5197 u93 93),Z923,Z923⟩,⟨(R u107 Z1815 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5769,Z1108,Z1108⟩,⟨Z1992,(R Z7307 u16 16),Z1992,Z1992⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z366,(R (R (R Z4762 u14 14) u78 78) u106 106),Z366,Z366⟩,⟨(R Z1330 u30 30),(R Z6715 u16 16),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2218 43),(R Z7455 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z605,(R (R (R Z5077 u14 14) u78 78) u93 93),Z605,Z605⟩,⟨Z1492,Z6936,Z1492,Z1492⟩,⟨(R u109 Z2358 109),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z5275,Z991,Z991⟩,⟨Z1856,Z7191,Z1856,Z1856⟩,(R u60 Z2648 60)⟩,⟨⟨Z247,(R (R Z4150 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z6097 u64 64) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,(R Z7345 u16 16),Z2047,Z2047⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z403 u88 88),(R (R Z4913 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1351,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1351,Z1351⟩,⟨Z2242,(R (R Z7503 u30 30) u88 88),Z2242,Z2242⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5097 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1584 27),Z6966,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7669 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,Z5434,Z1008,Z1008⟩,⟨Z1888,(R Z7234 u88 88),Z1888,Z1888⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z294 u78 78),Z4224,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1212,Z6320,Z1212,Z1212⟩,⟨(R u120 Z2078 120),(R (R Z7410 u64 64) u128 128),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2990⟩,⟨⟨Z483,Z4983,Z483,Z483⟩,⟨(R (R u27 Z1385 27) u59 59),Z6842,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2300 45),(R Z7576 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3328⟩,⟨⟨Z776,(R (R (R (R Z5142 u14 14) u78 78) u93 93) u106 106),Z776,Z776⟩,⟨Z1652,(R Z6992 u30 30),Z1652,Z1652⟩,⟨(R u113 Z2508 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5170 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R (R Z7052 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,⟨(R Z1065 u23 23),(R Z5642 u106 106),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1967,Z7288,Z1967,Z1967⟩,(R u120 Z2775 120)⟩,⟨⟨(R u87 Z340 87),(R (R Z4733 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z6532 u64 64) u128 128),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7436,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z579,(R (R Z5060 u14 14) u78 78),Z579,Z579⟩,⟨Z1451,Z6913,Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z7614,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z5206,Z930,Z930⟩,⟨(R u107 Z1828 107),(R (R Z7136 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4070,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1127,Z5782,Z1127,Z1127⟩,⟨Z1996,(R Z7322 u16 16),Z1996,Z1996⟩,(R u87 Z2833 87)⟩,⟨⟨Z380,Z4789,Z380,Z380⟩,⟨Z1337,(R Z6722 u30 30),Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3191⟩,⟨⟨Z611,(R (R Z5081 u14 14) u78 78),Z611,Z611⟩,⟨Z1563,Z6944,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7647 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,(R Z5301 u106 106),Z995,Z995⟩,⟨Z1869,Z7198,Z1869,Z1869⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z269 u14 14),(R (R Z4160 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1188 87),(R Z6234 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2051,Z2051⟩,Z2942⟩,⟨⟨(R u1 Z411 1),(R (R Z4919 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z6788,Z1355,Z1355⟩,⟨(R u43 Z2246 43),Z7527,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3255⟩,⟨⟨(R Z747 u16 16),(R (R Z5117 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1606 87),(R Z6972 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u128 128),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3551⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z1023,(R Z5463 u93 93),Z1023,Z1023⟩,⟨(R u45 Z1898 45),(R Z7239 u30 30),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2731⟩,⟨⟨(R Z298 u78 78),Z4252,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u23 23),Z6344,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2082,(R Z7414 u30 30),Z2082,Z2082⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z506 u78 78),Z4990,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z6863,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2307 45),Z7580,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3353⟩,⟨⟨Z811,(R (R Z5148 u14 14) u78 78),Z811,Z811⟩,⟨(R Z1672 u88 88),(R (R Z7000 u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2512 113),(R Z7737 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R Z5176 u14 14) u78 78),Z883,Z883⟩,⟨Z1780,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z1095,(R (R Z5711 u93 93) u106 106),Z1095,Z1095⟩,⟨Z1981,(R (R Z7295 u16 16) u88 88),Z1981,Z1981⟩,Z2785⟩,⟨⟨Z348,(R (R Z4752 u14 14) u78 78),Z348,Z348⟩,⟨Z1311,(R (R Z6568 u64 64) u128 128),Z1311,Z1311⟩,⟨Z2176,(R Z7444 u30 30),Z2176,Z2176⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z5065 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z6919 u16 16),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2329,Z7628,Z2329,Z2329⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z5238,Z934,Z934⟩,⟨Z1840,(R Z7173 u16 16),Z1840,Z1840⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4126 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5972,Z1131,Z1131⟩,⟨Z2018,(R Z7328 u16 16),Z2018,Z2018⟩,(R u120 Z2878 120)⟩,⟨⟨Z386,Z4903,Z386,Z386⟩,⟨Z1342,(R Z6732 u16 16),Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3203⟩,⟨⟨Z615,(R (R Z5087 u14 14) u78 78),Z615,Z615⟩,⟨(R (R Z1570 u78 78) u93 93),Z6954,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7653 u30 30) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,Z5377,Z1000,Z1000⟩,⟨Z1880,Z7216,Z1880,Z1880⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z273 u14 14),(R (R Z4169 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1192 87),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2058,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2058,Z2058⟩,Z2952⟩,⟨⟨(R u65 Z446 65),Z4936,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z6805 u64 64) u128 128),Z1359,Z1359⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7560 u64 64) u128 128),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3262 u128 128)⟩,⟨⟨Z752,(R (R (R Z5121 u14 14) u78 78) u106 106),Z752,Z752⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z6978 u88 88),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2486 u128 128),Z7693,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3570⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1030,(R Z5600 u93 93),Z1030,Z1030⟩,⟨(R u109 Z1925 109),(R (R Z7247 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z321 u23 23),Z4440,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6416 u30 30),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2086,(R (R Z7422 u64 64) u128 128),Z2086,Z2086⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z5007 u93 93),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u27 Z1421 27),(R (R Z6880 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2311 45),(R Z7588 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3373⟩,⟨⟨Z821,(R (R Z5152 u14 14) u78 78),Z821,Z821⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z7007 u30 30),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R (R Z5182 u14 14) u78 78) u106 106),Z907,Z907⟩,⟨(R u43 Z1789 43),(R Z7098 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7821,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,⟨Z1101,(R (R Z5738 u93 93) u106 106),Z1101,Z1101⟩,⟨Z1988,(R Z7299 u16 16),Z1988,Z1988⟩,(R u120 Z2815 120)⟩,⟨⟨Z357,(R (R Z4758 u14 14) u78 78),Z357,Z357⟩,⟨Z1321,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1321,Z1321⟩,⟨(R u43 Z2211 43),Z7451,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3158⟩,⟨⟨Z599,(R (R Z5071 u14 14) u78 78),Z599,Z599⟩,⟨(R Z1465 u124 124),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z7634 u30 30) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z969 87),(R Z5258 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R Z7186 u16 16),Z1850,Z1850⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4138 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R Z6038 u16 16),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R (R Z7333 u16 16) u88 88),Z2038,Z2038⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z394,(R (R Z4908 u14 14) u78 78),Z394,Z394⟩,⟨Z1346,(R Z6766 u16 16),Z1346,Z1346⟩,⟨(R u107 Z2238 107),(R Z7489 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u45 Z631 45),(R (R Z5093 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,Z6960,Z1576,Z1576⟩,⟨(R Z2456 u64 64),(R (R Z7658 u30 30) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5385,Z1004,Z1004⟩,⟨Z1884,(R Z7227 u88 88),Z1884,Z1884⟩,(R u49 Z2688 49)⟩,⟨⟨Z285,(R (R Z4183 u14 14) u78 78),Z285,Z285⟩,⟨(R (R u87 Z1196 87) u88 88),Z6308,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,(R Z7399 u88 88),Z2067,Z2067⟩,(R u60 Z2962 60)⟩,⟨⟨Z474,Z4958,Z474,Z474⟩,⟨(R u27 Z1371 27),(R (R Z6820 u30 30) u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2275 107),(R (R Z7569 u30 30) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3321⟩,⟨⟨Z772,(R (R (R Z5138 u14 14) u78 78) u93 93),Z772,Z772⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6984,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2497 49),(R Z7703 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3578⟩⟩,⟨⟨⟨Z167,Z3863,Z167,Z167⟩,⟨(R Z1037 u88 88),Z5608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z7253,Z1943,Z1943⟩,(R Z2760 u56 56)⟩,⟨⟨(R u87 Z329 87),Z4616,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1266 27),(R Z6462 u88 88),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2090,(R Z7426 u88 88),Z2090,Z2090⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5028,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u60 Z1426 60),Z6895,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),(R Z7597 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R Z825 u78 78),(R (R Z5158 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7018,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5165 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z7032,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,⟨Z1050,Z5627,Z1050,Z1050⟩,⟨Z1962,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1962,Z1962⟩,(R u120 Z2772 120)⟩,⟨⟨(R u87 Z334 87),Z4704,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1302 u91 91) u93 93),Z6520,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u120 Z2095 120),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R Z5042 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1432 60),(R Z6905 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),(R Z7603 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,Z5199,Z924,Z924⟩,⟨(R u107 Z1818 107),(R (R Z7127 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R Z5774 u106 106),Z1111,Z1111⟩,⟨Z1993,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1993,Z1993⟩,(R u120 Z2821 120)⟩,⟨⟨Z369,(R (R Z4763 u14 14) u78 78),Z369,Z369⟩,⟨(R Z1333 u30 30),Z6717,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2221 43),(R Z7456 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3183 u30 30)⟩,⟨⟨Z606,(R (R Z5078 u14 14) u78 78),Z606,Z606⟩,⟨Z1556,(R Z6937 u30 30),Z1556,Z1556⟩,⟨(R u109 Z2363 109),(R (R Z7643 u30 30) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5276,Z992,Z992⟩,⟨Z1858,Z7192,Z1858,Z1858⟩,(R Z2651 u56 56)⟩,⟨⟨Z251,(R (R Z4152 u14 14) u78 78),Z251,Z251⟩,⟨(R u87 Z1185 87),(R (R Z6099 u64 64) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z404 u88 88),(R (R Z4914 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1352,Z6779,Z1352,Z1352⟩,⟨(R u43 Z2243 43),(R Z7507 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5100 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1585 27),Z6967,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨Z2474,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2474,Z2474⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z5435,Z1017,Z1017⟩,⟨Z1889,(R Z7236 u88 88),Z1889,Z1889⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z295 u78 78),(R Z4232 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1213,Z6332,Z1213,Z1213⟩,⟨Z2079,(R Z7411 u88 88),Z2079,Z2079⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R Z484 u14 14),(R Z4985 u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1413,(R (R Z6847 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨Z808,(R (R (R Z5143 u14 14) u78 78) u93 93),Z808,Z808⟩,⟨Z1654,Z6995,Z1654,Z1654⟩,⟨(R u113 Z2509 113),Z7728,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5171 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z7055 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨Z1067,Z5645,Z1067,Z1067⟩,⟨Z1973,(R (R Z7289 u64 64) u128 128),Z1973,Z1973⟩,(R u120 Z2776 120)⟩,⟨⟨Z341,(R Z4740 u93 93),Z341,Z341⟩,⟨Z1307,Z6556,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7440,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5062 u14 14) u78 78) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1453,Z6915,Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z5207,Z931,Z931⟩,⟨Z1833,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4121 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1128,(R Z5855 u106 106),Z1128,Z1128⟩,⟨Z1997,(R (R Z7323 u16 16) u30 30),Z1997,Z1997⟩,(R u120 Z2867 120)⟩,⟨⟨Z381,Z4791,Z381,Z381⟩,⟨Z1338,Z6726,Z1338,Z1338⟩,⟨(R u107 Z2228 107),Z7464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3193⟩,⟨⟨Z612,(R (R (R Z5082 u14 14) u78 78) u106 106),Z612,Z612⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6945 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7648 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,Z5342,Z996,Z996⟩,⟨Z1875,Z7200,Z1875,Z1875⟩,(R u120 Z2667 120)⟩,⟨⟨Z270,(R (R Z4164 u14 14) u78 78),Z270,Z270⟩,⟨(R u87 Z1189 87),(R Z6236 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2053,Z2053⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R (R Z4920 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z6792 u64 64) u128 128),Z1356,Z1356⟩,⟨(R u43 Z2247 43),(R (R Z7530 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5118 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z6973 u30 30) u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2483,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2483,Z2483⟩,Z3555⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z1024,(R Z5475 u106 106),Z1024,Z1024⟩,⟨(R u45 Z1899 45),Z7240,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2734⟩,⟨⟨(R Z299 u78 78),Z4318,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z6348 u64 64) u128 128),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2083 120),Z7415,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5003 u93 93),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u27 Z1418 27),(R (R Z6868 u64 64) u128 128),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2308 45),Z7584,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩,⟨⟨Z812,(R (R Z5149 u14 14) u78 78),Z812,Z812⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z7002 u30 30),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R Z7739 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R (R Z5177 u14 14) u78 78),Z894,Z894⟩,⟨(R Z1781 u106 106),(R Z7070 u88 88),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2550 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,⟨Z1096,(R Z5712 u93 93),Z1096,Z1096⟩,⟨Z1982,(R Z7296 u16 16),Z1982,Z1982⟩,Z2787⟩,⟨⟨Z353,(R (R Z4753 u14 14) u78 78),Z353,Z353⟩,⟨Z1315,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1315,Z1315⟩,⟨Z2177,Z7445,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z591 u16 16),(R (R Z5066 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6920 u16 16) u88 88),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5241 u106 106),Z936,Z936⟩,⟨Z1841,(R Z7175 u16 16),Z1841,Z1841⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4128 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5976,Z1138,Z1138⟩,⟨Z2032,(R Z7330 u16 16),Z2032,Z2032⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z388,(R (R Z4904 u14 14) u78 78),Z388,Z388⟩,⟨Z1343,(R (R Z6747 u64 64) u128 128),Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z7484,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3204⟩,⟨⟨Z616,(R (R Z5089 u14 14) u78 78),Z616,Z616⟩,⟨Z1572,Z6955,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7654 u30 30) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,Z5382,Z1001,Z1001⟩,⟨Z1881,Z7223,Z1881,Z1881⟩,(R u49 Z2682 49)⟩,⟨⟨Z276,(R (R Z4170 u14 14) u78 78),Z276,Z276⟩,⟨(R u87 Z1193 87),Z6296,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2060,Z2060⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z449 65),Z4939,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1362 27),(R Z6806 u88 88),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2251 43),(R (R Z7563 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3263⟩,⟨⟨Z756,(R (R Z5122 u14 14) u78 78),Z756,Z756⟩,⟨Z1625,(R Z6980 u88 88),Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z7695,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1031,(R Z5601 u93 93),Z1031,Z1031⟩,⟨(R u109 Z1930 109),(R Z7248 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z323 u23 23),(R Z4448 u106 106),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1227 u56 56),(R Z6452 u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2087 120),(R Z7423 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z512,(R Z5011 u93 93),Z512,Z512⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6883 u64 64) u128 128),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2312 45),Z7589,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3375⟩,⟨⟨Z822,(R (R Z5155 u14 14) u78 78),Z822,Z822⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z7750,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z920,(R (R Z5185 u14 14) u78 78),Z920,Z920⟩,⟨(R u43 Z1792 43),(R (R Z7106 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,(R (R Z3978 u14 14) u78 78),Z192,Z192⟩,⟨Z1102,(R (R Z5742 u93 93) u106 106),Z1102,Z1102⟩,⟨Z1989,(R Z7303 u16 16),Z1989,Z1989⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z359,(R (R Z4759 u14 14) u78 78),Z359,Z359⟩,⟨Z1322,(R (R Z6626 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u43 Z2212 43),(R (R Z7452 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z602,(R (R Z5072 u14 14) u78 78),Z602,Z602⟩,⟨Z1477,Z6933,Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z7635 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u91 91),(R (R Z5262 u93 93) u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1851,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1851,Z1851⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4140 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1143 u88 88),(R Z6040 u16 16),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R (R Z7339 u16 16) u88 88),Z2043,Z2043⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z397,(R (R (R Z4910 u14 14) u78 78) u93 93),Z397,Z397⟩,⟨Z1347,(R (R Z6767 u16 16) u88 88),Z1347,Z1347⟩,⟨(R u107 Z2239 107),(R Z7492 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5094 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u27 Z1578 27),Z6961,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5389,Z1005,Z1005⟩,⟨Z1885,(R Z7228 u88 88),Z1885,Z1885⟩,(R u49 Z2694 49)⟩,⟨⟨Z286,(R (R Z4184 u14 14) u78 78),Z286,Z286⟩,⟨(R (R u87 Z1197 87) u88 88),Z6310,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2072 u56 56),Z7401,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2965⟩,⟨⟨Z475,(R Z4960 u106 106),Z475,Z475⟩,⟨(R u27 Z1377 27),(R Z6824 u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u107 Z2277 107),(R Z7571 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3322⟩,⟨⟨Z773,(R (R (R Z5139 u14 14) u78 78) u93 93),Z773,Z773⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6988,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3579⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,⟨(R Z1038 u88 88),Z5609,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1955,Z7255,Z1955,Z1955⟩,(R u120 Z2762 120)⟩,⟨⟨Z330,Z4632,Z330,Z330⟩,⟨(R u27 Z1267 27),(R Z6476 u88 88),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u120 Z2091 120),(R Z7427 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u107 Z542 107),Z5031,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1428 60),(R (R Z6900 u64 64) u128 128),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),(R Z7598 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3388⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5159 u14 14) u78 78) u106 106),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7021 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z7763,Z2522,Z2522⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5166 u14 14) u78 78) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z7033 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,⟨Z1051,Z5631,Z1051,Z1051⟩,⟨Z1964,(R (R Z7271 u64 64) u128 128),Z1964,Z1964⟩,(R u120 Z2773 120)⟩,⟨⟨Z335,Z4708,Z335,Z335⟩,⟨(R Z1304 u91 91),Z6526,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2097,Z7434,Z2097,Z2097⟩,(R u45 Z3108 45)⟩,⟨⟨Z565,(R (R Z5057 u14 14) u78 78),Z565,Z565⟩,⟨(R u60 Z1433 60),Z6906,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z926,(R Z5202 u106 106),Z926,Z926⟩,⟨(R u107 Z1819 107),Z7131,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R (R Z7842 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4050 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z5777 u106 106),Z1114,Z1114⟩,⟨Z1994,(R (R Z7320 u16 16) u88 88),Z1994,Z1994⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨Z372,(R (R Z4766 u14 14) u78 78),Z372,Z372⟩,⟨Z1334,Z6718,Z1334,Z1334⟩,⟨(R u43 Z2223 43),(R Z7457 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z608,(R (R Z5079 u14 14) u78 78),Z608,Z608⟩,⟨Z1558,Z6938,Z1558,Z1558⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z7644 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z5287,Z993,Z993⟩,⟨Z1859,(R Z7193 u30 30),Z1859,Z1859⟩,(R u120 Z2660 120)⟩,⟨⟨Z263,(R (R Z4156 u14 14) u78 78),Z263,Z263⟩,⟨(R u87 Z1186 87),Z6174,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4915 u14 14) u78 78) u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1353,(R Z6781 u88 88),Z1353,Z1353⟩,⟨(R u43 Z2244 43),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z724,(R (R Z5101 u14 14) u78 78),Z724,Z724⟩,⟨Z1588,Z6969,Z1588,Z1588⟩,⟨Z2476,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2476,Z2476⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z1018,(R Z5437 u106 106),Z1018,Z1018⟩,⟨Z1890,(R (R (R Z7237 u64 64) u88 88) u128 128),Z1890,Z1890⟩,(R u113 Z2725 113)⟩,⟨⟨Z296,Z4236,Z296,Z296⟩,⟨Z1215,Z6336,Z1215,Z1215⟩,⟨Z2080,Z7412,Z2080,Z2080⟩,(R Z2994 u124 124)⟩,⟨⟨Z488,Z4986,Z488,Z488⟩,⟨(R u27 Z1414 27),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2303 45),Z7578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3351⟩,⟨⟨Z809,(R (R (R Z5146 u14 14) u78 78) u93 93),Z809,Z809⟩,⟨Z1657,Z6997,Z1657,Z1657⟩,⟨(R u113 Z2510 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1778 u106 106),(R (R Z7056 u16 16) u88 88),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2531 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u87 Z1072 87),Z5646,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1976,(R (R Z7292 u64 64) u128 128),Z1976,Z1976⟩,Z2779⟩,⟨⟨(R u87 Z343 87),Z4750,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1309,Z6562,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7442,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z588 u16 16),(R (R Z5063 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,(R (R Z6916 u64 64) u128 128),Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5211 u93 93),Z932,Z932⟩,⟨Z1837,Z7152,Z1837,Z1837⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4122 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R Z5856 u106 106),Z1129,Z1129⟩,⟨Z2006,(R Z7325 u16 16),Z2006,Z2006⟩,(R u120 Z2869 120)⟩,⟨⟨Z383,Z4806,Z383,Z383⟩,⟨Z1340,Z6727,Z1340,Z1340⟩,⟨(R u107 Z2229 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3201⟩,⟨⟨Z613,(R (R Z5083 u14 14) u78 78),Z613,Z613⟩,⟨(R (R Z1568 u78 78) u93 93),Z6946,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7650 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,(R Z5346 u106 106),Z998,Z998⟩,⟨Z1876,(R (R Z7201 u64 64) u128 128),Z1876,Z1876⟩,Z2670⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4166 u14 14) u78 78) u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1190 87),(R Z6244 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(R Z7377 u16 16),Z2054,Z2054⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z437 65),(R Z4931 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R Z6794 u88 88),Z1357,Z1357⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5119 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R Z6975 u88 88),Z1608,Z1608⟩,⟨(R Z2484 u128 128),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3557⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨Z1025,(R Z5494 u106 106),Z1025,Z1025⟩,⟨Z1913,Z7244,Z1913,Z1913⟩,Z2754⟩,⟨⟨Z300,Z4340,Z300,Z300⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6356 u88 88),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2084,Z7419,Z2084,Z2084⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z5004 u93 93),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u27 Z1419 27),(R (R Z6873 u64 64) u128 128),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2309 45),Z7586,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3359⟩,⟨⟨Z813,(R (R Z5150 u14 14) u78 78),Z813,Z813⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z7004 u30 30),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R (R (R Z5178 u14 14) u78 78) u106 106),Z904,Z904⟩,⟨(R Z1782 u106 106),(R Z7073 u30 30),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z1098,(R Z5715 u93 93),Z1098,Z1098⟩,⟨Z1984,(R Z7297 u16 16),Z1984,Z1984⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z354,(R (R Z4755 u14 14) u78 78),Z354,Z354⟩,⟨Z1316,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1316,Z1316⟩,⟨Z2178,Z7448,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z592,(R (R (R Z5067 u14 14) u78 78) u106 106),Z592,Z592⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z6928 u16 16),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u23 23),Z5242,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(R (R Z7176 u16 16) u88 88),Z1847,Z1847⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4130 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R Z5984 u88 88),Z1140,Z1140⟩,⟨Z2034,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2034,Z2034⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z390,(R (R Z4905 u14 14) u78 78),Z390,Z390⟩,⟨Z1344,Z6758,Z1344,Z1344⟩,⟨(R u107 Z2234 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3205 u128 128)⟩,⟨⟨Z617,(R (R (R Z5091 u14 14) u78 78) u93 93),Z617,Z617⟩,⟨(R u27 Z1573 27),(R (R Z6958 u64 64) u128 128),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7655 u30 30) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1002,Z5383,Z1002,Z1002⟩,⟨Z1882,Z7225,Z1882,Z1882⟩,(R u49 Z2686 49)⟩,⟨⟨Z277,(R (R Z4172 u14 14) u78 78),Z277,Z277⟩,⟨(R u87 Z1194 87),(R Z6304 u88 88),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2062,Z2062⟩,(R u60 Z2959 60)⟩,⟨⟨Z455,Z4942,Z455,Z455⟩,⟨(R u27 Z1365 27),(R Z6809 u30 30),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7567 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3317⟩,⟨⟨Z758,(R (R Z5125 u14 14) u78 78),Z758,Z758⟩,⟨Z1630,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1630,Z1630⟩,⟨(R u49 Z2491 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3574⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1035,(R (R Z5602 u93 93) u106 106),Z1035,Z1035⟩,⟨(R u109 Z1931 109),Z7249,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2758 u56 56)⟩,⟨⟨(R Z325 u23 23),Z4592,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1254,(R Z6456 u88 88),Z1254,Z1254⟩,⟨Z2088,(R Z7424 u88 88),Z2088,Z2088⟩,(R u60 Z3067 60)⟩,⟨⟨(R u43 Z519 43),(R Z5023 u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6885 u16 16),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2313 109),Z7593,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3378⟩,⟨⟨Z823,(R (R Z5156 u14 14) u78 78),Z823,Z823⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7012,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,(R (R Z5186 u14 14) u78 78),Z921,Z921⟩,⟨(R u43 Z1801 43),(R Z7108 u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2555 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z193,(R (R Z3980 u14 14) u78 78),Z193,Z193⟩,⟨Z1105,(R Z5746 u93 93),Z1105,Z1105⟩,⟨Z1990,(R Z7305 u16 16),Z1990,Z1990⟩,(R u120 Z2818 120)⟩,⟨⟨Z363,(R (R Z4760 u14 14) u78 78),Z363,Z363⟩,⟨Z1323,(R (R Z6628 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u43 Z2214 43),(R Z7453 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z603,(R (R Z5073 u14 14) u78 78),Z603,Z603⟩,⟨(R Z1489 u30 30),(R Z6934 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2337 45),(R Z7639 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5267 u93 93),Z989,Z989⟩,⟨Z1852,Z7189,Z1852,Z1852⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z6044,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,(R (R Z7341 u16 16) u88 88),Z2044,Z2044⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨(R Z400 u88 88),(R (R Z4911 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1348,(R Z6772 u16 16),Z1348,Z1348⟩,⟨(R u107 Z2240 107),Z7497,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u45 Z638 45),(R (R Z5095 u14 14) u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u27 Z1579 27),(R Z6962 u30 30),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,Z5390,Z1006,Z1006⟩,⟨Z1886,(R (R Z7229 u30 30) u88 88),Z1886,Z1886⟩,(R u113 Z2714 113)⟩,⟨⟨Z289,(R (R Z4186 u14 14) u78 78),Z289,Z289⟩,⟨(R (R u87 Z1198 87) u88 88),Z6312,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2076,(R Z7402 u30 30),Z2076,Z2076⟩,Z2971⟩,⟨⟨(R Z480 u14 14),Z4961,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R (R Z6828 u64 64) u88 88) u128 128),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2297 45),(R Z7573 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3324⟩,⟨⟨Z774,(R (R (R Z5140 u14 14) u78 78) u93 93),Z774,Z774⟩,⟨(R (R Z1650 u16 16) u64 64),Z6990,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7708,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨(R Z1040 u88 88),Z5610,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R (R Z7256 u64 64) u128 128),Z1956,Z1956⟩,(R u120 Z2763 120)⟩,⟨⟨Z331,Z4644,Z331,Z331⟩,⟨Z1279,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1279,Z1279⟩,⟨(R u120 Z2092 120),(R Z7429 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u60 (R Z3076 u59 59) 60)⟩,⟨⟨(R u107 Z545 107),Z5035,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1429 60),(R Z6901 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),(R Z7599 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩,⟨⟨(R Z827 u78 78),(R (R Z5160 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1731,(R (R Z7026 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7764,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28226 ok28226)
