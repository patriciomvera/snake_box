import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1135019264605519900) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 1044951124644003900) (lf 14564270277) (lf 14564270277)) (node (lf 16040943787) (lf 828759099599945766) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605869319544422404) (lf 17046986782) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 7379562415175108132908) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728707) (lf 6272532573176966791180) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 129755526299716) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080497675) (lf 900799095143366672) (lf 2080497675) (lf 2080497675)) (node (lf 134152767963284) (lf 1144037464479629390) (lf 134152767963284) (lf 134152767963284)) (node (lf 1007691) (lf 10738581518) (lf 1007691) (lf 1007691)) (lf 1148553160883421374)) (node (node (lf 2080563219) (lf 8264916047727113371672) (lf 2080563219) (lf 2080563219)) (node (lf 12953559213) (lf 14161182740) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 103365905481788) (lf 1925283) (lf 1925283)) (lf 3162419))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 1116985074618007582) (lf 11342766215) (lf 11342766215)) (node (lf 13893197963) (lf 15839518828) (lf 13893197963) (lf 13893197963)) (node (lf 139104127393965) (lf 6936804527508742930474) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454313395251101828) (lf 927847087293972544) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577741) (lf 9298086849239174463532) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 1044923083876270092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440393785)) (node (node (lf 79724190736521) (lf 1144006673992843280) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 122606285029384) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 127552879132686) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 101715094462613) (lf 1144026465739309080) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421873) (lf 130856850292846) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443580645) (lf 882808891795603516) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 1117002666804314142) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906611405) (lf 96767761776648) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983758) (lf 1044938479454978108) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13624500363) (lf 1008922877850550356) (lf 13624500363) (lf 13624500363)) (node (lf 7449403407) (lf 7600977398250670227520) (lf 7449403407) (lf 7449403407)) (node (lf 1728663) (lf 93467883945996) (lf 1728663) (lf 1728663)) (lf 1121530463204868280)) (node (node (lf 10805715081) (lf 9150512881256066826256) (lf 10805715081) (lf 10805715081)) (node (lf 12953526441) (lf 116010289037324) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 11812372500) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 1269787) (lf 136347495153692) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 950362886608748582) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1099005863165591656) (lf 15638257831) (lf 15638257831)) (lf 3490125))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 7379562412976084877352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15101190349) (lf 91268592222216) (lf 15101190349) (lf 15101190349)) (node (lf 13724936103172250681444) (lf 12616958002) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 81000834017453136398098436) (lf 139654889758844) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 168232929878050) (lf 9150503904843137646664) (lf 168232929878050) (lf 168232929878050)) (node (lf 5973286937) (lf 127552744914956) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347548)) (node (node (lf 46731190509573) (lf 1134990677302804504) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705696410) (lf 1004396184921784334) (lf 137451705696410) (lf 137451705696410)) (node (lf 15101272225) (lf 828753601639153702) (lf 15101272225) (lf 15101272225)) (lf 3490079)) (node (node (lf 106113677861009) (lf 918839882200645660) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490512007) (lf 127558315540584) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 846773497975242788) (lf 128108608430249) (lf 128108608430249)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 139651801792540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 14161510460) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501029) (lf 101166210285606) (lf 8389501029) (lf 8389501029))) (node (node (lf 92918464454791) (lf 139649251344419) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403915789) (lf 7527172396562072010796) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 720657313635139596) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 134155988795496) (lf 8121147507) (lf 8121147507))) (node (node (lf 927820697673220230) (lf 1008885487810871312) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308695) (lf 9298167936022699835476) (lf 12819308695) (lf 12819308695)) (node (lf 1827037) (lf 6936723447322287325198) (lf 1827037) (lf 1827037)) (lf 3227907)) (node (node (lf 1253527) (lf 7379562404179991855128) (lf 1253527) (lf 1253527)) (node (lf 4362592287) (lf 116009618112550) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 130853696176238) (lf 1876069) (lf 1876069)) (lf 3211577))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 918828887084204062) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 720652915320127496) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 8781496949281563050026) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1138699) (lf 1116999922857476160) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1144030865128063020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729111) (lf 10738565132) (lf 729111) (lf 729111)) (lf 13872496543863466033208)) (node (node (lf 97316511015049) (lf 9150359758868735950864) (lf 97316511015049) (lf 97316511015049)) (node (lf 1405158271937216536) (lf 122607358771208) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510321741) (lf 134149948997646) (lf 6510321741) (lf 6510321741)) (lf 3293453)) (node (node (lf 101715631349909) (lf 1144030863785885720) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557171377) (lf 122607359000612) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 12617777212) (lf 15906676933) (lf 15906676933)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 139651064135696) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1117005965339246622) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886822541) (lf 855771899257929736) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696963176) (lf 12617908284) (lf 24696963176) (lf 24696963176))) (node (node (lf 42332338626571) (lf 139652204494915) (lf 42332338626571) (lf 42332338626571)) (node (lf 1360147564766478350) (lf 1144026468423663680) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1630359) (lf 1062946278478807052) (lf 1630359) (lf 1630359)) (lf 16980599027)) (node (node (lf 1204243) (lf 1144037460318879760) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 950367282910494732) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 765702107344224292) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 1269907) (lf 1008898681950502940) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 1004403883382341674) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 15973220462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490127))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 7527172394363048755240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15101190289) (lf 1062946278210371592) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 127555697705016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685090965) (lf 1144037464076976200) (lf 12685090965) (lf 12685090965)) (node (lf 16711885013) (lf 134149814779916) (lf 16711885013) (lf 16711885013)) (lf 14020088509751603462204)) (node (node (lf 10182981046450943836164) (lf 954846689523646488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 1004407180038225934) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 11141382182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 105563922038928) (lf 1116998268757737500) (lf 105563922038928) (lf 105563922038928)) (node (lf 40136939708425) (lf 130856850423918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 11812503588) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 1135030259721961500) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 1098994320709419076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 127554489745446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001325701) (lf 918841537910636588) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 1144024268058198060) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 747685508469276684) (lf 119311307415701) (lf 119311307415701)) (lf 16712130791)) (node (node (lf 113259295359110) (lf 864770297587548176) (lf 113259295359110) (lf 113259295359110)) (node (lf 12819161239) (lf 1144052858045300820) (lf 12819161239) (lf 12819161239)) (node (lf 1810587) (lf 1044931880103510030) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 31337759301641) (lf 8265006119719660945432) (lf 31337759301641) (lf 31337759301641)) (node (lf 2089151) (lf 14966718624) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 129753110380594) (lf 7047258149) (lf 7047258149)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 1135001672419213342) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 792711608869699592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909391) (lf 127554758180906) (lf 909391) (lf 909391))) (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 4228210727) (lf 9298276000423524368428) (lf 4228210727) (lf 4228210727)) (node (lf 103367511432038938879508502) (lf 6936714439023520940044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641238745)) (node (node (lf 11879456911) (lf 7600923328666862616592) (lf 11879456911) (lf 11879456911)) (node (lf 1515673) (lf 1062972116733624328) (lf 1515673) (lf 1515673)) (node (lf 8389369941) (lf 846764700808478740) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 119307817394313) (lf 1144050654995480600) (lf 119307817394313) (lf 119307817394313)) (node (lf 869299194305118384) (lf 1062972118612672548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 12751994942) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 1135014318682636312) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 139652204494878) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322920488879339945998) (lf 1071944681372106760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1126035163149394130) (lf 1071984266475061352) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 42333143965709) (lf 139653009899555) (lf 42333143965709) (lf 42333143965709)) (node (lf 106114751733905) (lf 1144027567935307840) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288981) (lf 8707691942095406694412) (lf 6510288981) (lf 6510288981)) (lf 17114816747)) (node (node (lf 10134659219) (lf 756688302966538264) (lf 10134659219) (lf 10134659219)) (node (lf 136901614182553) (lf 1071972719187050508) (lf 136901614182553) (lf 136901614182553)) (node (lf 2089183) (lf 882795697656070180) (lf 2089183) (lf 2089183)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 918828887084204060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 14161362986) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 91270471270436) (lf 7047258185) (lf 7047258185)) (lf 3424597))) (node (node (node (lf 22541666164743) (lf 138551552344092) (lf 22541666164743) (lf 22541666164743)) (node (lf 15772000427) (lf 1144026466813050920) (lf 15772000427) (lf 15772000427)) (node (lf 15101141137) (lf 8560136001704948105224) (lf 15101141137) (lf 15101141137)) (node (lf 16443662549) (lf 8707908141265799938108) (lf 16443662549) (lf 16443662549))) (node (node (lf 7527046280383705464964) (lf 8264825971336519286800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443187349) (lf 9150512914241415659596) (lf 16443187349) (lf 16443187349)) (node (lf 15101272217) (lf 765699907113009166) (lf 15101272217) (lf 15101272217)) (lf 1139548161054703804)) (node (node (lf 10268876933) (lf 139648177520664) (lf 10268876933) (lf 10268876933)) (node (lf 1423172670715166748) (lf 14966439950) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1876163) (lf 846770199171924010) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 1008911880453030032) (lf 954873077803057180) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12101532526851584983048) (lf 127558314950706) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117020815994978472) (lf 8560136017098110894116) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 900812289282998302) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 15570985064) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 882802295396925482) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261177481) (lf 900825483422728227) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 9150503889449974857772) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 828750301762093068) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 1224988445433233416) (lf 7084306408210998558736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252682408086) (lf 1144052860461219960) (lf 135252682408086) (lf 135252682408086)) (node (lf 1728715) (lf 8560136005003482988558) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 8265042148516679974936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 116011631378500) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1044936279357980728) (lf 7852564549) (lf 7852564549)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 79169333723152) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 927847081589604382) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 8559955857719852957704) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017663206) (lf 101166881374258) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10403045515) (lf 1117004870861127756) (lf 10403045515) (lf 10403045515)) (node (lf 7449600043) (lf 7600959383852160712768) (lf 7449600043) (lf 7449600043)) (node (lf 2023641) (lf 8560036924712169029644) (lf 2023641) (lf 2023641)) (lf 1121531563521933496)) (node (node (lf 97317584773261) (lf 1144024266179149840) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711688377) (lf 950340894631034892) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 10738630676) (lf 8389369885) (lf 8389369885)) (lf 3178773)) (node (node (lf 7969822190145161576596) (lf 112155286552604) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 14966620196) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1098986071956291652) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 107213658325020) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 1135043453861691422) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 6936714436824497684488) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867109) (lf 1099009162774216814) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 81000833945388945089052676) (lf 1135043458626453624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 9298167925027583557696) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288969) (lf 103363488743436) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 15944596496403) (lf 918817891967795224) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819194011) (lf 116009215311886) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348696) (lf 11007164452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 1116987273641295900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 116011094638652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 8560054952304818077732) (lf 66527500509225) (lf 66527500509225)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 107215269134366) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 9150593959243499175976) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159128375440) (lf 130851011411976) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114405) (lf 130854501072956) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 79166850695184) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 9298276018015710412876) (lf 16443023509) (lf 16443023509)) (node (lf 9150593986187708924056) (lf 855771899660582926) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 7084324427007554584600) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 122607358869524) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1098971778305130538) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 352291) (lf 927853678659469340) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 1071979319209607224) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 8707908128071660404772) (lf 16040960235) (lf 16040960235)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 139651667558428) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1062965523153518652) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 1044931881714122790) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605869320014209030) (lf 17046200350) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 7822284272944942678060) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 792711609138135052) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 130855037943876) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080497671) (lf 918813493921284112) (lf 2080497671) (lf 2080497671)) (node (lf 134153036398740) (lf 9298276019115222040654) (lf 134153036398740) (lf 134153036398740)) (node (lf 614427) (lf 738668407570071566) (lf 614427) (lf 614427)) (lf 9408965512754617893054)) (node (node (lf 2080563207) (lf 9150359763266782461976) (lf 2080563207) (lf 2080563207)) (node (lf 16980123837) (lf 14966489108) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 107763951992900) (lf 1990851) (lf 1990851)) (lf 3277107))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1134999473395925022) (lf 15503532199) (lf 15503532199)) (node (lf 8634004080183119200394) (lf 15973736558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598604) (lf 8707691958588081111082) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7379454317793297612932) (lf 954870336271843392) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 1144027566593130540) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 1062937482385784844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306077753)) (node (node (lf 97316511015053) (lf 7379472327789397770256) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023593) (lf 1004392885984198664) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 8781713106670514438158) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 88520954929289) (lf 1144027565250953240) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691389105) (lf 1310803) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 1044938478381236284) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 139647640690704) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 139651399090206) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738445) (lf 87970057437192) (lf 14832738445) (lf 14832738445)) (node (lf 7449976937) (lf 1062952877964492860) (lf 7449976937) (lf 7449976937))) (node (node (lf 7453250302387237781643) (lf 1117009268907638868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449600015) (lf 7822338327135587500096) (lf 7449600015) (lf 7449600015)) (node (lf 2023647) (lf 846773496364630028) (lf 2023647) (lf 2023647)) (lf 2056315)) (node (node (lf 11879456905) (lf 1144027564714082320) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 1004403881369075724) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 103364025614356) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 2080612379) (lf 17045897244) (lf 2080612379) (lf 2080612379)) (node (lf 46734143692805) (lf 1071979318001647654) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 15570567272) (lf 16040911015) (lf 16040911015)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 112163272884252) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 7527136365566029725736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214353) (lf 828759097586679816) (lf 13893214353) (lf 13893214353)) (node (lf 13724918087124272316500) (lf 15570108466) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 95117487743115) (lf 684626310076760080) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378164161560985618) (lf 1144026468960534600) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120901657) (lf 8781713105571002810380) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675347516)) (node (node (lf 10182728842672787832836) (lf 139648177504280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004373065121946) (lf 116010289053710) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1013431976714764448) (lf 846768000148668454) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522847)) (node (node (lf 123705863905425) (lf 927847081589604380) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 129756533489772) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 1044931881579905060) (lf 136904835899561) (lf 136904835899561)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 1135023662652096540) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 14966816828) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8560136018197622521894) (lf 8389501005) (lf 8389501005))) (node (node (lf 92919001325703) (lf 139649251565608) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 7600959372857044434988) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400632900) (lf 792714907673067532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 130857722298476) (lf 8121147495) (lf 8121147495))) (node (node (lf 927820697673220230) (lf 1116971880478375952) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577454265) (lf 1144037464882282580) (lf 16577454265) (lf 16577454265)) (node (lf 1810643) (lf 6936741461720796839950) (lf 1810643) (lf 1810643)) (lf 3260675)) (node (node (lf 1237139) (lf 7527136356769936703512) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 122606687879206) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 134152231059572) (lf 7315726437) (lf 7315726437)) (lf 3277113))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 954857684640038942) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153092) (lf 792710509358055432) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298226494919463764140) (lf 103365502009386) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 1135014321366990912) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 9150593961442522431532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974919) (lf 6272631652368769122316) (lf 974919) (lf 974919)) (lf 13872496543862660726840)) (node (node (lf 9731956873) (lf 9297933711458680799248) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058262794264) (lf 122604673712136) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389402717) (lf 738678309751390228) (lf 8389402717) (lf 8389402717)) (lf 3326221)) (node (node (lf 119307817394325) (lf 9150593950447406153752) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115557105825) (lf 1004406082002976804) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 1044939577892864062) (lf 15906676901) (lf 15906676901)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 107212584484888) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 139651801792542) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854107422429315212) (lf 882793497022201864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696946792) (lf 1044939578966605886) (lf 24696946792) (lf 24696946792))) (node (node (lf 15944059559941) (lf 139652205404244) (lf 15944059559941) (lf 15944059559941)) (node (lf 106114751766697) (lf 7822347334334842257472) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023575) (lf 1098975075497836556) (lf 2023575) (lf 2023575)) (lf 16980599019)) (node (node (lf 3422724115) (lf 9298275985030361579536) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 1044957718492545036) (lf 16711622809) (lf 16711622809)) (node (lf 778271) (lf 96768030408740) (lf 778271) (lf 778271)) (lf 3522841)) (node (node (lf 1269899) (lf 1134999473395925020) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 1004407181917274154) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 16375873652) (lf 1908841) (lf 1908841)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 123156241842204) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9298059825442386935848) (lf 1400875) (lf 1400875)) (node (lf 15101173961) (lf 1098975075229401096) (lf 15101173961) (lf 15101173961)) (node (lf 16712114419) (lf 129754720993336) (lf 16712114419) (lf 16712114419))) (node (node (lf 112711552835717) (lf 7084234350616960499728) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220153) (lf 9298276015816687157320) (lf 16443220153) (lf 16443220153)) (node (lf 14564368537) (lf 81373390077966) (lf 14564368537) (lf 14564368537)) (lf 139105067245805)) (node (node (lf 10182981046451145187332) (lf 1008889885857398808) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311917) (lf 1044957718626762766) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 96768433061930) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 123156108083344) (lf 1135012667535654940) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 134154580000884) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425576) (lf 6936804524210208047140) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 11342749829) (lf 139653009899548) (lf 11342749829) (lf 11342749829)) (node (lf 1663051) (lf 14161576004) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 129753513033766) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 110511187370117) (lf 1135014320024813612) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 7600977387255553949740) (lf 130304007577771) (lf 130304007577771)) (node (lf 134705007206597) (lf 765699906978791436) (lf 134705007206597) (lf 134705007206597)) (lf 2040055)) (node (node (lf 1187857) (lf 918813493921300496) (lf 1187857) (lf 1187857)) (node (lf 16577454247) (lf 9298276029010826690656) (lf 16577454247) (lf 16577454247)) (node (lf 1827019) (lf 11812323342) (lf 1827019) (lf 1827019)) (lf 3326211)) (node (node (lf 31337759285257) (lf 9298023787849274884120) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 122607895838776) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1310770) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 139649519812638) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601103884) (lf 78074452492296) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140203773485263) (lf 129753781469226) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403029131) (lf 1117002671837872200) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 1144050656337657900) (lf 2886000655) (lf 2886000655)) (node (lf 1777875) (lf 8560027917512914272268) (lf 1777875) (lf 1777875)) (lf 136905641238713)) (node (node (lf 88520417976457) (lf 8265006115321614434320) (lf 88520417976457) (lf 88520417976457)) (node (lf 2039993) (lf 1071979315988381704) (lf 2039993) (lf 2039993)) (node (lf 6241820701) (lf 882793497827508244) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 119309428072601) (lf 1144052854018768920) (lf 119309428072601) (lf 119309428072601)) (node (lf 869299194305118368) (lf 1071972720797663268) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003074085041038983332) (lf 1044942876427747396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457353))) (node (node (node (lf 1105927) (lf 139648916717592) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 1117015860944044062) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322920488879339913230) (lf 1098966279136378888) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1099005864239333480) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 139653010448480) (lf 42334217707533) (lf 42334217707533)) (node (lf 864788446778294416) (lf 8265096213702441074752) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973385289) (lf 101164465455116) (lf 5973385289) (lf 5973385289)) (lf 2089211)) (node (node (lf 10403094675) (lf 774702701744455704) (lf 10403094675) (lf 10403094675)) (node (lf 16845889725) (lf 1098994316951322636) (lf 16845889725) (lf 16845889725)) (node (lf 1843297) (lf 1044925284241702948) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 10478164998020038606868) (lf 927836086473162780) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670172896167502018) (lf 14161412146) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032777) (lf 792727003911766052) (lf 8121032777) (lf 8121032777)) (lf 3473749))) (node (node (node (lf 40134925950981) (lf 17045938204) (lf 40134925950981) (lf 40134925950981)) (node (lf 15771984011) (lf 1144027566324695080) (lf 15771984011) (lf 15771984011)) (node (lf 123159128408264) (lf 103363220307976) (lf 123159128408264) (lf 123159128408264)) (node (lf 139104933028069) (lf 8781695117560772362300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918828891648401546) (lf 9150269686876188377104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12684927125) (lf 1144030867275546700) (lf 12684927125) (lf 12684927125)) (node (lf 16711885001) (lf 96767761825806) (lf 16711885001) (lf 16711885001)) (lf 1139548161054572732)) (node (node (lf 14295441557) (lf 7084306412609045069848) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465900) (lf 116009215361044) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1876131) (lf 882798996190953514) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 1008911880453030032) (lf 1008916274136809500) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135754527523827993837576) (lf 1826866) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 8707709969688055742500) (lf 7449976939) (lf 7449976939)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 918826688060915742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772262603) (lf 15571083368) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1062946280492073002) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261243017) (lf 900825483422752832) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9298077842039919706156) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 846764700271607820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089207)) (node (node (lf 149534722342924) (lf 7527028265980833103888) (lf 149534722342924) (lf 149534722342924)) (node (lf 135252279607446) (lf 1004379691844468744) (lf 135252279607446) (lf 135252279607446)) (node (lf 2056403) (lf 8781496933888400261134) (lf 2056403) (lf 2056403)) (lf 3178761)) (node (node (lf 10330573028832560988168) (lf 1144024266716020760) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028284) (lf 127557510103144) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 1062950677867495480) (lf 7852564517) (lf 7852564517)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 107212047613968) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 954868679756480542) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 738678308946083848) (lf 14832738501) (lf 14832738501)) (node (lf 131407344877774) (lf 1044936280431722552) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476787339) (lf 1135019269370642508) (lf 11476787339) (lf 11476787339)) (node (lf 7449436175) (lf 7822320312737077985344) (lf 7449436175) (lf 7449436175)) (node (lf 1777815) (lf 792727002301153292) (lf 1777815) (lf 1777815)) (lf 1121531563521802424)) (node (node (lf 10805715085) (lf 7600977371862391160848) (lf 10805715085) (lf 10805715085)) (node (lf 12416524441) (lf 116009215295500) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 792727002838024212) (lf 15101305045) (lf 15101305045)) (lf 3227925)) (node (node (lf 7969822186296669536392) (lf 113254932398108) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 1004396186532397094) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 13154648132) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 94568939094044) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 139654620708894) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714383) (lf 90169080578056) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 15973351534) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017446539126980612) (lf 139654621323384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995911824) (lf 1144037463540105280) (lf 105564995911824) (lf 105564995911824)) (node (lf 8120967257) (lf 8560172032700990390284) (lf 8120967257) (lf 8120967257)) (lf 68727732084797)) (node (node (lf 15944596496389) (lf 927825091356753944) (lf 15944596496389) (lf 15944596496389)) (node (lf 16845889707) (lf 122606285078542) (lf 16845889707) (lf 16845889707)) (node (lf 193520556818524) (lf 765703206855852070) (lf 193520556818524) (lf 193520556818524)) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 1135001672419213340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 122608164405308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 8707628904894762926116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 136350381572126) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1144037461929492520) (lf 24741897609229) (lf 24741897609229)) (node (lf 123158994157712) (lf 134149546344456) (lf 123158994157712) (lf 123158994157712)) (node (lf 16712114389) (lf 134153036005436) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080514063) (lf 756683904920027152) (lf 2080514063) (lf 2080514063)) (node (lf 103366442385556) (lf 1144050658485141580) (lf 103366442385556) (lf 103366442385556)) (node (lf 761931) (lf 882793497424855054) (lf 761931) (lf 761931)) (lf 1148555360443678942)) (node (node (lf 1677910035) (lf 7379472332187444281368) (lf 1677910035) (lf 1677910035)) (node (lf 1548461) (lf 950362885400789012) (lf 1548461) (lf 1548461)) (node (lf 1892515) (lf 11409817642) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 417827) (lf 954875276826345500) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 14161477688) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 127554355527716) (lf 16846266603) (lf 16846266603)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 954876376337989660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490495625) (lf 1062972120223285308) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 1098975077242667046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869320014209028) (lf 17047248926) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 8265006130714777223212) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728659) (lf 6936615359831718608908) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513108) (lf 129757942218856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301854223) (lf 927820693310242832) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675520786580) (lf 1144050658619359310) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1007643) (lf 6936714440123032567822) (lf 1007643) (lf 1007643)) (lf 3162371)) (node (node (lf 10268893331) (lf 9297933715856727310360) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 116009483894820) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 127555161292904) (lf 1990819) (lf 1990819)) (lf 3309875))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 139649251344414) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 16376291444) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 101166478721066) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379454317793767399558) (lf 1008911880586788928) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 1071944681640542220) (lf 729159) (lf 729159)) (lf 13872496543863466164312)) (node (node (lf 9731956877) (lf 7527046280379342618640) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 1004396184519131144) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956932425629850) (lf 129751902421006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 101715631349911) (lf 9150539907251877609496) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691389089) (lf 1826976) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241445) (lf 1062952876890751036) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 139648916652048) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 1117004865827602462) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480269) (lf 828750301493657608) (lf 15906480269) (lf 15906480269)) (node (lf 202317522370664) (lf 1071960077219250236) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1155085) (lf 1135023667417153620) (lf 1155085) (lf 1155085)) (node (lf 1360147563424301070) (lf 8265060184905422045248) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1826967) (lf 882802293383659532) (lf 1826967) (lf 1826967)) (lf 8389615723)) (node (node (lf 11879587985) (lf 1144030863249014800) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 950362884863918092) (lf 16711688377) (lf 16711688377)) (node (lf 16980353229) (lf 127553281785876) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 1946378259) (lf 900812289282998300) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 14966636582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1099008062188847212) (lf 16577781927) (lf 16577781927)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 113260637044764) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 7822284270745919422504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101190345) (lf 846773496096194568) (lf 15101190345) (lf 15101190345)) (node (lf 13724936101522781798484) (lf 8707709980683172020280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 112711552835723) (lf 684626310210977808) (lf 112711552835723) (lf 112711552835723)) (node (lf 1378164161560985618) (lf 1144027568472178760) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272277) (lf 129751768203276) (lf 15101272277) (lf 15101272277)) (lf 14020088513050675216444)) (node (node (lf 10182981046451145187346) (lf 756688302966554648) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 137451571331226) (lf 122607358820366) (lf 137451571331226) (lf 137451571331226)) (node (lf 942181) (lf 1044926383753330726) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 123708011454617) (lf 954868679756480540) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 129757338796140) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 1062946280089419812) (lf 128108474212521) (lf 128108474212521)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 139652204494876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270217) (lf 14966833214) (lf 14564270217) (lf 14564270217)) (node (lf 8389500973) (lf 8781496947082539794470) (lf 8389500973) (lf 8389500973))) (node (node (lf 110511187370119) (lf 864785697394393132) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 9150485875051465343020) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102762089264516544363790356) (lf 8707529812508821061644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 134156257230956) (lf 16712130803) (lf 16712130803))) (node (node (lf 113259362508938) (lf 1134986279256293392) (lf 113259362508938) (lf 113259362508938)) (node (lf 12416508055) (lf 9298276022413756923988) (lf 12416508055) (lf 12416508055)) (node (lf 1810635) (lf 93468018163726) (lf 1810635) (lf 1810635)) (lf 3285391)) (node (node (lf 1237127) (lf 7600923333064909127704) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 122606956314666) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1441952) (lf 7852597349) (lf 7852597349)) (lf 3195197))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1008900880973791262) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124496039062568972) (lf 8707493781512778776584) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135037413527748780) (lf 8560172049193664806954) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2885787659) (lf 139650862964800) (lf 2885787659) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 9298167914032467279916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 581655) (lf 792723703766220812) (lf 581655) (lf 581655)) (lf 13872496542763149099064)) (node (node (lf 97317584773263) (lf 1144008873016131600) (lf 97317584773263) (lf 97317584773263)) (node (lf 1581241) (lf 950362884595482632) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 765699907515662356) (lf 6510321693) (lf 6510321693)) (lf 3375377)) (node (node (lf 101715094446217) (lf 9298167903037351002136) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288670369) (lf 1044957720103157796) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443547845) (lf 1062953976402378814) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 1008922871206674462) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879339946054) (lf 1044923083607834632) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990771) (lf 1098986073030033476) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626565) (lf 1117015865977405536) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318390276241) (lf 8265069192104676802624) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002143725928598) (lf 11812306956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2072827)) (node (node (lf 3422740499) (lf 1144050654458609680) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184553) (lf 1062965519932293132) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 828752502127525924) (lf 1843423) (lf 1843423)) (lf 3375389)) (node (node (lf 33537050976269) (lf 139649251344412) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377215173) (lf 1044957720505810986) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 792724804888477732) (lf 8121032807) (lf 8121032807)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 123158389325852) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 1144024267789762600) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758963857) (lf 11812274184) (lf 13758963857) (lf 13758963857)) (node (lf 139104664576213) (lf 104466221613116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774698310208405636) (lf 7526956208386795044880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 1144050658216706120) (lf 12416491669) (lf 12416491669)) (node (lf 15101272265) (lf 738678309348737038) (lf 15101272265) (lf 15101272265)) (lf 139104664527069)) (node (node (lf 10268876947) (lf 1116976278524903448) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 1071972719321268238) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 93469226188842) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 123158188531864) (lf 139650862153756) (lf 123158188531864) (lf 123158188531864)) (node (lf 12101532535098123534404) (lf 1728688) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1049465172316979368) (lf 8707691955289546227748) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 139654620708892) (lf 15369314469) (lf 15369314469)) (node (lf 5302231115) (lf 1062977070374420584) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 134151559610406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 92919001391241) (lf 139649520787500) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 96767761809420) (lf 121510330671253) (lf 121510330671253)) (lf 17114783987)) (node (node (lf 9346855575561) (lf 1116971880478392336) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954029718) (lf 1144050659827318880) (lf 104465954029718) (lf 104465954029718)) (node (lf 2056415) (lf 101164599672846) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 1144019868669444120) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356260921) (lf 116011094507580) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 846777895753318456) (lf 7315693637) (lf 7315693637)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 900825483422728222) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980293) (lf 720657313366704136) (lf 13758980293) (lf 13758980293)) (node (lf 140203773452495) (lf 130853293113386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476770955) (lf 139651400097864) (lf 11476770955) (lf 11476770955)) (node (lf 7449436199) (lf 1144052855360946220) (lf 7449436199) (lf 7449436199)) (node (lf 1827033) (lf 8707601870102859120652) (lf 1827033) (lf 1827033)) (lf 136904835801273)) (node (node (lf 97316510998665) (lf 9298023783451228373008) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526441) (lf 14161084424) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 1044923084413141012) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 6789122479188201341064) (lf 105557411479580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869298094524989600) (lf 1071979317867429924) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892455) (lf 1062957274937262148) (lf 1892455) (lf 1892455)) (lf 3490121))) (node (node (node (lf 1006706695) (lf 139651064201240) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 1135030259721961502) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197967) (lf 10738532360) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867123) (lf 15570698344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42334217805837) (lf 139653009899587) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944616) (lf 9298113881832055013440) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120901717) (lf 8560136003903971360780) (lf 8120901717) (lf 8120901717)) (lf 2056435)) (node (node (lf 945840594210685075) (lf 864774695634042904) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12684976283) (lf 14161117196) (lf 12684976283) (lf 12684976283)) (node (lf 1585320401457348696) (lf 1062939682751217700) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490077)) (node (node (lf 10478164998020038606860) (lf 954857684640038940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7822338331541218279556) (lf 116010826203192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032745) (lf 6789167521225479897124) (lf 8121032745) (lf 8121032745)) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 17046986780) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 9150539916047970631720) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113263389507728) (lf 127552476479496) (lf 113263389507728) (lf 113263389507728)) (node (lf 139104933028053) (lf 127555966140476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828891447050372) (lf 9297843639466133225488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443220133) (lf 9298167931624653324364) (lf 16443220133) (lf 16443220133)) (node (lf 14564270233) (lf 828750301896310798) (lf 14564270233) (lf 14564270233)) (lf 1139548160517701820)) (node (node (lf 14295408773) (lf 7379454317788934766616) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 950349691261059092) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 1044928582776586282) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 303139) (lf 1135017065582231580) (lf 303139) (lf 303139)) (node (lf 12101532535098123534344) (lf 950362887816708152) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 103365099356196) (lf 7315742763) (lf 7315742763)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 954855485616750622) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1099008065611399276) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1098975077511102506) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6198790635083801870468) (lf 900827140743299136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 1144026467081486380) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 855771899526365196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023655)) (node (node (lf 149534722342920) (lf 9150341744470226436112) (lf 149534722342920) (lf 149534722342920)) (node (lf 1107989974287171734) (lf 1004380791356112904) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728667) (lf 103363622961166) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 10330573028832560971784) (lf 7822338305145354944536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 127558315409512) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 1098979474886524984) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 1116998268757737502) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480325) (lf 747685508200841224) (lf 15906480325) (lf 15906480325)) (node (lf 139654017663182) (lf 12349472824) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 13624270987) (lf 139651668533324) (lf 13624270987) (lf 13624270987)) (node (lf 4228177935) (lf 9298059838636526469184) (lf 4228177935) (lf 4228177935)) (node (lf 1728711) (lf 6936741460621285212172) (lf 1728711) (lf 1728711)) (lf 9187586568371679461560)) (node (node (lf 11879456909) (lf 9150503874056812068880) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 950349690724188172) (lf 16711622825) (lf 16711622825)) (node (lf 15101305037) (lf 93468420816916) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 7969822190145161576584) (lf 116553869934620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 116010289250342) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1062977066146562152) (lf 16577798375) (lf 16577798375)) (lf 3440973))) (node (node (node (lf 10134560903) (lf 107213926793244) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 139654889177118) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092016033906830) (lf 792724803009429512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 16376004724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 81000834017453136398098442) (lf 139654889177123) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446778294416) (lf 1144050657679835200) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510288921) (lf 107761535320076) (lf 6510288921) (lf 6510288921)) (lf 68727329366077)) (node (node (lf 46731190542357) (lf 954846689523630104) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222497946) (lf 1004392886386851854) (lf 104466222497946) (lf 104466222497946)) (node (lf 193520556818520) (lf 96768164626470) (lf 193520556818520) (lf 193520556818520)) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 139649519812636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 116011631509572) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915977) (lf 93469494558756) (lf 136904835915977) (lf 136904835915977)) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 136352529055774) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 1144050656069222440) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 720654015100207116) (lf 696403) (lf 696403)) (node (lf 139104664461525) (lf 129755123646526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43432789811215) (lf 774698303697944592) (lf 43432789811215) (lf 43432789811215)) (node (lf 134153036562596) (lf 1144052857508429900) (lf 134153036562596) (lf 134153036562596)) (node (lf 1007709) (lf 1044923084010487822) (lf 1007709) (lf 1007709)) (lf 1148555360443547838)) (node (node (lf 2080579607) (lf 7527046284777389129752) (lf 2080579607) (lf 2080579607)) (node (lf 2072765) (lf 1062965520469164052) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 11812470834) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 1351843) (lf 1008918473160097820) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 14966784056) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 129753378816036) (lf 15906726091) (lf 15906726091)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 10773348923201055662114) (lf 1008919572671741980) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128107668906181) (lf 1098994320172548156) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 11812519974) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432583) (lf 878307491728326696) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 1144019870011621420) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 8559928838321111941132) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 79174434898054) (lf 954842291477118992) (lf 79174434898054) (lf 79174434898054)) (node (lf 12819308711) (lf 1144052857642647630) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608356753915930) (lf 90169483231246) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3187075)) (node (node (lf 10268893319) (lf 1144008873553002520) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 122606553661476) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 129754184548460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 900814488306286622) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 16376389748) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 8707709972986590625834) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379454317793767399556) (lf 1008913531800387648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6936768500368374268044) (lf 9150539918246993887276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 974937) (lf 1098966279404814348) (lf 974937) (lf 974937)) (lf 13872496543863466164280)) (node (node (lf 88520417992841) (lf 8264916043329066860560) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524279021593) (lf 116010289004552) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 88520954912905) (lf 9298113859841822457880) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691323553) (lf 116010289233956) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 1098981673909780540) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 139647640952848) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222823) (lf 139651667558430) (lf 101716705222823) (lf 101716705222823)) (node (lf 130306960629957) (lf 846764700003172360) (lf 130306960629957) (lf 130306960629957)) (node (lf 24696963180) (lf 1098981674983522364) (lf 24696963180) (lf 24696963180))) (node (node (lf 15944059559947) (lf 139652204494883) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360147564766511118) (lf 9298077853035035983936) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 2023623) (lf 1044931879969292300) (lf 2023623) (lf 2023623)) (lf 17114833147)) (node (node (lf 6493974569610265067656) (lf 9298167898639304491024) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 1004406080392364044) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 747687708834709540) (lf 794719) (lf 794719)) (lf 3473689)) (node (node (lf 1946378251) (lf 918826688060915740) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 122607359049770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 15839002732) (lf 15503777959) (lf 15503777959)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 116559171977244) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 1144019869743185960) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181585) (lf 1044931879700856840) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250566740) (lf 103366441533496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 95117487743109) (lf 6198790635077291409424) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685090981) (lf 1144030867007111240) (lf 12685090981) (lf 12685090981)) (node (lf 14564368585) (lf 130851279847436) (lf 14564368585) (lf 14564368585)) (lf 14020088513050138345532)) (node (node (lf 10182981044251920580612) (lf 774702701744472088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1004403881503293454) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1098969579281874982) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 123708011454609) (lf 1008911876090232860) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 130856045117550) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 1098975077108449316) (lf 136904835670185) (lf 136904835670185)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 11611218085) (lf 1117015860944044060) (lf 11611218085) (lf 11611218085)) (node (lf 15638012041) (lf 1062965523690389572) (lf 15638012041) (lf 15638012041)) (node (lf 7315497005) (lf 103365233573926) (lf 7315497005) (lf 7315497005))) (node (node (lf 110512261111943) (lf 878307491996762156) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 9298059827641410191404) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 738678309214519308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 134156391448686) (lf 17114800375) (lf 17114800375))) (node (node (lf 113259362508934) (lf 139647640633360) (lf 113259362508934) (lf 113259362508934)) (node (lf 16577405095) (lf 1144050659022012500) (lf 16577405095) (lf 16577405095)) (node (lf 2056413) (lf 882802293517877262) (lf 2056413) (lf 2056413)) (lf 3293443)) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 14161412256) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 127554087092274) (lf 7047258181) (lf 7047258181)) (lf 3244349))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1116987273641295902) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153036) (lf 720654014831771656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 107763548586026) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 139651064528960) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 1144037462197927980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974871) (lf 6789140486433576091660) (lf 974871) (lf 974871)) (lf 136905775456441)) (node (node (lf 10805715087) (lf 7379562399781945344016) (lf 10805715087) (lf 10805715087)) (node (lf 1515689) (lf 1044957718224109576) (lf 1515689) (lf 1515689)) (node (lf 6241820749) (lf 96767761874964) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 101715631349897) (lf 1144037460855750680) (lf 101715631349897) (lf 101715631349897)) (node (lf 7121298999747529801888) (lf 1062965521542905892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443547813) (lf 1071961175657136190) (lf 16443547813) (lf 16443547813)) (lf 3408201))) (node (node (node (lf 13221666949) (lf 1116999920173121560) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 1135023662652096542) (lf 101716705222821) (lf 101716705222821)) (node (lf 12322848423038629232654) (lf 1062937482117349384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679219) (lf 13154779204) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 1135030264486920288) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751766673) (lf 9298086860234290741312) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 6936804511016068513804) (lf 1777753) (lf 1777753)) (lf 17114816755)) (node (node (lf 3422773267) (lf 1144052853481898000) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184537) (lf 1062972117002059788) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827023) (lf 846766900637040676) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 10478020865789331144716) (lf 900814488306286620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853765) (lf 1071979318270083114) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 6936723459416915230756) (lf 8121032805) (lf 8121032805)) (lf 3391829))) (node (node (node (lf 1122313) (lf 136352529055772) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 9150503887250951602216) (lf 11611234443) (lf 11611234443)) (node (lf 15101173905) (lf 101164197019656) (lf 15101173905) (lf 15101173905)) (node (lf 16980549875) (lf 107764756545596) (lf 16980549875) (lf 16980549875))) (node (node (lf 918813498284261508) (lf 7600743184681767469072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187365) (lf 1144052857239994440) (lf 16443187365) (lf 16443187365)) (node (lf 16711950553) (lf 747685508603494414) (lf 16711950553) (lf 16711950553)) (lf 1139548161054703836)) (node (node (lf 14295408787) (lf 1134990677302820888) (lf 14295408787) (lf 14295408787)) (node (lf 68723570745373) (lf 1071979316391034894) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 828755800662409258) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 123158188531856) (lf 918844280247222300) (lf 123158188531856) (lf 123158188531856)) (node (lf 12101460469257547055112) (lf 1826992) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1117020816129196200) (lf 101166076067876) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 139654889177116) (lf 11611185285) (lf 11611185285)) (node (lf 7181279307) (lf 1071984269629177960) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 846773498377895978) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187435657) (lf 139651064365100) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 8265060173910305767468) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 87970325872652) (lf 134705007206549) (lf 134705007206549)) (lf 2023667)) (node (node (lf 1224988445433233416) (lf 139647640649744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252682408102) (lf 1144052858850607200) (lf 135252682408102) (lf 135252682408102)) (node (lf 1826971) (lf 7231970431693979353102) (lf 1826971) (lf 1826971)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 7822320290746845429784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 122608298491966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 882806692772347960) (lf 7315693605) (lf 7315693605)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 918839882200645662) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480331) (lf 7231790284410349322248) (lf 15906480331) (lf 15906480331)) (node (lf 1144045712696983758) (lf 134151828045866) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13624254603) (lf 1008918479804039244) (lf 13624254603) (lf 13624254603)) (node (lf 4228210703) (lf 7527172407557188288576) (lf 4228210703) (lf 4228210703)) (node (lf 1777863) (lf 90169349013516) (lf 1777863) (lf 1777863)) (lf 1121531563521933528)) (node (node (lf 9731940489) (lf 1144019868132573200) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 14966390792) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 1062937482922655764) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 7969714099905612644488) (lf 109955994861596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 14161313828) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1071964474192019524) (lf 7047274535) (lf 7047274535)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 13086474268) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 139653009899550) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 792723703497785352) (lf 16040714439) (lf 16040714439)) (node (lf 68727329415253) (lf 15839133804) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 80999653353768227677749252) (lf 139653010710624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 1144030866470240320) (lf 97318323159184) (lf 97318323159184)) (node (lf 5973385241) (lf 8707709956493916209164) (lf 5973385241) (lf 5973385241)) (lf 2056427)) (node (node (lf 1220629) (lf 900803493189877784) (lf 1220629) (lf 1220629)) (node (lf 16845873323) (lf 14966423564) (lf 16845873323) (lf 16845873323)) (node (lf 1585320401457348696) (lf 1098968479770247204) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522845)) (node (node (lf 10478164998020038557708) (lf 1008900880973791260) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412634141899923931268) (lf 122607895969848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047028777) (lf 6936741473815424745508) (lf 7047028777) (lf 7047028777)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 17047248924) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 1144030864859627560) (lf 1417261) (lf 1417261)) (node (lf 123159128408208) (lf 129751499767816) (lf 123159128408208) (lf 123159128408208)) (node (lf 16980582645) (lf 129754989428796) (lf 16980582645) (lf 16980582645))) (node (node (lf 918828891648401540) (lf 1143997877899690000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443220117) (lf 1144037464345411660) (lf 16443220117) (lf 16443220117)) (node (lf 16711884953) (lf 846764700405825550) (lf 16711884953) (lf 16711884953)) (lf 9335178535360133824700)) (node (node (lf 954846693886673028) (lf 1144006674529714200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 116010289102868) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1062942981286101034) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 319523) (lf 139651399090204) (lf 319523) (lf 319523)) (node (lf 12101532535098123517960) (lf 1062972119954849848) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960491) (lf 8560172045895129923620) (lf 7449960491) (lf 7449960491)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 1008898681950502942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 15839420524) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 11812552746) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379382255801213173892) (lf 918841539252813888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812916909) (lf 9150512896649229615148) (lf 130304812916909) (lf 130304812916909)) (node (lf 9003002018649834406036) (lf 882793497290637324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 149534722326536) (lf 9297915697060171284496) (lf 149534722326536) (lf 149534722326536)) (node (lf 1515577) (lf 116009215262728) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 8707908115977032499214) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 88520954929301) (lf 9150503878454858579992) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223011896) (lf 129756533358700) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 12349341752) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 1008913528579162128) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 139650862153758) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758931085) (lf 765699906710355976) (lf 13758931085) (lf 13758931085)) (node (lf 139654017630414) (lf 882808892869345340) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 11476885643) (lf 139651802751054) (lf 11476885643) (lf 11476885643)) (node (lf 7449600039) (lf 1144024269400375360) (lf 7449600039) (lf 7449600039)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (lf 1121531562716496056)) (node (node (lf 97317584773257) (lf 1144026465202438160) (lf 97317584773257) (lf 97317584773257)) (node (lf 16711622809) (lf 1004392886252634124) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 846773496901500948) (lf 16980386013) (lf 16980386013)) (lf 3293461)) (node (node (lf 7969822190145161560200) (lf 123151745007644) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 122607359016998) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1071984265401319528) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 107215269134364) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1144008874626744360) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214409) (lf 6936723444023752441864) (lf 13893214409) (lf 13893214409)) (node (lf 68727329300565) (lf 12348489778) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 81000834017453136196747268) (lf 139654889177155) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 168228701880338) (lf 1144052856703123520) (lf 168228701880338) (lf 168228701880338)) (node (lf 8120901705) (lf 8707908114877520871436) (lf 8120901705) (lf 8120901705)) (lf 68726792364093)) (node (node (lf 46730922074117) (lf 1116976278524887064) (lf 46730922074117) (lf 46730922074117)) (node (lf 137451705696426) (lf 1004393985898496014) (lf 137451705696426) (lf 137451705696426)) (node (lf 15101304993) (lf 91270202933286) (lf 15101304993) (lf 15101304993)) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 900825483422728220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 127557510234216) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 828759099465728036) (lf 136904835915945) (lf 136904835915945)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 17045938206) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 1144052855092510760) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 6051171644292049518604) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 127556503011396) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 864770297587531792) (lf 5301739535) (lf 5301739535)) (node (lf 134153036562580) (lf 1144030867409764430) (lf 134153036562580) (lf 134153036562580)) (node (lf 761883) (lf 1071944681774759950) (lf 761883) (lf 761883)) (lf 1148555359906676926)) (node (node (lf 1677910023) (lf 7822194189957278826520) (lf 1677910023) (lf 1677910023)) (node (lf 16980091053) (lf 1098994317488193556) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 101166882226232) (lf 1925315) (lf 1925315)) (lf 3522863)) (node (node (lf 1368227) (lf 1117004865827602460) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 950367286131720252) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 130852890460196) (lf 15906726059) (lf 15906726059)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd23bfc7a10efd4066191839ca02f3da47df477d90121df280ac26b06c9404e0ae81d2a02305f4807c3891e6b152c79a4f3186623cc2806c47f093d3d062a580fb1e820e6a805cf590f2d40267e986a8a00f0e3c78ec5511e393f9e23e815d1fcd40160ba816f004d400e2e983f4a003132426383189fff150c37b4ffd81a207427fdc4190a493fe6290844a9fef15447f14a5f94be154478e839114bd0c5e1c5854d1e390c5618a84cb062d3fd63aa87ed10653ece7d986a49fe71a6c7e64ff183123fbe27581b89f9b15447e64fed87160dd419683b29fd7143c28883609fd311f47f3c65b091d3f961c5833707653f8e1c88f1c9fc314e4271865b1ee53f7e0ed8fdd9e660e727ecc54d1fb13f6e22d810c9fb313c42b14fd787220c627eac0971d713f4e75a881a9fa3206c35447d9906e1f6425846958d2a1a642c34f699ed20e723cfc7a10f3d1f1e40487c69f9f057432d8f529f9b1b1c37e4fcb80ee066a7e4c6810a861bca7e3c15d03313f160688ca89f8703446514fc187060d0c1da4fbf89b614b42ac4fbd8c16174c742449f82e6127a7ddc4df0ba61aaa7dcc4830a493ede2e085ec9f6b18f45d04fb389560fd27d8c3791f213ebe03b81968aaf13642ab4fad8a86127a7d5c52d0aa93dde3ca879d106e1fb43ac87eb1eee076a7d4c5a502e2086a783c47f1e0d3e9e2aa817d0fde076c3b1c7a10ec53e963668f949f4713dc79e4fa18a461bca7cfc52d09ba15540cc8f9d8fce3e6e40f87449f33182c7464f978d221a342c34f359e6a076a415c82d10561b9a7cac37d0de53e4e29f8f918d9a1bca7b6cf6d0eb13e3e22d863a9ecf1b4436785869dab11fc76a47618ec23d9c1cd4f8d88fe150424f4f8b88fe127a7c4c3cb09353d063ce8f4103b93e1e2cf86249f0b104c2254f8388fe126a7c0c7ed0fd53dfe2fc8f169e5b074c3a1c74f0e850d7e0e1817d1e5a076a053c35f03310296052800d014d3df62dd8f7b8b3e17b27bcc54b01f6077a7bbc4a90ab13dd633586790b0d3dce0ae8f4788fa3d1a7b8c36d1b513dbe27b81b89edb20dc3f14f6b89ee3d0a7a9c4d708fa3d4a7b4c7eb1ecf1fb43ce4f6582ae0bea7b1c3451ec30e2c1d94f5f83120c627aec11503a13d6e19983189e9315347a44f59905a20aa3e7c3f70f5f1f3c41687ae9eaf3ab474f47d1903e1f427aac47d09a2123c75b8e9e9ea7123c0cc8f518f9e20b43a14f4f8da61a3c7a6c551071a1bf27a5c7cf105a1d6a7a4c4ef1e753d1e2478f458fa2207c3a881d29d5b3ab44154f43831206e2339c6690ce6161a7a0c7ed0ec13cfe1c381da9e7b1a4c35d474f905a1d3a79dc53f0ac53ce626586ba9e6f1fac3f688229e6b0e64799c759106e1e52798c1890d360c62797c5510d1e1bf2796c1d31e571d6441b874c9e5319ec793c4e90d75082601e82089e4b15041e5849c9e470c94271819a9e4302d431645c58b8e17142664f1f8c0218e278ec6d30d361bf23a4c7ed0e913c6e3a587649e33167c2f54f178b3e189a78ac12301d93c4e2e186389e2316ec13240f78b4e1bca079c0f3001e03da787c4f309993c362cf85c1049617aa785c5f905593c262e0824b0ff91e463ff87909e0f14ec24f4f058d2613cc2f386bc9e0702ec13a4f01876e10a41e447ab8fc21eaa77fc7710ec93bf62db85da9df70e8c16d4ef9815a037a75ec3b709120f1a360c04f1d791ae635c84b90d813bde0e581c9004d1c9641487249deb15143794ef3871e18e2778c57d0c711c16382800a9ddf16ac3124eed902220a43fb43db877211241ed4781876e166424483c8888f139c24f4439888e10e4292474b904e1e0238cc19b0e321d2a775c66502d21be638888148de31bc428786f89dd30ee41ed4ee78b7617b2772c5bb0bd5204e3d487078ffe204a171c14b0c9e07ec3d187070f020b8a3fec065044d1c5638a87fc8ee3209c3b847f58ad21c543fa4ee38c4617ec2fe85249dc3161c01382250b0e009c34e818d06393b4611f81fd1dbe086c2b5856d1da13b7e006800f044e15d413a4edd8bfe09d23c1c14b05bd1c3638687828f0f1e0441387869db71dd43914ed9877201442d883d69daf0ee402885b107b13b5627484a08e7f059c388c7110e7d1dd641387749da717fc3134ed1844e005413a47298fc21ca2767c7270f4f205c3d34ecd83fa01442d8821a8ed3205c3b44ecb8b2e00e4106462d8c0209d2314c6290ada18b2764c72d1d8f20dc3ac410f8b4617a2086c10d002a043a762ce891d1a190c7474a198bd2094c2cf82ac8be317c450c85d514811ece40487b28be3175c2e98a208bdf17c42b585ee880f1534277856287f7101c1fd84cc9d87180431d4ec186ca3afe36b86d50b0d3af61dc84990b5a0f6a75dc4f503753ae627a81bc9d6f1f9475ac82d0f9d3ace299848d1d6307443e8881f0ea13abe3a78ead905a1f92210c42108b91f260fe81ff04c91c5e38b87c89d570d1c0b981ba8dff1b4c37f47418d9a1bda31fcc5d18c608cc633463d8c7e15d431e435f8eb220dc3a041bf867e13dc0de41b5837e12ec0da435d86be148c1ae4ea98b4217a2753c6150c36161a752c0d102353a8e30b861d0b0d3a861a381ba9d3f151c26885270ab13a76294855a9d37151c26e855c9d3314a474bc5470aab13742aa4e95816602dc2924e9383ea0822748c04701dd) (ReplayFast.packedGroup 6 0x123c7a98eb5095e3f4284bc415089d4256293865b2127156475b848ea1231a047c1508f8c0e1bc2258c6a1096142362d183d6a117190c226505f9f361f74271905f1f8d4226271815d1fce3d467a88196a107420c3524f858fba3e147df83bf0ca6128a7cfc19b1f363e7a841c4ab07d93efe2e986ac9f3f1f9c2ae4f858f421f742e983ed09561aaa7bbc6c70df53dce20a844c9eab091418d4f019f063e2c0ba83d69dbf154c0f64ecb8a021b9a759c4c70d7d3aae02783d68e131c2406d4437886e1492384c7090e4d3a7629d8562905b1504274882c943319ec25048378082011424e4061831a0184266482d8cf63e0a414c18b004d15262a48f84904f28642f7481f8a92420a2a3c5471d3920762a38f9e86bf152c1af48178a663dca408c5471eed202623e8eb28fff149c7aa42098b3a08223fdc5471f7d1fce2ca8f008f0707ec3c147f184023b7a3f6c1f51d951f862758eaa83bb152c0ee455d8a8e1572170c1fb05c10b960fd82e485bf07ec16f426d83f209b21e2c3b707890f1e1db83c687930edc1e4420783ea081a106c1f50419113e2a4844e891f11f4247448b88fa122a2adc5470ab507662a581d883bf152c0ef44538a92114a226c549089911462a48450841707d4105420583ea081239ac7ed0e691d563f687548f6b1fb43da4709902e1c2239dc8170e751f7e41488108f4b20a43d2478d90521e323b3c8290ecd1efe40487be8ef320243bc473390121cca3eec81f10391c4e41687128f7720b43dd4507906e141a3bdc8370ef51e4e3c987fa8f5b1e4c3d6471f8fc21c7a3c5c7ff0f151cf63ff873c8ad3209c2b44705904e1c122b4c7f10ad11f6e3f985688a0f1f7428347138fbe141a258c7db0961002e389800a8e171c2c00547098e12002a843c5b7043f07dc10f45578a8e155a0edc54b03b53e2627385411f110f362a183cca0c313dc8304f6b867e3daa79dc5511e751e0601d87809e07080478147fd83fe1ff2790c2011e4142162e18ec28dff154437f44218a9e10821e9c3b907a50f661dc83d88ca3120c3284155890a055210dc1fd0435158e2a68562844f07fc11344a388fe128a24ec47f0939128623f84a088470ef421143d587720f521ebc3b907ad09d6100827488bb153c22e47038aa21c0a37dc5510df506fe0c481be8dfb154437e47018aa21c02797c6c71e5d3fce1c78ff29e1307fc7844ed1851e3b42841c1d90a06113a840c62920ff182c6e3507d882a10aa83dc141014919f62d086850aee17aa1e6c47f0cfa0f3283cc48917d541de0c48eba9f5312b41fa47b19f521ec2834c8330f831fb43e047d58faa20ca411c653063e3cf23f5c5a50bd91d163d783ec8aab151c2aa87eb0fce1fb440f88230e8a41a27d5c5471f5541d63058e769fcf138c29c8fe6a0d3138c193807b0bb241a2839c60b1b0d15662a38558a0e3206c3524ff1866205cc7f8506f8a9605f40ed506d8baa1d62835c4df0bb21aaa365c6cb0d92161a3d0c81f0f611d5e3d08756a0d3417c0cd50678a9a3cea832cf370d55418e349867706661aea830c693067e1afa82dc34b0d71416624284cc9f0b191422686071f09127e275849ea0ab0314217448d88fa12327f1c0d103a92236446853f0e623f8a812d025073d3f8e446854d1fc6223429f905b20aa13b416a9058a0ab297c2a6856303d2051423885ef20ae415282dc88d0a7e1cc482d4fdf8a963f7a3acc54b073a1e543cc8837103e1d6440e81db20bf12bc355505d8e9e1e5a82dc88d0a9a416c7f1cfe31565416e44684f10a9a14fc2b181e305ba297c366905908d60df437986f50cfe189c2ba85eb20ad416652f85ef20af175472a5055951a414e2eb8e54a0a31f0c3964ffd8a6e3ff27d6c81d1f53207c402488d911a2a0e7fb8aae930713a47d6488d94be2a0c4c1888d1f52152c7fb898706fa19dc199832102fa0bfc0ab8f9e9e8f14cc7a34fa993062a1627b86770d260cfc35d4a8183fa0bf24bcc6bf0b7e1332447c68f0d7522364c18a830a96297c4478a85111a14b47d4897902fa13742aa8fa70fce0e1c40f874515020c7c349837d0cee40ac0e481cb06320bf417f818d200a411e02681769f5322344c1837d1f5140ee17e903b05fd260e7fb8aaf15062a1c8238ab30712260a827c7850e1f002c3f0870e93073e9c4c18f3187223cc27d3c52d0386152c7d3449f8d02127a826c35d2097072c316c2010c5941260be81989e7f152c79f504795062a1c8238a5e9e7f1a1c2578f3f0631411e19183890935411603a819aa08724b40688a9ca083055c0e94a879fee2a1a81fc23d18b540f623e8157091d40ee026821aa073062475c50378312133281ac09703120cc475c50338e9e1cba818c0d1192940be80b88208fab1fb43ea502d8bde370a39bc7a10e6d1f0e41b87c2a0571b341be83609dbb080476e50298a7e1cc636686771f290676398811c832b06742548194a04f141427e81d2a04b0664811cf9b0f313eb623f8fac9f1311fc7c44f2588fe3c92810c3dd07e9407e3f7901d8f3e0e7a80bc649100f20244034f3989763ce2541cff71465126e2a39016879b0f3424d4a818332066c0ab815d00f62a0c540844788fe150c34084469f5313dc19f86930cee0bfc17e8fa90d793eb633a8fac9f8f135c7e3449f88fe150c24f463f9c0608f431f501b8a8a)) (q (ReplayFast.packedGroup 6 0x13327aec2791c3d3d4661086dd184d3cf61e0848c9d5f138c3ee8f9b0d5612bc0cc4ab1801e09d2556c2991db92a9e1388586953f13b42b14a3187d636ea516c52d0ff63abc88a492981360cec81c47d787160dd47f5478d87061bc23a3c15d10391a86880845289f3196c354438f950e1a841c7831715510e3e54386a1071e14fc366837907161bd4815835d017e3b721c7ca870d420e3c18b8986871f2a1c27c86a103ce0e3a361c3391e79141e0be81c309ae05742998f51091e1f343eb8ec70eae3d740ec438f950e0e3c18b8a32871f2a1c0be81c30a96135c0ae878d145a24a455a869b071e1bf438086c30c5e141c54780770ba6065c80b87468a0f14cc23e846b153611940688aa103a21054283874c945b0c5c496478d89ae05743c68a869303194c847497f9e96123a494c17d03863ac47f39089022a42c23c6c97f156224a4517878d0c5203cc86c8a988f1b11ac546846100ee1e3454f497f9e9e2ad44968a3312fe18a482180f3224a2a724bfc46b1522118403b8aa30f1b0f7487746a1950e1a843c68ff315511e3654386a10f1a3fcc4c3400b81a2031c1e287ad00151f6602480ec8f1b13e454386a11fe626041968aaf02ba14cc74f87e51d6a123c3298a8707160de4823470387160ec2350c4f90d421c0c5158a2d1d3e1f9451889671d6a3f9c51747038d4228ac35089670d42260427c8a2d150e3eac3f2853302ba3ad4247865307160dd48a545698ad21e8a350c98109f22a1c0f5914f0d4225fc5528aa71f4e0cb40be838706ea0d743818157103a0c9c52f82d107611c0e1ba832d226e0bfc17d81cb0b5e1a142be82748d43044c54386a106ea261c1c687028d43070c54386a1155a2aac7f0836707162abc381c6d3227a1a6c1ae904b0e051a860be815d0a6611f40e1854b1f4e3eac40e83870fc61f943f3831f1d8e1d3c75a8f9b03b2074c247848d032e00c402a915115620c9c35087d907d201fc38e83738f1a0dca8a8c3bf0ca6057429981d306ce0744062847d1fce1b6c2838413084e0d747f582fd1532112c777c5ff1ddd453e0f58a870d260ce41c58375228e0ec435f831506320b448a6c5c1031a089a8a5c6930672451c35e831505fe0bf402685a5048a086a822c3272089451605a82749ef305f47bc513787160cb41b082ff05f61b547dfc5af0d09276608281d890bb01e408e485b82f20c623c7c7ef0e6e047227cca8709f20c5c4ee44f9950e451427c89d68da303ec08e44f98f1e1b4427c869f150e44dc8a346d18f1e26044a989d513b6273c74f87e70fba1b4432d9095217a064c7df46d190ba216c543913713b22774349888f071e1afc37e87010cf216ec7b346cf8dfa1c0444786bf0da21b3c2dd85a10b0d452630180c104e91e3e543832d0f1e451e25d84b907160c62162c26b0c5e0b123c7ca870f1e45167f989dca287044c0f55047a0560bfc17e8153208d17962f085e50b0d45062fc85868f1f27543c789daa27f3b441ae47db8fb61eac1e2513d8da60d8289dc3270baa1ab287ec0fd21fa11423c7ca8713020cb454389d71d3e1f941f3913b13b2196c4ee869b0f1d44ee5438e9f0fca0f9c34986bb0ca627743c7c38f0dfa1b0c7ac8eb50a62122c24786e50dc200ec1b8860b0c121e3c3d383c4a273182c4e84981930225fc26e8aa49303135c2688980a26f0d144ec51358f5a1dba899ce4f09123502319c6350c66161a898c5a907ad44be0e181da9fa73f4c352512d868e06f287fd0ff03b13e463298f90a25703ec0ee51299d8e0772893c173093944963058ce4a247107422551219d5e156288fcf810ab144760c380a0a23702c407650a78e9e3d6485351198a0210ba88bc7dd0f42420a874c60b21d210aa88ac1c303a5444e20a8506a2231a3432844cb899606e2887c5ad07b144361ee8f72a15b149c26883c12159441604a91049b371a8c6cd510b8d1e1bea884c0950379441e2f18586a17b1e843ee90bca1330f7484c5105868e06d2881c5b11dd144063e387e8a1ff12b42275077868e026c83b50fd8a06076287dc3df08ed416e329905aa1f317e431350f789ca3a7287ac5bb0c751f3e1e0852f0f9e1232804d009091d43ce329848ea1e3012c1eb47d58faa1b82877c17d01fa065c3e2cf9b0f8943b61ee80fd21da1f127a8cf51091d43b63d083f4a1d710bc874c5010dc14316270865309460efc1fb90c507dd439e28f844aa1cb1a4c35f50e3885e43863df8752a1bf179c2f183d6a1bb1b34377481f81fa207a86cc60b21b1436e36986fca1b3034467250d78f8e1d7a86ac44501e140f6329903ca1a712bc35450d1808e03b2867c6970ca14336020809ea19715dc34250c983160552316c0bb0c591f163ae87c5103d431e4018646a18b12b4351819aa187122435250c1878242da85fc04507a942f632d8fb38ba63eca20dc41b0a4920a60c68828a16342c43e64eb18a7205747588fe6a1770cbc13450b982fa070c0ec50b78a4e196c75bce9f1d6e122a85ac52d0ab2070c859c7e321633b1c0ec50af8782123421587bf0fa542b62468eb50fca15623a2c52f07821d1424650ab8c6242a622686450e2f1c5c405500387ba400a853d0270dc9429630586468a9318c42a450a3878234ca850c82f0dc9427e2d683d6a13b3f4c245509b87ba114a84cc63108a53f4626b865b0a62) (ReplayFast.packedGroup 6 0x17c113809d0af2009c0b690c88c0b0dc411485c1044e006c2a785510c7a07fc28a851304320a742f586051eea2dc48f84b1d96522cbc1b887910c26153c2a8863d163a2d849018b64963b0dc43c88b2f0c260b0c15d8bcb074e2e3238ac3710f22184c2a785510c7a080c58e8715164a2d0c11c82bb17992c961b8854f0aa218f438a82290b82089c02f8b25046e2d0e15d8bc8964b0aec592471584521c545fc46138a9e154431e82cf045209dc14782930522184c5fc8bb50e2b08e411b8c1714e62cca309cbb90a9e153438a8bf70c262d0a38ac2290a9e153411c82370e2a017c11385c11696184c60a47158a9e153458d8b310c2700d42f98597041a1dbc38a8613084a11da58ec22916ce2d7411c823716d629cc58e4b2f96520dc42a78551165e18f45af4b6596b60e9c5b44b5f96ca2d7c5b78bc305662f3a5afcb5f05820ad45b04b5f96be0aec5dd4b65851e2d945e282c116ce08ac5ae4b6597862fe41158bb4965f2ca41b88b6517ae2efc1198be105820acc5f491dd178d2ca61b8854f01f204341678bd7165e2efc1188b2896e314542618650965f08a42a78b65021a1ff42e0832d17c22f5c11e8b299652049c5c84b2196e204b45d24791a40e2fbc8eb8b2116f209dc149879117720bc43f6cbf318422e0c3f68f1b0f052c865c38bfd23ae2de45904b23964608f411b8bac96472cbc11c8b229643475c1b88b93098a130c18d8229177208e411b8b2097270dc48fa8b79171604fc59b823717712c865908a7317392e2e5d48bd7045608dc8e64b87865a2f6c36c91e717262e2c5d483a7170d2e4e5eb83a717252e2e1b88229045608dc8e682cf074e2e2c26182fb05fa169c590805f0082089c8e9809ca39b08a48e68bbf14e62ca28f3c37117fa2ee48f382cf17dd479e3c886d90452130c1158237178a0bec59b805f0082089c04e856b23a715dc2e091cf02e61a127a8c05f044d2f6e8eb8b79851e2fba539c05f0feb170411347919ea2302a1b8c3710a9e154431e8c230a9e15443188a7286e347dc1bd87f5018a09dc10782cb06820a9c8e98b7101562ee4102876d0e3e1ca43b58791006a153c2a68bdb06e22ca408a805500fe036c1f3842508e50dc61c98371039a2e445bc81a72401474e8e980bb23ce0982903c5150a2e0d82902c11500aa01f2901c2b9056e2dba900c54d028207aa8ffc3e708e544261a39108a3fb193c33051fba1de035a8fcc7650e960b828fbcba523ea05145f751f58a9a07ba043c54d098a12d40f681ef010e06ea8f9c4c3098a0c6a8f8c2270036161a112c225063547be124805f23db170c11347f586f61fd28f5c057043d47a6089810ca3cf153c02d8110a3cb044c07747f597de475c1488b5680130b9400487f4a3c70cc40f651e1866206f28efc54f0aa218f23c9c54f0aa218043c951dd8a9e154430085bb0c81476e0e1852d03a1476619991ab8cf646aa8ebc5170a2a0d923c9c5c30c811dce3c98772a3ab170c3fe4205806a08128e9c54f23a302ec0328110a39b47345eb51cf89ee1afa8e6cbe104722ea28e5c23b18c5472601b83c51d9e03628e3c02f1d2547162ff82931e053e3e2fc85c31f1d470e01a8e92a383101476c51bf80fe1eb4390517f807e04848bf51bd8bf2188a8ddc4e90a8619d47c151b98812168c02283d8a35713dc0b98f8d235612828dbc4d922dd46d626c855ca3670dec89e51b1894a12b42ac8f6d03b546be26f85d3222d46b66618de10512390a2f1c5e30d7946ae34981890d7a06ec8d4c0450b4610241eb51a78bfe16ac14b8626a34b0a5402480f4a31f174c430517589b637cc2ae4e27900e1fa26f9d1750fd1376e1f385e89baf004400f80ec98bb16a42d686f098af315c11d822f18b937366eb8e4898af373462b4dd79bd20a146664d65989a35941168d5299af335c6ee8cc1050a38aa66bccbf04fe09e465b4cbfa31e37d265ecca9050a3562658ccbf19ae32f413e8cb099af0a0c6eb4cbf99ae37cc13d8e26996b32d413f82851bb532d665f82791969468e1c982cf03c20e3a8d0c22f040d45a68b486f2a33f003c00e8176a33b003400b8176a33702e408351998042004c07a5197842a19fc17e48b1919a174c45851958b56086a8c9c34105960ec28c8c7370fdd463e66c827b1c5546360f290669baf0a246eb518b9d2a43428c4cdc7050635ea832c08b004d373611a8dcc83af136c2ea90650ab1073e0e784ff03ad461e26d8558a30b114427d8558a307055c79251818a5215628bfc0b101dd45f602684a2a2f715e42bf863aa2f315b431d5177827633328bac8070c8d45ce1b781d4a2e3072c13a516f8a5615628b6c20106b906662718198a2d73a8c37a51698a1e14441b14f2589ce3c928b3c5750bd14596058810a882f10bc21984170ad20f1a7a6c6d31e99458e3c9876ea2c312ec2648410a2bf05f43a350938a4e424a8aed1350789456e2a286210de9002e065800aa2b3116c23b5157882a1142857c0fb0235422e20a908b215d265e26a84df132d45563188afea2a7174c6e15151838641ba8a7c7dd0d55452e2be8626a26f04442348106a1df1da439350b18c221b9a847d08f2162385c1428cbaa16309e413d8cc2a11f3784656827f1ba5412e13c827d1c85410e7238ccb04fe3872053c17d014e41ba81cc40b07fa133280bc5bf0b7a))) (q (q (ReplayFast.packedGroup 6 0x2b2c2e98415229d48c6392871ca45f1e641ce4f238ba6192a3e2c07701fa0f743e28f22a45b3b2408d522b8d361bea914c3bf0ca62e92913c69d04460c6a912c59f0bd10226197820f059a0222911c65b0dc948863cb85051055487e2e98648a43b04147f1514f8c8a42a440284ab229d46962b591a4a43715c42bc85e8a43315e41134b938af20eec2bf83bd1725402626a9008a42f02c4904521584a24632909c2930c51482602d8106927348349048938a42317546e1520f80ea3102881c051220548364908a6d241701dc62a52098bb201ec63a520398ba0f4a900c5a716c147e620785eea3ef089475151f5841e0c128f9c0b1020d47c634e86971d45479e2b985810c4d478e2728f07213e2cca8f0c22700d20c628eec405106e0f5a8a5c60f01a633222b7c56f22950226044822104c117960fe8201054d10ce13485e51d5110b621684fb08653aa613482610b823aa2860c38d2182158a8e9d1d30b52149436b8622a11b100c84651d789aa3fa28e9c5a90bfa188a8e6c6291b8d472e01e859d078e1eac3b6820aa36717fc31151a58aea188a8d0c6dd1d0912ee25c84bb0631442625d84b906362e2c884408f87c2023c208519580b602728c9c56d0afa1a128c6c5af05362c728abc29d0c5144fe148913aa23344fc88c5147854218a225ac4b50a4944fe2b7857d0c4544f632987fea27702d4078512784de0d8a88cc5a70d090f961f2845ca22b1b1c37a4c158bb214bc1e08c14a21308840135107871a1bfa87dc38d0765432687d8410a18312e486d4eb787823ada85bc45d07be11ea84ec6110dc54256196838b07620c5489f82faa11707f417d4c1780de055c60b479b900e1e6a822c6311fc61c5c32350378c623f8c38b90a49fc718c48ab4fdda0160e6a7ebc00d001e041a7e7c0fb07123f740ef4fb5a1ae113a78dc6e709fb13f488c4e478c161b8a355c4e3064a1aaa71fcde52096386a701c3bb0902133269fc60f0c8d332e07180e7004d305626a8c1498af3c642cf86049843332c2448c8a82ab06140aa44cb8972132a5d5c18700d92e2e0ff831a9127062444981bc90cf38fc72384891a7d1c4e04b8bab171511f623e852f0e2502164338869004d020e8ab87170c910006041800101091a9e0c491e0894f1a9c25386ac982f174c3e74c15a13a1ab2606c189221130162978f3c97fb07fc8f84bf98a6e3f8a5fbc4e32089136626c90c097e7138c89d47cf89a61f3a3a2c4d30e892fc61c48f4096c317fc5b045138286144a5f4c38123252f9611c91ca97c316448d04bdb872246ca5ebc4d1216d2f3e1c8913c979b14b488a4bcb870622ea24cc5ad09312f262dd8f18978f02d48d2499789c6265a104c32d228d07d60fa82088fe700dc3f94b3389ca2cca5e2c4f123190f3627383cc97871b341be8fc8977f14e47e74bbb8ec207725a7c5570fd2201c3254215842a084c5a74bb58d363f5a5d8c18901361f825d6c077023922ee33b86f0912712e418d48919122224c30788ba975715e42b885ea975302542f648918c1618344484ba589ca14ec7c14b9d87722e5e2759126972718e422e4b9184a2086a5c6c5230de92e2e1dc83bb09ea10425c3c20319620a1c65a435986b214925c1c6cd0de92de62a8848107762dc634d903696df315c6338de3045a380a5b5c25320752da61298b2096cf13dc24083bb16cb1a4c81b4b618526189a5afc67709ee0d2c4474b5d913e0f044514b5b917a22d41e088ca83330c940cc4b4f862a08841118ef71d7e0d825a5c37b168f083c17e4b43a0421ec63d8864a967f0f7429b84e10782057424687450f9a1f0c84547d58a621f542474b338a761272598c0cf01a228a224cc49907b1205e2ef91068dd3135c40b46cf89de1a3c36746e38dc613f43744b2f89e23cea595c4db21292ca62ad8f6d03b90f6e02585a907b51dbe2bf82748a2f2fbc004d1d7240e15345d283a70012478c8f94009974a0e9c004876f150e0804768808705fa47d409c85170bfe09d401082d50b4e088c2c3866f0c49145e28b8b47167e0a1c5a74aad816a2ab2592c04923292c8e2b6821a9643169458ec049043504ce09981ee963704b408647ed8c9e0b923c9c03506e11e4600a82748edf2fbc5d28393028a47d238ac5a504b21936021821a8a2f145c14482851809184e38f876c8c0b15d4313451797560a2c5d8451384be0b72262c03501560dc68fd820c8293193c0a582e480130dec0044087860e481a004c00917fa144c8eb84c50986002418d8793040209c41b8822902920864147829717d22f9428b822723e22dc417c80871721145e2e0864317c105265dc84c5098600248eb831b040209c41378371045209dc1018239046e2e2c17d82fd05260a440a48b2316622cac58d85c10b42165c01a91f1041a19348fc414980be010411385790b82009c60a8b4b17e205242cb803505be0bc678d820c8013144c5f7854f0aa218f4611800906e208a416d8c0d05862c82004c27723ae0c1c147829305222f145dc8c210fda2fcc5ab81f70b7200d42f9859705e2083461387650ede193c3a580088a27153c2a885130a2e2fbc1d68fb48a2f144c5f7854f059e0e8c1d6810d16b60b0c5cb451397de2cbc0ff8b290f220dc4114854f0a2e144c2a882cf0c7a184c38a8b1d17f22ed410b829b0c0a030c60b823d1666) (ReplayFast.packedGroup 6 0x136c18f916f0fce3e6c0be819b03861f8c76381d900aa3e9c1c3881d02b6056427383e70226059426d916f0fce1f743f2874f0a560c7c6c982df0f0a1c7c03f80390ca60bbc253823b1ab100e60ab8f8b241a3fac65480d5007115560ea836f150d13660b28654882f0c7c2958165082e226444d84d902fa15543a3832f14c913664c584d9131d226e4c4915f157522664f089e509b2277a370cff7132919567fb89ec882f121c18f8417065e17322e7c2cd150d173634f85ef22a5105e29581650d3e277c4c48ab7113622640be881d1f56056c30587e51b8e1eec7ac8629234a0dec9128da91b8607342e685cf09fa105c32a86e0a41b03140ea836706de0c0c1ae8295150d475e33890ce89f3135427c51838cb614ba874c53521d143ce1cd905d03a93cd6017820a97c3194c5a541c9839205525ebcbe11dfe421a46ec4fb03a90fa60488171036905961f4832506460c7c46e816517ae070c7fb8a7f136624a42788ff107122bbc7a18c0d1622137c0ab894f0a6603ec5f881dd06d21d6c55a8eb521e62d2a5ebc9611e62285a1f4d18307d2070c46e816507123fdc4d984e3014e057487b8b10964714dc06a81d491bb059446e8ff7162d237e02480b5052a2c8c13a48dd89b605945eb83311e62367c1918a7f12522bbc7f88b111d3e1f9475a87e31d8e149c46e88df1b26285c0e1838903b607740c0818305be1e14080870f02c20f0c2464bd782ca0fa47fb867d13650fa60b28ff7142d0e6691681dc83f73cd41cc416582ca07ec1f48ff106622f5c5858d9f09aa196c1918a7b1426070c1b68f4702ae4414477894897af3cc40fd473f8f06052c39f416589b645bc3f7879f03f63fc419881891e62364c0b2836d145a055c2658319070e0e6a0b2c4db22de1f9475a852b031e05948eb8a0c82cb1e0c0a587850e2205940b1803b17ad460e1988d9e8cfb0e247d34659979e07041c4906e85e309746c641fb85e21a7c1f48ff71b2607ec32c84870cb6372c4b183251fa2367c0af8783065e0bac177874b0cfa36a46ac87651b860dac4cbc591041919667fb8963064a367c197865914191d0e0ab8eae8cb3138c50989cd0a5645bc2aa85d50fce27dc8c18eae83f7364c7fb836d1b520dec0fd89af130e196426d916f0c1a196c91c87e483f70db429c81c303f60c940be84e30e86056c0ac87830f0a0e7c3ca87970f321e74763874f1f363e040ec81d50336208402a80ab11aa1c3a32cc53906da26a44d7898709b645bc516860d0fca1fbc0ab8f590f3e3c94371839f13361a8c5a742f185e23fdc32c8dc70c16280a32ccff7234a1a7c4b183251b3e0cbc78c921113990bc61b689971b5100e617582e71b96364c6ac86590f0600e417849979fee0dec3148dc70c16183454e481b8f3e0e6a1f4c3e9248a206c9068487132e49dc501520d87d2206c0e1865b06da13c426a8f4702ae3d0e1988f4290370fa487b881b20d73cc4506502f868e367a40dd0f707d213c40e18f310d4e0cc40c481b902ae206c3a687511d8e1f7479f902f11de2512817cc0d012e29dc573832320d5265e79883e8927309bc1b2473f8e7e1e12483c2fb05b2083c16d48ef83860db45f843e9a4ea11ac1f4846f08c223bc1928d9f065e1a7c05285ef18aa483403a893891df23dc4d187c581fa043468046ad8c62498a1f4c8ef08d643dc4cb83e908de0c94235869b07221c0431784610f8a196c48385d3205e1ab2483c17d064a3f3c48047c593e2241c3e28a04a17b1674106481f865e2ed21f4c46f08d6265c34d839112ba255c47187010a62196c2e9862f0c06192440088051d8e1f0c3ee90bd0d4a0fa4257881f08c2256a477d25311dd49f6811839e91df11bc23088eea4f7033c0ea52798c5e492a477c36d03862fc493288eea4eb3fdc93a89a1064a05f487b8af3177e280a807c1c306da403a93acff721ee49d493bc69f24e6283293ac36d1b520dec84052738c16196c6e391191b9549c60328106a4df2ed40bc83890ec31d840ed526d898e1bea935c60b0a7203440ea8f1b8ea61d5c3df88351e3549961c48105177540863cb839a8e8741243a1881a9043136c8b7481b83860db493247af8cb614c41ee84df1036129c18f81b9037a055c03791d70f5e0fd240dc53109be206c4108eb50f66475c810815700de06da534c5d50ba629a2934c325014d499e27f8558a4cb14e40e95129a2521e52931c6490e2e114a930c3891fbd491629e8fd88f8b05f43e24825a03a2092869c4a921a53cd69228f3488af115c266525f87120e6a855c41507ba174c855525d8712077292dc5350dce140421552458f3212a4922525983862fc292bc1c324ab0e240ed525383860db4808c3252021438e06890e317f1075e19181d68a5f14bc1e085d30c0549466668c6d022a344a927c49f161544ee14a913aa49b083c17d524b8d3649261c88700a48f16a41e9460389be180a750c1891d41420e26f852f0782122c35183eca0ab172c32986a48fa70aa4153860720a9180e24587d31d6a1ecc40d90828847180c21152458fba434a921c8030c9510c69148430a483182c307892aa47f15ac31d4f0789ca3c1a91ec325247705f47e752399eb21b8a84ec36b213943ae3dd8f5921d548de19782fe9e7b14bc2e98f3d0e8a3ad4255881b1f7548d616c8e56a467034c672514f9576)) (q (ReplayFast.packedGroup 6 0x2b5c3a3815d08fa123a74cc37d208d27c674a80f488fb0c7c1be8653208d109e213847c8cab01f432a48939f16128c2738ed885e316a4774409984fa35c203ece9900fa02641f380390d3e174c1a3889280fb3a647aa8ff705e20c9403e836913e2261a03ecff705e20c947aa807d03863fa6932846913450bc67aa81c30132137c1c485d30eb101f67fb8f551d32026408985d305e20c941c489af0ba6370c0e1822909be14b43fd87e30fce46c476387dd0f42076c1f683f5095e060c01886a500fa166438e8767041635641298d8c85e3370c1788d9e903f05e440f4f558d3e02641f385d300723a647f48ff5063e224e6e1921b0d9a02541be8f550496224a7face99205e3fa224cc04f09313fa67f48ff5064a258a7facfe912c63a6401c809907120df42e9839d0f321f7475784a702ae194c91b4fe99d3200e46c682cd1fc30df4380c69b0e013f36408839a9eab07241a383e9012a303488481cb06ca02ec05a81469d33026460bc3e70b992f3e24e909f1f152b3e7fb89cc8f3b447c3ce4abd9d8e4952536d0cf1d4e1bda2b2cc551ab208b46b441c982da072204cc565206a02622b2c0990aca02547fb83311b3e0c8c53645658132063c0898331036a31546cf8d930646000438d871d0e961d9c17082df0aca193c002820b1b960be46ac4abb8f3a13fc88f49f3871236c24aece270c91026604c847112ba3fdc4cd495d80720c94271809908e23fdc1c489f70386029c0ab815d15ce20763408f068cdb3cec25c8fcc829b194c7834099813205341e1cff7135d053604c832502fa3fdc1c4814d1fbd053e3368650829b070c5094099903a0f0c01c811312ba1f8c3f78ec70f3e3fdc1c486590646364c4bb809918aa000438d874b05be053c0a681da92bb136c3fd8e9f0ab2257429486811f1225624ccc5d50c9120761e1832509b600e47fb881d13321fbc3cf865893331fec74f8a0c903b05f434084471f12055c824881d1f36280c3f38e9892eb3174774495786d20e7a44cc6811ffd0f0e1e18999064a05f44f981c324c10f0e4ba83c312ae1fec3f7879f071219641cd889906d225ec4f8c2cd1b1919661c4839c878700e40be832506fa0f0c74f87470fc63b1c32c89f6878700e4192867d06fa27c44fb86810a8643741e186210c2a2f3c1c8917106b90f0e2a1868113de3a643f38f9b2092055c2518ed90785264e7fb89f693230da4591497589b6138c4cc489986460c944ba47b382fa495a1e1c37d060505665e1803982b205945678ad50072264c1e1846f09e22b1c81a8abd0d4e305c7a143c3807205940ac899303122b3c56a84d515b2149c74f87e51d6a0cc47ea8abd0b9a174c6cf8dc304524414606832902ae12e43c4848f091a3d543b3865d0786082c6ac47af8f661fa237ec50f0df9056e31e8dc882b3056c0ac846f02ca2aec0ad81590f5e135429881651d3e1f9475a8fe902ae4414236889882b3056c2378165007225540e187af09aa196c298815b132245bc3f2874f1d6a3d640ac8fe9195207346d486e306f6183454347af82ca1ebc7f88eb19fee2b5a3d7c15b007205944c7846f007205943d7898909be056c2a0899112aa14ac0e1916f0fc61f943f387e90f861d3c3d0880702b2174c231898d0a930f741f683bf0a911ebe236815b807205940ad8eb11fc2262c5618471156e174c0c484f108d21ebc5604fe19fea460c7f08eb102ca3cc456b4ff582b63f840b28f311fcf11c455f43ef87ba0fba7f0c16500721b82758d0f702b7056c0b2803913222aee7988ada82b72b3c01c81651d62056c7988ac882b700e45678eb102ca40d426d852b1fee056c32d8eb7157d056e0ad8aba9d631a7c0b2898b24e6263a567c039159d2efe2d485a71f052b3e0b28ff10dc1298e1ee84fd820a1ab201cc16509fa00e456c846f14c52996023817694c7059427e803915b22b1c4f581c302fa11a4567921d020a226e3e5876303b113f644d846f1fea070c44d817d02ca13f47f08bbf1d62422432d8fe706de0c9c062806f0f9a2a1c76381d901f2051c166847114c614bc53044fd9fea059434f90ab063e0c9c8268ac314ca182c27e8a87169644646e350ab913605948268ac30c1611c456184e308d22b2c318914e89fb070c27e504da1ee226a380c391179e41343804ff5913611bc0b2889b08e211a44f0860b13be42ac4f14feb8c1a369244dc03902ca226a27ec36f09b3035430884d91646438427e44d98a72136244dcff715b513661b786111646105e7fa86e6807300e40b284168073059426c81c30a5a3eac3f2874f1f4e0e1c7fb8039063e0c9c5338d8d059a2a1c1b781d30326315412483148073059401c8d9f08da0cbc44ccff70b9a2afa2aacff714cd056606280e90aa900e60c7803902ca056220bcff715bd00e626c81c309b645bc3f18ec702fa076407c87e50e9e00e40b284171b3e3fdc1938a67013231540c98bcd23b60dbc0628a87059a051a20bc4d91f4e00e40b2841682b7182c0ad91a51b8d105e7fb8387157e0c542e6822302b71a7c30585d31b8e48946e14039882e0c7c26d81650d3e136401c86e122de1f8c0e1852b0a9605f43a38ac31746182c6e386292232119c1bd8dcb159636a436d91128073136c8b787e30f86105c0b280391316119c90e898c8073136420b8165007205667fb8ac88073) (ReplayFast.packedGroup 6 0x4aa615a8e0ea54f18c416452a587160c541ae82fd1da20eba7c9c37d1f254a8e12f81b48d5b03fc35652a1992a0454620529f9d9e037a94ec3eb23912dc62a88b7086e30a242cb83709e830a0c6e94f358b363cd232ac1c31e81045e0688ffd022e055c32a529b89e2078c60643fb8b7a405c1fd83d909d217ba787c5ed0bd61a4c787504b9bc2412c70b52999cce37d41158e0e9d2b03cc2a28e94a343468474452979cf61a8c73a5127804e3bdc89352958a8a188486e51118b0e17ac75f898f8cd644423c3c32b0f0e1fb21e3c02d0b1a0fac24483c7131e176a0d9c1b3034a133277fc02f23d63bfc7494fff8b2e0a248e14f5f8a720dbc7ff434f8d260e2c1a78f5ea52707ac1d9529184961fd2947c36f16451e763ce839aa51b0e24945c1c306da1d824a2cff712894a2620d85869eb71a4c7ad528780d6089a569c64b15a6202a35dc6f30d721aec2de86caa50b39dc6fa827d1c552f3e366837f0de920de41b8bcea3c714ec41b91e2a50719e42cf86b88fb70edc3ed48138b32204a940c40307a549fe13b86269027122475e88130ccd49de81c85eea4eb04f407952738bea09b2933cc890cca325a14fc29f05b932d600a800f014132c600a800f013932ae6588cb505160a0465552638296059a92bc6b5081617ba309c0310c2601fa92ac591041546c66d48db10742363288ec1e31fb13f2e2708fca9f6b07947ec44fd8f863b1c0e184fc8df304141c481dd23623ed20dcc1b9223a06d2332c14b0912193c0b386f90cc92e8e0b38ba30791058e0a581629e3331cc1f58e6e883f107c22e4a23a34a3c6250dca230c16286a309c61303e9476e29691db0e9e1f942ad525389b642d2594c1c316513cde8c8811a85cb1dc43a591eb0ace0b92352c4db0ba6155c79b86a4a41b0154015811500fd46b612d81af01393ea68d6920c87eb12a47d4419189c212b40c883f4a01b13ac806438f83ca0e3a139c38b24720d7418a82fb05fa088c11090050d0619c41398586a4730e2c10a52379e6207a20a6c157029948b627b86baa42300cc0e680d6a35b48446648285235948461438289198548366f28cad051646b28facd571a5612246a841598f863b1c0ac5051882a03fc2288ea5a0a23a92367c3910d9d43861c9803891371d143f190e11135478607e81c303b21d7c3998ea4a30b00ac2c5842922e30fac1e251618bfe3c0a053c15d014d3e167c282fea2bf06f41d7805f0492089a8a7c52d0ab144ee0ab8193218944860798fc2a23f0c542bb869723c10d7e0ae835ea22f0624349833f1715444e0ef81dd0952499a3a2c7c31d8e1d1203ec75f00fa1f1c25284529137156c2ae84fb11354426295855a980b134c602421583fa0852882c4df222d31ae36e8c6aa203179c2084eb3896e3aca87fc5c31e3d43f605d9270913712a444d50e189fe156a44dc0fd11361142855c38901f60b2284fc24b05b542260ab9092a0df055c3ff4b4f8bae2d3a826c81704d13e767ce8196a0930ef41dc844aa08f0dac1cd5035934e3cbc4d2502fa202113a1f2c41907c93ffe30686e69ff713a47c64ff5809244ea7f3c4f522c206ea7e9c38920313efe54e820f14e13ee60be92609f670c943a14f9f94da19bc2c3867f14d93e4613f8e1e9f0b3efc17d4f3b8ba61912756c6210ded305e75686e697471cf43d44ad39f021572561c54f1ff52ae63e18ec70a0a140487f4ab780ee3e7a3a1c4db0ba615743f387431f09263e3d287f68e8b03f43a2478980ee3eca3b1c0fb0c621d1687e84ad08a51bee07d8bac8dc3196c352465580de3a82163c1dd058e1df43af45498b0e3afc7dc44fd882a056607e90fe80fb1d7c76387c70fc6461201cc47d0072025460b86e080730564237807d0072118c56686e107ba174c27e40398caa11f419881b502ae00e40ac849f0dc2137c2a2807d0a5a0dcc2ac80c50fc61f943f387e90f861d3c75a87a1100e2f341b384630a923e4424745cd8ba62d3a2a4c4df0a8a2b2c2e9854886e714b489091da86533f4c247415988fa01f401c832902b22b145978ac882b317340ac847d00fa00e41b984f1165e30342348ad714ce2b447a185d907ba055c3a245cd88fa01f401c8373165e3f9a258c3e309990fa680b85ea86e71b8403e8329158a11f401c849f15a60f041f38c17068e0fa41ea8dba86531b8423e8329012a305a194c4b100fa2b2437084df07ce11f401c849f00fa14a42ac87e50e9e1bec2e68229068e44146cf8157179a476c06a847d031e01f401c86d906520dcc3c446fb8df60cc40da46fb82ae278485689e48dc311f481a84b100fa2afa0c2c18502da06da258cf3108fb01f437084b108de11f2336c15d091d12c603e80391fea12c44c589950a7e11c44c485d30d8e3cec87b84b9131e11a437d852f131a18bc329841507ba1bbc30390a889633fd432a807d09622b2403e86551fea11c4258866d157e2b5c59f846915a119b67fa84e5007214fc2388681174a43742d48f008963138c0be803908e2070c03e854b0d8e3cec33690f7174612e41c384690df641bc317875b0eba1d7c3b18eb51f361f1c55c8ab715862b04299815d1f8e0f74258848e9573138c55c910d159605746024ab9a43a2ae27fac07d08fa1b827aac38523e911f603e8ff702b22b6c271817d0caa01f401c852d1f563e9c3f283871d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x352413b80430c0e0d1412885af0b6235e46b989ff0cc6324c179871093ff04d44ff4ab784b60b4a538c01501d927fe65a80ec93f710941e249a584963eda4cfc42501e526760588f1491e709f46bd48ed9a9a09f46b748dd8ee247aa3f9c7ad0e420202331cae31936324c1408ca289f335246aa82811a9d06d62448db4813306d41438098836b35dc13c8da482d30a7c0da8d8d04ee13e457186630e2a09441a282f51d9a0bcc173858902d20a0c6bc8d730e2334b46b6848905c61fca0b4cdb51b8a34dc6c88af7006e05a2331cc4f050630fa27cc1b51b1a09dc2d5834518a905a6244864f02960b8c33183c9102a03543888168868b010c5c841b5836a0a7e6bd827b1ab106d66c6827713fe440c479869f068a09fc14f8ae31b4216ac0da804d05f2086c6d38229047e094c2cc8d63134a3baa0dac9ff22060d1413f829f1b4201bc6988d9d05de366c0da88ec853f0d1447989ff1b1a09dc17984f905ce0bd435c8253053e0e0c31444f985ea0a0c69b91031b6a29c46e24345868a0bcc27c8d6f068a27fc8818d7300de34b40da819305ea26746bc44f9868a363413b824f07520b4a1a2c9ff220635cc4798d71133e35e42cc84f905da0d146968d6d039a122446e836b13c913e64ff91031ae6267c6bc859915c616ac479869f1b1a09dc27c804d043608a411f82531ab635d44d2c5b707d649a227ccd9b1ae201bc69681b509f1267e6b8806f13f523ce4ff806f1b1a09dc8c488f3134a35c44cf8d7913f70be41778d2d036a366c27cc1cd032613e24cfc8f304ee36344ff9189134a35c48818d73133e35bc1768d2d039a12247e589fa933f09dc6c6918911e6267c6ba86a3121526968818d73133e35d403782f305ce0bd469681b51ade35e424481930d462692479c2771b1a46244cf89ff220601bc13f8ab71f7e36846dc8db305e60b9c69981b51b2e064c35188f29f7f09fc13b8d8d2312267c2d589ff211201347df82f30436369c6d18229047e16641f58d630b6e49a68f587738ee6176a844cd9d1a71267e1298c5691e7267c06988f29b3b09fc0378a711b4e0b9c0da8d9d11db064c471c8ed01a6035447148ed91da033c4ac499d89122514069899c9f97034c4a249ff93fe2ade17a8d7b04fe36a24ffcd8d04ee2adc7e58ae32112242e48580cf01a627fa844c4e921121284766805121be45f612786b8a11316ac026821b05da094c35c4fcb84ee3f2c2a1900f85e6224a7e5c62923113efe13b804d05e62b8c2d5821b05da094c6cd8eeb0d4635e413f8da69dd735d413f8da29b3735bc13f8d94956f363413b8ab723112bde6e28d9b1b792b8e5718d7704fe3692571c28b050635c255bcab7049e094c6e58dc30d46367a55bc5ab043645f42a18628921724f406a890a94e312244a280cf01a627ea516c27701e525fe1f3809e8e5f09dc39780f319292376244803b0296193c775472f9b0e0a0c6b544f991c6034c4ac4447842a280a0acc72d0e5e05643a788dc842b111c4d08a47038613e457e88bd15c62bcc26a897f15ee1fec3f187e71d8e1f740c48331156e28b40ab837d1e7e0bec17f86530d520c8c5388215070e4ada55bc4471342291c5718af312fe2bdc3fd83310fde1e7c26a836706d22a741c4901914e23efc5a582fb0ca642224bfca4715c62bcc29984d5088e26840e18393103a24fc7e5831f064629c455b836706d22a747df8b4b05f6194c0ab897f22553f2e1c98a47088e268440e893f03863cce8958f330cb12ade2238ab713412b8e22389a109f2127c57e4ab78726291c40e9259127d20760f18038888f291c0e184e31cbe111c5718a4702fa138c192818f09f22bf41c9881d15ee07b455b8039127d111e27c8afd1f96055c0ae84469f97138c52381c31cbf0e24934481d82ba20721fac3f51f9513e627c8a028e7f05747e844f98db21cfc72f84f91341397e36c900f148d13e6523836d09f2070c72f52b5838644aa55ec1c306da4ad2223c44715e51cfe0b28a4689f313e439f8af689f31b6480781c306da14e455e92d515ee1fec51687e30fca1f9c763874f0fba075401984f8a5ab1b6480789a103860db472f8164a5a705cc7834abda01e268457e836d0386059455e8e5f83c62fc449f4abd864629c418f84af15fa0db480789a1031214e40b2839315ee07bc516809502ae3aec3f08ae315e6196c352473f83861fec55e87e289f326840c483311e7e397c27c873ea01f2bf40be8325201e280a40ecaf302ae207289ad13503e94b46032810aa2fb01448be52cf81a6184421652cd8efe1f2a965cbd90dba2faa964c6c9219d42c629c836f216112360ae848c88fb07b423e50db8d1e436a834c1e7080d20d60f390f68eaf41a437344318ea61d5c3df88350dce1b8c2808430911f0d14447466d8a6619b2869c32521a60662850c7d10a0a4282811d02303294b1e1b6839ea58b19ec7fd50c5802a03ba0e8c53302ba07420c8d0c502ae06540cb86a303214b0e2a18524a58313dc1a581ba979f15143108bcea57f02440dd52bd8cf6403295dc5a1202e17b279bcf370ab54ae68958ec9215d45ce0679172a56f070c95ac52d1f9944ae1c4912aa56701dc08f52b18a56407c74b522f9f3648ba957c5a507d11bf634786fd080d45c60ff83149d4b163c8b8444f882a3a9422752ad8b3e188a955ce791c56) (ReplayFast.packedGroup 6 0x2dac17e43a18d923bd42b7439980623a921afc0d107310b9e0ec87e305cb12a42ac40a78386135c05342e3a2520e5a169c53306bd00a637a82eb0ddd00164798d59005236ec17282d3000a363413b85b11d9a08a417a82f305060d1412982e3185232646508ca71912325c35181930f0d0b8e09e82e285a700a4002828111e6181c13b82d309f236846c0824f1d990b8e21f80f2805323cc172802905a70b9c6ac402991e600a46ac40f18566351a023c1f9015e01543824029808e00a417280f105e60bd46e08d99006234d40c98d8f0912165416940f1808e00c41728595000a0a0c17982e3193232240c982f5194e325c2449267029603c2171c27705e600c42ca8b2105ea094c6bf8d2f1b1635f40c9848905a7052c33280f18c222e8a023c02905ca00141418277102a011c6208c2916d23132023c2770e2a361465082f5026a37041798d3505a6363a014c2e5000a0a0c479827700520f9c1f5804701e20b9c6a58c8f18760ea409e8ab6808f0bcc6a58c8f187604f402380ed223632d467682b30fd903c601483eb07ce001414188f301e234ac61a8c891a5e09440218135014a0284265805f030e0c6a078c8f301e235620dcc4cb239d03c601483eb07ce0b94002828304ee0bd40788d8b18a606e465340f180520fac1f38005050609dc0788c451afe32640dcc251008627fa078c489007600a41f583e70b2a001414180f1037230a464b825102860b8c05283c9031e184493341b98d461224024813d05a6310c12880a1014a06e402f81871ede13ac2c98d5e85a7122401d859504ee0b8c4cf83c881e3122401d802907d6165400282830c0e32546208d7d026e0b8c3978425079100a617288f30052352c17a82f305ce362c69783a11afd00a601482e5000a0a0c13b80f1027a0dd416943a18d46198a078c0f1193a0e8416a40f185620ae415b8c91194a475463e402d826a03ca014c005050623cc13b802d005200c407887ed078e323c61d813522360acc67643c781e21fb4141825105661dca078c2831a96310412187df05663572016c2e511e603c42b385b7005a352c6ae824104860bd46bf83c7188100b607885b70ace0b9447987ed0e0e093c11f8d6105ea00b46b3470791e6001414182e501e21c1c2db87ed00aa159c114859504ee323c6a3824711da1c4457b83c48e231eb43908081032634ac17b802d1aad1c1e3838d590b6e09dc11f8c910e2233ba383c5b70ace352c3ef8d5d0ee6090417a8d7f078f00b46c540f184520b94002828311e61fe438380f11a961f7c6ae877304820bd46bf8d8b0d460f1c1798d2e81e31fe4383822905ca1654002828304ee205411f880f192233bc2ed80490162048c3fb80f10f4a27ea40ac8f31ab11fe611482e50b2a001414188f304ee0acc40a87f70ff21e9438f83c5084a36343f6805500fe044c535823f01e6323a535c0f31921205611485950bb620546a58d5d04820bd46bf86a31b1520566ac880f849e08fc6b086a305ea359a3f6c7ed187a08fc61d47ed849209446a347df84ee352c64a8cf300862b8a383c229000a0a0c47982b30e0e1dcc6c682511ab11dce13b8c3b188230a4617871180922672383c60f1d4a23743d142e585ca0012331c03b0c1a204a2c9c23314e90b961408da8805b1a8c2ca8031005a183c1e2402d8f521c1c3068660800b23cc30382771a920b941f3802d1ae600146b787110cc635ac1278a6b05da34b2002c02d1ae6165417283e711e635242c9860711e6352417283e7005a35cc2ca87730fbe35e413b86631ae22c8436e8d750d4635b43278661101e20543a587ab17220f1400287ec9723181c13b86631ad62bde212927494d700ec5c847df84ee16bc2c9821b0092198a3b9c02d1ae60b941f388f31a9208a46b58251047e30fc6ad803100ae35344798d490e2235c46b582531aea08fc6ad85b7005a35cc1288c3f04521f7c6bc4711805a35cc2ca82e507ce23cc2c98d488ccf00ec75e459395ee0bcc01d8d2c805b23cc6a482770b6200b461f83451ad500b63338d6f11e6352413b8ecd04520b941f385931af20be46968d6d005a064c0a58d6b047e356c02b8d368ccf23cc6a482771d9a093c6b5459391e6352413b8ecd0b26356c11f8d6a8b27015c2c988f31a9209dc766822905ca0f9c6b582531aea1a8c2db8773210d0b964798d490e2230fc6b58a6b0452094c11f824f1aea356c6b7858b0b6e34cc6b985b100a20f6424382e51af21a8c6bb82f31ae21b7433391eb0ee2203a6bbc2e51af21a8c69681931ada1e1e0a5878685cb01442d883d9090e12646968d6d005a064c0a5926305ca1ce2699cd6b11e6352453582531aea08fc6ad85b70e2230fc02b858b049e35bc114803107d634cc6b887df1af2353617c8d2d1ada064c0a58d3781020b9438d47df87d6162c35186dd0bb61fdc3ef91fd1ad934ce61f83eb00622bde17982f51a5a35e457b8ebc94d723cc6a4860704ee3b346b98a6b1aea1694590821b0cc6324c02682f5085234b46bc8af70f0129ae3888c3f11e6352413b8ecd1ae6181c1f58d3305f235e417982ed1ae235bc36e823d0de229aa699c711187e23cc6a482771d9a35cc1f580311ad6181c6968b910cc6324c8c28af785ea2bdc6bc4b919d9a35cc2ca918d1af23af457bc2e31ad91c463888d6a95c7048488d471191e6)) (q (ReplayFast.packedGroup 6 0x13cc20846418c820b9a46cc189067e13dc7b588c3828206ea320cff711862d9c2bc857f0c8222fc3188c22918722fc2a98ff7144e210445c855b0fc63b1c42748b99fee21da427c8b310a921067fb88848e8f06247ad44738fca1d3c2394713877220b2239c747072a2e1a173c87d0e26213c23982e7117e21bc23788cd0a5a22cc76387e31d2d1c4e79888da88e7210423988cd05ce078c45f88c30afe00842bc801b02221be631d8ab488e721bc43e81c3117e0b9c45c884110fa14a42a984150df222a40f0871308e5230e082887c9083213c45f82e7108223344378fab0fc63b1c43e88b382fa070c4ec484190de213c45c88411152079c23888b3167e43dc4614841909e22e41dc857f0ae211c44598b3f11862a845998ba511b2188c17b836d20e90b9e45f884110de0b9c45c844f10f90b9e5d688bf05ce2e8c420884f0026008400d846b1166027c03b887d02122e325d6cbad05ce07a25d6c8bf10822e8c5d682e7109e21bc43e817d038607643af87c723c2236c45c846b220e22cc317909a975b03f443e4ba390fa2104173884f119a22fc07e817d10de2e460e190b31f550b9e45f8b9110fa2334420886f05ce18bc92588da85cf14b40e180fd00fa1d141734b9191b613c45bc4b8d81fa30ba5c3c52d20252dc62e988b496d704146934b31865a0ec257bc4e715c7150c1dc9090956f232c32d88e0956b18c467f471389ea3034389421591ae11ac10a4aa187721a045d24a9b99fa03f44244a939526419a54cc54117392a5624083bb09d62dc2549c4b922f63dda547cb3305f22e92372c6e51eb241c2546c077151a13cc44e4a8d87720eec037807722022272545c4d11d6d2a261dc815702ba26144654a75970e32aa513ca2710da14e429988c0944f14ac5134a6b8462381a383c0fd0e0d28c643b88cb167e22d2514c0771865289e296852713f528665188dc293ff0ee446591bb11c123061dc88cf237623024fdc3b900260094010801b010a46ec43849db86420e7a4e9c3b913a513e634984f893a719ec5d249cf89d21a4c701499f83da05924c2c4e9143122fe7fb88be92fb14ec5ce47df89d61f7a27cc54d09de380a04cc09909f1254e1ba89530716481c5b3495386ea254c009897b804a05dc84a4953877213a433d87d71f05145628d8515099924ae2888b8c924b18c45684923849a06f2332c17d0cc923ce09d80f291db0a3c1a246e19dd63282269c4d30ba61b8235bc2ef0d6d1ee60b98fee891f2a0481d4335a45e066a000c7c51fee000208bc325014d00064ee8335000223b4446929b125a13c429f8a33093e2aa429984d5150e223419d8189112a225c0e180fb22562fc43ad875f06ce1d3c75a8733022e1b3410a87b9039a123c329922714d90cd60008a8711da261c1928335125a48ec519433591da000454389dd08e22a4419a846f04290cd632a8469154504660e18fb8800327745e289870232079c234800121ee11bc5518aa9167e2a7208ccbc5130e2774476892d1466070c0be80fb03b21d6c3ae875f0e9e3e6c3998bf714be0cd447980f3153a03447fe8cd303260462479c46b175a2a42476cff720522aca447c66f259120561e08e4e901f07a47a447f98d9a0d923fbc63d1cb51fb634b83188fbf05cc25047c59fee2ad23dcc1c325711e1e18a83190d3a457a38bc3750e011bf607d90b48cab0f74318921f0e2e3dca2c9c1c3080f034495c40298cf63c1a000c029080e11ac0008bc50c521fe4235847101e62f143fb8fc5145211943e286290b262a4a000c40708e200a42789067080e11ac07980290caa063c51490f7195218a46e384291b76440c20184051ab2370c62a823b0b22470c3b6871f0002034430589da8cab2a1c235878713a22a745978a9b06da059454c86fd08e20e1c32a89248f0f11ac54f853f0c521e1c23887ec8f0f2a7c29f846b08ca18a43c389d30b27164c5504787889e18a483f89da889f03f48f084ad089d1dce3dc842e880f1e1c3b98407151a00a43ef881d144d1f7e5448815139d1e1e9228028880f3d2454784070a7a1e1a014c7df00521bbe16c8d8c8053203c014846f151100a64078029151e182c21291cc8053203c4e7880f12f61f7c5438f49151a0c9429f8425102a11a4545863115221b1c6cf8dc90dde00a240ac425124603cc40a480f89da203c833846b12fa18a44c2860b08e2254c4be80f31f8623a2407c80f153d205606882d91929203e3ef853f101e20542358a9b08e203cc7e2892a902b2a1c407846b0a7e18a429d836d08e2371c6d4860b152a057439f8d391532363417482f71e0a0b7239fc3250e7d203e235853f0c521fe64ed907f13a11f7e3b987df08d62744276906713b611ac84047df88d61f7c4be847101e63f1447445938c16164a3efc4ed20ce11ac40787df0ff1203e27690670ff211ac08980f302fa203c27690f71952034454e8a950a0e194c32d888f1531203e276906708d62a6c3fc846523c22a823fcc46b08e21fde31489250fdb49046e347df822603cc5988ca88f4b0cb41ba92a48f0f18a483f8a888ee71f5c8608a908e5f13847d740a78712029a388c53d1f691c1e0688c7c8ddf17e491f90f88d93194c283466589c201dc8764663864a029a2c9c11322410d7e0e180fb06bd159e0e186e88997070c5e68f2b03b50f1e34984cc8753) (ReplayFast.packedGroup 6 0x303e5be8c1d0912303a6a6c47f08063b5a69bc201090612042ff85ab0b0d209e26088269a6b0dec5434d338e4e265e3b489969a57090c7a8419f8a3a067a093c127232933fe23f84bd0966104421f910299df0f9c0524ceb8b76120c240859f228132d62fc863a9957013c0bb4c97807e04dc04e4c63849229ca621c47f090a01040d38176965b2dec0c98b2c987f2ddc0c98b26896b12cc25a4c33986630fc65d8281198530fe14582831c2d30ce6648e1b04fe390a611c21905f92fc65f88ac8963715ac2b6863888b3006c010810686a70ad470a40679636019c09683a703d207bc278846108ca0b6416d8c2308b20cec34b831318661b341a9820f04ca069c5b58f84986711641d38067025a07a458d81ef05b60c4c19d84bf05b2157c22a854f0a4a466c0458c3e88b30e9c09681e9163607bc16d84f108c211642a7818906761454266851d074e04b416d82d91fae0dec1b2820f238a44fc1d3812d05b20ab487e8c32987f083c1324c33874e04b416d82d900ce0ab45b8826498470d448724c2186da070c5dd4bf1888e2bea033c12d074e0b641bd8066817b18e478f8f0a80cf0e9c09682db04a6097412f82d9163607a40f784f100ce06ec26080632336041c05880bb017a0ab42cf8bf080cf0e9c09682db04a60b6458d8067016202ec05c80bd055a167c5f8819f8a360d92033c3a7025a07a40cf82db04ba3c240338827897e0c6a033c12d020e019c1d381e903de13c458d854f099a405c2af869305b23f5c2a7845508c211941ac80ef104d2fc60f784610a9e2f142878364978b14943668ee2975b16e477f435986b60d625d1cc2119892e4e22f8108902702c4092845b25a100ee01d881286e300d41b84851807a21425bcc02b240928c62688a3096e302ec904448d89ae12325b5c4e523c52da609f91ac951714a454543c98b3a0f225adc2971ddd2ca609092168cdb135c33646678b32199a0a7c6d5029d059636c8164964b2e4c0844ab788d2042254dc29b16d1108e1528b24818303042114a9388c20422219d04d086529b62a28f9e94531514536478989be1e22483c38b120d27fe8b88ee080170edc005432989aa0ca24cfc4d51e7925ee07f903691c303fc822414f8d2e053a465c37521290f2601e83c890631a442e091ce882f14dc41885030a02105c5fc48318a6e034421790e30f7e141441886e6918b070c8b948bf86d249ea45ec03f223522d636a90ce913700fc05a813701d921a62fa80ad0f461dd413648518b3a45740fa484f9b92371c3218dc2908344cc72e463f908218fc70088419082318c11a8e3a908308cc1188c66907f31bc1168dee8603084c18046378b2e471a2c1cd891b0e190c6c244f986d20e6a173c4291cdd042645f82e7108222e431b81090ff61f8c7638ff7115e070c10ac10524b904261738841042a22e431b81c30212160c27c88ab10a20c9441f80a7118920fe42884e307722ccc0ab8e5e89f320fc31b84f8907f0b9c10a8637021220fc7fb88e0907f0b9c42088b906da14e410a86370212160c0e183b916662e940ab865303a61d443ee8f9b21a63fdc42a4583933e229a084c1091e62235a084c8bf05ce210410a86370042006c40e8109103a160c79888488b0703f42c1869f0ae225f434284f116f22adc694470786860dd42bf8583004215e42b8838b062a1f5c5ce835d0d0a2ff437ccb4b04e919061ba89fe8c6f19042bf85790c6e210445f8021003604443188b6a889f0ee4329865b0fbe21a210ac7071fe60854227884105ce22fc01c86f9114e20f493c889a8df31c1c7f982151082113c173857f0072006c0108109117e15e441f80fd0df120fe42088bf107e2ca441d4707889e15fc2bc8637108222fc010801b022218c45144215889e213c10a8707178a22ba383c8af06fa004c550897a842b21dc42083930aa60b9c45f80130042006c01c8109116a11ac07788490e0e085245ac39300721a7c90d8b711535213e549844f9fee213c42088bf11ae21dc227884105ce1a7c45f83b90042006c90d88b50ba639fc45e8109109203f469048bd88de2a845ad444f88d611c445e844f1091213e4278ff7117e21044578b2910ed213e17388411196136c7f988bf10ee453c3f18ec7174607844274ba3919621047f98ba3117d046e067811a91973fcc1bc86cd1082235c29f8bc503ce21dc3798aa110aa2124329850711952e8e424863111352ca6296810507122ca2544c0ff1a3912767c182f9093928c60ae909291c322bc46588e110ee1cfc42a49ff865a3e12407c95d0ab119062bf85790c76441a173c2e717462212173c80f05ce13e67fb88ae85cf190417384f91e9e21dc36c8f49178a14fc7d889ff03ce21543298507109113e6173864109f20b9c7a7864110ee22fc00980250042006c51890691f6a0424424885513a603f4544817719d528c647083b90afe15c429d853d117a188c30591e11092079c2388b5b1b6928a60828cfe89f305e427c480f85ce19042a68b67072622fc2bf80210ae2006c5d18a310212212440780fd11c228a445e86230c163492514c84910aa004c00d846b116a027c5144a31946211bc45e4a3190aa11c44e98a3097470b9c2bf85790d1e18ec9244b8d83860772320c64111ae0e4432082e721b6235a59fc0051b0d2ad604b8eba93b30ec40a283b291b7))) (q (q (ReplayFast.packedGroup 6 0xcee50d811903c2070c19d894503de059453b8407018d29de584838924b20d7c1b48af3179e2a9219dc1c31d62031c29687fb0fc63b1c19d81891e620cc479f81d714ed0cee0e187fb0fca1d3c4c887e70fba1f8c26d833b012a3b1c0c48f311e7e2aa4166820f169641541344eb19e622c2a6b5cd6b153d10ce153827108652fa629c8eeb117d1146323880110061f0c7ac8ecb08a12f2e0f481648233286c7fb89a9161e0c9408c8a5095cf0dec9264a1b83c23ac2459d21d21ae22ca355c5d517ee12bc355471989c601dc8014383a016255a18ec7190f6d078677a8bcb15ce0c741c181e11fe629420f0caf306860de40c4838b1de2481c8158209062a078428e89450b8a03448ed8157037634ac17d438386ea0c741a18ae715e62f2c79b89450a8e1fbc39b80d107160d7418a83b10706232c9098ed105222fa40ab811f19ca32dc66991db046e286a79bc42f06393cae0f287d71fb13bbe6e382a119513b2631e8e8a9ce3061c0de438395e618a4079838319ca2fce30787c497972f2c778831c97972f2c18e81e516152f2e798831c8ee73e042a3431d863a2f2c5064699801a431227ec0d10a6e105427e8772863b0c7434c831713511a6634c8ae715e60c7418b8a51128a034407d8e71215d2f2e18b831c8d330c7434c81e708d218f48aa8dc88d330c740f3838d0da643047a691070a221a642348ec306ea0d8a1c1caf30c5203cc892431d9dea0c745e5838295ff42dc23b431d9d920e0c1c58ff306f20cb418e8e990ca60e2c290832d20020c541ae8fab0fce1f743f18ec709ba294457f8b0f02fa42d45f980f914ee11741118f1e9d933b241c1c3831ddd2bfe4598afe8a43147c290836087073fdc5888ae715e62ea47d587e51e2a0e2c1ba832d07620e0c1d94f159eb21d3c947850521613c2e22e8d038a1a147c3794ae795ce340c785853d21822942573cf0b1de2340c785853d218226a46818f0b08d614f4860846f08c22b9c4a2807707160dd41ae832d075e043418a8ed105f6467486680fb185d3c2e6818317141a340c18b81e7128a07944d48a510df611ac5734ef186ea3f92764cff31615340e21280c717533fdc5854a6d9c920e9c7364a298ba61ab61ee86ac9193136c76448c7867e3e8a3c3c0cf21e51e1604b8ba8818f28a4063906a8d2f041484c40c79e0a031c514869715e51c3e2d285af0d791a5e75886971e622af458846979d623cc45e7869706d22aa234bc1c30a5a0e247e643739b9a0cde5568de4841b117408440c795e628a406380cb9e622942063c34f066e0e2c8b881891e6208241ba81c9062a380c1ae83190f0e481c2e2869703c2251453686410e0e055c0b88b0f1192231c26d80fb06e6494c06580cf018e06040c18aa90e1e09bc138876d0f0a009c2c382df00ca162410c820d1a0529b64a2838b06ea0d74366902b1e162c9453682711de13c2e032919a9de314b455480fb019e3cda514cef11de9062e366854506fa0ccc33b90dd252a28a417e861b03153bd67fb8a0c9de33bbc77a8af31de23eac3f18ec70f663c12778cfab0fc63b1c26e8a3b02fa42d445980fb1de22b2a77aceef1f561f8c7638ef51e0b3fdc5284ef5a1720cb41c5837501f60ecc1d8814512890e0e8d181ea863b0e0c19686771e720c72778c46312892af61c48abc9ddf3fdc4d44eeb8a0a3d7a770c43f055d2f2e7f989a8863b0cb434990630cee2f2c35c83b1063a13cc94189a49d933da42ae4af39fee2bca37dc0fb0df639c676490b899ab39c466a8df1051632ca66ac28705123352738ccdf1bf20a147384ebd855e0a9c5df91b2893b3b6424e43578c622c1a1aac35706aa030429241f183e236321e4d13507913ae66398df5047639d275bccd91cee0a0c7154ead8682108a07ac00d002a03d2752ce491f223332749c51106c9397e1158e069c7f37a463682371c7937967248f5d1bd1374e8258e3f1bca0a046e94e3fa0960a1c71f4e43937e04145034ab19562086a70dc3791705385e008802302ee422a70ac9711342268c08291811eda2e32706c66d1e9645420c5c69d091e0bfc109822302ee062c18d4cbb88fe4b0a656c3c10859128e2a184a2838b071465682891e8132b6656827d1975380e26084bf063138062b590ca999317047a88cc8987b30ec1178c3c87030e041968f608f1f1e3c74d478783121e1a664c189037e3ae42f747558c6241422bbc5771de11cce2a28eac8da301bc368472d90661d540e7470988ce18ea217c38b066e07846ce42e58c1610ba0e3c72d0e663b1c3f482e503b1066629c819906da3cb20e2cde51c3609ec6644071839e074c0ca802b038e071403a80710e11373e13a9149039614926dcc347257d36761ba83b2869b0d3440b86b89b3714e48534d99a4fa066a6c8c05b08b604ac6c84d978b2a00dc1e24d918176042a6c7c59104763a4a6c4c63112b518162b586049aff2c6c87c4d6d8cd219423abc12322c90c2618484cc8bd7169412985ec8a07169412985ea885f140c2828757085d35863418f8a8e8744ec3a14c5f9ac2317a361c2b11ad10ce619c8d6d0d8535de2d185a11f0535d67ee86e69ae307b46d44d6f8582383a6b6c5a10d7d35866b08e0a9ad711c40f44d6785660aec7064d618476373a6afc3310375357609781ee8bc70d242f14d5b8b464a026abc405217d) (ReplayFast.packedGroup 6 0x202403887d510220cec1b68945018e164c5274811872607bc19d8da9018e0dec40847d580e20ccc19d87d4905704242a789ce90130cec40444cb979a1d3c3f2914f071212a426545018c8a42a440185011055202603883330d261f5429688091086236491681570ca6156c3f2884796220db46cd4843818e0e4c0f68d9f10220dec6d4836d072a293c7d389a6902310943148dc70c1e182c3e2480980e20ccc3ea924b1e620e443178809157a19f481a4809818e293c4b4860b1be63eaa3eaca4d1612070c1b68b0b24de29323e7c5cb0d59066e03a832103351e2e75f928888371a447cb8ebf083512c656186d71d7e3e5c25842e581a20b94935470d8d260ccc35e46f988fe2efc77146e7856638aa353c2b31c1d0cee34983331e510a360c4833106f607241078db9044a0d941ae8ef70116088435382610636019c2638baa8407080c14642d3865e1be2053c32f169501c60388ff70676296c169836d1dea2c6405389b10dce25341c4835f179e2bea373c47115da11a4582929b14c6175c53e40a780e23fdc1c480a71c1a0c7c190865305c229f2169c0711fee296c386833b00e23fdc52d82d3136213c40e18533072611bc0f18bf10d4e3d0c04b81570dce2bb23c3c5111f410bce17982fc8f070d7418a84bb1c0609c42e28bfc844b09c41378587004e1a74112477d8cfe308a386d25912990cee7fb8071162a3a7c3f18ec714b6070c19d912b12990cee0388ff707262c5452d833b13623a7c3f18ec7066206240e1877d06ce0da41b68ab316322f3c5f88215160a1e0c0ab8ab50e1a0bfa3c1ce9f0fca3ad4602846715d91df60388ff7162a296c55e8b1906fa1cb66d481451c911c36576865315151ba60ab86e88e1705c410b82fa8dd30254750438386f60e0a336c2891935062e1b4836d0f8901c60c5902900e1195e55287fe831701c4542818a8c37195c33b854521ba186c75386151f2e177c35e418b80e219b47fb86770a66121c4b889af10a621540e1838906fa134474f8811073a1f8c18f818b1d8e0bfc4d08e152256055c85688f708ce266a336c0711fee19b2346c32b063519b633b84870cda3a7c19d87ef066609343cf8387073a13e41908a3305c22892336ca5705a6029c1b4831f06422abc1708a7a8caf1b343468d6c85c30e145a3424d866619dc74c42078a36147480a40719fee01c4126820705c2195a32fcef50f0e000232bc94f069629740e1869303123d6c18d8387043a0d7c8958afd0ebe1df4855846106ad0e0e1078b4b05e740f417d42e1840e0934277854d00e23fdc0c4833f05c21a4c1b683931eb60c6c1c3839b0f2e3bc4179837b0dd20b6c5ec832b899a171494342f3a4b228ca170c36d049a081c0388ff7122e070c4238843067e0624349818f09de153429983931eb60c6c1c3839b17761d843cb8103020206043a781d302ae0584960870b00be1c343c5878305c20b6c1138bd30b890b861148249065638e2103c071049a3fdc1c1836d040e23dc92c8970840f0db40ae87d50f9e081c105865306662d2c1698a24841714cc336420789ae1f540ae87cf06da0e4c0f482d91afa360469782f705e6362c6a586570cbe0b843a58765040e082c067872d007a141440447d586da0b4c48b472d819e1cb47af46e9841e0dec1b6839b0f2e3d945f08d9a8cdb1ba4850866c8f9f0c8403a9023258d09360388393049a13dc349833f20c2062418d81ef124509367fb8071049a26cc58b833b14b909361c981f306da36a41c9837b05b207c2038cff7049a13bc03887d503120cfc23781e3253606f47b58fd500de055c3e745c79dee06240e4831b004e3d4413785c70a2a0d923e7cafd14fe1f3c57747d580e209347fb83828f0b06344148ef712710e0e4d98a5d06660b4c05387b31dea0c843ad8a7f1d6a3bac5a54071849a13bc7fb807103120cfc23781e3253606f47b58fd500de055c3a3838707051b9e7a28c0487070db429983830386074c3a790208707291c51287cf148501c61b68ff7049a01c40e182d31fd101c61b6853312e2220c43f815d0f0a289419092c70f2e1e643a78f591f36409c37383830c1601c23c2c4d7066605741b6853308de291c305878514662d2c32987d50a0a3d1a3c2c60b06da035478d81ce87070e0c7af424d9fee09341b68b1714ba0cec58788c714ee2362126c24d0f0a0cec74f87e50e9e2f340ab88d9161f2af44d9478586661a4c0e1838905a626bc3b090610312231c25485a10636194c4188f470f0a2c3a126c24d06961a4c8308189118e1684329831b10621e1496081570ffe295a126c39303da36a44b883331b3e364c349848702ba0c8469c919d05ee0bcc6e586b91e723564327831b05c217043a582270eca093479a8c548f9f175c3e74aeb88c211ac581869715d53bd61b4836d000136e60b88db89de31d3c7ac8be89dd7194c3364da79d6a3012698cd311b4212246d346959eee185c34a4ecb9d72297a758c1af1b51332619f911716ce1b3a491c923199135d67b3910a961f055c9604aa58ca6231a53bc15722790b1e1c480fb058d0b4e1c482d288e7175c324433b82fa070c7d384731f5504663058d748197032c08c8f31161d032e08c80cb14360784782881d1fee0cec0e189451e6649641ca835f08c22bca19dc9450c7a455408680fb1a4d032e19d80cb0231)) (q (ReplayFast.packedGroup 6 0x2e0bd86cd0a7e1b642a68071049a0e4c7fb800b122e0df419881fb00023bd406782d917b2330c74a87d923160bea0fdc88f06623fdc4408885031213c4366854d07261d0414682db144a0c8c2ea8bd507d238ea005cff70f8207ec77a8971122e21fc00541fb82f63fdc3e085330d9a14fc038839306fe07ec1c3835d12e207a448b815d064a0b9432980a721ba1ccc16d82992062111a0fdcff70f8214cc0388971122e057419282e5073a194c3cc80a70fba3e6c3558a24838b13542e990c30389073e331807082f701c40e7817b0cba07ec798894f03c6438232ec1fb02f61f047fb8071022e26ca0fdc17b1fee29720bdc17b0f82073c7fb836d00e213540e1865b1e8e055c32e8071072620740e1836d071207ec191892106622b9c49686758a6e2eec49f810508c2250a32ec3890cea01c40e1865b06da07ec1918977063e0e4c5e584d51e8e055c57389870a6e11bc223417b9fee1f04038865b039e05ec2788189122e11bc0f187d50662111c1918c151faa290a0e7cff70cba073c0e187c10a6601c426a9259071244ac77a875b1d8e3ad43ca839d20320c7c1c18a7e8cbb23bc0e743f382ba0c9417241cf9fee073c1b68a5c85cb3d4c2579008839f297408987c10a6601c4172844708d611841f9417f904a1aa20bdc8090f81002e038832502ba14cc26a9025073e12bc0bd817f0f2e1e64804874f1d6a3e6c82f865d039e12340ca83eb001520264b8867514b91f566068a248f83053412680ca829b2f0c0a6477d845a3bfa2a4c32f0a91178e33c85e28e830e143be43398d260ce239fc13122b1126e24d80708dab00bc6c746cf8852365a328c6d50ca1048609088bc8ceb1cfc038448d8a661232338c1e113c9186e3fd8070849b1a7c12645f182623f6a0c8c4df03210fee2b583fa84e70cbc139454986ea48e21d0c3a10de1127629c88c4891f23d40b288e4829b053487b442ba54233ca17bcf2505ee3e221aac6d523ad06760e5841d0a9106660c48d5e829b0d540388199029a078c29d84e50312253c52e900d02e60cc43298b3303760efc037840516d61184577819d160d0d561b68199029a078c272818902e60cc459981bb080a2dac230835524b210aa0cec0fd235e0672215c07107e7290c2e9848e86ab0db448b81c324ca250a0e2c5d309be0fca0ccc14d0726078c91b414d87263fdc0f4853b09ca153423f846f08e211a40a2813b093a10ac314814d000207141aa8fa8829b0db403883930a76139424e842b0c521a7c0cc897103862fc44c3860b029910ae29d84e50be106661b6842b00e20c941b6869f0726070c0be819917e2055c3058f071cd60bac73b45dd92ae00022c9c1c3202201c2174c2e905d63c1a218c6870631053629c80d508622c8a038c24d00e2032c367824d0bba29640e1814d0b26186c4a5912b0ebe1f1c57545dd86da05342c9824d0bba070c92c861b24ca11844a0461b8b2611bc0a645dd849a1d020a6c6cf049a05341b68ff7163105362c986cf049a053452c8af903860e241af894b24ca11a4581414d8b2609340a68a4503864964932893d08d22bc20a6c5390bba0b942c9824d029a24522eec5930bba05361c4814c8be30dec75e45dd8a72164c367824d14b6182c925862f0bba11a494d8471149217c430d85008bbb492c12685390ce217740e981cf038203545ed8a2e8bbb09344b6860b0a72164c29d84e50e9e10c43cb80c501aa19d4517837b0bb919c6305824d10f621f429c859302ae2ccc78383bf0b5a194c3388e470c6620cc52487c120f9053629c8119073614143cb874f1eb2074c0a68e468e833fdc52d45378a6e035487946cf80e209345e180ca8c3729241ee8a408b27164c126839300e2032c7f881ef031213ac0b98ff10662230a106c3bb077a08322c9cff70c3609342c98fab0fc63b1c3d98a5a8ceb276c510461b80e2093406589ab14a605f40e18389251a49843b08b13063e0c841b48a7915561a045a54593849a26c2215ca4714ba292c29b860b082a18c4863860b0f763d6421592291c8d06360c682210635123e48b8a430d5a292a126c24d091e164c30bc53b25791776166820f1d79164e126848f0cf63c1c0ba8ba50a7613bc1c990f71ad607a4237813b02820514846849d22621ae41a482e9055e3ea477a8eca891f09348148071049a123c2ee854d16ce0cfc88b85928bbb01c4126848f0bba0e2429c836d038649641cd89450f2e078c3a790411ed517762478a510a9a33222c9c6cf1621123e7828ff707122c44945817d135109362c980710499053e27485430cea1a4c19f86bd1aee445c8dd83b91306053c1bf92950e823aac2ee8ea2849b19dc12684e90a86260c8dd870d15c635dc0ba861b066619dc1be8617091d186e4c1817509d219dc3868ae32376437c199867706fa2a0430d424d950a20443ea8ff7101226a41268fa6901328744b4824d101120463ea8a851fee14b406386770ab61fbc3cf87e50e9e0ccc40881c313222d2c5544811866619dc12684f9169628aa126c387049920267d583211ed11f5633b86d9072623047fb8ba909d2150c4c191bb23b21c346bb817503da1f54404836706d2223430bc3330cee437494a82fd0c2e44c40fe85dd222120268ec8333135e29ec190837d1b291f5633b84e90e1a46ec4c1817521be0ccc469861a8b27) (ReplayFast.packedGroup 6 0xe6e3cd839a873b0aec68e43978c6228221c2ca03078227da1b6c27b19b10da68f78e0e85c7275c4fe890901e6034c66c41db83b62b6216fc9e90cb619c2163c62904d639da146c24b1c1d09ae12680010c1e2802126c60d227108567338df5253208dc8f78c7283af075c5f98af483f7284430589fc83b7182c56241d78c1a182c54b41d59912327c2448ca683a70bd480741cf9b4a19b46a741c584ee0b620c5cccf1bd60a24732416784ee059a0c1ca6d1b510606306860f158d059e7d4908f177e3b4a0b0c61119c905360a6891900f624ba0a6c07700ea298208bce6701970eb46d4408986ee1c0a038c1e51b51002e04481170cfa045c0388393001602240c781ed019605341b4803902fa0c947e78926829b02242c98117819605347f08116829b032c0a68369146505360b3861b0fde1e7c0388089064a0e7a08bc1670c361fbc3cf80710112032c192818b073d032e0a680710196045c1c2878701120c9481583870935032e0658389019601c4044817d03860c947ef40cb8302002c0a686c7070a02240c7839303da01c4126924b17b60e44288835d0306032c0fd8653014e058486e4183870a1a0444c80a702c32f241498161143d06060058a5682c317546c2414d9fee05840a6861b0fc63b1c04487b314b90586044818f06da002c0b0414d80160e4c0388089064a063c0b0836d029905861c9837b1ae105360f68a55007248ec14641178112093432986811462032a081cedb24e50406329865b201a032a044c1030386022430d87ef0f3e1f9c3d087e51d6a1f8c76380710a5a045c005824d0712085427c81db02f212b4080814d093e032c1a384db176a0e0c0b086591546119c548908308c62a720b0c39303de1bba0a6c1010206045c044861b07121fbc3cf807109f21f9475a852d09b609340a68abd0f8905361a3838315ce05cc06541018206022430d87e31d8e0e245c680f90386076c0bc87ef0f3e01c427c8fd30fca3ad429684db022e093452f8101093e032c1c2888f066207245da86cd164a1d0438582f303fa08941b2892b1dee47c48fb4101822e0cc4044861b0fde1e7c1c4807109f23f4c52f81c30fc63b1c0ed8179176a0dec044861b0fc63b1c1c48b8d0202070c0ed8183030201c43f7879f1fa61f943a7852d14fe2224445836d099607547308033209e0b7a081c103029a0e1c08b83470112186c3f28f590e9e01c429684db03123cc48b88315110a12ec1108db91dee40ac0e78a5d1466062c5f48f5f122e1ba4813414d822e040c1a380890c361fbc3cf87e51d6a01c429684db049a13e47988a33169605340e741038112186c3f7879f00e214b408b818906623cc4512901903ae0e1c21840899fee01c4005810306da2c5c08b924f09aa07241b48aaf04d6252446b88d302ce070c1b3816114f60d1c04a82cd041e223c0538089199610ca0b0c323071240643ac8795058e3b1c10a8b0082073fdc08b826b0206059c17182290016235446881c300e20e243b0839b177612b4257818103061e5c3cc81010e9e1f743d08397161614cc87981d302ae058483b870515d21c6c5bc81c4872f121c92742e3801629ec0388323001625240e1838905c60e5c082879516023b1c0ed84a90eb20b1e2ec846715d1059e00582028207045c798800b14ae0e2408b800b14ae2c5c19881890a72070c135894911aa23440388c2121e60e6c3b0810102061e5c3cc84af03021d3c3ee81d302ae00cc55a870515d21ce42698166851b0e4c0f78165128d09ae08b800b00e20a34135836906623cc452b8389249e2abc0e184d50a6644ac3ad8ec71d6a1e541c1901914f50a36005811704d60db47988b1684d7002c92c82039fee295a0e7c3311d6a029c57383830ca6055c0b98846822f045c0388393001607b401c817b9fee25c208bc07100160e4c0f9811702f6186c3f7879f039e13e41c3820311ee3f8424742038c361f943a7852d1de222fc0e081c3205625ba0e7c17b0c361f8c763811711d2045c95a896682f7002c1e1414d87061a040654117829a045c1bf807100160e4c0f6817b21c2070c1c8924b0c5e0d7413581cf0c361f8c3f78ec70f3e070c038838922564064897881f11cd073e16388f082f71b4c925862f001625ac30d87e9100e1f9475a852d00e2136c1bf824d133245d44b28607065e22641c180ca822f002c1c9811706f607b47b8896e829b002c0388393135e186c3f18ec703da25c487081c3225623da08bc07100160e4c0f68165038626b430d87e300723b1c89588f4801701c4126814d0016032c08b8ff700e20e4c005817b039e20741018ef50db200040e183890a6e499422384631345080e038814d049a0e4c005817b039e20740658bcf08e23e4c3298ff7088e14bc4cd41cf82f6080c7fb888f06fa21244228071049a053406584d50d9a002c0e186d90712073c47b84f106620b944909197051a000477a867485cb0c8c8364203849a0534065853300e2135400581c302f61b641ce80011dea197c06788bf05ca0e1c3a88753063e1f443bc837d06ba0bcc1358202873b3fdc00581c300e20e745e7817a873b101c22342e58386255c82e88be801705ec29f800b223a3fdc4b8814d049a032c00582e508e2290a172c07103f6194c192815d02f61b642e9899f20be111c3cc92950bb907ee29983f300e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c42a98e49007e1c0c20682931c56186c73c86c7073900b6150802c849b06bc0f940cd807e392406685ab053a455c31385fb05c60e6c12642e39f92440a126ce49007e03342d5829d21f201c42a9824d22ae18141b190c909723ddc205890f007e392406682e319b2034c501440b9c92033401f829d13b90d8e36c82530bd6140c10d8ecd07ce1a7c33b804d1cde39ec01d8d4285c716ac14e90f9178e01242118e2b133a08fc6b38d1c819b31cc6fa802f1c9200fc0a58cd9049a0f9c3b58e6f0b3a033413d87671c56167c8e28e751d72347490683630e390936724863700e1069601791fb0da9052e09e82a101e502065e19102808f04b46d4403f9c9200fc66c8e7700e2154c02381430f3639d40408df504a2010c8e08e6f0852271c0a583e70e7209dc1a285af0de20934500414b814a028402f8e0f04661eca040c0710aa63924023879b1cea00fc66c8e77051202041f382e3080a1ce473740818aa61c0a023ce490736020401f8cd918e600ac7248e7708160f9c0d28d1d022a20e448184291cde100c73a8725045208f47668e6704ee0a3c176866d1c56350c73087230296011a392c02b241a1c74392860f0cd906960d28e4900e2154c39f86e99cf239d43218e7688171ba403841a5810231cc724803f19b239dc0388c091816094c78486e91c1e100c1fe840b1cde10a448189c700ea08c46d489591cce06cc0d286af255d02067248071010218de1cd86e88103392401f8cd91cee0f9c3ac872b1cdd00fe724813d1c9239dc0388553007e03cc14d8df5052238ac13b855318e600bc3bc86370eda1c7c3e28d1d00aa0adc23d83e70102063c6d48a6d03e51f1607982911c561cfc73c82b51c1e3c243e0c6431ce91ece7588e66826b389c8c0403f807e04d489f8e2b0f3639d430d86748f37103c38147799bea31cc6048c0b04523ae411682371c1e399c23b847b24ae0c341ef8777861e13323b5cdf519b231cc01585a90ece033420185911ce91d9e6fa827b16c238aa3acce491bea0a24639802b00e2154c2018e750daa1db4394866d1a3a1cfc33a47518b560a741a247398b2a01c42a983c50c8602ac73c873f1a391b1e6048c0b056a383c15c82490ffa39b418885c48c371cfc8f7861a878b00dc94f83c4819b01c42a986c71cea1b543b687290cda347439f91c51b5239e4715806701991b1e2ec80710aa63024605859f16c238ac36380d70e4e1da48e3822d046e383c7338f0d061a1abc81c46c78226045423b8d1d08b63c24363472b9bea31cc01b84290d9e0a2442887ad1d7208b43958e0f0cda3c2468e471b82560282382c5bb04b21faa381c14308f51bbe2c584292539176605680ab0bb238aa374c55308f519f62d490f08cbf04fc6d4407180e239221f4c2bb1cf101c6038839b828a36a2038c0711c910d8e3b3925485cf0ae471542e388520d8a163c307019b0ae473640c9853a3ae2038c07113fa2424171827708f60b1c4e482e7081e39d41cd829305420a747158cd91bea0324066822f1c1e47bc73c85f704da265c3bb439b939217545078e77117607ea173c9c918e60b9c150829d19b237d475c8115045a34747848e0e85cf27244fe8e7703f61b344958365051e0a4475c8cd908060b9a163c07105c60b2c0b5c1ef1b5101c603882c701e61b6429f86cd0de6336400086f50b4e2d84715827b1bea0bbc17c83451cce350c639819311c63ed416c407187d201c414e816b073619f463986a90cbe1a9a363d2a91cf11aa66398df51d7208b42cf89a51c1d1a9e47d895100ee27121cdc293073512ee25d82da8cfb029432fcfb505b512ee1d3838080e30fa40384363880a39ba038c16b05b639dc0388c7306c612ec2af83808977386c305890d139601e44fa43639206271c03c89ee80e301c4052416b84ee0b2c0b5829305420a7466c8df507d20d8a1cdc50f1d250d8e7158607045230246058475097631cc32f8e6f2262491c00690f7073614ec68e806723360d8c36691d28737045415d88ff0c8e0adc1cd465f806a02b40fa87650eda1dd4394826d0cda17dc68e845b1cf112ee71582491c1e0acc68e845b255505ae0b583e988ca0fa20b5c16b0abe36a2223cd911a3905ae73b84bb08ea05ac22344bb85363b6466c8e6f097610a44f744478cbe31cc7158e77059608a413b8df5055a18dc22387651cf21dd493980af0cc7116c68e465f9c56094412482ad1c1e45fc32ec2b31a3905ae1148277051e09bc1488df519b200d47ff876d0e5205ac2788fd90cba31cc3368d1d0be249c40338e791c1e0afc736465d834e482441b8d1d217e02ac32e8e6e82d708a47ff876d0f561ca43b28771006a11d432f8c730cc639bc3368d1d04523ffc3b5873d006a05ac22d8e750ceb190c73c466d8156045406b416b84ba42346ad8e67009e121c6a1819302d5198e21486cf120601dc4ac465f8452097c1248e751c1e190c73c8d911a3a0164843465d8852037a30dc6a71a3912ee1288253097517761f3847a8bb3471468e459388b63b0a29cc0671b5114de13b82dc89f3383c265c2c11cf112ee78c8e74893714fc88a448f852610c2223c2a11cee190c73a909f255110ce475898900f225ca203c40701f604144984407922203fc51c43e9880e0fa2218c2bb1c55101e0868d1d07e703ec082890487d326ec47c810d1511) (ReplayFast.packedGroup 6 0x17c468e86e700e30a3c16b403f805639d40388e0f005a39240ce8e77020633646048c0b015e347405581150dde39bc21a843b05660af401f8e2a815f39242f8819c80e300b4724819d1cee00ac73a810319b204a4212823f23aa3b4468e8e2b015e045437780711cde0f9c76b833b0ba60e6c48e4129805639d40ce8e491bea04a475c822f06d104a60168e49033a39dc0158e750206336401a8289084a3ffc3b6872901be02ac090c5f11a39040e2c58425054238ac0fc85f5020637d414d8121045246347668e7b1cde0edc0948c7323de383c2db8568825308a47668e6f047a0e6473387a305da1d2c6a181491cc104860818df505360a84715812918e647bc70782b3024104a60818df505360124212807f1c1e0a8471582b3133a347203fc06f0b8608fc1138ecd00a639bc78c839900621eb439081ff00fd040e1508e2b04fa040c63991ef1c1e0a8471582b31a3a016c22d87568207109436a876d0f560e6421f8e6e805739dc0ce8e4903ee383c27c8cd90c3604a43538e49033a08a42d2866d1c560a0c056802d084a00ac08186628253186c1148e49033a07dc70784f91bea08b4639828d1c560ab41598d1d02520b5a146c1f71c1e186c6fa802d1c92067427c8cd9006a39dc14482290b76109476185931a3a117c05585ed01be168c393828d1cdd186e724819d03ee383c27c8cd90b7639dc30d8df50b4a094c2f5866d1c5618ec353c3cd18e518ee0168425005618ec39386628cdb0a3c3008ab08cc702b414180de8c770f9c3d386cf080639ba30dc02d1c9206740fb8e0f09f233642dd8e77084a0a2401a8fff0eda1ca42f980df1c5602ac289c6631d850a3601e828c89f30a84715865d054238ac218cda900ce0b1e1588e6c854318042dc41f7833a16ec724802d1812302c8f7824b18e6089c03580691e1e15b42d28b1b0c761a6c22f832b24ee118c92b84f7042a1a9a0cece491cf207dc0ce8e0f03630b0468e91c5255506760d88e751c9207dc0ce8751053a00b4212823f08463b3466c8e6f1e3217642c791c903ff044c16b41b18c3606740fb8e49053a16ac129821b00262a6c66c875118e600b421291c503fe2d6c68e8e0f0a8a1b3439881b10de617bc17783e71cce08c4038419d83ee39240168df5033a0a8468e91c5058d0a8627c8df5033a07dc01682a1058f38ac13d844519b10a861638df5054207dc72491c51a3a2ab466c84310492050c16b44319cea00b42128c731d720454038843d1e310b1e6fa82a103ee392401682c7255600b472481f71bea0a841638e0f1cf2471420541b19812302c08a8c731b52097c2078f7b0a2641ec8fc81b1034616f41d68978858f167c73c8f09134a347422f8109086207fe78685c1049607fc2cf85ff1f0e2ff433988b4833b37d40fb802d084a067473a85910cda38ac1638e0f045e111466c86c78be643bc8e142c783ee1b1c6398e79054239241248a5f04720b1c73346c7805a109436a876d0e521eac2f983990d8d19b66fa819d054219b40fb46c79cde112466c466d9bea39d40168425155a3b7466c80a9006a34cc06f419d833a186e71592ab1c920e7473c419d9c9207dc73c91c51a3a06746318d6e851b1da485e419d805a07dc6fa82a11c9217fc7c38545238a3474100859f1cf2302c639828d045a1aa4707845f0b8204240ce8edc851b297c160828c854307dc73c8e49005a109413b82a10526336471585f30e4e1da415d92ab057234747368f091cea164436a91c318e608a411c81291df6399a2b4c2331cce0bb42b48d4283ef07dc13b8e791cee392430d866d1c560a0c66c8a9b0f8119b673b87c11c923b447078253081604c416b461b9bea186c7078e791cee07dc13e8e2b0512336413b840b1c9200b431bcc0b18123c0c2bf857d0aea15b40918201016a110c3c580ed001a466a30dce771bea39e43e081f704ee39dc13e8e2b0512336405a8e4904ea15fc2ba856d04023024605824b0fe2089c414806b1e1d07de73c8e7703ee1f022f9c0351df116e6148914483ef39dc73c8e490c36169412981f718e623b47158a73255107de7248e79005a109431b82530b4a17cc768828f1c1e086c52f8ecd03ee16e402682311cde350c73383b70b2a0bbc73d85699cc21e0432785688c3739e472486371c9239e473b861b18e6318c707840b02522dc230dcdf51cf2186c66c86c70cda383a363ce4905820afc68e85398a7239b2336cdf51c923c2468e80ab022a0dc230dce791c92186c31bce2b25560e76784839c8c3739240168c0918160a4430d8e0f057e39b48a4844306b1186e72482911e12092c68e8a5f046e399c183840d858639b2205c2c11a3904860908d1c87ff016c38d43cd881e1c1206cc5c30c0203367fb863880e300ac055920d24620362020c45f0c7500fe1ac8e6c805b00fc0668e490ea237d401f80cd1c9200b466c80710aa6050c381847707fe102c3148041120623f413d8e2b238a2d842d383cd128a3a7c3f488071a7e18bc78540419c9200fc6fa840b0c52033403885530e061014737802d19b2103413d80d31c562d842d383cd1cf62bcc6d484891a8601040d382fd233a2da2206c40b019a01c42a98e49007e1c0c20683ff028611dc30389d10c3618bc32387731015186e3148e790c36117420f850d0a3e03dc313461ba38a1b1c715440b819a)) (q (ReplayFast.packedGroup 6 0x109421e8e6f1e3209f227cc0af071b00fc7fb840a81b700bc01f814b19b209ec8e1876d0e521c7c06d41b1852e3b32065c17d172102be707803f1c9202bc0d88e78815f00fc05791c5019638aa057cd1d1816302401f82bd056639b45368e2b070202bc1c684411afd052e222814a886317e422d90f481ef03dc3144111847e0a743fe85ab0436003c03282d70c0a118c088440d8bf20e72205c5f91e250ffe1868776822f3a8c08b43a18bfe0a5c2d58ab0873b170c77942e79a1609ec682423d847a21aa152c5f90b761c247be427da37e0e6211ec00b114907fe2ff81fe8183115406042158bfe2ac20ffc6cd1b9d05ae15280b121a903de57f816b0a1a147c07b41f78cd20e820b5c6270bfa2bfa08bcdd71d4e03ca081c61d0d2900fe01f811702063b4472441179c92045c081816b01b200fa0b5c03f04961ba208bc03f020603646fa8e771cf2045c1ce87c1007e040c73b8c0b18123c246318d1d18e60ac42b6821f0b720b3c1ff8cd882430a2466c41178056002c2aa803f1bea102c7338e79022e3ae432f82da822f3c24183840d1a39040e72481031c5639dc6058c09007e08fc0908e790b8647bc8ea8c7309f2089c68e8e7502d6144c08b8a5f07020adc5364117847a045a0b5c23f07360b6a090c23f1816302432184f91ce9040e7248df51cee00fc08182290496092473a8c730c8639e40b582cb05a2048466c83ff1fb634720b5cdf5020638ac73b827d0056002c54382cd02d5040e7158e771bea09f401f821503ee297c1c082ad059e29b41738e790b8607fc1138e7502061a621cecdf5086200fa10ace2b1cee37d413e802b00162a1c156813d05b507de715803f073a39e48ea821503ee34721cece2b1cee00fc321839d1ce9144e13b828319b2040c07a44f98b4a0ac2265c38109770ae45364431822e102e11b82391cea29cc63941f7860e07da1f2cde118ca08ec720424d849a311a158c5c10fea01ac2fa421f8ad615b43c8822683ff092c3fa813d0d32401c58d863d08be3b9a0c1c00d14e100fe01f8e4880b309dc13a403f80b2383c73b803f1cea190c73c85f11a3a0af40c14121820603ca065c2b1030500fe02c80cb05a20b2c7078e770452094c12f8df518e6165c01f8e2b0242336414483ff1a3a18b45d68e7882433c840798e790c6e102a02cce491cee0f9473a8e0f0b6e00ac00580cb045207fc66c812104a237d41448fff150e1d9415687710c8639e46c88d1d00b2087a090ce0f07ca39d473b8c730862190c73c84bb1c560acc09044bb851e111e1cd82d8886307fc66c83e51cea00ac0058e77019608a46fa8289150e0b341ff8d1d0be219d20ffc3e51cee39d470786431cf20a84081873f03fd0f96724802b001639dc065822904a6097c6fa8c7307ca33641448a87059a0ffc68e8d5d1b510ffe7ff876d0e3e1ca4144802f01b50f9670783e502460ffc715829105b10ffe707843107cb347427c84ca858f02d414a87d8857f01dc62340db8156045490680db07ce109423d424d9936045467b40cb81963922070c27701d9032e1cd80cb0c3633647078e77005603841638a5f1d9a033c06a891b0c1a18ec80d891e81c3383c065861b19b239dc6fa828914be0ab40708c73097639b415f8e79057a111a070ca5f1bea165c70784bb1cda0afc73c877d057a16d428940cb9c1e032c1f28c73049a197c07083e518e61974163c28f058d093670783e518e64a6432f824c87cb08b411a82311bea39d473385a51b5203840968d1d058239e433686e681c336a41d682da8197383c06580e10cbe31ca070c22d046a37d473a80e11cf236a4096840a8197383c1ff8c7305b6032c1f28e750466045a1f2c5a501c20f92065c0cb05b50ffe6058c09045a08d41188df51cea399c28185bf0b7a36a41d681b303e50f9647692aa849b36a41d6824c879b010c1e6840f08f202841ff83e48cbb0d1438a85af0d7118ee28790e68c3718ec1508e0f1cf2186c14882d68c7718ec7078e2b0246197231dce0f058f38ac16b84bb058d186e091840a8197032c94c45f580d23c3a2f9c2a1220d17665968bf48b173884732827d1bd50f1605683c48ad3317c2b4822f046a31622b4cdf118e208b470543b78c0243d21b4c42907890d8e1e08860851b16ec78f419d8d6e1afa070c5a51dc90376414831a8007037400180e08253301c5ff848916f5041e1f3847480ff0f9c1eb402d8226041a015ce49033a00ac2fc81290ea20a742d58c730c4a0d8c73a802d045208d410d8e0f001a47b2016c02b005a10f401684251c9206740158129053a1d4463985ab0bf218941b18e7500fe383c1468cd90bb2302c6048545015e38ac7378f190b1e4724158811303060b621b1c5bb06c50a363a88c73084a112454d84231cde39d411f83991c1e1e8c2db88dc82530674724802b005a37d40948229008231cc8f78e0f045e39d42078f7c808317e40378eb90d5216ec02041299bea00ac0ce8e49005a10946048c0b087a11142208e6f19b202bc715827b0be643bc0fa40af8bf20a4c6e786cd0da62c6c312403f856610c468e402b833a39240158c7323de383c094803f045202ba0ffc6e71a3900ae01f8229025239240ce802b1cea08d411e8e0f1cce475476883071a3a07e671581f7856e39b201fc1291c92067401f8c7323de383c12880af8286) (ReplayFast.packedGroup 6 0x1d3c7ac8f150f423e6c56b90270dc60bdc56441018202150456b42f785ee15043a18abe8617407c8b74309956a07ba063c60d09b21b8c7ab80c685eb19ec274870c85d7070c5c342e993ce05944df42d9982e208215bc0051b8d07e615b8e1e832301dc3ee87a11f3606443c441d385b2322a08cc25b0d7d03f666681d31cad03ce6dd84291b8d00be7fb8375005e40a4079800b15be03f4564802f06ce046456b8a3f03f20ba455f82f505d624da17ac3c1001628fc0e1836717f21d4c3df92cf1a690ba6005860b05d211c449b42e9801613f42328ad083f3002c51f84ef132a07e44118566823319ec08c867b09de03f429d82e91e0235dc35c411985d22e9420186b881e700bc814802f01e6285c07e8a0313da0d9c17589c30232258a175d11d0a1611c4277854d20c2231c0c4929b2575043e190807b05d503ce1be890f021e03f41bd8a1701e618a40b089dc85d7138418e83ee82c3034c0b041d38852393a0acc22f18c1043e07e8a02805f0dd4087802f00162b72087c37d06ea0564017800b01fa2fc456f810f15ae11c48c18abe821f00bc00580fd21ee14ec0e982e908e205040a28e3f14ce3aa4087415986ea00bc0058159126d00be50a837505ea056417590f70a76243c4f6911d005d0bae17a815901fa0bac487881d08e20c22175c2f513860bac01c89ed005f0dec36c8141028a00ba17ac37d01b627aa175c159008e23fa0acc37502b1057e278819882b3057c0ac80fd06ce0dec5438ac913da184420b415f82b2044c07e837d06f627ac5638a8701e60344314818119c905660af86d9001605620afc00b022603f41be837b140209ac07980010c5248ca0acc11301fa0dec1358629246903f67fb80fc82371a4c0c4833f063503f60ac800b0a7a0c2c388911d126e0c2c230871102b2002c56881590236002c185871106ce03f469a411b82b2002c08d853d06161184388911d08d60bd41758a3d14721f3c83041599fee0c2c38889ed061614f488e890f02b21184504836724be1e541cb874482b3046c18584610a7a1c4488e846b06ce0bd44e089bb13861a3c17583dd136a436c92483870c5e03fc229881b0f95046e7fb815e81fb03f40e180cf02b2046a0afc15f0a7a0c2c88e8711001624dc0af830b0e221184105837d001634d40058ad1001603f41cd8ade8417002c51f415f82be0c2c388853d223a23fc23589df08c2082a0afc15f0a7a0c2c88e8fd90e2248da0afc37d0a7a0c2c230911d08d6057c0b98b331e0e0efc329837b142e27dc4ee860d054b0a94791415f93860d9c1bd8a0d07d2285c4ee84af02bd0fa626a8a17121e28244fb865b0a62134c07e85d310322ae4372439d9fee2852185c46f06150e6e24e903302350c2e1ba853d061613bc0f48562871b175c61c430b86ea3fdc230830b08d624dc56e8995157e2b442e98665147d0c2e230846b06ce002c4fb8963142a243c5048719064a40743db430985d60c248c189b8861328ec00589bc85eb244400588f885d728d400589b6857324bc0058900854b46bc402427d83862e340ec838710b5040634f810084c315b48b3421f988a326408a8cf483f326540fc8a3e821f043c5d2420b9452278a087c26904c2100c2e0810e83f305f40e1853302ba3cb47e3417f81aa04f4671415f87121834823876109fe488208cc17d0a6a0e2408c85050ec1048e3dd8f5924b5044616c8d8681ef0c2c18440c9900a192a020c189225900be005836701b2036c4e189dd02fa0104506832509c60d9c1cf90250f32055c3ee8f070ca60bd417584a71bbe172c5f28269005d01060058873064a3f440af85310cb6138c1cf804102fe1e5c3cc868b0d123ad47ac87dd0916032484e84a70b1e0fac36287da81b7002c50b40d98016258a064c5312445011e005890e8083138c192817d1b3100fe32d820a805f002c4e6402b9c9200ac01780af008e0b6a015cc731c92347406c802f015e00ac005803f00821cb416e80c9123101066398e49007e347406c802f015e010473c872d091e0b72020c02f1c9202bc639802b001600fc15282dd12320a740208778805f036c73a8e49007e31cc01780d91a3a47147158113015e00ac005814b19b2033c0688a871b520a740338df51cda1b543b687ab073239bc21e9159057239e206dce49005e31cc06c8d1d1e12383c01f91c51c560ad42188e7881b313e401f402f9c9200fc01791c51c5603647c78e79057214e206cce0f1c9200fc01791c51c5602bc015800b026224cc29680d9056a39e206cc13101f2181c317845b0e7e0b64498862108a224d2017c1111c920364707824b1cea08fc6fa859118e600bc68e8229007e036c7158293073603da088c0d9071a383a06dce49007e00ac0a58cd9045202bc639800b01b609ec2e740d99a3a3924057803f056638ac1498446815f39240578c0b181200fc13e81f91c5603648ea8f09022239e46fa8eb90246132c16b412382460b3c66c827b14bd036601f8c09181602bc724827d03f2036471541f98bfe0a4c10f8b610c4a15140ff40d99a3a0fa4057803f0bf203641ce81f884fb3924057803f04fa4714715840b1cf212ec6d4440b807e102c2068f1c84fb3924639803f1a3a09f427cc1150296336213ecc73015e392411f8df5005e092c73a82cb05a208a427c80f798e6347402a803f01ee))) (q (q (ReplayFast.packedGroup 6 0x3d3c2f845339076452c43142ab85d60aaa293c625209109d62bf802104ea0ab2155cc330556000228fce491c3e0a0472b43b18212153c5b342ad855a29d400043af8cf21c3c1824191832246d2158c157056109ce2f390c88003000454183b1001607ac543400180020cec139438f9a520c5e36e8d2484e700bc1d8800b071e2a1c7b180018762002c54381eb065a0e2c18a82eb22da1c5c20b851f00021b647958317075e1e9476882fb0a4e20d42f8827305ad149e8c9919f04e90c5e5438717071e121c18b8ab28a3f002c5438717155d0e3e1c78a86862f147c2938a87062e20d438b892c8a4f002c1d843179fee28cc2938a87062e149c543853b1f6a27740e18527150e225c44a898702fa03ec0ec875d1f362fdc1398a5e8a4f044c00589dd000205941c992368a3f0784543800b13a91236942848d1bfa0a046ee448d84f20a1c719430983120c247b54459801627e2228c201154d08b663a822d1c21109e5dc8c1b04762cda210c421050e0a146514421991e0a2c6aa440d84fe34ec2448e1887c709fc71242f3850a09fc6ee41eb8b7e07aa167c28b1cad07ae803838b0aa60bac1968417062a0b3c17981eb0f4a0ebc32986811da2078483782fa85e70e2c1968e030fae103418a84170412127c0c481e10b8a13442938e9f0fca3ad42c2859705e50b3e1c5832d05d6154c9498089059e173c2b38a1687633fdc4ee42cf859e0784268852b1d3e1f9475a832d0a710b3e2df82cf0aa607ac7f642cf8db202242e742899ab2371c1448ca883a3072c13787f8824f3ad43a781d1084e1232044c127059e02221c0c467021103fe07d80ff13750da62ca8368841b116410641278762049a1bdc6cb22d50dde0c487ed082e07243a0845304490d3e34c91f28597382463082371ba1049e09382cb01110ce66128c1309122e02194c08b1ce10c661f18420824f049c1c0833906520c5c0f285f112ee248418c8a2486730ca40938ff7067229ea194c127159d02261968088824f0ddc0934319865a0e2c88f816f06f6078436482fc824f049c1c5832d0cea049c1c081e5062e0e2c196911f0be205bc18a864106f6467428f82fc8563194c17f4127824e0e041a781ea824f11447fb8b15065a0e0415883a7223e3fdc2f881eb0312049c465816f06f60c640ab81e105fa1a1c29986530baa0ca2228c1270673159c1c5832d02dd0ac61c58b30824f0e0433481e50a9a3fdc19685f1024e1a4c277833b0d7e0ce4228867d074e2fb471e82b114d6397c6368de91962085c06e467d865a0e047fb8669024e19d627786930cea1afa115c22b18b519d67ad914d0629049e0f2890f12c6285403a81e5064e19d46378fd7024d19d603a81e5064e345463780a508ca0fcc4e14669870207ac7fb890f138603ec5098a1722121f8c3f787e91d8e1f0c39b88070ec6217450489f7071619a43a38a148cd31754325845f0c5919966fd8e69046e31d2331cfe3259a4a9a32fc02f0769138e26e84e3141d197617688928c6f10f4770462d9406182c50b461d99ca1b74674461b9c4e42921aac021002a003c00e83548beb175472945f188b22c922e7c343235605cc1f784eb0fae1c1c0cc82fb1ac209cc32645cd988e314c36e8c4e86ab45b4893417589ba05f47ce8e9682df0c540b7801b243105be20b827104de0d541bd82fb05fa05d40b7868313fd0dee20b826f081a0bac8b68217043220a41bd45bf865a0e2c17589d8832306443f345b789ba05f437e43b185d60e2c815832d0fae105c20683b10a3a24ac14981fe8a730bac1c585388b2f0e8469590dd05f2066229cc3150a72105a2c2c32d05e60e2c20b83830a9200843b7456785d60784268852d07160cb418a84171d3e1f9475a853985e63b441d8451f9c02089a28bc2eb1b51144e27587e11b724192180c1710601144635289810b9914360fe82fc8a0b155c2eb895c89fb17bc27a92ae89f315cc0fe85850d0a0bf226cc349060913561a4820f0609134e1d68ba28997338466986a319d112ee94b8e6689634644959449d805e39d2247d1dd1aad05ae092816a8917100c76c445385d61c2a228c2eb1c2d111e1758700886300bc87d441b85d6226220bc2eb06b91036175920686070bac18142ff85d60bfa182c2eb06090bf617582fc8817112433e43ef85d6422a1f4c2eb0a2d00261758008844b0804112437b86f61e0a1d4c54f09610e7e25f841a87370bac1d4437d85d60d921bac2eb120d0bce17582f286cf0a0c434427385d609ca17dc2eb05f500fe01f82fa863b10f4881430b845a2eb217bc02f1c910bae1be803e85b321b400588a68417194c1c38f391eb5040610589c2807f00fc7fb802f06ea2b6c0058a1281b714447fc403f9fee00fc1ba80c781b62b7a01fc52b1fee0d9c01f800b06f6277430680c7142a0ccc19d8a0d09a23a7c3ce87e5070e3d647ad86e30ca63ce2063c00b0a5617344fb800b018e258c26d916f0fca1fbc7ac879f0dc60e7c32d8323141a2ec44e640c789b60c94185403f9fee0d9c1bd803f06ea27b45438101067628fc46381c30ca6031a080cff706ce27b44ca833b1f5628fc56b87e50e9e0baa01fc375007e0dec1b389ed15ba2a1c26d8a3f0c1a070c8a784d90fca2b247ac86e30cb6040201fc37b06ea14ac1b389ed15ba26545438fab0c1a1f943f3803f05b2) (ReplayFast.packedGroup 6 0x11c441a81e1085e258c26b81eb05a22734044800113ee01ec2eb846f14060e1430787b107ed07ae19681db83ce197a0ebc38b1b39074e2d382fc839f19940e78239047631ba0e7d03f1bdd06d60449144833702246e68000832f0a1c1458cae832b28dc00589b88323075c0fd80890016076a0bac3e70bd905be27b86bc82c32f7483c8b7682bb1b0c6d8412199c237ec13d8e308223170c65a4109853608fc58e40fd859620fc118822a81e70e1c04480f3000103e607c827906d903e66fa827f196d03b60768df5196e0a2c6fe40ed81da048473b40ed850e03b2079d1b101df356413c8d7a81db0a1467240cb8842073a04fcd7b1ab209ec654409d801621d203bc20103fa17948478000804b0aa46e98000804315ac8bc401b80261bc4941853f09de1aea009c15d0026006c1048ae28037006c010800b10f1006e00980f902ba0444010802500362a8423e40258016057404e8a9502ba004c2a180f915ee2a8403b889d03220b62010c11102ba004c2a180f910be006c57b8aa100ee21847d982d880372a540ae4013803603b407c80250afe15e42b8862300260e042f48021113a22ac7de889e8043002c2b880130702006c2bf862310e2218c30580f9004a15e42b885e9231e3a12009c571003615fc31180ed01f205741dc80130042027c5ce897d01de0274065800b10e2218c22780fd02c2182c746800108f6125c1988375176205ba065c0ed013a004c010801b01de15c42bf862301e5027e2b8801b0afe188c076815d0772008404f8b331d2201dc04e80cb01e722ac44f90d910bd032e07c800b247a215a04fc571003615fc311809f0016006c07683b90026008407781f310c603cc654409f81da15c400d857f0c4622ac44f860b03e6371a00dc10908c200940ae8a9901da01dc07c8109002615e400d82d902ea0654231845f013a07cc912809f1952370c62a81150196463a0cac44502e9032e00580cb10f105d6076815d0a82009454c80f9021215e42b8845f08c641242f481f3018a370c8c7800b096103b607681eb011200042bf85710c5646640ba88cf10da22dc30880d519c905d60ae83b9005e2a3c13a40ed83d60224000815d002600840ba80ed027620d4467886d06de145a0bac15d0afe15c42a0852681f300940ba80f9119905d60f58174826b04d4852419386d605e61758e7682eb0094437800b1151057645c800b1fee22bc45c80f91fee022400085670be20094084857f0af215c42318467116e189c8cc85e91162183c06a8cde823f105c87e831481f33fdc55b85f0804b254c012810908c6009408483b901f21b640ae811f0016218c4fd8e4f0782119c430411f877203e48dd811f02ea0b620aec3b901f246ec08f82d902ba05d642f88a31d3e1f8c76388af10f204242a78f2f070e45445b3884c82bb009408486d90016218c4fd8e9f0fd2201c0ae868f1eee18bc3248d3f00020b3423388590bae21820aec02502622c9207cc1090a9e2d9c0ae811f05b2289c012810908ce05e407c813102ea21e442680cb10bd05e616c8109077a0eec22e862f0326002c430886302f221c20c9c89f113a22ac0bcc61b0aad05d62b8857f0c46002c431907310e105760f6811f956e0092088c8af001621da012c5390762009403bc84d0016212a012c539013a01dc08f815702ba009400d80130042021426b885f022205e40c981750fce3e6c42b817d0336135442c419382f214e404e8077023e055c0ae80250036004c010808507622a4c0f48863077215fc2b88f4910e2188c30581b51b8905e629c809d00ee047c0ab815d004a006c0098021010a0ec408483b90afe15c433b887102f22a4c43186230c1607a46da846506c505e629c809d00ee047c33b801b00260ec408481f302ea1fa4403817908be027c905886082f321c443190a50c5e08320aec3b91309047e0ab83b9001605744c288a2813b20ec005883c80ef14e41d88109002600942bc8571003601dc04e811f10be21641908075032a3e6c3f3817513a611940bb88610bda0e320bac2d9144e3a5a08fc01b00260ec403b809d0a72002c4438075023d01de29c83b10212153c00984810776006c03b806f013e13cc23282d9144e13742ac87e71f36065c0bc83c680ef14e403b800b151a047e08f82d9144e05d443c411f8a720ec408483b9002600944e9846502ee227461b846116b901de29c83b103d20ec408483b900260094010801b00ee274c230846502ee021443190a310c101de29c83b102120ee416c8a270ab61f9c7cd82730026009403b872f186a05e44158176822314e41d88013004a04440bb81d30016212c0c981f3023e212c41d80130036027416e920f10b1047e0e9800b0762212c012801b00260444175883b0a7205dc0c98a2705b2156c3f488070fde1cdc0f9800102120ef41dd85330f1e047c07c80d308ba218c3178b930c8e027c1458c468a67074c00583b1109600940098111107614e40bb819302120ee4037807704e72184279845f04e5064e41d8013004203b4000857f0ae200bc549862710c614cc13a860f01a60b741278345191a33440c98c2c83a704441d88013004a05dc01080ed0a72000441e884d10be228c067815d03a512c641e884d114e22742588e9a8b0b0a1c6f441118afe15c41dc91bb0c4a14e41d889d30e2607cc44881108a73)) (q (ReplayFast.packedGroup 6 0x2220cbc2eb1b9903d6044847b011203d42ff927f0b4e469c0f58197085e0b5c7e0419785d6022407a85ff24fe16a42d391a701e6171c5e1800f003a07840bb819683d70d0417e416981120d0410d40f581120bac0798ea501120bac23d80f319ae08541688169195103ce0448a2d05d603d4079842305a2159c1da40f3955a02240ae82eb011228b409c80f501e505761758de481eb03d40448ead05d60cda07ac0890afe28b407a83a3075a0b44556822702b903ce07983b283ab15d42b581d483b72e7c5c282871729065e0cb8d3080630fac1cc80310fe5075627483b8801300240ff4197a3ea0a140ea418b842a2d6a036c4c1097a121403640f985ce03e20bfc2791709033e2d5804d0435032e06581db019e02240c5817f011200bc2f983f30b15062e06581db01120d0409e82d68197076c0678089005e07ac0c583ad0195062e0cb818a87e702247f9847a83d702240f5802f19ad07ae044847b0a7e076c9008fb083b702240178dcd011207ac516417f82fe28b2067c089063e033c1f981db14590fce0678089005e3732179cc03169a0a145d740cf863e033c0f3843102fd033e34f8089005e18dc23d857f1fe60bcc2e592250bd2152423285ff021a28b4067867281f3320463f82791909033e51683f3019e035449d891301f2041468643f3872e19d448188f9120a0fcc041467581fe349a179c0890c6e28b4017867524020bca33ac089197e19d404442f3811218dc23d831f145a14fc017854d0976132c379851b011207fc17945fd88f617f468185a724fd18de044802f0c6d1a0e017853f1705016600780588bb328b45a285d911c5065e0cb8cd1050a37b233ec28119c919d6179867381f23302179c2f30111038608980e08cd3111451642cf9c920b3c66640ef81de36a216cc2d920b2009a332c23b176d197e6d48dc7050e3562310c4150712041431081df222612b4817427b84f61b1a1bbc33106ed0ee628683b88c9b18ac4f64647a00e48da1bfc03d217907461bf81d086030d1c180416b809205aa1bac33106e9130e1978382879b09641e6436389860d8a1cdc50d07350a9e75282a6855f3ea4157414d97a22f641408be2814b02940868407029a30ba036c06d004d10ce1178bd6829b0534219458b8b16191c6ea82871c45191e13c82811bd919066398c7b0dba31da31bca2d01d918ce191832112bd0e4e1c981008c570e4c1c481008c5332546c082851a95189e1548364888f111c00044d98cee1362312c33105f5188676387e30ebe1f1c8c084a5212d05be1a8816e81470f9c05144579c3a396415a8e0482bb05746bd44418a9e115a21bc441086d187e6e48d7b056a35a230dc34905961ae230cc2eb1d491816387867905f90dee20b826f05b100061bd800083a30744000438d871a00021bbc37700010d5631b800084ef0d540004089811200020c1c277030507fe13b81fe83ef09dc0fb45f184ee19322f6c277163917a613b8f7e8bcb09dc868426b84ee09aa229c4530001053e0a78000844b089400040a7814e00021b6c36d00010b8617080008b9f3bbc0004103820600022e3c2771db9165e13b8ab08b2b456c000458784ee27c207ac27701e915fe13b86048af309dc6e745719eaa000205ec0bd000115be13b889a8acf09dc479455b84ee45822a4c2771e2d150613b90f8868b09dc1a2439b84ee0e6a29cc7d3000114ce13b9148888f09dc223452784ee15ba289c27723cd137613b8c5689ab2d2c00044b184ee1c52251c2771641128613b911a892f09dc76644818c32000214ec29d0001085e10b800085470a8c000437f86fe000214ac29500010a6e14d800085330a6400040eb81d6000214bc29700010a3e147800085270a4c000429185220002138c271000103960728000841f083c000421b84ee086a16ac27705a90b5e13b82d688f709dc314445184ee18aa157c2af0001113e30f800084230844000421984320002153c2a70001108613b8624859b0b3400040e381c60002073c0e7000109be137800087070e0c000440d8e6600021dec62100010eee5e780008027004c000416782ce3af4000437586ea0002074c0e900010e2e1c5841687730d3435e43b185da0bbc25043a9811200041bc80c5042a37321cfc3a706b9085610a82f91195085610a80891d9a1e342d5821b009a128c007842306f200040f08edd073d08560448ecd0f1a16ac10d804d0946108c1bc80010d9a078410a83a9074e45a210ac0890f1a16ac10a43a99a62075413f8d731a5a12246bc439fa086219c2068ba286f7083c19782fa8027004c1bd438d802611421bbc01306ed0e160098512822f004c08b40dd802603721c0c0131ae90896009822486eb004c2e3436d80261e121b1c013073d0d5e00983a88207004c081434d80263e5a196c01306990b76009854885b3004c41442cb8026205a154c0131ded09d6009863284e7004c365423980263dd2118c0130ce508ae0099004841b004c75f420980263b020fdc0130b0d009e009802682ff11c40f584690c7a07ec168883503ce00bc0bf8f4908de480c09e814304123d242f78089000236fc6db8c51194a0fac06a8a6915c1082662a9203205a36ec1f5863115c905fe044817f08de18a20bfc46f03f607ac234863d03ce00bc044800102fe0dbc7f5417f95fa0d5c307817e83f7) (ReplayFast.packedGroup 6 0x125c03680f5847e0c6a036c005092e181c02881fd090a12fc0a6806d168202d40c68026809b146c28e808f17d900ce23682da800b147428d800505d600cc17c804d011203d4094812517ba4b2c0b5842902922d020b5cac702c3002c5004149852a0d92094c51b0a3a00cc175804d05f2142c0ed86f6824b03d4026812917a20a5c5f140f5809a0bac057c51d0a36023e1478364809b00cc17c82ed097a12cc5f680f508221d445f684b3097a00cc17682f901ea104412884bf0d7a0bac002808f009a0a2c1418bff180e2fd46008bd108521a8c7688a6f04662f02026cbed009a0bac60180af03063b445e840f58b4a0e6a057c03305da209a047c03305d62fb402682ed097e13045a2818317a23b4418d406d97b20a2c5f1404d80660134175800503fa12f4259808f015e05347fa80b5024a04dc0368411048a128a057c005097a12cc54d8411026e28b2047c033097a12cc067808f04a61d44208408f806612f4259808f0822310c6c6408f8066033c0fe8ceb048a05ac5f38bbd05822d8a019c2eb0a3a146c07a8149011e0bac0028033168205fc1458bd1234e2f8a019c149011e02bc01984b3097a10442d7800504a6058429b814516760a2c0f28b9e82c312cc25e80330822094c0a4808f000a058416b4183850209fc5a64161819605145cf828b1675052604780af05de13040198ebb05d600145ec85d9028a2e52047c2eb18120bac28e851b011e03d607a8364811f02bc17784c100663aec0028109051e0a5c5ea8b7717ba2f8c5a08c3f085207344ac403385d6147428d803303b602bc01987510b5e001425e84bf0be212c41218bbd0a822f9c2e48d37056a2f42019c0af0b5e0bac019834517b22f8c0a6828b01ea2d02019c0af05de16bc175800507ce0224107808f02522f4414780f517aa2ddc5ee8bd317c62d040e6803308521b3c4e389e10f520c8439e816282530bac103408f81122f6414d88ed17a2023c09f82da815f02bc08480f5800a2f1a057c3e70292001423f812915e612cc25e80f50822169417580af18222d4c603842903ca3072057c12908fe0bac0f084b3097a03d42088253000a0f9c0b0818301aa02ba0c1c2530b4a455c14e81e50db213745bd818317fd05861298b39169205848ab829d0db213740c1c69f0075058623f850b03c2146c37b8b4d033e282c0058ad4825312cc25e80f50822169400283e70336060c00284b3097a03d420885a502c2094c175812903ca035404480af851e02ba0cdc16105d604a45a981e501aa066c60741e596c20a7413f8bd081eb0f9c07a875102932fac5bb8bdd0cce1e8c3a5814917a5076e14b836481eb0bac002851b08fe142c37b80d50112076c00580f503ca067c56a8ac70306146c28582eb0dee11fc0058ad502c203440a18934833f11fc0cf86dd02522bca0f2cb4d180607345be41db800a0bac28d850b0dee11fc19c8af31416307c0cfc19f0852304436e8bfe833f2d1436e8b52833730445a986cf06ce05841478bd081ab146c28586f701aa067c0948c0f03360a2c5a9419f88fe2bcc50586710c220dac60140d58a36142c37b847f01ea066c0f080d515e5066e0948c0f0516060e59c84891691035623f800b01aa2b541b78b448187030c01340f596fe2d4c0e68c06815f2f44057814505b502be1f3808f96762e7c5cc8b9516e602b40e68368800b03d4235845f08da0f9c28c84bd097e142c25982eb011e112c2d580af08221d442f8817f0136090c5e88d3716b617240028ff30c7902be175818304a614dc0c580af17a209fc5aa41838b5605fc5e88d370bfe17842cb408f85d603d42368445011e128c12982c70299023e222804903360bac07a846d03fa121425e84b30822060c0a680b5011e009a0c1c2eb0a3612fc28584b3242a094437b8537033a30240cf83430306325a0cfc47f183e2fec60c8c2506721a8c36e8b0c83370bac07a846d08fe121425e84b3009a05dc0cd819f088a053454d841101360b5a0cfc19b17a20bb407a82f905d6146425e850b0966112c0bf85ab0ea20e6c208419b890a013423f817701ea11b428c84bd0a1612cc163844b019e34dc04d85e10821023e04788de82ff2d0413f8bd881eb146428580f508960a5c084c2eb033d03d614a82a3033d00160f98b9908fe121402183cd02ee2e6c5b9858f000a03d414d8b8e81eb2e6421285190a16112c59d82eb052e2e545e881cd0789001600282eb01e711fc59d8b95051609fc5cf8bd1171e16ac18e88ed238a2c7c5ac811501e6094c29b40f3963e2e6425e84b3173610441f582b8800b03cc02482c7000a12845e885ab16b22e3c08482b3171103ce17580f501e605fc5ca40f583b600161638005173d03ce5568bd0815f0224057875119ad032e175808901e6032c75280cb01ea0eac1cf40cb8bfe080407a80890336079c06581e5121611ec293857f24fe08c4941832d075a0ea20f2c19b03ca14fc044854d01e609e65aa81fe8197469c06541e5833617fc07a80f3011211442d585a70b522e940f081e509a60c120f2c19b0bfe022422885a70b522e9407a81e5233e171a0cdc5ff01ea03cc044819b06f20eac22885ab032d07ae5db8bb90a49066e0f580f3234e066c044847b1fe615fc8e285fd1e3e2bfa0f5c5ff03d649fc04441eb83d603d41bc85ab01e605140cd41eb88f6)))) (q (q (q (ReplayFast.packedGroup 6 0x264a168c2d106660d6c4c7836d04490b461bd8f5a842b135c29884c2803719dc286801a83e719dc1a4801a83e301c47fb8abe838b01c40e241eb80e207ca0f3c071159e002c2aa41e598d60ce20efc2390d7104ce038813283af01c408981f0836b01c416a409f828a027a0d8c20d05520e341be405780ae01c40058039121e136c2ae87e31d8e36340b280c70c560b6c07d923d2256077c4b184ff095e24a41f189f680af01c40f78edf0712002c26d8057139a3f4c55d82e480af062400580950002029c3f081570ca60b42018c0570061032e0cb83e90b5e18640ed819f0bfe15143758bed0af102660e68b3a81132ce41428b7480e316fc06581b1075a01c40448197019606c41d6807101120b745568098836306c40658071011210841a082d6836302640388089155a079a0aec1b103d60da204cc0710196022404c815c8197032c038808903ca01c404481d7019606d20d8c3670099032e0388089019608540d882fc8197032c2a28071009a0fa404482fb06cf07fc0f58366842b085417dcaad07150b7614a85851cad085603882f30111075e05a85e505f506d6044807101d9062e35c86bf0d2208e2038c1b5042a075c16e818b011201c40ed41d783ae022210ac2dd0112108c163823101120b7416b41d7882e0e9c30c41b5836a0b7410a84510a2d06d616e80890bda15b40da848303ae0e8c20b448381120b742118b3e88a30224654828b04fe371c5ad8d7a874b05e418d864306f10b2e6728d25022a31da0b7c2cb069a05ba175c3a505163a020b5c2eb02d50536175814c81f30bac07c443185d615a206ac2eb01a910be175897480d70bac03540af85d602ba021c2eb008510861758628881b0bac320440985d61b821f9c2eb0c4d0f96175901a80370bac00d42bf85d60afa03bc2eb00ed004e175801287c70bac288435585d60d521ebc2eb0b9909de1758276879b0bac25d43c785d60f92126c2eb04990b8e17582e2878b0bac3c3436d85d60db21dcc2eb0a410ed61758cd482cf0bac0b343b385d6445205ec2eb01790ebe1758538855f0bac157408785d6021a1d5c2eb18b90a9e17582a684130bac10443a985d6345a1d2c2eb1cdd0e861758da0873f0bac37a439b85d639121ccc2eb1ce50de61758e7886eb0bac68d42ad85d60ab21b9c2eb1a9d0096175802486d30bac605436785d630221b0c2eb06c10d961758e4086bb0bac64d434585d634221a1c2eb1ac50cf61758c4686730bac632433785d63462196c2eb1c510c9e1758d0a863b0bac67b431b85d639d2135c2eb1a39078617581e11d6d03be3518e36809b0bac02680ef07750136175804d04d60e941ae426b809a151418d8fb107760bac17d835d074e09aa04cc3ad05d603ba026c2eb009a0eec2228cd6809b0bac01282ad07760134175809886370bac24683ba813302641dd402b85d600aa179c2eb19ad0b9e17389e9064e2552173c00b0c6500c611a803085a31ffc506422f8b2208bc77e42cf881246e48d492c50bdd0ae618686af0d6a0caa13cc2eb06e507ae1758cd70b8e02fc29985450d9a07ac1428b5704f10ade66e827f1c5d0a8e718827f19c1002601985ab0012067a14dc2eb18e50a561758e48850f0bac707408f8392023a141c2eb0b86204c2c982ac85030f9c24c4149829228b423d8ca284d70bac17c8dcd05d60be419b424385d6368a118c2eb0a3d081e17586f083ef0bac179828705162cf20f3c2eb0cbd0796175848c81db0bac07641e183c238cc1458cc083c309fc33e41db85d60b3a0dcc145056d01b6036829c829b15cc2c08623029904e619e81388363169c0cfc5ff0841066e238846f07ad063632881fa8307094c8be417f86a24a8c0dc416b8c2a07dc33b861a82d30bac66c406b8b2a0ef431d406980d601a41e3414d83fa080401241498302002c13541398d2613bc35f412987c6132a092c2351a8d04666fd8dd1046a316a07ac27f1af503ce12f8118805f00bc24d40d596822f641428ba6815f18042fc8024808713dc19f8693075e062496091170c4a046c12180430be2017c1ba408f8116009a036c25305a9013609c81c48067147428d80331da20df2019c8270066093c175829b0092086c2b6851d0a3616e41b24033849e147428d82eb05da0bbc01983a106c900ce285851d08fe001476b851b0a32112c06a808e800b00145f6824f00650016002851d0a3602bc175804d03620d92026c00505d6013436c847f220616c425f84b308da3534202846b00da0be435e80f501e600aa036c0af0066001424b808909823aec0364033800a125c044847f0066440a07ac48308fe1a1461240f38dba307a057c4bf09820c6c11f8bec80db07cc5c7404d85d60014201804d05de11fc00285b1090612fc259806d0d7e1a12036c47f000a440c21e851b203501360028d4d000a01442d8804d02d211fc881806d092e0d1c12a846d19fe03cc23581f280db0014026847f2206146c2068405000a01442d8816908fe440c26084b319fe11b4235806d05da02bc0f781b6815f07cc5b98b1f16762e540e689cb121a01d44b0406d849e2fb2026c005097e1304026806d092e03d4002804d00da125c11483e708fe2fac5ea8bd317c6193c1ed817f17a234dc2da85e117be1a8c2c685db1dda1982036c51d0a3602bc0ed8be2809b001425f84c1009a) (ReplayFast.packedGroup 6 0x94c01885130afe09cc3a88471017e3e5417c8fe703d102fe0188a9e813f086c127801b03b2094c004809f03e211d40a285d30811026604f8477007200c401985130afe16ac13980890ea2016400480f4811301241f48586807300240a582f28013002401886cd155a0e7a004c031019e002401886cd019e03bc02c85330b8e02fc25a85ff038a06d4076809f028a0fa42bc8cbb098244b48cf803909b20764870849b0c622d441428bb28073467c04484d903b2026401c83a681db00c4150860123be1b342bc81c5006603b40fb811681db477c01886cd0c0215e4019809f00420a840ae8b60813f00c42a781c5013e1b3409e84630286016407686010af200cc0fb92011f2903b60e28131013e1b34299854f0062117425e81ff073d027e0e2813d038a06d40768253013d03b617981c50286119c0f8814508c63b640b040d388b212b2067c031068101b6036804c807707f4100804c8063060c062803b01da00ec0c1853f0a86151488180cf03f201641458269028a011c16b81eb01a6094c11f818f1d0a384c175803118ed09a60c180cf03f20164145803b1b8d07e60a1825105ad033e0c1803b018a076a01dc183018a1514067803b04d21d440fc4269832e03be0a181c4819f060c06285430a8a440c1d5819716c20bca01dc18300b20a14062803b032e0bcc62d91c51a0e04540238145197900ee0c1805904fe1bb406285450db209a407791a70afe186471b85030bd6094c34f83e7019e00ec69e4269a34e0ada077c183018a151407781f9a34e1862077c5ab0306016437680c50a8a2d8407782d701eb051407a40ef849e03ba0c1c54506ce28b46668367038903be0c180ef03b10736063852b0aa6155c3f187c30d2e05240e681f9028600aa0fcc3e30a560dbc16681e7169e182c23184ae839b031c29585570fc60f8c3e18697029207e47d3848306ce0a5423181cd095e35048568173091907e613482c3057a07e472d90ff1c0d09a66c6812f1a2509860ab8042847311a402341e383c6011a063cff7018d078627a81f0833708341f9418d84720d340c641619432315209fc2691c7e079a096c33305f904862e981d8822f016409f85168123236c0f8408f8122023a07cc36502f1016614a81c5052a04f42058059022e048202cc161053604b402c80f9022a011c14a8145053d04b60908295238a058402c81c5025a0a7a0b0c29502c2060608981c482c30a540b080468243016414a8121038905860a2835c80b305a414a829b02c206040cd806d00b20a540f0840b02620cda0f0c5ab03e20714098846d068a2d842a08327056a0dd20cdc29b030216ac0b08295022a011c0f08261028a066c0f8846d0a820d0c16082b30659066e14a804700b2066a130c18100da0a520f0c181052a2d6c28d8008830300ac14a818103e211c40e2418183020a540e28059052a066e0a2833c830307840b082950b4a094c16b866d050e0de4160851104d5058614a823f0369045e14a802b08de11ec9008f9280b3102c14a813d022e0164103811702f2183c306816080b3045c0bc860d0c1e01640b0c39b02c1016602c80510d020e848874121828a0a2202cc1170b5a00ac33b81d9055a0484238819b04c20162090c3b50ba6060208bc5210b5210f493f84bf0a3e112408b8527009e0f3c4c181f104c207642e981208a4f102c21e83a12261148625f85a9087a144c2bf827305c512fe21e847a872f0e5c00584be8a3f16a414a843d16c111262d48449087a0f4a224c3a10817071414a41178892102c23d857f0a4e144c1d08116882310440f844998932002c503418188e207c20b0c1610301146e29f802a874311c4015439b88de00aa1b2c36507350cf619e824307d60e821d4c2ef0cb90cde19b83eb07511446096851688570abc2d384ec828f051c21580468a170d2c28643658c860d9227fccf9022a327206ac2a717de03540ff44ed855e46cc15343df9ed23a6a168c3df03e1042616881088997174c232c46503e1011e7fb80470995064e306819289bb13b40f84245848a4a44157449b8936002c4dd44db82e60662269c34903b112264ac800b09110526504800b094501c6038814885cf01c4173406d80e201b2265c071126d031e03880c6814b01c4052419580e2065211ec0710479130e038864c861301c4184410180e20402174c07105d111f6038847c897f01c449242df80e20b7a203c071080d06060388180897701c45f841ef80e207ba258c07111410b6e03882da83db01c40f641e980e207a2257c071159112b60388ac0895301c456544a380e22b42250c0711319126e0388a38893301c4566448d80e22b5a244c0711315120e038899488a301c44f3442180e227821f1c07113d90eb603888ac874f01c44da43a380e22b6a1c2cb6f04c6079a092cd65047604920a9c15314c903d607a8ca88253061c1c240ef89960f3413f812901de0a8a002c47f000a3b5a04bc09703e10e76107832f06090e2e30c81db16b6065a1bdc3490315026e04d81f086db083c0f342b1a15a0ac454541d986da002c1ce407d838614b403e81d9095212b4350855886db01c47fb8adc86d311ac0f8436786ce05148bb43679b1a04f465443418d9a0e7a01cc07100710ce6107826885f70aac15385ab0c450a0e7c7828285cb0d240f342d587123de20f8c1f10016)) (q (ReplayFast.packedGroup 6 0x4b1433d82ed1e4d000e10781e70bae07f4106820f03ce109463a8e6300f201cc03d80e919c2000c393873b02c6351417682f902e639a40ea828880bb083c29185b100a206fc0f380050da607f410685d707d20184476826f06b6028c02e83fb04f2392a030c20f0b6201440df81fd041a0fa4002822b04360284275869d00c108ae074814302ab10f415540a38146009c115815481c302d4070403180621e4a186c03109890c260188e4281ff00c407f43078062138a179c0310c590ba601882e8834b00c40d242df80620b7a178c0311b110bae018837082c700c40b140858062021206bc03101ad037e01880de800700c400142e780622812171c03114190b8601883e285b700c450942d980620e9a163c25b058d0b5e0f482ae859b078427581be858f06b410d4093868e0b1a046c09301190b1e04d833880370d2c00d408d811a009a161c01f0022479403b4245830e09120ccc19902823d0a088ccb502223c42160c23f08210a5e1f58ca0833f16ac0cf8296857b10f403f42b78b7605d2158c25f03d10a8e7fb863c85430dbc1b58450850b145c2cf85a1050909ee018827a853f00c4210428b816a4792144c03105cd0a1e28b82859b8e09fe36e8dca84fb0c1c20b42798062130a043c30f060e0c3428a808707fe14741b04261818a07fa064c2610baa032213ac69b0aa20b62139c7490f6a0fd2134c045037109863ee8f9b0d5507ce0f981e684a713ac26d424f8b5a06fa122c11f0999044e089897e8143044c05041078226041a11fc1130bb9071608981c4845b044c23b410b8226042a10dc11319dd07be08981ee83d3044c16d4159822607a2023c159008d01360268046812f025c02340e981d2011a109c463008d04be0978046827704ec0234145828a011a098c131008d04f609e8046825704ac02341418282011a0a1c143008d04de09b804684170b3402340e381c6011a073c0e7008d07fe29a90ea824b01bc09241f980120e2a0b7c50b02dd07de30e816883e309143fa41038012040a0f5c0090ae1067e004819e80d7002403541dd838e0f920e8c00908f5073600481d0838f00241de40a187ce02820e2c3e708f1070e1f383d2837f0f9c1ec41b987ce0f520c1c3e70bdd05ae20181f082bb10140f8415b879607c20acc46d03e1053e1fc81f082970ff40f84139881e07c2094c40103e1023604681f08127024c0f8412789ce07c208fc3e103e1046627981f080171284005895a822f12bc0058a0281b30364241410d8962002c432409d813a0eb207ac00905c1004e004801281ab002408183b281330464116823b02b101c613a924a806303440058031013e3fdc038803101aa0cfc8ec809901ea0c240ab865681eb01c406a91d901323a7c3f18ec7067e1a4c086804701f609f206ac071066203d41c3803101aa011c0f780fb023e340206ac0d503b2031c0388189021a2ad40ab8b2b02e6026207ac1d90ff61f8c76380f50386077407d804708ce043606a800b039a07c206ac07106623fdc03880f500160354086804708c612ec24f8467091a0ac40f8410d81aa07643fd87e31d8e002403880fb171a0e1c1bb40d58a5a01c40e1803101aa011c0f780fb037e071c36840d59fee002403880f508c6053c00584af00e203d4246804d04c242b2038c031001601c40ec847d008e03542db80ed9fee120a06ac0310016027a038c03100163fdc1d183331fee002c19d848301323e9c1058a3080633fdc0388101006211a4005804701da035424140ed8012002c0768376806300c40a4407180e211a407ac031001603be7fb84a280e301c4068cff702010296798810080e30294023800b00e20cc479880d101db0e1c1af8461095d034620b9001062a0ee487e90ff08b901c605281e9008e03ec0e1800b08c203b406880ef00e20cbc00081571ffa1d3476390b904fa1a6c24140ef85b633cc1a78c9481db122406ac6fb08c9029602380c70062002c24d84070a96070c06a84a901de0dbc07684a103d242e4283875b0ca61b6c09380a7095a11ac05240ed806203b2077c031021a002c203831d0c8e052206ac0310016035425080ed9e62052206ac4e50a76063c0f48562819f00241dd40cb88be07c203ec39702b500c67fb807d0062040203ecff700fa002c1d140bf8bce07c204fcff707450266005848c811307c4238804680fb022403e847103e23fdc318910d0f86200423981e72536002c24188b302010226023875500f901a6034822680fb01f4044809588de011a044c07d08d607c451486ad03b2172c2eb813903cd01f67fb800b095d01b600b812880b30254023404d88ce07c2018c631020a01f2004c031068200240268668801301b4004805880db013403682c700da00c404491a7068102260048031011101b60048619009a00243348230809b0134004861900da002402680cf0062469c044c0cb1f49013609d804c80db002413c80ce80b300c406a80ce809b00246c6403b89fe312201cc43d05e100ce63b83eb1d0100260e28033001206e2019c039006611b40e2403983e20024019804d0ea2016401d806d007205ac0ec85d302960a8a01cc06d007207c40048033009a079c21185d7081101b6004806d006500e60a281c4806700e40198213036900ce01c85ab006600c4289857f04e6022404c809f05c600e42d5821b049e) (ReplayFast.packedGroup 6 0x81c02e80c700de45bc3d78004808b137c1df8653016a441406387e722dd009605181d9002e00a400183bf008a009421e835507a2017432982a5019e07642e991050fce137c063802b22de1b7c3018ba880bb07642e98207018e00ac8d0818304ba0c12012c0450096028c0148003047e0094157820b03060184103805c80c307642e984df077e194c2d682a5220a070c3f38681018e45bc0c84025805247fc2a780450096009400185a90526070c030814708fe1b342a180c10a4a1a041e240258146076426f8063002e000c1df802500960ab430382a50ba6194c325880b100a1ed43ee83ed060a12ac18f8fba804b055401282ad027a10fc8f240a3802e000c054800d00960114066843d06aa00040f381e90bae04c418180a319fa02ec0558ca0814707c405140cd81520114025800d002e00a4001823f02c6082c0f385d7019a356c0e1856b044e3592066c003002e03320b1c2af0b5201844c181c281fb16b418140cd8cf60c0a054c003002e03341814063802e000c00a800f0152055403180e3055e082c0a181e70bae02ec2d181f1030642340df80fd0d663fea05dcca11aa60bac6de4063801e055400a80170052000c029823f087e0ab405d81e902c60ac4031416380c6044c0bf815ba2a60762031cd0118aa045465440178006013c0aa8063002e058c21f815a82c7018c00b804f02aa00a4001823f01c6056e13782ac80c7013c21d84950371005e0148017047e013c00b807f0ad606e4248908d0502055486e8029000611fc8ff854f00c611fc06382af026e04fc1c28163069207640ad802a82c701a402e40638416050c0f3805d0bae01a46b240178502013c0aa90dd018e00a4001843f086a0d5400b820b0286079c2eb8281005646842d181750b82159200bc1c50a9e0ab40f4816308b600b4031801700b6059c1ac86ff04f236c20b3c4b308fe44b40bb4163a1ba07a406384d5058e09741a4824d03b2056e2e991a080a7000c1aa805282ab16a415e412381560692051c6b301f900a601483bf0146181c2d481c700fe070c02789831e0e076432982a4816b16b4067807e81471a0c0144053855e0094025828a805302d4014809503d2014c0638029087a10fc2308003055a028c36e8201024607640aa85a30bbe09c40c6415589de0804138837a82470efc2e991af100a1924317924b072d033633d824e81473fdc1cb8ec8805302d40638003077e0334025804f005208e4105813103ce175c051860b0c96200c3dd8f5921d2194c78381c31ab616242d48122805302d40f480cd02aa16b40e18653009e031c1df802903b246bc3de882f21d2111c08b4155819a013c1ce40cd816a000c03f856d0b5216b406682ad04de055416981e882ab000c03f85a9019a014c06385ad0b12423405a805f041604c40f385d702461b746e0412399be37e41868d1e81f3175c2e980d389a6079a066c07f0b5a16a484680b500a604f42b9856d0ad6031c06691a103be0482066c0c72342174c26981e8816b000c1aa80610b52168c1578025009602d48f2823900be04dc1c290850b05018603f804b09d9014e0638003077e014c04a823900c201fc0e1804b0a7613940b3820b03ce175c051860b0246490a051c5d701a6298c0ca4061800616a42d181790c16034c030820b03ce00842eb863107310186157802501f204dc842838480bf04ec0a282af0b5213b2029c0a302aa014c17b805f0536018403f800d001e012c0b48115226e09aa030c56b0ada16a42d180cd0749017e2b0855f2352123c12d85ad079a0182029c0030146056c8d480451aae01fc29d85ad201a044c029805f06e6090c219834282b7031c0518155057e056c0bc860b091213c4020415b8b5201fc006800f009644dc126415583ce175c03c829b23521272051c4611fee18f41cb8378806b00d4046d0ef01bd018635c81d880a3088411181b08007000c88180512382094a028c00300a20cec88140518006440c107806103ce07641448051228614ec1d4848b010317547344051841e079c14480030102031c030805103ae0a746cf8dc70a2e0bbc13f4051a20616c4028807f024e3a72030c0030b62014403f8061011902860f68d8c811b083c0f382891b3e02240f640618006440c04082ef05da3c1c0f680c71b1a0a74143405d80e600aa002c3f1094a0fda001c20f000607a402e400380c207f402881c9000a0fa400180a3004e061c10780a10b620b3402e81e7087e0554138808d02b609141a681d909fa415a046c1e703fa069c04682cf20a5028e0e580e504de10e415540a18b62014416681fd004e061c051808d037e02843dc40a3836e0bb40de40618146018402e8003041e056c1b481d682b7079c02885b1037e01e42eb8c67087a060c634841b0cf6079406340a380ba083c0f4406180ba083c10d815c80bb000c10783e900a216c400281fd03ce10f4023843b086a084c04a805d037e175c292841b0552031c03081ed014619ec1eb807b07860bc429585048147060c6e140a185de0bb47c6406180a216c41668187201a05cc17781ba80bb05040a18d8c8007000c0ad85b103fa083436686d7041e10f4094816b06d20574015805d00c201ce0f380c703b217548d040618a46143c0fe8363033901760fe82ef03163802001c05d041e16c402881bf03fa083400185bd0306))) (q (q (ReplayFast.packedGroup 6 0x11c10c80168033468418d40178076013c00b80cb0039005e0308017011a031c0278019008e00ec01a845b005a016c0328d8d012a01246e386091ab2372462a830b1ad1012601d8d8d0526018a01ac061009e011c002803b013207a404a8035052602a40248c7d19260acc648824904960a5c6144049845200ec21280531a9233b4024824901e1014e01b859d03ea09ec3b68cf10e52014a054c2290076109467d8c9f1aa235cc08a827b1896174412f8db2806b018404c8095007607a4114804f008e00142128ca9015233ec6da8d51015600d47ff40a9807607a4114804f008e1094051c0371ab2340403b81f4812b011c002829d051e18ec06d809480c3013c01d801da3d203fc6804017808e00ec00a800f003a007c20e806123d2005a030c01f001e00540278047000a00ec21282a904de02640f48229012a18ec14e8dbb195235640308d7a812b00ec2a7809903d208a40238095009e011c0028425053a10dc59d8b9917a201845c24099809e363204ac20f05590236023800500d5021e0238005007610948f480ff19da214467d407d872e1fda037c047000a00ec2128397038a18f474188511bfd013e01d81ef003300ec23080191fee00fe1cb863d19ce31e408a91e91a4d00662308369007601bc02786070032079c2eb864b10161cd407f811c8033013c0e380470902181c037846106d214f401d803f0032021c0ec84df0ba62d0c32580ef0016202c1928272807f3f640d381af01fe47a4689829d007d013e01d808d03ce0da42eb807d09e214f40238005089614642a68fd90346013c0f48e54811b01f402380050a7a448c230803b011a022c085807f81fe01fa03ec3690076086c046853d08c201f2046c25904be0aba043cff709de0d341cb863d01e6396a03fc2a300fd01f60ac80ff00fa158c69084ef024101fe6928d210c86349a00cc0190022044a03ec05b0226003c085407781560232030c59d04f5014e05580de801b003414d404fa02e05d2025cc311a1e0fac6884049987633b408a8c8e808f00ec0c0804b009e012430c804f0092011c0ed404f85ba11140cb404b8096011c01d80e103b5011e023803b088a156c9284047808e012e30c84450461011e2b781f8807700ec1098ff700f900ee023804f009600ec2eb836c807700ec0a28e5480970254023803b0282051409f821302760abc0e380f90c0e012a027c13b028a07e201dc2130076181c2e58095008e071c025c0c70c96202c7c091b70932298c101403b807600140748213008e025431d804b0286082c0c181e703ba00ac063804f00420ada027d10b072e3a2c36f850505b5012e01d800501d218ec1098047055e0aac1db820f030600e688580388077172c1098047012a0024063860d0c96200440587c31f0246dc24c82a107ba18c422684fb0a0100e61cb8e5a805307642ea831a802f09bc15480c2801b09ac08a8168800b0014006846505460014094800d002e00ec2b1850f24560014094800d002e00a401d906708ca0da401c403b82b2022201cc39705e63a2a014c005001a022400b81590c0e00a4002800d011211940ae91e900ed00a6002800d01120da4094800300a600a42d4854d09da012c1ed91e5016614ec37c4029800a00340448017025200960ac9066802f001400680890a9a05ac0a7815d0252000c00b81e703d22dbc0148e3e802f0034002808908ca0da40b5814f02ba04a400b834703b247a407f81890376013c36083cd25a600e4774842f0042031c18b8ec4802f15347fb83970c7a47a407f8b6d16c900360028017004a079c006815d025207bc020400d80fe00140ae816b004a079c001806104ca005c8a1800d00a6021c6d68dab0c8636bc141803b0522105a043c01722860e44043854f23be0e5c5d04087800a05740b5802503ce000c0308265029e04a41888313099a121423f8cab000101fe002815d02d600940f3800300c2099400b800d00fe450c1c382210c561f240a7812924961b4c141827704ea012c10f8395049901fe10e809f01da3a6c3f187ef0ef61cdc16c8279215e03ec06282ad058a492a030c02500bf0cbc0f3405d881a07dc08a838e801b0014303801702ba01741ed8039001a003c016807f24a101762d4800500ba10f40a78061010e188c00b805f093e450a043c5f9083d017e0308005002e017c0ae860700ed01fe0f780778b9e315408a8d0080c300140ae816b00ba005c02f81e9000610f422a806104ca1cfc14983472286187a031c1ef0c3d01860f4854f0b52000c123806500c6018405c802c80c7124c24a830480c311fc5e2405f800a11fc02e816b029e057409480030a9e0e141ff813e80bb005c21e822c804b00140b5815d000602640018005025205740a7816b004900a61ff8bdf174e08ec5934025839e109c1ff8c190cca2cd200bc029000a05740b58017000600940f380459aca049461e4029804a00140b5814f02ba04a40018087039e079a012c00502ba000c0b5820b2175005e001813b028a0014023805f025e01340b5815d055e01dc1538385210a040c1cb8e8718f237fc693812319cd00160018005002e04ec0a282af06aa16a40e18bc300bd005e002802903dd001600b8003004a001407e807e800b00940aa80a3002e00a4001843b06aa00140ec834105d2031a002c15503b2174c26f83bf008a) (ReplayFast.packedGroup 6 0x19fc008801308ca00aa009c0010082003c063801b03b2127c043852f05c5004659780110136069c04c83ef00e1004601786070a7e00442bd87c91bb62384232810c8023004c06a86350221003e010800101660d1c229800100420d1c36c80b3041e00440208087004a003c2ba856d0afa0e3410481cb011e13c40cd81870376055c03681c105c604044bd912b02921d6c6d38464801f02cc010820f00020d1c00781d30db202cc010820f0022016c0008347004a021c305804109e20054156826f011e18ac165801f00590056000808701660084031805b004a182c02084f1052201d40e580b701620df4287807d08ba001423284c7172e178c0ec918305c5003e36c80b30042083c008806300b60094043860b007a019c1488075002a003c058819b063201f61cb80ff1a4501d6059802100020d1c229808c80cf000404386d9007a07240598021041e004402d8347004a182c02084f1055a09bc047862b00ce114c0134067807a0d1c00fc3291cfa019c16540118ae6007c00882010b02023401e82ac80c70094031857b0b0218e2031c0870c161b64012802101662c6c01f862f214a200c2bb80010082018c03a81fb0b763a1203acb1b041e182c2ba8271017a03140ff8653060202340e5820880c73d643dd8577163618f410783470c16172c26581d90c2e018c2ba80bd018a416c0ff406383f605bc2e1865304ca43a404d83c105c5016e0598021041e000401280870c161b64020805b1cb602bc72b8b1b0079016e059820f068e0e5c02d85cb0996024c09f81d90c2e021440a82e280b702cc107860b0db2192c401805b0ca6098403e405b8166029a012cf31000100860f4808b00820004278854d004202cc349833f0312072434684530c0a0422010c1e703b20c8c03f4001812a00042e580b300423fdc01280c700b6018c08087cd1d8e0b52031c2f5042a0b8a02dc1e700423fdc02d867b05c6135c315807506423fdc19a817d0201016e02080210002172c277870c804b008481480408043008402081d90002174c26e80248043076402d8021018d016e063800103b217540f38325065e39ac71e805b082e0e440ac81650725000605980950146031c03181d9064a02a4064864b03ce20140008eae81530764010c3250c1648ec010406381463fdc05480630c9502a64018eb51fee028c06380950166056405480a7042a19ec17140a3808240a404a8ff703b20c9491d8100812b3fdc06c407f80fe0564054407f80fe010405481af0352057a03fc1e91c7901060f7800d00fe0784054809b008101fe05480a3001a025416880b3000a363403f81d91fee18ac02b88c9064a05ea03fcdbb0d3e046405f807f1b8609241288d691ab208bc8b1837e8167002400e80c68123025400282d1012102a60f48d8c8147028c1c882da8147080c0f789f2810f3fdc043400d801a08fa04cc00d020d0256006822c811b00348f2408b801a0b0a043c00d022d0216006826880ff0034160407d801a10aa03cc00d09d901de00682fa80df00340a6406b801a0742032c00d0321018e00682f280c30034956405d801a288a02dc00d2425014e00691a4809f003488c4047801a451a01fc00d237900f60068622807700345794035801a1222011c00d053d00860068194803b00340e881928003055c00040179cba0a5436e8e56801b00ec01181e7008e00fc02781c5001a04e4010400d807e00ec01181e7008e033c027807d0aa200740e281e1007a003420884c9098e12f41958b6f0c7e0bbc01a400d807e00340238016809f032c006802303ce00ec03c803f008e005c6364047804607a401d401d804600ec0f480230076011c10d81e7003a075a023c02300760da40f481d68047008c01fc46100763fdc015d1e901fe0e5c31e8d268047014c0678023001a011c01f8445088603ac072803d00762e5c0b6834709f2009c045818703de00ac06381bd1b8e078436e815b009e372a029c0cf0046003402380c70452111401e803b084a450c28b8dc71b761b746e5820f1ab221441e4815b090e013e1428e011bb5008e01e882d007e003402380eb007a00ec0f7804f02a646740bb820f0692054417e867900a6044c01186b102c1014e01d81ef0452032c0434023890a008c01d800d08860d5c0e2404f8076003402381ef007e055c07580e506a213dc194816d004e021411e913d0a15012608f8410807f011c000403d808e001201ac00d003a031c2228034804300ec00e8020806b00ac72b86dd1cb900860f78d8c803b00ec1b4807918d9005e0998d8c801b003401d91e9002e00842d0800d008e113c00e8211055a15ac2c9803b08c207bc4274021802e0034023844f003a084415682af0ad6164c002806b018e00ec2d982b1050a019c37f803f08c207ba00ec047002e113c01d821905ad00360238005002e113c01d801d055e0084230806b018e01fc2d082b100ba0032010c047002e113c00e82af0076001403580c700421684158805d005500860238017089e0074157803b006a450c00281e9045218ec01e80cb01360784010806f24da104201ec047000a007400b844f055e00ec01a914303d208a421281c5083200f41a88eb3239e11743478b1a807b07642e98dfb19c2348473f8205007a01da01ac017008e001400e844f055e00ec21281e9045236ec0518ca8803b)) (q (ReplayFast.packedGroup 6 0x2401740018002001a019c3df007900c602b803c805f0004063402d821e00f2015c0870c4200f2014c663010d009e32a8086804b406401e40238cb200f2010c52f010d007e0418086803b3f8c043401ba15a021a00cc429010d005e1e08086802b14a40434013864600f2008c325007900361c4803c8007010404440019fee021c02080010c1604040068239029100060208011010e00040f6803d20c2231c2d086d9000606243498b8b09ee00741f481c9008619ac0b8822502360144418832b0a3a0822008c087007a1b64001801d0c16371c6cf8d8d02860a741058c551ab208dc0f3400f8a8e021a006c087020a4112003c0c71e920762000c1d9000e1b64006860b1cd6000402e808103cd0006003800d001e0074000820b1c7900360ec800f003a003436c860b064a0c8c00883c303ce082c02c8253014e013c72b40118002003e04f800d807a0764068801d1fee015a003c6d900070ccc007800d00020fa4001825d000e031c00a81d90306021c3058c1f1d1a196c7fb82e30022105c146804d072e3a2a008c127029603da006c00d0006172c00380c7002a0ccc011860b1d1a14d4325880b000a3e04017400f800e031c00a8016801b001c0638015002e001c00181b504ae097416e4003865e00340038003001e06d416e400f800a0032001c4970005003600380c7002a0034011860b0022004c0f38255001e286c00c8033024e0ec2007c013001e079a009c007018e003400a801b00261c3200dc229018e008c305807302f1004e08c85d7003100460098007018e0034011860b02f200540084013802a00340078229000e031c011860b0026096c00c8dfd1d0200cc8e5400f800e031c00680230c160054243801b1d1900360038015001a003c01083490002031c00e820b03b2196c01280270ba6007a013c001003a082c7294025818e076432d8f988043003c00a80c703ce0ccc0ec865b0055003e00a800d0606031c00e8001000e0054007820b0027005c063400f802a001c0f3800f00230ccc039400f801a031c0038015063e05e4305803b08fe2e94014806509d23e0c284800f256200d2007c1ad03420f1c21885c500250036063801d000e0054199820f03b2031c0f385d50031001e199800700d60a7400781d9041e415c0f3400780d600140078011000e01ac020820b1ca9001e0038011001e3952003c04700d60a4c010800f00220094020800700a60032012c59b0b3237da006c0251bee336c0068e2c804b009c6598dd9015a00dc0128edb01ad009e1bf87650eea38c4012c5f7056a0aec13680ad190e1ff465c401b86920b7a008c33303b2175402f40078082001c035820b03ce0a4c0078143028a09f4022400d815a00c2003c053001e0034035829900f21624020806b0532001c6638e511bc6164c1868d10801b0a9c006801b00220004007813b026e0582008c01b054e01ac006800101c6039c0078021018e04ec09b80890022046409381d90cb60594782401180de0124013818501410036010806b0c0e031c00a8011007e16a400680230a6a0ccc0ec802f0fca1fa43dd8807075e3cec20a804d01dd0036008803f0b520a9c0628607002a00340128023018e14d4010806b002a0ebc20a80ef005a0d2c23281d6805b031c16f87df174a075a008c0c7004614d415380c5001e00840358607002a00b400690c70f7610b41d783bf0826105407782d108ba119459480110822049c16f400d801a1eec40186451e76175c069400d804632b42168a1b077e2e94006402d80460a9c062802100d6181c063801501ce00b40aa80390f7632b450d87df174a03b404f84e1026900e601185350fca200c017847305c900b606380230a6a0134011806b0c0e03bc20a83af004b1eec863400f80a601842cf85f90bf600b4023800f004a0cbc02e402580720094026400f80c200b406285f90b02167c2e5802100a6181c0638015010e000429a864b1006202c3dd8f81085a0efc0078381005f076416f9187174a027a016c0610bf217fc2c0859f00a601ac016805d02ea0e04017829d03d2001402683971c6a339c6ff8e83015a1674018402f80a601842ff802d00ba167c0ba802100d6005403c82ed00063b540178ccd052a387c6a08e4f015a199c7679210805f00044208a1a805b095c12e82a68043008401681e7005e167c12b825d00f100be0178041800200f67fb82e0805f00b40f3802100d60054105802f000e01dc15385f90482115a017c0151d1100b61148015005a018402e85ff0bf2309c6128e8f1c6e0ae41a9402d802a0ccc015c1d90baa3a22012c34902e9008602380151cb9007e2fa8de710a2393200dc06b0009005619783330ca60c7c06381e703b2021c2ea84a70c163eb43254013848e01a2008c00d0121003e00082e0800f01ac0cf82931bd201ac14c80070526003c61581411929003e0358293000e0a640028cc507d608ec3098055190604bc64a400780d600440358293001e00140558013000e343c0978d828027067c03582930b9608ec2eb8b6f186201348e840078156001c2e5806b0526003c002801307d6012c0978c40802701ac0cf8293009a184c61881e723a2098a008c5910061003e2c8806b061a01ac149812b028233ca000c00f018e0004010834701ea008405980010082003c063801b041e0d1c04386530cde) (q (ReplayFast.packedGroup 4 0x347fb8008801b010411c800b801607b4020800f000e00040ec80111fee0c1c6c6820b001a04c413c81831a0201340198308801f00bc0038005237600bc003800b0d261b3433b8333025a14340e682ff042e467406e80a11da20fca006c00b000e000410581e70baa07b4002813d028604c46d98ca1189a33f400c807b15a60134184400b831e000604a80a50026000400683c30056002a006c00d093e00ba006c007001a010400d81e700b2082c007830909320074318801f0f96172c3cf877f05920874133831f0045003e00380150056003c17387e50fde134475a879f00460c7c1c1401b805e003400d802b001e1fbc3cf8149004a00d200dc041061212640148631003e08cc11a85d70baa025c0ec833f18dd004e003802f008200040268005012a004c01081d909ee46ec16d804105c6006c0ab81988043001c01882da80270104026854f004e13dc0ec801303ce001c27b81d90ba613ac267800500422ea400a9279101d0086003802f0082082c27b81d9097212dc25980170042360c32981b3035607aa009c013006e49e44cc4037901a1e7c0114027805e009c01acb5f03b1009e0038041009a0034013880d0f3e00940f381890d36492c1058bed0881009e2e992790c9100060018ff7008208e404a81e3000200260138148800f) (ReplayFast.packedGroup 1 0x800300150006017800b00020034003800903b23fdc002809d020205248dd817d05c6005c01681f28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29795 : (runProg 6 (evenMask 217) (s29795,get4 s29795 0) p29795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h56 h63 h64 h78 h79 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1874 104),Z6582,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2720 113),(R Z7502 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z165,(R (R Z4250 u63 63) u79 79),Z165,Z165⟩,⟨Z1104,Z5464,Z1104,Z1104⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6888,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2991 90),(R (R Z7829 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4759 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 (R Z1357 u89 89) 90),(R Z5846 u63 63),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u45 Z2309 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u43 Z525 43),Z4961,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1556 90),(R (R Z6230 u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2517 113),(R (R Z7334 u16 16) u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),(R Z5205 u79 79),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1931 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2780,Z7588,Z2780,Z2780⟩⟩,⟨⟨Z190,Z4562,Z190,Z190⟩,⟨Z1137,Z5492,Z1137,Z1137⟩,⟨Z2205,(R Z6927 u16 16),Z2205,Z2205⟩,Z3056⟩,⟨⟨Z380,(R Z4798 u63 63),Z380,Z380⟩,⟨Z1430,(R Z5968 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨Z594,(R Z5035 u63 63),Z594,Z594⟩,⟨Z1653,(R Z6284 u16 16),Z1653,Z1653⟩,⟨(R u113 Z2550 113),(R Z7363 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,(R Z5282 u79 79),Z1017,Z1017⟩,⟨(R u104 Z1983 104),(R (R Z6767 u16 16) u24 24),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R Z2839 u87 87),(R Z7655 u24 24),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4676,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1167 23),Z5761,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2234 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u104 Z397 104),Z4886,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1450 90),(R Z6054 u24 24),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2360 109),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩,⟨⟨Z618,(R (R Z5070 u78 78) u79 79),Z618,Z618⟩,⟨Z1742,Z6366,Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7390 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4156 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5373,Z1036,Z1036⟩,⟨(R u104 Z2077 104),(R (R Z6805 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2968 u26 26),(R (R (R Z7704 u64 64) u89 89) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z273,(R Z4732 u63 63),Z273,Z273⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5793,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2251 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z477,(R Z4919 u78 78),Z477,Z477⟩,⟨(R u93 (R Z1515 u89 89) 93),Z6120,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u104 Z2479 104),(R Z7310 u16 16),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3465⟩,⟨⟨Z820,(R Z5149 u78 78),Z820,Z820⟩,⟨(R u107 Z1819 107),(R Z6476 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R Z7425 u24 24),Z2664,Z2664⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z906,(R (R Z5177 u63 63) u78 78),Z906,Z906⟩,⟨Z1879,(R (R Z6598 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u56 Z2745 56),(R (R Z7530 u64 64) u128 128),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z173,(R Z4309 u63 63),Z173,Z173⟩,⟨Z1114,Z5473,Z1114,Z1114⟩,⟨Z2175,(R Z6901 u16 16),Z2175,Z2175⟩,⟨(R u43 Z3002 43),(R (R Z7848 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z348 u79 79),(R Z4763 u78 78),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u91 Z1392 91),Z5855,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2313 109),Z7086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5012,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u23 Z1580 23),(R Z6238 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2522,(R (R Z7340 u16 16) u24 24),Z2522,Z2522⟩,Z3582⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z989,(R Z5214 u79 79),Z989,Z989⟩,⟨Z1962,(R Z6715 u16 16),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z7602,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z194,Z4580,Z194,Z194⟩,⟨Z1143,(R Z5498 u63 63),Z1143,Z1143⟩,⟨(R u43 Z2214 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z385,Z4810,Z385,Z385⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5984 u24 24),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 Z2331 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3378⟩,⟨⟨Z603,(R Z5046 u63 63),Z603,Z603⟩,⟨Z1662,(R Z6304 u24 24),Z1662,Z1662⟩,⟨(R u113 Z2554 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4048 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z5295 u79 79),Z1021,Z1021⟩,⟨Z1988,(R Z6771 u16 16),Z1988,Z1988⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R (R Z7659 u24 24) u64 64) u128 128),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z251,(R Z4691 u63 63),Z251,Z251⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5767 u63 63),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2239 107),(R Z6978 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z406,(R Z4897 u63 63),Z406,Z406⟩,⟨(R u90 Z1454 90),Z6074,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3437⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,Z6412,Z1756,Z1756⟩,⟨Z2626,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4168 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1041,Z5382,Z1041,Z1041⟩,⟨(R u104 Z2084 104),(R Z6825 u24 24),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2973,(R (R Z7762 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨(R u90 Z1345 90),(R Z5810 u63 63),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2271 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z484 u26 26),(R Z4931 u79 79),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1533,Z6140,Z1533,Z1533⟩,⟨(R u49 Z2505 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3491⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R Z5154 u78 78),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1841,(R Z6484 u24 24),Z1841,Z1841⟩,⟨(R Z2675 u120 120),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5185 u78 78),Z922,Z922⟩,⟨Z1887,Z6646,Z1887,Z1887⟩,⟨Z2754,(R (R Z7560 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z181,Z4340,Z181,Z181⟩,⟨Z1124,(R Z5480 u63 63),Z1124,Z1124⟩,⟨Z2196,(R Z6918 u16 16),Z2196,Z2196⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4774 u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u91 Z1403 91),(R Z5862 u63 63),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2317 109),(R Z7113 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨Z573,Z5016,Z573,Z573⟩,⟨(R u93 (R u91 Z1611 91) 93),(R (R Z6248 u16 16) u24 24),(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u49 Z2526 49),(R (R Z7349 u16 16) u89 89),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z5220 u79 79),Z997,Z997⟩,⟨Z1968,(R Z6736 u24 24),Z1968,Z1968⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7626 u64 64) u128 128),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),Z5506,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2225 43),Z6937,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3092⟩,⟨⟨(R u104 Z389 104),Z4861,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z6016,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 Z2335 45),(R Z7179 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3394⟩,⟨⟨Z609,(R Z5055 u63 63),Z609,Z609⟩,⟨(R Z1673 u128 128),Z6336,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2558 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R (R Z5302 u63 63) u79 79),Z1027,Z1027⟩,⟨(R Z2020 u40 40),(R Z6776 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2942 u89 89),(R Z7679 u24 24),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z262,(R Z4705 u63 63),Z262,Z262⟩,⟨Z1244,(R Z5773 u63 63),Z1244,Z1244⟩,⟨(R u43 Z2243 43),Z6997,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z434 65),(R Z4905 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1459,Z6090,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3454⟩,⟨⟨(R Z693 u16 16),(R Z5094 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,(R (R Z6446 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u56 Z2640 56),(R (R Z7410 u64 64) u128 128),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3710⟩⟩,⟨⟨⟨Z149,(R Z4184 u78 78),Z149,Z149⟩,⟨(R u93 Z1077 93),(R Z5396 u63 63),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2093 104),Z6851,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u90 Z2982 90),Z7787,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z296,Z4746,Z296,Z296⟩,⟨(R u90 Z1349 90),Z5820,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2275 107),(R Z7055 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u90 Z499 90),(R (R Z4936 u63 63) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1540 u26 26) u29 29),(R (R Z6168 u64 64) u128 128),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u113 Z2509 113),(R Z7323 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨(R Z828 u79 79),(R Z5159 u78 78),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨(R Z1860 u40 40),(R Z6516 u89 89),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R Z2680 u120 120),Z7456,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z927 90),(R Z5199 u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1918 109),(R (R Z6686 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z7571 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z186,Z4553,Z186,Z186⟩,⟨Z1131,Z5485,Z1131,Z1131⟩,⟨Z2201,(R Z6922 u16 16),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4789,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u91 (R Z1409 u89 89) 91),(R Z5872 u63 63),(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u109 Z2322 109),Z7140,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩,⟨⟨(R Z588 u16 16),Z5024,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6266 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7357 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3979 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z5270 u79 79),Z1004,Z1004⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7633 u24 24) u89 89),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4640,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1163 23),Z5754,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2229 107),Z6954,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z393,(R Z4875 u63 63),Z393,Z393⟩,⟨(R u91 Z1446 91),Z6034,(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2339 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3412⟩,⟨⟨Z614,(R (R Z5065 u78 78) u79 79),Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6348 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7381 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4128 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R Z5310 u79 79),Z1031,Z1031⟩,⟨(R u104 Z2029 104),Z6784,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2957,(R Z7685 u24 24),Z2957,Z2957⟩⟩,⟨⟨Z269,Z4724,Z269,Z269⟩,⟨(R (R Z1251 u87 87) u120 120),Z5781,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2247 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3158⟩,⟨⟨Z460,(R Z4913 u78 78),Z460,Z460⟩,⟨(R u93 Z1506 93),(R Z6106 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R Z746 u16 16),(R Z5099 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R Z6458 u24 24),Z1781,Z1781⟩,⟨Z2648,Z7418,Z2648,Z2648⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R Z4216 u79 79),Z160,Z160⟩,⟨Z1100,Z5409,Z1100,Z1100⟩,⟨(R (R u104 Z2100 104) u120 120),(R (R Z6882 u64 64) u128 128),(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,⟨(R u90 Z2987 90),(R (R Z7795 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z300,(R (R Z4751 u78 78) u79 79),Z300,Z300⟩,⟨(R u90 Z1353 90),Z5835,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2294,(R Z7060 u16 16),Z2294,Z2294⟩,(R Z3210 u128 128)⟩,⟨⟨Z512,Z4956,Z512,Z512⟩,⟨(R u93 Z1549 93),(R Z6188 u24 24),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2513 113),(R Z7330 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5165 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1864 104),Z6560,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2708 113),Z7479,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R (R Z5171 u63 63) u78 78),Z883,Z883⟩,⟨(R u104 Z1875 104),Z6586,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2726 113),(R Z7507 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z166,(R (R Z4251 u63 63) u79 79),Z166,Z166⟩,⟨Z1105,Z5467,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6889 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2992 90),(R (R Z7831 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4760 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z5850,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u45 Z2310 45),(R Z7071 u89 89),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩,⟨⟨(R u43 Z530 43),Z4963,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1558 90),(R (R Z6232 u64 64) u128 128),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2518 113),(R (R Z7336 u16 16) u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R Z5206 u79 79),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1939,(R (R Z6708 u64 64) u128 128),Z1939,Z1939⟩,⟨(R Z2781 u120 120),Z7593,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z191,Z4568,Z191,Z191⟩,⟨Z1138,(R Z5493 u63 63),Z1138,Z1138⟩,⟨Z2206,(R Z6928 u16 16),Z2206,Z2206⟩,Z3067⟩,⟨⟨Z382,Z4804,Z382,Z382⟩,⟨Z1431,Z5972,Z1431,Z1431⟩,⟨(R u109 Z2327 109),Z7167,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨Z596,(R Z5041 u63 63),Z596,Z596⟩,⟨Z1656,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1656,Z1656⟩,⟨(R u113 Z2551 113),(R Z7365 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4045 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z5284 u63 63) u79 79),Z1018,Z1018⟩,⟨(R u104 Z1984 104),(R (R Z6768 u16 16) u89 89),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u56 Z2841 56),(R Z7656 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z244,Z4684,Z244,Z244⟩,⟨(R u23 Z1168 23),Z5762,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2236 107),(R Z6973 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3105⟩,⟨⟨(R u104 Z398 104),(R Z4888 u63 63),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u90 Z1451 90),Z6064,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2361 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5072 u63 63) u78 78) u79 79),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1746,Z6392,Z1746,Z1746⟩,⟨(R u113 Z2614 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4160 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,Z5374,Z1038,Z1038⟩,⟨(R u104 Z2079 104),(R Z6819 u24 24),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z2970 u26 26),(R (R (R Z7726 u64 64) u89 89) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z276,(R Z4733 u78 78),Z276,Z276⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5795 u63 63),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2252 43),Z7031,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z480 u26 26),(R (R Z4920 u63 63) u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1516 93),(R Z6122 u24 24),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R Z2484 u128 128),(R Z7311 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3467⟩,⟨⟨Z821,(R Z5150 u78 78),Z821,Z821⟩,⟨(R u107 Z1827 107),(R Z6478 u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z7429 u24 24),Z2669,Z2669⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u26 26),(R Z5181 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u104 Z1880 104),(R (R Z6600 u64 64) u128 128),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u56 Z2748 56),Z7534,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z175,(R Z4311 u63 63),Z175,Z175⟩,⟨Z1115,Z5474,Z1115,Z1115⟩,⟨Z2176,(R Z6905 u24 24),Z2176,Z2176⟩,⟨(R u43 Z3007 43),(R (R Z7850 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4765 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u91 Z1393 91),(R Z5856 u63 63),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2314 109),Z7098,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3323⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5013,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u93 (R u91 Z1599 91) 93),(R Z6240 u16 16),(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u49 Z2523 49),(R (R Z7341 u16 16) u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R Z5216 u79 79),Z991,Z991⟩,⟨(R Z1964 u40 40),(R Z6719 u24 24),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2785,(R (R Z7604 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5500,Z1145,Z1145⟩,⟨(R u43 Z2222 43),Z6933,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u104 Z386 104),Z4811,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5988 u89 89),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2332 45),(R Z7173 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3380⟩,⟨⟨Z604,Z5048,Z604,Z604⟩,⟨Z1665,Z6316,Z1665,Z1665⟩,⟨(R u113 Z2555 113),(R Z7372 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R (R Z5297 u63 63) u79 79),Z1022,Z1022⟩,⟨Z1994,(R Z6772 u16 16),Z1994,Z1994⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7662 u24 24),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z258,(R Z4692 u63 63),Z258,Z258⟩,⟨Z1238,Z5768,Z1238,Z1238⟩,⟨(R u107 Z2240 107),(R Z6980 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z414 1),Z4901,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1455 90),Z6084,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7295 u16 16) u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3439⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5086 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1768,Z6420,Z1768,Z1768⟩,⟨Z2628,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4170 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5388,Z1042,Z1042⟩,⟨(R u104 Z2086 104),(R Z6827 u24 24),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u90 Z2976 90),(R (R Z7765 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z292,Z4741,Z292,Z292⟩,⟨(R u90 Z1346 90),Z5814,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2272 107),(R (R Z7052 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3189⟩,⟨⟨(R Z485 u26 26),(R Z4932 u79 79),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1534,Z6152,Z1534,Z1534⟩,⟨(R u113 Z2506 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R Z5155 u78 78),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1853,(R Z6486 u24 24),Z1853,Z1853⟩,⟨(R Z2676 u120 120),Z7444,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z923 90),(R (R Z5186 u63 63) u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1890,(R (R Z6650 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2759,(R (R Z7563 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z182,Z4364,Z182,Z182⟩,⟨Z1125,Z5481,Z1125,Z1125⟩,⟨Z2198,(R Z6919 u16 16),Z2198,Z2198⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨Z353,(R Z4776 u79 79),Z353,Z353⟩,⟨(R u91 Z1404 91),Z5866,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2319 109),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩,⟨⟨Z579,Z5019,Z579,Z579⟩,⟨Z1625,(R Z6256 u16 16),Z1625,Z1625⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R (R Z5221 u63 63) u79 79),Z998,Z998⟩,⟨(R Z1969 u40 40),(R (R Z6747 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2827,(R (R Z7629 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z225 65),Z4612,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),(R Z5507 u63 63),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2226 107),Z6941,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3093⟩,⟨⟨Z390,Z4863,Z390,Z390⟩,⟨(R u91 (R u90 Z1443 90) 91),Z6020,(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u45 Z2336 45),(R Z7181 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨Z610,(R Z5056 u63 63),Z610,Z610⟩,⟨(R Z1674 u128 128),Z6338,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2574,(R Z7378 u16 16),Z2574,Z2574⟩,Z3656⟩⟩,⟨⟨⟨Z88,(R Z4118 u63 63),Z88,Z88⟩,⟨Z1028,(R Z5304 u79 79),Z1028,Z1028⟩,⟨(R Z2021 u40 40),(R Z6777 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2946,(R Z7680 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z263,(R Z4706 u63 63),Z263,Z263⟩,⟨(R Z1248 u87 87),Z5774,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2244 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z437 65),(R Z4906 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1496 93),Z6094,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z7302 u16 16),Z2435,Z2435⟩,Z3455⟩,⟨⟨(R Z694 u16 16),(R Z5095 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1778,(R (R Z6450 u24 24) u89 89),Z1778,Z1778⟩,⟨(R u56 Z2645 56),(R Z7411 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3712⟩⟩,⟨⟨⟨Z157,(R (R Z4185 u63 63) u78 78),Z157,Z157⟩,⟨(R u93 Z1088 93),(R Z5402 u63 63),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u104 Z2096 104) u120 120),(R (R Z6855 u64 64) u128 128),(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,⟨Z2983,Z7788,Z2983,Z2983⟩⟩,⟨⟨(R Z297 u78 78),Z4748,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1350 90),(R Z5827 u63 63),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2276 107),(R (R Z7056 u16 16) u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u90 Z501 90),Z4942,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z6170 u16 16),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2510 113),(R Z7325 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨(R Z829 u78 78),(R Z5160 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1861,(R (R (R Z6532 u64 64) u89 89) u128 128),Z1861,Z1861⟩,⟨(R u49 Z2682 49),Z7457,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5200 u79 79),Z932,Z932⟩,⟨(R u109 Z1924 109),(R (R Z6688 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2777,(R Z7574 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z187,Z4555,Z187,Z187⟩,⟨Z1133,Z5486,Z1133,Z1133⟩,⟨Z2202,(R Z6923 u16 16),Z2202,Z2202⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4791,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u91 (R Z1410 u89 89) 91),Z5956,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u109 Z2323 109),Z7142,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩,⟨⟨(R Z590 u16 16),(R Z5028 u63 63),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6274 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7358 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z5271 u79 79),Z1005,Z1005⟩,⟨(R u104 Z1980 104),(R Z6764 u16 16),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7647 u24 24),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1164 23),Z5755,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2230 107),(R Z6959 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u104 Z394 104),Z4876,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u91 Z1447 91),(R Z6038 u16 16),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2356 109),(R Z7215 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3415⟩,⟨⟨Z615,(R (R Z5066 u78 78) u79 79),Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6352,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4130 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R (R Z5311 u63 63) u79 79),Z1032,Z1032⟩,⟨(R u104 Z2032 104),(R (R Z6792 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2958,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z270,(R Z4728 u63 63),Z270,Z270⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5782 u63 63),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u43 Z2248 43),Z7017,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3165⟩,⟨⟨Z470,(R Z4914 u78 78),Z470,Z470⟩,⟨(R u93 Z1507 93),(R Z6108 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7307 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3462⟩,⟨⟨(R Z747 u16 16),(R Z5100 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R Z6460 u24 24),Z1782,Z1782⟩,⟨Z2652,Z7419,Z2652,Z2652⟩,Z3724⟩⟩,⟨⟨⟨Z161,(R Z4242 u79 79),Z161,Z161⟩,⟨Z1101,(R Z5411 u63 63),Z1101,Z1101⟩,⟨(R (R u104 Z2101 104) u120 120),(R (R Z6883 u64 64) u128 128),(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,⟨(R u90 Z2988 90),(R (R Z7796 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4752 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R Z5836 u63 63),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u45 Z2299 45),(R Z7061 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u43 Z516 43),Z4957,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z6198,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R (R Z6566 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z904 u26 26),(R Z5172 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u104 Z1876 104),Z6588,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2731,(R Z7510 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z167,(R (R Z4252 u63 63) u79 79),Z167,Z167⟩,⟨Z1112,Z5468,Z1112,Z1112⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6892,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2993,(R (R Z7845 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u23 Z320 23),(R Z4761 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1359 90),(R Z5851 u63 63),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2311 45),Z7073,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3317⟩,⟨⟨(R u107 Z542 107),Z4964,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1563 90),(R Z6234 u16 16),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2519 113),(R (R Z7338 u16 16) u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R Z5207 u63 63) u79 79),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1943,(R (R Z6710 u64 64) u128 128),Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R (R Z7596 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z192,Z4570,Z192,Z192⟩,⟨Z1140,Z5494,Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R Z6929 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u104 Z383 104),Z4805,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1432,Z5980,Z1432,Z1432⟩,⟨(R u109 Z2328 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨Z597,Z5044,Z597,Z597⟩,⟨Z1657,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2552 113),(R Z7366 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R Z5289 u79 79),Z1019,Z1019⟩,⟨(R u104 Z1985 104),(R Z6769 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7657 u24 24),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨(R (R u23 Z1171 23) u24 24),Z5763,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u107 Z2237 107),(R Z6975 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u104 Z399 104),(R Z4893 u63 63),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u90 Z1452 90),Z6066,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2363 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨(R u45 Z625 45),(R Z5079 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1754,(R (R Z6400 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z7393 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4162 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z5376,Z1039,Z1039⟩,⟨(R u104 Z2080 104),(R Z6820 u24 24),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2971 u26 26),Z7737,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z283,(R Z4734 u79 79),Z283,Z283⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5801 u63 63),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2269 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z482 u26 26),(R Z4921 u79 79),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R Z6124 u24 24),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u49 Z2492 49),(R Z7315 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3488⟩,⟨⟨Z822,(R Z5151 u78 78),Z822,Z822⟩,⟨(R u107 Z1828 107),(R Z6480 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,(R Z7430 u24 24),Z2670,Z2670⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u26 26),(R (R Z5182 u63 63) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u104 Z1881 104),(R (R Z6628 u64 64) u128 128),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u56 Z2749 56),Z7536,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z176,Z4330,Z176,Z176⟩,⟨(R Z1116 u24 24),Z5478,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2177,Z6913,Z2177,Z2177⟩,⟨(R u107 Z3028 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4766 u78 78),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u91 Z1394 91),Z5860,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2315 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3324⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5014,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u93 Z1602 93),(R Z6244 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R Z5217 u79 79),Z992,Z992⟩,⟨(R Z1966 u40 40),Z6727,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2786 u120 120),Z7613,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4586 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1146,Z5501,Z1146,Z1146⟩,⟨(R u43 Z2223 43),(R Z6934 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z387,(R Z4812 u63 63),Z387,Z387⟩,⟨(R u91 (R u90 Z1440 90) 91),Z5994,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u45 Z2333 45),(R Z7175 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩,⟨⟨Z605,Z5049,Z605,Z605⟩,⟨Z1668,Z6332,Z1668,Z1668⟩,⟨(R u113 Z2556 113),(R Z7373 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5298 u79 79),Z1025,Z1025⟩,⟨(R Z2017 u40 40),(R Z6774 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2893,(R Z7671 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z260,Z4700,Z260,Z260⟩,⟨Z1239,Z5769,Z1239,Z1239⟩,⟨(R u107 Z2241 107),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z420 1),(R Z4902 u63 63),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1457,Z6086,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7297 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3451⟩,⟨⟨Z688,(R (R Z5087 u63 63) u78 78),Z688,Z688⟩,⟨Z1771,Z6432,Z1771,Z1771⟩,⟨(R u56 Z2633 56),(R Z7399 u24 24),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R Z4172 u78 78),Z139,Z139⟩,⟨(R Z1067 u29 29),(R Z5389 u63 63),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2088 104),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2978,(R (R Z7775 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z294 u78 78),Z4743,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1347 90),(R Z5815 u63 63),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2273 107),(R Z7053 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3201⟩,⟨⟨(R u90 Z488 90),(R Z4934 u79 79),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1535,Z6158,Z1535,Z1535⟩,⟨(R u113 Z2507 113),(R (R Z7321 u16 16) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R Z5156 u63 63) u78 78),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R Z1858 u40 40),(R (R (R Z6490 u24 24) u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2677 u120 120),Z7449,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z924 90),(R (R Z5191 u63 63) u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u45 Z1892 45),Z6676,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2768,(R (R Z7566 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z184,(R Z4366 u63 63),Z184,Z184⟩,⟨Z1127,Z5482,Z1127,Z1127⟩,⟨Z2199,(R (R Z6920 u16 16) u24 24),Z2199,Z2199⟩,(R u107 Z3037 107)⟩,⟨⟨Z354,(R Z4781 u79 79),Z354,Z354⟩,⟨(R u91 (R Z1407 u89 89) 91),(R Z5867 u63 63),(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u109 Z2320 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨(R Z586 u16 16),(R Z5020 u63 63),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1626,(R Z6258 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z7353 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5268 u79 79),Z999,Z999⟩,⟨(R u104 Z1970 104),(R Z6748 u16 16),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2830,(R (R Z7631 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z226 65),(R Z4620 u63 63),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1161 23),(R Z5508 u63 63),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2227 107),Z6942,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3098⟩,⟨⟨Z391,Z4866,Z391,Z391⟩,⟨(R u91 Z1444 91),(R (R Z6026 u64 64) u128 128),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2337 45),(R Z7183 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3397⟩,⟨⟨Z612,(R (R Z5063 u78 78) u79 79),Z612,Z612⟩,⟨(R Z1677 u128 128),Z6340,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨Z2575,(R Z7379 u16 16),Z2575,Z2575⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4120 u63 63),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,(R Z5305 u79 79),Z1029,Z1029⟩,⟨(R u104 Z2026 104),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2947,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z267,(R Z4707 u63 63),Z267,Z267⟩,⟨(R (R Z1249 u87 87) u120 120),Z5777,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2245 43),Z7004,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z455 u89 89),(R Z4911 u78 78),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u93 Z1500 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7303 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3456⟩,⟨⟨(R Z695 u16 16),(R Z5096 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1779,(R Z6454 u24 24),Z1779,Z1779⟩,⟨(R u56 Z2646 56),Z7413,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3713⟩⟩,⟨⟨⟨Z158,(R (R Z4186 u63 63) u78 78),Z158,Z158⟩,⟨(R Z1091 u87 87),Z5405,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u104 Z2098 104) u120 120),(R (R Z6877 u64 64) u128 128),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨Z2984,(R (R Z7790 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z298 u78 78),Z4749,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1351 90),Z5830,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2277 107),(R Z7058 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u90 Z505 90),Z4943,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z6174,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2511 113),(R Z7327 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1862 u40 40),Z6534,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2688 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z5202 u79 79),Z936,Z936⟩,⟨(R u109 Z1925 109),Z6694,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2778,(R Z7576 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z188,Z4556,Z188,Z188⟩,⟨Z1134,(R Z5487 u63 63),Z1134,Z1134⟩,⟨Z2203,(R Z6924 u16 16),Z2203,Z2203⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4796,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u91 Z1411 91),Z5960,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2324 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨(R Z591 u16 16),Z5030,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6276 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7360 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R Z5274 u79 79),Z1009,Z1009⟩,⟨(R u104 Z1981 104),(R Z6765 u16 16),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4648 u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1165 23),Z5759,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2232 107),Z6962,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3102⟩,⟨⟨(R u104 Z395 104),Z4880,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u91 Z1448 91),Z6042,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u109 Z2357 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨Z616,(R (R Z5067 u78 78) u79 79),Z616,Z616⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6354 u24 24),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7388 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4132 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R (R Z5312 u63 63) u79 79),Z1033,Z1033⟩,⟨Z2048,(R Z6794 u24 24),Z2048,Z2048⟩,⟨Z2960,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z271,(R Z4729 u63 63),Z271,Z271⟩,⟨(R Z1253 u120 120),(R Z5787 u63 63),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2249 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3176⟩,⟨⟨Z472,(R Z4915 u78 78),Z472,Z472⟩,⟨(R u93 (R Z1513 u89 89) 93),Z6112,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7308 u16 16) u24 24),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3463⟩,⟨⟨(R Z748 u16 16),(R (R Z5101 u63 63) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6466 u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2662,(R (R Z7422 u64 64) u128 128),Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨Z162,(R Z4244 u79 79),Z162,Z162⟩,⟨Z1102,(R Z5416 u63 63),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2989,(R (R Z7814 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z309,(R Z4753 u78 78),Z309,Z309⟩,⟨(R u90 (R Z1355 u89 89) 90),(R Z5837 u63 63),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u45 Z2300 45),(R Z7063 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u43 Z519 43),Z4958,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z6218,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7332 u16 16) u24 24) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1869 104),(R (R Z6568 u64 64) u128 128),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2713 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z905 u26 26),(R Z5173 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1877,Z6594,Z1877,Z1877⟩,⟨Z2734,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z172,Z4276,Z172,Z172⟩,⟨Z1113,(R Z5472 u63 63),Z1113,Z1113⟩,⟨Z2155,Z6896,Z2155,Z2155⟩,⟨Z2999,(R (R Z7847 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4762 u78 78),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u91 Z1391 91),(R Z5852 u63 63),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2312 45),(R (R Z7081 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3318⟩,⟨⟨(R u107 Z547 107),(R Z4965 u63 63),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R Z6236 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R (R Z7339 u16 16) u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(R Z5213 u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1950,(R (R Z6712 u64 64) u128 128),Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z7601,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z193,Z4572,Z193,Z193⟩,⟨Z1142,Z5496,Z1142,Z1142⟩,⟨(R u43 Z2213 43),(R Z6930 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z384,Z4808,Z384,Z384⟩,⟨Z1433,(R Z5982 u24 24),Z1433,Z1433⟩,⟨(R u45 Z2330 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3375⟩,⟨⟨Z602,Z5045,Z602,Z602⟩,⟨Z1659,(R Z6302 u24 24),Z1659,Z1659⟩,⟨(R u113 Z2553 113),(R Z7368 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1020,(R (R Z5291 u63 63) u79 79),Z1020,Z1020⟩,⟨Z1986,(R Z6770 u16 16),Z1986,Z1986⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7658 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z249,(R Z4689 u63 63),Z249,Z249⟩,⟨(R (R u23 Z1172 23) u24 24),Z5766,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u107 Z2238 107),(R Z6977 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z400,Z4896,Z400,Z400⟩,⟨(R u90 Z1453 90),Z6068,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3436⟩,⟨⟨(R u45 Z627 45),(R Z5080 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1755,(R Z6404 u24 24),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4166 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,(R Z5381 u63 63),Z1040,Z1040⟩,⟨(R u104 Z2082 104),(R Z6824 u24 24),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2972 u26 26),(R (R Z7740 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z285,Z4735,Z285,Z285⟩,⟨(R u90 Z1344 90),(R Z5806 u63 63),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2270 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z483 u26 26),(R Z4922 u79 79),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1519,Z6132,Z1519,Z1519⟩,⟨(R u49 Z2496 49),(R Z7318 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3489⟩,⟨⟨Z823,(R Z5152 u78 78),Z823,Z823⟩,⟨Z1837,(R Z6482 u24 24),Z1837,Z1837⟩,⟨Z2674,(R Z7432 u24 24),Z2674,Z2674⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z920 90),(R Z5184 u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u104 Z1882 104),Z6638,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u56 Z2750 56),(R (R Z7538 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z177,Z4332,Z177,Z177⟩,⟨Z1122,Z5479,Z1122,Z1122⟩,⟨Z2178,(R Z6917 u16 16),Z2178,Z2178⟩,⟨(R u107 Z3031 107),(R (R Z7852 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4767 u63 63) u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u91 Z1395 91),(R Z5861 u63 63),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2316 109),(R Z7111 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩,⟨⟨Z565,Z5015,Z565,Z565⟩,⟨(R u91 Z1605 91),(R (R Z6246 u16 16) u24 24),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u49 Z2525 49),(R (R Z7348 u16 16) u89 89),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z5219 u79 79),Z993,Z993⟩,⟨(R Z1967 u40 40),(R Z6732 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2787,(R (R Z7617 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R Z4588 u63 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1147,(R Z5502 u63 63),Z1147,Z1147⟩,⟨(R u43 Z2224 43),Z6936,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3087⟩,⟨⟨(R u104 Z388 104),Z4859,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z6012,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u45 Z2334 45),(R (R Z7176 u16 16) u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩,⟨⟨Z608,(R Z5050 u63 63),Z608,Z608⟩,⟨Z1672,Z6334,Z1672,Z1672⟩,⟨(R u113 Z2557 113),(R Z7374 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,(R Z5301 u79 79),Z1026,Z1026⟩,⟨(R Z2018 u40 40),(R Z6775 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u49 Z2902 49),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z261,Z4704,Z261,Z261⟩,⟨Z1241,Z5772,Z1241,Z1241⟩,⟨Z2242,Z6992,Z2242,Z2242⟩,(R u109 Z3143 109)⟩,⟨⟨(R u1 Z423 1),(R Z4903 u63 63),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1458,Z6088,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7298 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3452⟩,⟨⟨(R Z692 u16 16),(R Z5093 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1772,Z6440,Z1772,Z1772⟩,⟨(R u56 Z2639 56),Z7402,(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z4180 u78 78),Z141,Z141⟩,⟨(R u93 Z1076 93),Z5394,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2090 104),(R (R Z6847 u64 64) u128 128),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u90 Z2979 90),(R (R Z7781 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z295 u78 78),Z4744,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1348 90),(R Z5816 u63 63),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2274 107),(R Z7054 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u90 Z495 90),(R Z4935 u79 79),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1539,Z6160,Z1539,Z1539⟩,⟨(R u113 Z2508 113),(R Z7322 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5157 u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R Z1859 u40 40),(R (R (R Z6492 u24 24) u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2679 u120 120),(R (R Z7452 u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z926 90),(R (R Z5192 u63 63) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 Z1898 45),Z6680,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2769,(R Z7569 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z185,(R Z4368 u63 63),Z185,Z185⟩,⟨Z1128,Z5483,Z1128,Z1128⟩,⟨Z2200,(R (R Z6921 u16 16) u89 89),Z2200,Z2200⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4783 u63 63) u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u91 (R Z1408 u89 89) 91),(R Z5868 u63 63),(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u109 Z2321 109),Z7138,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩,⟨⟨(R Z587 u16 16),Z5023,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6264 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2529 49),(R Z7355 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R Z5269 u79 79),Z1003,Z1003⟩,⟨(R u104 Z1972 104),Z6757,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R Z2834 u120 120),(R (R Z7632 u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1162 23),Z5753,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2228 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u104 Z392 104),(R Z4867 u63 63),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1445 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2338 45),(R Z7184 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3399⟩,⟨⟨Z613,(R (R Z5064 u78 78) u79 79),Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6346 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7380 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4124 u78 78) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,(R (R Z5306 u63 63) u79 79),Z1030,Z1030⟩,⟨(R u104 Z2028 104),(R Z6781 u24 24),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2952,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z268,(R Z4708 u63 63),Z268,Z268⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5778 u63 63),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2246 43),Z7005,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z459,(R Z4912 u78 78),Z459,Z459⟩,⟨(R u93 Z1501 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7305 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3458⟩,⟨⟨(R Z697 u16 16),(R Z5097 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1780,(R Z6456 u24 24),Z1780,Z1780⟩,⟨(R u56 Z2647 56),Z7414,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3715⟩⟩,⟨⟨⟨Z159,(R (R Z4188 u63 63) u78 78),Z159,Z159⟩,⟨Z1095,(R Z5407 u63 63),Z1095,Z1095⟩,⟨(R (R u104 Z2099 104) u120 120),(R (R Z6880 u64 64) u128 128),(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,⟨(R u90 Z2985 90),(R (R Z7793 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4750 u63 63),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1352 90),(R Z5831 u63 63),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2278 107),(R Z7059 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3209⟩,⟨⟨(R Z507 u78 78),(R Z4951 u63 63),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1547 93),(R Z6186 u24 24),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2512 113),(R Z7328 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5164 u63 63) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1863 u40 40),Z6556,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2694 49),Z7469,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u27 27),(R Z5203 u79 79),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1930 109),(R (R Z6698 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z189,Z4560,Z189,Z189⟩,⟨Z1136,Z5491,Z1136,Z1136⟩,⟨Z2204,(R Z6925 u16 16),Z2204,Z2204⟩,Z3052⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4797,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1413,(R Z5966 u16 16),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨Z592,Z5033,Z592,Z592⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6278 u16 16),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,(R (R Z5276 u63 63) u79 79),Z1016,Z1016⟩,⟨(R u104 Z1982 104),(R Z6766 u16 16),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7653 u24 24),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4672 u63 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1166 23),(R Z5760 u63 63),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z396,(R Z4882 u63 63),Z396,Z396⟩,⟨(R u91 Z1449 91),Z6044,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u109 Z2358 109),(R Z7229 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3418⟩,⟨⟨Z617,(R (R Z5068 u78 78) u79 79),Z617,Z617⟩,⟨Z1731,(R Z6356 u24 24),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7389 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z5326 u63 63),Z1034,Z1034⟩,⟨(R u104 Z2076 104),Z6797,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2963,(R (R (R Z7696 u64 64) u89 89) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z272,(R Z4731 u63 63),Z272,Z272⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5788 u63 63),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2250 43),Z7027,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3178⟩,⟨⟨Z474,(R Z4918 u78 78),Z474,Z474⟩,⟨(R u93 (R Z1514 u89 89) 93),Z6116,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u104 Z2476 104),(R (R Z7309 u16 16) u89 89),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3464⟩,⟨⟨(R Z749 u16 16),(R Z5148 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6474 u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,(R Z7424 u24 24),Z2663,Z2663⟩,Z3735⟩⟩,⟨⟨⟨Z164,(R (R Z4249 u63 63) u79 79),Z164,Z164⟩,⟨Z1103,(R Z5417 u63 63),Z1103,Z1103⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6886,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2990 90),(R (R Z7826 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4758 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 (R Z1356 u89 89) 90),(R Z5842 u63 63),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u45 Z2301 45),(R Z7065 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u43 Z521 43),Z4960,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1554 93),Z6226,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2516 113),(R (R Z7333 u16 16) u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3543⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1870 104),Z6574,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2714 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29795 ok29795)
