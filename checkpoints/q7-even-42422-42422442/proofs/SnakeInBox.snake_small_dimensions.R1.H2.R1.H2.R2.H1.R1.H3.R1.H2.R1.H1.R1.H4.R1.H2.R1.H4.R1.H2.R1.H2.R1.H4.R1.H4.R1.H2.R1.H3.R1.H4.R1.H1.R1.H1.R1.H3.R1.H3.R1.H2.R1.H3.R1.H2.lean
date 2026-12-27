import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s24220 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 954875284275494988) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 8265096208204882935862) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 140753864081422) (lf 13893214411) (lf 13893214411)) (lf 140203773255855)) (node (node (lf 3154370575) (lf 819742001653530654) (lf 3154370575) (lf 3154370575)) (node (lf 106114751766697) (lf 1144030862041350228) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 7010591500505180471332) (lf 123709085573321) (lf 123709085573321)) (lf 14093884496544365527102)) (node (node (lf 118759605059732) (lf 7527172394363048755240) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639145) (lf 6936723444023752441864) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 8707800044979138199594) (lf 1827037) (lf 1827037)) (lf 3522881)) (node (node (lf 31338833174537) (lf 8265069181109560524844) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691421873) (lf 855780690384781324) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 7010609525898806263864) (lf 16443613413) (lf 16443613413)) (lf 3506559))) (node (node (node (lf 1089541) (lf 1144030864524427348) (lf 1089541) (lf 1089541)) (node (lf 1062952877965025444) (lf 7822338327135587500096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 1098976175545794580) (lf 130305886871749) (lf 130305886871749)) (lf 1657385143260479536)) (node (node (lf 122893) (lf 900806795214782494) (lf 122893) (lf 122893)) (node (lf 4094058517) (lf 134154579902500) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771093) (lf 8707800041680603316260) (lf 134704738771093) (lf 134704738771093)) (lf 17249059008)) (node (node (lf 14765490330) (lf 954855488301465640) (lf 14765490330) (lf 14765490330)) (node (lf 1024061) (lf 1098979473275420680) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 7674674293757002055728) (lf 8389369933) (lf 8389369933)) (lf 3408207)) (node (node (lf 101716168335497) (lf 819750797746552878) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 140749836845068) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 140753864425528) (lf 1908841) (lf 1908841)) (lf 927848736896958504))) (node (node (node (lf 2617319431) (lf 7379454321087469649950) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 1144019866925072448) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 1153052356423565332) (lf 131405666967755) (lf 131405666967755)) (lf 2023543)) (node (node (lf 12013723795) (lf 1008893186271871006) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 140752455172156) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 7010564480006927826982) (lf 2023641) (lf 2023641)) (lf 3473695)) (node (node (lf 352291) (lf 783720901484331052) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 792714901499052044) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 8707908134668730171440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 8560118005452542083208) (lf 918829989548884014) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 140751447654412) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 1153052359107919932) (lf 16846266603) (lf 16846266603)) (lf 927848737836482614))) (node (node (node (lf 13490004101) (lf 774706005648179230) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 8265096220299510841420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465225) (lf 1153014974101405732) (lf 5436465225) (lf 5436465225)) (lf 2056315)) (node (node (lf 1237127) (lf 8264925063722461151272) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925142) (lf 1062924286097981448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 6936777505910978658346) (lf 8120901705) (lf 8120901705)) (lf 3457327)) (node (node (lf 88859811120682653817520134) (lf 864785694777147436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833775) (lf 765703198936973324) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925315) (lf 8707709977384637136946) (lf 1925315) (lf 1925315)) (lf 3473785)) (node (node (lf 59926672416811) (lf 7822284278442500816950) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 1098971777096564750) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 1153049061915164752) (lf 130307833233580) (lf 130307833233580)) (lf 105564055994432)))) (node (node (node (node (lf 1204357) (lf 112161125793868) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 1008906380411404342) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1098968478964285460) (lf 1679437) (lf 1679437)) (lf 1144045712696787118)) (node (node (lf 113810124955787) (lf 7527136360068471586846) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944616) (lf 139646433460344) (lf 105564995944616) (lf 105564995944616)) (node (lf 123159329751240) (lf 1098979475154468900) (lf 123159329751240) (lf 123159329751240)) (lf 141304358985919)) (node (node (lf 1269787) (lf 900812292504485928) (lf 1269787) (lf 1269787)) (node (lf 4228358187) (lf 6936741458422261956616) (lf 4228358187) (lf 4228358187)) (node (lf 1826971) (lf 1099005863836581930) (lf 1826971) (lf 1826971)) (lf 3227973)) (node (node (lf 26940786647049) (lf 954857687056285740) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 1071953475719790604) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1153024871048380472) (lf 16443547813) (lf 16443547813)) (lf 878307491057238046))) (node (node (node (lf 4630585349) (lf 123156242071648) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 7822347334334842257472) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1098979474080727060) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691)) (node (node (lf 3288457225) (lf 918821193455861790) (lf 3288457225) (lf 3288457225)) (node (lf 3825508373) (lf 950357389721616432) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406036) (lf 1099005863433928740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248813248)) (node (node (lf 86441664369572064459407374) (lf 9371954888128416448552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 8707718961494147710984) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1153022671488221232) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 97318121808009) (lf 7600923345159537033262) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 1044938474622779404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 1153025970828460092) (lf 66527500509225) (lf 66527500509225)) (lf 107213658980392))) (node (node (node (lf 13355786375) (lf 756691606870229022) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 918844283200045128) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 8560036937906308562980) (lf 131405666967695) (lf 131405666967695)) (lf 17114783987)) (node (node (lf 5704425491) (lf 1144001175227432990) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 134156257165395) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827015) (lf 1098979475288686630) (lf 1827015) (lf 1827015)) (lf 3195173)) (node (node (lf 1400995) (lf 7600878308063751618604) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 747687700647411724) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1099008063262523440) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342703)) (node (node (lf 90068884478223274941366282) (lf 954858786567913518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 1071986461069115404) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 1153035866567475262) (lf 16040943819) (lf 16040943819)) (lf 107214598504502))) (node (node (node (lf 1006739467) (lf 7379481342685233922078) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 1008918474770874444) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 7674638258362913259556) (lf 53331750395977) (lf 53331750395977)) (lf 17114816755)) (node (node (lf 10671546503) (lf 7084369471799921393704) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 6936615357632695353352) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 6936804527508742930474) (lf 15101272265) (lf 15101272265)) (lf 3408183)) (node (node (lf 6715398561535624495238) (lf 7822320301741961707564) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019871287656622) (lf 792726996127137804) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1597603) (lf 8707718984583891894322) (lf 1597603) (lf 1597603)) (lf 3375485)) (node (node (lf 33538124898317) (lf 9371810780636921724982) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 8781442890692871716878) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307430383788) (lf 1099008067020619880) (lf 130307430383788) (lf 130307430383788)) (lf 1144019869408149568)))) (node (node (node (node (lf 1204359) (lf 1008919579315667022) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1144014369366966326) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1098971777499217940) (lf 59928820162573) (lf 59928820162573)) (lf 7449976881)) (node (node (lf 113811198697607) (lf 864777997927317534) (lf 113811198697607) (lf 113811198697607)) (node (lf 133053122240674) (lf 16376291340) (lf 133053122240674) (lf 133053122240674)) (node (lf 1728707) (lf 8560136017098110894116) (lf 1728707) (lf 1728707)) (lf 140204578824383)) (node (node (lf 1269899) (lf 8265060171711282511912) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 7010555456314998652936) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 140753864310826) (lf 1663131) (lf 1663131)) (lf 3424585)) (node (node (lf 57727112224777) (lf 1008900882853265452) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 1062947375842476044) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 8560226100085774745656) (lf 16040927463) (lf 16040927463)) (lf 1008895937332641822))) (node (node (node (lf 4630814725) (lf 10939760760) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585067) (lf 9371873836529263165504) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815690) (lf 1153024868632461332) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16846315699)) (node (node (lf 3288440841) (lf 8265069173412979130398) (lf 3288440841) (lf 3288440841)) (node (lf 1499191) (lf 134154580000816) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1153051257985663012) (lf 729111) (lf 729111)) (lf 3326217)) (node (node (lf 999903581552459918) (lf 6715398563727063498796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 1099008060578168840) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 8781496952580097933360) (lf 778319) (lf 778319)) (lf 3490133)) (node (node (lf 128104447385737) (lf 864786794288775214) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840344261) (lf 936853181466918924) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542568) (lf 1153035866433257532) (lf 128108541542568) (lf 128108541542568)) (lf 1008913530458210348))) (node (node (node (lf 11208417415) (lf 6715389548831227346974) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 9371900862525073948744) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125265038) (lf 6494019616045590200356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781943)) (node (node (lf 1220741) (lf 7379472340983537303592) (lf 1220741) (lf 1220741)) (node (lf 135802102669479) (lf 17181868243) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 140753864278054) (lf 2023575) (lf 2023575)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 819749698503360556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 828752495148040204) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 7010591508201761865778) (lf 1990885) (lf 1990885)) (lf 3457393)) (node (node (lf 1053937981860438178) (lf 1008901982364893230) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 40136939708425) (lf 17181868044) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1153051259730493502) (lf 1941613) (lf 1941613)) (lf 900827140743299136))) (node (node (node (lf 11476787339) (lf 783713204902936606) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 1144026463994839116) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 1153018272636338212) (lf 6510223437) (lf 6510223437)) (lf 1711436586065690684)) (node (node (lf 12416376981) (lf 9371765736944066543656) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023607) (lf 6125057697579801018376) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 7010609518202224869418) (lf 1007709) (lf 1007709)) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 9371846803936382615596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 855777391849848844) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8707800049377184710706) (lf 7047258149) (lf 7047258149)) (lf 3473789)) (node (node (lf 26941055082509) (lf 9371846809433940754486) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1153024868229808142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449731119) (lf 140753864818792) (lf 7449731119) (lf 7449731119)) (lf 954873085252239432)))) (node (node (node (node (lf 1335435) (lf 1008922877850550356) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 8265042170506912530496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1098975076034150420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315726385)) (node (node (lf 927837190347636870) (lf 7600959365160463040542) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094107699) (lf 1004403881503293454) (lf 4094107699) (lf 4094107699)) (node (lf 12544200349672429731908) (lf 1153024869706203172) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445881518900173848766)) (node (node (lf 14832607381) (lf 927833890268758056) (lf 14832607381) (lf 14832607381)) (node (lf 1548349) (lf 1153018270757289992) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 8707664940288851722288) (lf 6510321741) (lf 6510321741)) (lf 3440973)) (node (node (lf 92919941079177) (lf 1144008871808827436) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231119024) (lf 936849882931986444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 1153049060304551992) (lf 16040911047) (lf 16040911047)) (lf 107212987924510))) (node (node (node (lf 11074183301) (lf 6346436652957855711262) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 1008911877701107776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 1099005862360186900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443654356)) (node (node (lf 5436219405) (lf 954849990474891294) (lf 5436219405) (lf 5436219405)) (node (lf 34638307680295) (lf 1062972119954849848) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 8707628905994274553894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326221)) (node (node (lf 794655) (lf 7600842279266732589100) (lf 794655) (lf 794655)) (node (lf 69823350956087) (lf 846754799297871884) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 1153025970023153712) (lf 1827023) (lf 1827023)) (lf 3391835)) (node (node (lf 128105521160329) (lf 900815591307804718) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 1062957271447273484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108407095464) (lf 8781713131959281877052) (lf 128108407095464) (lf 128108407095464)) (lf 864791194952532022))) (node (node (node (lf 9740205152082650513412) (lf 7600833264370896437278) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1144024264971583560) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465229) (lf 7010528450110397169700) (lf 5436465229) (lf 5436465229)) (lf 1693419988264353848)) (node (node (lf 1237015) (lf 774711502937882664) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 765686706262343688) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 8560081977201117233194) (lf 5973385289) (lf 5973385289)) (lf 3162411)) (node (node (lf 1026913085091496068) (lf 7600923344060025405484) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691307167) (lf 1044925280483049484) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990887) (lf 1098979476093993010) (lf 1990887) (lf 1990887)) (lf 3375481)) (node (node (lf 1417261) (lf 1144009971320455214) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 1098968478561632270) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 1099008064604700740) (lf 68726792233005) (lf 68726792233005)) (lf 954868685058244672))) (node (node (node (lf 909820593553129611) (lf 7527091324072197799966) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 532529) (lf 113258020143182) (lf 532529) (lf 532529)) (node (lf 663625) (lf 8781451909986754379812) (lf 663625) (lf 663625)) (lf 1711436585126035516)) (node (node (lf 14564139157) (lf 7822284270745919422504) (lf 14564139157) (lf 14564139157)) (node (lf 8120639529) (lf 8707601867903835865096) (lf 8120639529) (lf 8120639529)) (node (lf 1007691) (lf 1153024870108856362) (lf 1007691) (lf 1007691)) (lf 3375425)) (node (node (lf 22542605918217) (lf 918828890037256236) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575921) (lf 140748897206284) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 1099008063396741170) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 59926672416781) (lf 9371864823832450269238) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 8781695092272004923406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773485231) (lf 109964250021960))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918477656555596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 954863184882860086) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 6493992585651732906004) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983758)) (node (node (lf 5301854223) (lf 819742001921966110) (lf 5301854223) (lf 5301854223)) (node (lf 97318457409704) (lf 1144030862041382996) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709085556937) (lf 7674674287159932289060) (lf 123709085556937) (lf 123709085556937)) (lf 14093884494345342271550)) (node (node (lf 972878684649324680) (lf 7600959370658021179432) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526441) (lf 8560036922513145774088) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1098992669696852010) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 57728185999399) (lf 927836089292013612) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744829) (lf 882802288551657484) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676933) (lf 8707709980683172020280) (lf 15906676933) (lf 15906676933)) (lf 3539327))) (node (node (node (lf 872488965) (lf 1144030866671910996) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8265060184905422045248) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1153019371074240532) (lf 121510062301381) (lf 121510062301381)) (lf 1657385143260282928)) (node (node (lf 3288457229) (lf 9371846796239801221150) (lf 3288457229) (lf 3288457229)) (node (lf 3422855189) (lf 140752454975524) (lf 3422855189) (lf 3422855189)) (node (lf 134704470204565) (lf 1098992669294198820) (lf 134704470204565) (lf 134704470204565)) (lf 141304291655872)) (node (node (lf 14765490324) (lf 9371900844932887904296) (lf 14765490324) (lf 14765490324)) (node (lf 8389107757) (lf 1153022668803866632) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 8560118009296671146032) (lf 15101305045) (lf 15101305045)) (lf 3440975)) (node (node (lf 128105521160359) (lf 819750798014988334) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 855787287454646284) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 7231979464182001549372) (lf 8121032777) (lf 8121032777)) (lf 1008898686447255592))) (node (node (node (lf 2617368583) (lf 7527028273677414498334) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 1144019866925105216) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 140753864130580) (lf 114912858300559) (lf 114912858300559)) (lf 8523817079)) (node (node (lf 12013756563) (lf 9371954882630858309662) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 140752455188542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1098976176753754150) (lf 1777815) (lf 1777815)) (lf 3490079)) (node (node (lf 417827) (lf 9371729710346070769708) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 1062930883167813644) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 8781695110963702595632) (lf 141302345441489) (lf 141302345441489)) (lf 3473761)) (node (node (lf 8560118009301034123400) (lf 918829989817319470) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 1062977062656868364) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 140753864458300) (lf 15906726091) (lf 15906726091)) (lf 1008906383028650038))) (node (node (node (lf 13490266249) (lf 9371720695450234617886) (lf 13490266249) (lf 13490266249)) (node (lf 8781505959783715618958) (lf 954875279242330188) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223439) (lf 6567833613938326896676) (lf 6510223439) (lf 6510223439)) (lf 8523849851)) (node (node (lf 1499287) (lf 783718702192640040) (lf 1499287) (lf 1499287)) (node (lf 9076626847213796245654) (lf 134149545492488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 7674647268860702900266) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 100617059377319) (lf 9371810775139363586092) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833759) (lf 846767993437601804) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 8781496953679609561138) (lf 1925283) (lf 1925283)) (lf 3506553)) (node (node (lf 33538124898341) (lf 8265006136212335362102) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 6567833601843698991118) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 1153051260938453072) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107215269593152)))) (node (node (node (node (lf 1335429) (lf 112163273277516) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 9371954895824997842998) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 1153011674492731412) (lf 59928551710789) (lf 59928551710789)) (lf 1144045712428351662)) (node (node (lf 113811198697611) (lf 7600923336363444011038) (lf 113811198697611) (lf 113811198697611)) (node (lf 450611) (lf 140751649439752) (lf 450611) (lf 450611)) (node (lf 123159329734856) (lf 1153022670682914852) (lf 123159329734856) (lf 123159329734856)) (lf 141304358953199)) (node (node (lf 253979) (lf 900812292772921384) (lf 253979) (lf 253979)) (node (lf 4094058539) (lf 8707628889501600137224) (lf 4094058539) (lf 4094058539)) (node (lf 2056403) (lf 1153049059365027882) (lf 2056403) (lf 2056403)) (lf 3342661)) (node (node (lf 57727649128485) (lf 954857687324721196) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557171377) (lf 134152230141964) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 1098982775031578680) (lf 15369543845) (lf 15369543845)) (lf 900827138461597726))) (node (node (node (lf 1409392645) (lf 123158389555296) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743847) (lf 8265069192104676802624) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 1153022669609173012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846332147)) (node (node (lf 401423) (lf 918821193724297246) (lf 401423) (lf 401423)) (node (lf 4093943829) (lf 1004400585250062384) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 1153049058962374692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 105014032031887) (lf 92367299215400) (lf 105014032031887) (lf 105014032031887)) (node (lf 12886450348) (lf 1153029265873731592) (lf 12886450348) (lf 12886450348)) (node (lf 1810645) (lf 7010609521500759752752) (lf 1810645) (lf 1810645)) (lf 3391829)) (node (node (lf 128104984289445) (lf 7822284274044454305838) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 1062952873400696844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 8707746011679214305340) (lf 128108608430249) (lf 128108608430249)) (lf 918841537910636588))) (node (node (node (lf 10134610055) (lf 756691607138664478) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 918844283468480584) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 8707610890496253411364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880247)) (node (node (lf 1243039678052057092) (lf 6420241649148895789096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091735) (lf 134156258009196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826967) (lf 8707709970787567370278) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 1466531) (lf 7822239236948668891180) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 765702099425329164) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 1153051258790969392) (lf 876647) (lf 876647)) (lf 3375473)) (node (node (lf 96218878664843) (lf 954858786836348974) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893165191) (lf 134156257165324) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 8707908142365311565886) (lf 16040943787) (lf 16040943787)) (lf 100066497888310))) (node (node (node (lf 2885787659) (lf 7822203200455068467230) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 1008918475039309900) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 8560081973902582349860) (lf 5436448841) (lf 5436448841)) (lf 17114816747)) (node (node (lf 12282224791) (lf 8264961092519480180776) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 8559928836122088685576) (lf 4362543159) (lf 4362543159)) (node (lf 1843417) (lf 7674674290458467172394) (lf 1843417) (lf 1843417)) (lf 3424567)) (node (node (lf 8486322024707362447522) (lf 8265042159511796252716) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1144019871287656606) (lf 801734195516096524) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8929278100447367282850) (lf 1098982774628925490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391869)) (node (node (lf 59927477723179) (lf 7822320307239519846454) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 1098975075631497230) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1153051262549065832) (lf 1957999) (lf 1957999)) (lf 1144021520621748288)))) (node (node (node (node (lf 1335431) (lf 113262784872526) (lf 1335431) (lf 1335431)) (node (lf 130304812916909) (lf 7527172407557188288576) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 6567833605142233874452) (lf 59928551661581) (lf 59928551661581)) (lf 7449944113)) (node (node (lf 113811198828687) (lf 864777998195752990) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089971177395601554) (lf 17181696012) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 8707709969688055742500) (lf 1990867) (lf 1990867)) (lf 9445881521099734106334)) (node (node (lf 10671579283) (lf 918826691014000680) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751533025017898) (lf 8560081958509419560968) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056347) (lf 6789203556619568693296) (lf 2056347) (lf 2056347)) (lf 3457353)) (node (node (lf 57727649128457) (lf 9371954890327439704108) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 134152364376076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 1153035866164822072) (lf 16577798375) (lf 16577798375)) (lf 1008913529518686238))) (node (node (node (lf 10000343173) (lf 13087244408) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 8265096213702441074752) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 1098982772615659540) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056519836713138)) (node (node (lf 5435924489) (lf 927828392710619166) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930803) (lf 1062972119552196658) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 140753864261668) (lf 974919) (lf 974919)) (lf 3178765)) (node (node (lf 999903581552427150) (lf 7084333445201925619756) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 1153051256106614792) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 1098981674983063600) (lf 1040479) (lf 1040479)) (lf 3359063)) (node (node (lf 101716705222793) (lf 9371810776238875213870) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 1044939574134423564) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 8707908141265799938108) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 107213927448620))) (node (node (node (lf 13356032135) (lf 7084324430306089467934) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 1008916275747618888) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 6567806592340562624548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144050111280365750)) (node (node (lf 1745045) (lf 7527046293573482151976) (lf 1745045) (lf 1745045)) (node (lf 105015642841255) (lf 17181868255) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 6567833617236861780010) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3211559)) (node (node (lf 774711505958748292) (lf 9371765739143089799212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691372719) (lf 846766893925957644) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876163) (lf 7674674294856513683506) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 8633859947400709554314) (lf 9371954891426951331886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 6493920524759159963662) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501005) (lf 140753864474686) (lf 8389501005) (lf 8389501005)) (lf 918839888039215168))) (node (node (node (lf 13624270987) (lf 9371729702649489375262) (lf 13624270987) (lf 13624270987)) (node (lf 401453) (lf 1144026463994871884) (lf 401453) (lf 401453)) (node (lf 663629) (lf 6936777502612443775012) (lf 663629) (lf 663629)) (lf 1711436586065559612)) (node (node (lf 12416376969) (lf 7379562412976084877352) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136297) (lf 6493992579054663139336) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 7231970447087142141994) (lf 761883) (lf 761883)) (lf 3440955)) (node (node (lf 1384489) (lf 7600977387255553949740) (lf 1384489) (lf 1384489)) (node (lf 4362592313) (lf 1044928579017981964) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 1153035865762168882) (lf 7315693637) (lf 7315693637)) (lf 3506557)) (node (node (lf 59926672416805) (lf 7822338321638029361206) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 1098982772213006350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438094895) (lf 1153052362329145452) (lf 69826438094895) (lf 69826438094895)) (lf 1008916280780783688)))) (node (node (node (node (lf 1597579) (lf 116561319755860) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907620) (lf 900825486644019264) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114897932) (lf 1153018271562596372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315529777)) (node (node (lf 927837191354310794) (lf 7822320294045380313118) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825623077) (lf 140752454844436) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 8707718976887310499876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9408965512754617893054)) (node (node (lf 12617728148) (lf 927833890537193512) (lf 12617728148) (lf 12617728148)) (node (lf 532541) (lf 1153019370268934152) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 1098976177424842800) (lf 8389402717) (lf 8389402717)) (lf 3457357)) (node (node (lf 101716705222823) (lf 7084369475098456277038) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620096901296) (lf 1044936275599491084) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 1099008063799394360) (lf 16040911015) (lf 16040911015)) (lf 1144003926154002462))) (node (node (node (lf 13221666949) (lf 6420223629252828135454) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 1008911877969543232) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 1153049057888632852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706416615636)) (node (node (lf 401417) (lf 954849990743326750) (lf 401417) (lf 401417)) (node (lf 93694038668630720082395158) (lf 134154580066360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 6789194543922755797030) (lf 1777875) (lf 1777875)) (lf 3178773)) (node (node (lf 794689) (lf 7822203208151649861676) (lf 794689) (lf 794689)) (node (lf 35738356146207) (lf 134149948162060) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 1153029268558086192) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 9371846805035894243374) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 140750642249740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 1099008064067829820) (lf 7315742763) (lf 7315742763)) (lf 878307492667850806))) (node (node (node (lf 11342520455) (lf 7822194193255813709854) (lf 11342520455) (lf 11342520455)) (node (lf 7010555477762724118670) (lf 1144024264971616328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 8560054952304818077732) (lf 5436465229) (lf 5436465229)) (lf 13872496543862660726840)) (node (node (lf 3691241495) (lf 774711503206318120) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 792708304429219848) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 8707655929791062081578) (lf 8120901717) (lf 8120901717)) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 7822284272944942678060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200686117039) (lf 1062939679260966924) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892547) (lf 1153022671622438962) (lf 1892547) (lf 1892547)) (lf 3408249)) (node (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1153011674090078222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307900154029) (lf 1153051260133146692) (lf 130307900154029) (lf 130307900154029)) (lf 954870336271843392))) (node (node (node (lf 5167751181) (lf 7600878300367170224158) (lf 5167751181) (lf 5167751181)) (node (lf 97318524526761) (lf 1008922872817385556) (lf 97318524526761) (lf 97318524526761)) (node (lf 794705) (lf 1098976176619536420) (lf 794705) (lf 794705)) (lf 2089087)) (node (node (lf 14564139145) (lf 8265006128515753967656) (lf 14564139145) (lf 14564139145)) (node (lf 66524816023593) (lf 1098968478158979080) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 8707718980185845383210) (lf 614427) (lf 614427)) (lf 3408193)) (node (node (lf 57727112241189) (lf 918828890305691692) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 801737494051029004) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 1153051258925187122) (lf 16443580645) (lf 16443580645)) (lf 3408255)) (node (node (lf 33538124849165) (lf 7822347328837284118582) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1099005861957533710) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452495) (lf 1144024269602144328))))) (node (node (node (node (node (lf 1106053) (lf 1008918479804039244) (lf 1106053) (lf 1106053)) (node (lf 103915728511147) (lf 9371900852629469298742) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 7674584206371291693076) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983726)) (node (node (lf 5301985295) (lf 9371765731446508404766) (lf 5301985295) (lf 5301985295)) (node (lf 105564995961004) (lf 123153624793184) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912791199944) (lf 8707691955289546227748) (lf 114912791199944) (lf 114912791199944)) (lf 141304358985975)) (node (node (lf 118759605059720) (lf 7822320299542938452008) (lf 118759605059720) (lf 118759605059720)) (node (lf 105565532897448) (lf 8707610875103090622472) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 1153035865225297962) (lf 2056413) (lf 2056413)) (lf 3178821)) (node (node (lf 57727112241161) (lf 927836089560449068) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 1044931877552914444) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 8781496956978144444472) (lf 15906676901) (lf 15906676901)) (lf 878301993499017246))) (node (node (node (lf 1409359877) (lf 123156242038880) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 918839885153534016) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 7674674278363839266836) (lf 130306155323589) (lf 130306155323589)) (lf 1657385142991847472)) (node (node (lf 5435940877) (lf 7822338308443889827870) (lf 5435940877) (lf 5435940877)) (node (lf 4094107685) (lf 950356289538883622) (lf 4094107685) (lf 4094107685)) (node (lf 9003002018649834406084) (lf 1153035864822644772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304291655872)) (node (node (lf 1302559) (lf 1008898683561574440) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 8707709954294892953608) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 8707691961886615994416) (lf 15101305037) (lf 15101305037)) (lf 3457359)) (node (node (lf 128104447402121) (lf 7379562416274619760686) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 882808885621522444) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 8707718990081450033212) (lf 8121032745) (lf 8121032745)) (lf 1008913530189774888))) (node (node (node (lf 9597689991) (lf 7822176178857304195102) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 7600977402648716738632) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 6494001601647080685604) (lf 131405666967751) (lf 131405666967751)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 86869741076510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 134154580164676) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023635) (lf 6936804525309719674918) (lf 2023635) (lf 2023635)) (lf 3522847)) (node (node (lf 1351843) (lf 7084369473998944649260) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 134150350864396) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764496) (lf 1099005864239235120) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 8560118009301034107016) (lf 927837188803641390) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 134155988697100) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 8560172060188781084734) (lf 15906726059) (lf 15906726059)) (lf 1008913531129298998))) (node (node (node (lf 900812293645844612) (lf 6715398556030482104350) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 954875279510765644) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 6789194542823244169252) (lf 6510223439) (lf 6510223439)) (lf 1024123)) (node (node (lf 10671546515) (lf 783718702461075496) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 140746615259144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 8707664936990316838954) (lf 14564368585) (lf 14564368585)) (lf 3424565)) (node (node (lf 127005338443943) (lf 7527172396562072010796) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551768223) (lf 1062940778772611084) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990851) (lf 1098981675117281330) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 24741897609229) (lf 864791192066850870) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 7010555459613533536270) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833036972) (lf 1153052360450097232) (lf 130307833036972) (lf 130307833036972)) (lf 105564056027200)))) (node (node (node (node (lf 1597573) (lf 1144026468625399884) (lf 1597573) (lf 1597573)) (node (lf 130304812884139) (lf 100063880609846) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 7231889370199221420052) (lf 59928820162629) (lf 59928820162629)) (lf 7449976937)) (node (node (lf 96217938911367) (lf 7822284265248361283614) (lf 96217938911367) (lf 96217938911367)) (node (lf 133602945163411) (lf 140752454746120) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 7010609514903689986084) (lf 696403) (lf 696403)) (lf 141304358953151)) (node (node (lf 1302683) (lf 9371846801737359360040) (lf 1302683) (lf 1302683)) (node (lf 4228276267) (lf 1098971776693911560) (lf 4228276267) (lf 4228276267)) (node (lf 1728667) (lf 1099008062859870250) (lf 1728667) (lf 1728667)) (lf 3375433)) (node (node (lf 31338833158153) (lf 9371900847131911159852) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 140749299908620) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 8560172056890246201400) (lf 7047274535) (lf 7047274535)) (lf 918841536971112478))) (node (node (node (lf 2483134469) (lf 1144037461594194016) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 927847084408291392) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769924) (lf 7010609506107596963860) (lf 990906280989769924) (lf 990906280989769924)) (lf 16443662515)) (node (node (lf 5436219407) (lf 9371864810638310735902) (lf 5436219407) (lf 5436219407)) (node (lf 1387141674337452068) (lf 950360688256548912) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 729159) (lf 8781713118765142343716) (lf 729159) (lf 729159)) (lf 3252619)) (node (node (lf 999886538786652302) (lf 1144006672785539112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 1099005861554880520) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 8560136023695180660784) (lf 1810637) (lf 1810637)) (lf 3424597)) (node (node (lf 101716168319113) (lf 8265006131814288850990) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 134153035546636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474212521) (lf 1153029269363392572) (lf 128108474212521) (lf 128108474212521)) (lf 927848737165393964))) (node (node (node (lf 11208351879) (lf 9371702681051725103134) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 8265096218100487585864) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 8781397866791225835556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783975)) (node (node (lf 1220755) (lf 6715389554328785485864) (lf 1220755) (lf 1220755)) (node (lf 135802505339063) (lf 140753327874156) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 1153024869840420902) (lf 2023623) (lf 2023623)) (lf 3309861)) (node (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 792723697592205324) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 1153052358302613552) (lf 1892581) (lf 1892581)) (lf 3408241)) (node (node (lf 129204361715851) (lf 9371900848231422787630) (lf 129204361715851) (lf 129204361715851)) (node (lf 8486430125394151096454) (lf 140753326931980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1099005865178759230) (lf 16846250155) (lf 16846250155)) (lf 107214598537270))) (node (node (node (lf 2885804043) (lf 8264925058224903012382) (lf 2885804043) (lf 2885804043)) (node (lf 4362477615) (lf 9371954907919625748556) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 8707655926492527198244) (lf 5436448841) (lf 5436448841)) (lf 139654823035114)) (node (node (lf 12282159239) (lf 819747499211669544) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 1152999579059339272) (lf 3825655849) (lf 3825655849)) (node (lf 1777865) (lf 8707691958588081111082) (lf 1777865) (lf 1777865)) (lf 3506487)) (node (node (lf 8486285992611741450374) (lf 900814491527741484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019871287591070) (lf 828755793682972684) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7315726437) (lf 1153025970157371442) (lf 7315726437) (lf 7315726437)) (lf 3416479)) (node (node (lf 59926403964941) (lf 900819989085880374) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013001) (lf 1153018271159943182) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523735119) (lf 1099009166532264040) (lf 8523735119) (lf 8523735119)) (lf 918844288233209928)))) (node (node (node (node (lf 1597575) (lf 113262784905294) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 7600959383852160712768) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 6789194534027151147028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449747505)) (node (node (lf 783713206178758790) (lf 9371810767442782191646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 133052920774802) (lf 950356287928270862) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728659) (lf 8781496945983028166692) (lf 1728659) (lf 1728659)) (lf 9445881521099733975230)) (node (node (lf 10671579275) (lf 918826691282436136) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751533025017882) (lf 8707655911099364409352) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 9224371956932425629850) (lf 7010564485504485965872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490121)) (node (node (lf 97318121824421) (lf 94566322470956) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545776) (lf 140749434142732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257863) (lf 8707908139066776682552) (lf 15638257863) (lf 15638257863)) (lf 107212987891742))) (node (node (node (lf 11074084997) (lf 139651063988344) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585063) (lf 954868682172563520) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472298815684) (lf 1153025968144105492) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 134706416615636)) (node (node (lf 401421) (lf 927828392979054622) (lf 401421) (lf 401421)) (node (lf 31339772796967) (lf 134154580017202) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 6567806593440074252326) (lf 581655) (lf 581655)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 7379481350381815316524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 140753864032264) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 1153024870511509552) (lf 778271) (lf 778271)) (lf 3424599)) (node (node (lf 128105521225897) (lf 8265042160611307880494) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747289221) (lf 1062953972912341004) (lf 117111747289221) (lf 117111747289221)) (node (lf 1049465172316979368) (lf 1099005865044541500) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878307492130979886))) (node (node (node (lf 1122313) (lf 7379472335485979164702) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 1008916276016054344) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 6789167521225479897124) (lf 1712209) (lf 1712209)) (lf 1693419988264484952)) (node (node (lf 14295408773) (lf 7822194198753371848744) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 639585914816921608) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 6789194546121779052586) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 1026915284316102818) (lf 7379562415175108132908) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691372703) (lf 855774093314916364) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 8707691962986127622194) (lf 1876131) (lf 1876131)) (lf 3506545)) (node (node (lf 1053936882281627786) (lf 95665834098734) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 1098959682468478990) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1153035866970128452) (lf 8389500973) (lf 8389500973)) (lf 918841539252813888))) (node (node (node (lf 11476885643) (lf 7084369466302363254814) (lf 11476885643) (lf 11476885643)) (node (lf 4362477609) (lf 954876378753957966) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 7674647265562168016932) (lf 6510223433) (lf 6510223433)) (lf 14020088513050138345532)) (node (node (lf 12416360585) (lf 7527136365566029725736) (lf 12416360585) (lf 12416360585)) (node (lf 4362543145) (lf 6936714436824497684488) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 8560136020396645777450) (lf 680011) (lf 680011)) (lf 3522875)) (node (node (lf 26940786663461) (lf 7822338316140471222316) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592305) (lf 1062942977795899404) (lf 4362592305) (lf 4362592305)) (node (lf 7315693605) (lf 1099005864373452850) (lf 7315693605) (lf 7315693605)) (lf 3539325)) (node (node (lf 33538393350157) (lf 8265060179407863906358) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 1098992667817803790) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110621361574202983892762670) (lf 140753864851564) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 109964249989192)))) (node (node (node (node (lf 1597587) (lf 116559172304980) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025450) (lf 900825486912454720) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 114912724082885) (lf 7674647256766074994708) (lf 114912724082885) (lf 114912724082885)) (lf 7047094321)) (node (node (lf 927837191354310790) (lf 8265042151815214858270) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825623061) (lf 1004399484933111844) (lf 3825623061) (lf 3825623061)) (node (lf 12544200349672429731860) (lf 1098982773689401380) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 141304358772929)) (node (node (lf 14765211796) (lf 8265096200508301541416) (lf 14765211796) (lf 14765211796)) (node (lf 8389140541) (lf 6936804508817045258248) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1153019372953288752) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 97318121824393) (lf 7822239238048180518958) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 1062950674377408524) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1153051259327840312) (lf 16577781927) (lf 16577781927)) (lf 1144021518340046878))) (node (node (node (lf 13221798021) (lf 6715371534432717832222) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 9371954901322555981888) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1099008061383475220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134706416615636)) (node (node (lf 3422724115) (lf 9371900839435329765406) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 140752455139384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827033) (lf 8560081975002093977638) (lf 1827033) (lf 1827033)) (lf 3359007)) (node (node (lf 303139) (lf 8264925065921484406828) (lf 303139) (lf 303139)) (node (lf 69823350956079) (lf 140747017928716) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 1098992670099505200) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 7822338317239982850094) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172895966150788) (lf 1062963868517138444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960491) (lf 1153051259596275772) (lf 7449960491) (lf 7449960491)) (lf 900827140072210486))) (node (node (node (lf 13490004103) (lf 8264916051025648255006) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715651750) (lf 8265069198701746569292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 8707628904894762926116) (lf 53331750412361) (lf 53331750412361)) (lf 13872496543862660726840)) (node (node (lf 1237139) (lf 9371720700947792756776) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 846751500762972168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1098975077510545450) (lf 6510288969) (lf 6510288969)) (lf 3309867)) (node (node (lf 30239724216359) (lf 8265006130714777223212) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117023) (lf 134151424737292) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 7010609522600271380530) (lf 1892515) (lf 1892515)) (lf 3424633)) (node (node (lf 33538393350187) (lf 7527136373262611120182) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 6494001589552452780046) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 140753864523844) (lf 130307497500845) (lf 130307497500845)) (lf 1008911880586788928))) (node (node (node (lf 9887797121270128132100) (lf 7822239229252087496734) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751783085) (lf 1008922873085821012) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 1153019372147982372) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902529118)) (node (node (lf 101165137297544) (lf 864783495485456424) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115288719529) (lf 1153011673687425032) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007643) (lf 1098982774092054570) (lf 1007643) (lf 1007643)) (lf 3440961)) (node (node (lf 26940786663433) (lf 9371864818334892130348) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 828759092217905164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1099009162908385330) (lf 15638241477) (lf 15638241477)) (lf 3441023)) (node (node (lf 59927477723173) (lf 927841586850152502) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 1099008060980822030) (lf 1663051) (lf 1663051)) (lf 140203773452463) (lf 927853686511222860))))) (node (node (node (node (node (lf 1138821) (lf 112163273244748) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 1008906380142968886) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 8707601874500905631764) (lf 15772246155) (lf 15772246155)) (lf 1076488969238724782)) (node (node (lf 96217938911371) (lf 7379562407478526738462) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961000) (lf 1144037459111116896) (lf 105564995961000) (lf 105564995961000)) (node (lf 123159329751244) (lf 8781478931584518651940) (lf 123159329751244) (lf 123159329751244)) (lf 141304358985967)) (node (node (lf 118759605043336) (lf 8265042157312772997160) (lf 118759605043336) (lf 118759605043336)) (node (lf 4228358195) (lf 1153012773199069192) (lf 4228358195) (lf 4228358195)) (node (lf 1810587) (lf 8707908131370195288106) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 31339370061861) (lf 8265096202707324796972) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744825) (lf 1062946276330831884) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1098981675519934520) (lf 16443547845) (lf 16443547845)) (lf 864780749256523806))) (node (node (node (lf 2483101701) (lf 123158389522528) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060971) (lf 918839885421969472) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960662733) (lf 8707691946493453205524) (lf 130306960662733) (lf 130306960662733)) (lf 1657384043480219696)) (node (node (lf 122889) (lf 8265060166213724373022) (lf 122889) (lf 122889)) (node (lf 4094107669) (lf 140752455024682) (lf 4094107669) (lf 4094107669)) (node (lf 8117540287063797563540) (lf 8707908128071660404772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304291655872)) (node (node (lf 4228112399) (lf 1008898683830009896) (lf 4228112399) (lf 4228112399)) (node (lf 8389107757) (lf 1153024867827154952) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1098979475959775280) (lf 1843421) (lf 1843421)) (lf 3490127)) (node (node (lf 101716705222821) (lf 7527136368864564609070) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 936852081955274764) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 1098982775300014140) (lf 7047028777) (lf 7047028777)) (lf 92369916461096))) (node (node (node (lf 11208302727) (lf 8264898036627138740254) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 8265060189303468556360) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 6936723459416915230756) (lf 114912858267791) (lf 114912858267791)) (lf 8523800631)) (node (node (lf 1220629) (lf 1144001175227400222) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 134155989573736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728663) (lf 8707691956389057855526) (lf 1728663) (lf 1728663)) (lf 3178789)) (node (node (lf 1368227) (lf 7379517379178834346028) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 140747420631052) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1153049059767681072) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 140753058463756) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 8707746012778725933118) (lf 16846282987) (lf 16846282987)) (lf 100066497855542))) (node (node (node (lf 1138699) (lf 7084333437505344225310) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 9371900864724097204300) (lf 3288719401) (lf 3288719401)) (node (lf 663631) (lf 6936768495413189017636) (lf 663631) (lf 663631)) (lf 1040507)) (node (node (lf 12282159251) (lf 9371729708147047514152) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 6493893499862860808200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777877) (lf 1098976177022189610) (lf 1777877) (lf 1777877)) (lf 3359031)) (node (node (lf 127005875364007) (lf 7600959372857044434988) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144030826654) (lf 134151558971404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990819) (lf 1153024870645727282) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 59926403964965) (lf 864791192335286326) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 8707655914397899292686) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 140753864622160) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107215269625920)))) (node (node (node (node (lf 1138823) (lf 954876383787122766) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 1144014369366933558) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8707628896098669903892) (lf 44535388872717) (lf 44535388872717)) (lf 7449976913)) (node (node (lf 113810124955783) (lf 8265006123018195828766) (lf 113810124955783) (lf 113810124955783)) (node (lf 100067571941522) (lf 122606552645644) (lf 100067571941522) (lf 100067571941522)) (node (lf 1745107) (lf 7674692301558441803812) (lf 1745107) (lf 1745107)) (lf 141304358887615)) (node (node (lf 1269907) (lf 7822338313941447966760) (lf 1269907) (lf 1269907)) (node (lf 4228276251) (lf 1153014972222357512) (lf 4228276251) (lf 4228276251)) (node (lf 2056395) (lf 1153051258388316202) (lf 2056395) (lf 2056395)) (lf 3408201)) (node (node (lf 57728185999397) (lf 1008900882584829996) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 936846584397053964) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 1098986073566511160) (lf 7449927719) (lf 7449927719)) (lf 927848736225869854))) (node (node (node (lf 4630618117) (lf 1144037463741677664) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 927847084676726848) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697860) (lf 1098981673104015380) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577880243)) (node (node (lf 106505) (lf 7822347315643144585246) (lf 106505) (lf 106505)) (node (lf 1387141674337452052) (lf 1004403883784994864) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 974937) (lf 1099008062457217060) (lf 974937) (lf 974937)) (lf 3514795)) (node (node (lf 999903581552459926) (lf 1144006672785571880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 1153049057083326472) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 8707709976285125509168) (lf 794719) (lf 794719)) (lf 3473749)) (node (node (lf 128105521160357) (lf 864786794020339758) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747322053) (lf 140750105313292) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542600) (lf 8707800054874742849596) (lf 128108541542600) (lf 128108541542600)) (lf 1008900885470511148))) (node (node (node (lf 13355835527) (lf 6420241643651337650206) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746027) (lf 954873080487510088) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297806) (lf 1153012775078117412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114783927)) (node (node (lf 14295408787) (lf 7084324435803647606824) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 134156392226926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 1098982773823619110) (lf 1630359) (lf 1630359)) (lf 3326245)) (node (node (lf 3020234789) (lf 819749698234925100) (lf 3020234789) (lf 3020234789)) (node (lf 69823216672799) (lf 801730896981164044) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 140753864359984) (lf 1925349) (lf 1925349)) (lf 3441009)) (node (node (lf 783720904639398026) (lf 1008901982096457774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646665) (lf 134156391399436) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 1099008064202047550) (lf 15772246187) (lf 15772246187)) (lf 900825489529700416))) (node (node (node (lf 10403045515) (lf 783713204634501150) (lf 10403045515) (lf 10403045515)) (node (lf 401455) (lf 112158508515404) (lf 401455) (lf 401455)) (node (lf 6510223437) (lf 1098975077107892260) (lf 6510223437) (lf 6510223437)) (lf 1711436586065690716)) (node (node (lf 10134659209) (lf 819747499480105000) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 1153002877594271752) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 1098979475557122090) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 8486322021408760414342) (lf 900814491796176940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019320927797406) (lf 846770192460890124) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258181) (lf 8560226096787239862322) (lf 7047258181) (lf 7047258181)) (lf 3441021)) (node (node (lf 33538393350181) (lf 900819989354315830) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 1098981672701362190) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735087) (lf 1153052362060709992) (lf 8523735087) (lf 8523735087)) (lf 927851487487967304)))) (node (node (node (node (lf 1204363) (lf 1144027568137027662) (lf 1204363) (lf 1204363)) (node (lf 846773498580123812) (lf 7822320312737077985344) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827885064449117683724) (lf 8707655917696434176020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726417)) (node (node (lf 927828394254614662) (lf 7527172388865490616350) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089971177395601554) (lf 950360685974847502) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 1098981674177757220) (lf 1744981) (lf 1744981)) (lf 9445881521099197104318)) (node (node (lf 12684845205) (lf 9371864816135868874792) (lf 12684845205) (lf 12684845205)) (node (lf 11585104751533024952346) (lf 1098975075228844040) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 6510321749) (lf 7674647272159237783600) (lf 6510321749) (lf 6510321749)) (lf 3375437)) (node (node (lf 101716168335525) (lf 1144008871808794668) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 846777889042399244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1099005864776106040) (lf 15638257831) (lf 15638257831)) (lf 89620801880094))) (node (node (node (lf 13221568645) (lf 139651063988348) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 954868682440998976) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1153035863748902932) (lf 1695823) (lf 1695823)) (lf 16443654372)) (node (node (lf 663565) (lf 8265096195010743402526) (lf 663565) (lf 663565)) (node (lf 34638441930791) (lf 140752455090226) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 6936741474914936373286) (lf 974871) (lf 974871)) (lf 3293453)) (node (node (lf 532511) (lf 7527055302971760164908) (lf 532511) (lf 532511)) (node (lf 35738356211759) (lf 792711602964119564) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843423) (lf 1098982774494707760) (lf 1843423) (lf 1843423)) (lf 3359067)) (node (node (lf 128104984289417) (lf 900815591039369262) (lf 128104984289417) (lf 128104984289417)) (node (lf 7822338331541218279556) (lf 140750239547404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541313192) (lf 1153049060572987452) (lf 128108541313192) (lf 128108541313192)) (lf 927848737299611694))) (node (node (node (lf 4899282953) (lf 7527046288075924013086) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 109959485259848) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 6936741473815424745508) (lf 53331750412365) (lf 53331750412365)) (lf 1693419988264484920)) (node (node (lf 14295408773) (lf 8264916056523206393896) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322675) (lf 738665108095467528) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 6936768498711723900970) (lf 6510288981) (lf 6510288981)) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 7527136367765052981292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 936838887815544844) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 8781478939281100046386) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 1053937981793255562) (lf 1144009971320422446) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135754527527676485877828) (lf 6493992582353198022670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 1099005865581412420) (lf 7315497005) (lf 7315497005)) (lf 927848738507571264))) (node (node (node (lf 13624500363) (lf 7379517371482252951582) (lf 13624500363) (lf 13624500363)) (node (lf 401449) (lf 954876379022393422) (lf 401449) (lf 401449)) (node (lf 6510223433) (lf 8707664933691781955620) (lf 6510223433) (lf 6510223433)) (lf 14020088513050138345532)) (node (node (lf 14563844233) (lf 7600923341861002149928) (lf 14563844233) (lf 14563844233)) (node (lf 8120705081) (lf 8560027915313891016712) (lf 8120705081) (lf 8120705081)) (node (lf 1007699) (lf 8707709972986590625834) (lf 1007699) (lf 1007699)) (lf 3350935)) (node (node (lf 31338833174565) (lf 8265060173910305767468) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575929) (lf 134151827439628) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 1153049059901898802) (lf 6778560549) (lf 6778560549)) (lf 3359103)) (node (node (lf 59927477755949) (lf 918834387863830582) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 1153035863346249742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773485263) (lf 140753864867950) (lf 140203773485263) (lf 140203773485263)) (lf 109962102538312)))) (node (node (node (node (lf 7158066364012550996100) (lf 116561319788628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 9371846814931498893376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 8707664924895688933396) (lf 130306155323595) (lf 130306155323595)) (lf 1657385143260479568)) (node (node (lf 1006739465) (lf 900806794946347038) (lf 1006739465) (lf 1006739465)) (node (lf 4094058533) (lf 1062972118612672548) (lf 4094058533) (lf 4094058533)) (node (lf 134704738771141) (lf 1153025969217847332) (lf 134704738771141) (lf 134704738771141)) (lf 17249059040)) (node (node (lf 120958896783508) (lf 954855488033030184) (lf 120958896783508) (lf 120958896783508)) (node (lf 499757) (lf 8707691939896383438856) (lf 499757) (lf 499757)) (node (lf 8389369941) (lf 6936804530807277813808) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 128104984289447) (lf 8264961095818015064110) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 134152767078412) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1153052358839484472) (lf 15503777959) (lf 15503777959)) (lf 900827139132686376))) (node (node (node (lf 882795696851320965) (lf 7084306415907579953182) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 131403519221931) (lf 105561438748736) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 1153051256911921172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443539668)) (node (node (lf 12013707411) (lf 1008893186003435550) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 140751649865788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1153018272770555942) (lf 1777863) (lf 1777863)) (lf 3408159)) (node (node (lf 319523) (lf 783720901215895596) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 738671705165299724) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1153035865627951152) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 8265060175009817395246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 134154377887756) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1099009163579473980) (lf 16040960235) (lf 16040960235)) (lf 918834390481076278))) (node (node (node (lf 11342520453) (lf 774706005379743774) (lf 11342520453) (lf 11342520453)) (node (lf 8781442908838841073806) (lf 927853681746493516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465225) (lf 1098971778572959780) (lf 5436465225) (lf 5436465225)) (lf 1693419987324829752)) (node (node (lf 1302679) (lf 6715398561528040243240) (lf 1302679) (lf 1302679)) (node (lf 9076653869361651925158) (lf 855758700151930888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 1153018273038991402) (lf 8120967257) (lf 8120967257)) (lf 3326251)) (node (node (lf 88859811084653856798556166) (lf 864785694508711980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015642808479) (lf 140748494503948) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990891) (lf 7674692309255023198258) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 26941055131661) (lf 7600923349557583544374) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 6494019603950962294798) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233612) (lf 1099005866386718800) (lf 130307833233612) (lf 130307833233612)) (lf 1008913531800387648))) (node (node (node (lf 1171471) (lf 8264961087021922041886) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 116556555026516) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085573325) (lf 6936804524210208047140) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544902398014)) (node (node (lf 118757323341960) (lf 864783495753891880) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953526455) (lf 6494001586253917896712) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1098986072626987050) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506497)) (node (node (lf 57727649128487) (lf 7822347323339725979692) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421881) (lf 846773490995822604) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 140753864376370) (lf 15638241445) (lf 15638241445)) (lf 3473791)) (node (node (lf 59926403915789) (lf 927841587118587958) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1099009160492466190) (lf 5302231115) (lf 5302231115)) (lf 131407143362735) (lf 954875282128011340))))))
set_option maxRecDepth 524288 in
private def p24220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8433948cf9dc61952465c0d301c6139c080449d891a127241cc44901351bae28385011d7909ae465826b107214d437588d901c6399446b853709d6151c75b88cf05fe1a7408088db11ba031c06986430cc6235424684db0a3e1cae24e872b0e621db43a3875b0ef61dcc32a867d0c1a19ba75bc26b1de53aa670a875a9ccb09ac09c883891a7386c08e48cb84d620e4293813911ad09ae29e86eb01d60434097832d06c6237429988d90c863bac46786670cfe1ddc3bc86f906be232c13588d306320bdc1be48d391a6235c293853d0dd603ac086812f065a0d8c46e853311b2190c77588cf0cce19fc3bb87790eb23adc46a84db05ee1962469c6eb1dd63bba468c6431d510afe15f86e9862a1ba4378c76d0de123363318eb48dd7399446b85270a6e2334469883901b6236c46888d909d6151c34e88dd0cc60d3c75a877d0ebe1bac7014e65919a234c41c80db11b2191426f82ef05160d0c32c8e65057d1b9e3bc86e691a7234446988dd1dfb037c76c48d391a6235c4688efb8a4e043429e80df09d637fc2a383830241234e46d851b11b2137c33185330a7a233432280df1bfe0cb433f87770ef21ca439e87690a82234c18c867291a704344698e7f11a9234e46d851b11a517e62fc8ef49df31964732ce650dcd3bde75c87588e671de439984b89deb1924326856a9c93123c72447018e061c02468c8cf11a23bce09b883891a3233446c88cf05e2191429e8eef11ae149c27580df1bfe151419688db04f20c741be86fb0dfa1db43af876b0eba3b0c32c852109c22342778c77f0e4b1d4c3924eef8276233a701c64505de380a776c5a30ba636ca775c10d1d7d3ba626e84750a813b9e2cb85b29dcb386c0904ee389660f62770c5330c8e0d1433f4e83891e3a0a362c7030d893b7e3af86ea9dbb174c6fa4edb8a760d7434a8513025d3b6629d835d1bfd3b5e33586690ad53b5624986690c653b4e1df84d28953123c25444a5875e1292768c5790bc13b3e1fe84329d9b174c33c4ecb891e12923a2c7470e893b2607483c709a53b1e2c885790b653b162fc85fd0ad53b0e3328ec1863a19ca469c4d7091a127406388d29d7f14f41aa8ebd81d604ba469c10d023e14b423888d29d7704340904eb98ef21dda75bc0d3023d3ad62998647069e19fa759c0d1019a007a758c3c307f13abe3b6876a8e5b1cb4339875f0edd3ab61ed872b0eda1c3a755c75f0e592346468848311a53aa629986631d4219fc753c76b0eda1dea752c0df0201384e709876a8d871d1c36147638e8a1d1c3b14ea381c6193c1704ea18cc619ca2f4c5370bd13a7e08a812e82a300c40a84e9d89ca14ac253459f8a520ebc253459d8b3e16742694e818b961812733c1470b3e399a168c147060a0b44269859f1d0138ce2af85631c6539a62c38e689d3715e42d84e998b02178274bc57b0b613a562ac86369d27157c31b4e9180ea1452737c14b1cdd39462e28e509d1f157c2f04e8d8af2165c0cf85b09d170e3c1954e578296395a119c5bf043d01b62de823300da0722744c2410b2e067c72d4e87817e0a3e0a5828e9d0b01b411681c89d07148c2544e8180a605b273fc52b024139ee0388e7a9cfb052c31682929cf708f40e94e798af2177a73bc5810c6d39d62bd86369ce70e1412282869ce301ac03e42978296155c2af817100220a5a737c00f002e05c42ac82969cdb15ec7294e6b89ca134a734c4a30c7d399e029816e9c3f00ec70f4e658ef21d62731c6db0d5a38e2382c5910e0939862c285e09bfb173428a4429828a37f2210c429084214520acc1450afe056272fc5851cbb05140ac4765809e134a1dec39f07791c1634786048db31b643b287049cb701340b64e598b1205560a281548da31d943684e57817e391236ac145007a162c0ac46ad8d5a1b522e0c5c10b86145272ac1190a29394e31686369c7f051471f4e51847607420adc145000e056a727c14502b5393639d86b29c77051471d4e4b828a15fc0aa473b8eca1b6221ac4c305c910be21a8503085d1ade39d86b69c9314ac2544e478d6a1c263ab87089c8b18b414a4e4380d607b403e4153828a054a365c7570d9539062e7807703a938fe2c4862d052a00240ad4e3d8b8a179a71dc28f052200242a8815a8bd3148c27185448bcb17942a785e89c730504021822d02bd1af63bc86bc813b15f42d7409b8136003c04e4e378c5a18ea522c47908e6119c5224e35829638ce08782949c6301042c6815e9c5f052c70d801f017e0472716c5af035615e410f4e2b80e61452714c75d0ebe1bf22dcc5b91082169444f4e278ec21c4e3a987128b73169c2d188488b6f16e42a685b69c4b14dc24784e309a52bde0bf817515ed388e086812c88a314e42284e218b96181a1fdc5c90c050fd61fd84bf07e9387e1cf84a30b0e0ef270ec1450b16056a2e4c5c90b8e145270dc10f0222007a70cc4ed0209385e39f8e158eda1caa709c76d0e7d38460a2814703811c9e29d84d30d0a1452357c6af0e4d383e29c83c3080211f4226445187861142706c3c30a6e12042264e0b86062122305c631052918262e581d6820f182c2ab860881fb041c26180fc9c1301d40ea4e078af616ba702c2eb065e380e14582be9c03380409d8137117d38064488139147137fe086812e9bfb00e40ad4dfb817e0a4a6fcc13d02a1) (q (ReplayFast.packedGroup 6 0x3dce1a48f729f27190c32c4f818b5616b42b5496186b61a524afc2430c0d1b3e38586ce92ab13ac4aa45fb8bf617dc2b549458c8a0bbc32d463f8c7e034c4a2495b822a02240964957879a134a4aac5271e1d18fe4b0863f12ae256c4a280c712a9257624e8f611d5613e43b7866e92ab14744aa849d09b6257a4acc7690cdd25562e98eab0ede3e4a4a2c95d0a4e3e0246acea90ca9214e33284fe89731cd438884b90cba0f6406c82e91f7118fe4ae8f1b12aa256c26c89610a3e3f0c06388d510a61274394871f1d7218fa499c0a1087518fe06f895d1e36255427585250a8a11fc4ac83c108aa3ce4711894500fe18fc49948d59f86256c4b0895d09d614942a2847f12b2020c28f8f1b12aa0f0426c84551f161ca4755871f0ede10ec27c88d49f8b036c466864709721df27e1c95d0a4a3e02703c57b1d2a381a37ac3150dea1dd27e0c40308653efe31586369f7b0384032495d92ba034c2958f809f770bbc32c4fb980aa04127dbc3c308953ed607181049f67016c07080fe9f63169417c865e9f5f1cd43888ec89f5b09447104fab87fe13fa7d4c4c109a203fa7d3c03b07753e961dd858308613e8e043808d003d3e8602b85a9119d3e7e21f80a90c493e763238f5292c71c4439a89629f3710042294f998b160ef27cbc0df1c453e5626881049f231c943a1495d92b6257423d851709ae2584297873f1c2a3abc7c58f9112ae174c7c9c6650cdd3e462968f809f1f038479a4f8d8786121a7c5c0c709393e2626684529f0f0d8c0974ead874e1474756849a91bb237424e4f859e3e19ba7c1c4391de219f27c0c32b02453dfe0478e229efb149c0904f7b9c2a12727bcc4d1025d3dde28784329eeb198c7b7c6431edd3dce2f786809ee312dc32c4f6f8bda19f27b6c4f90cf93dae3318f698c8619f27b3c3c308993d961e0843a92c7168c467494586ca0d7c4b18ee112893d8e1d284988ebf03b43af4f61874e126c20a871b0e5d3d7e3738e029ebb043408e4f5b8d5e1d527acc52711a53d5e072801e9eab190c7a9c6630cfd3d462e986229e9f161c1dc4f4d9d52126231fc5f1087d18e631f85510c713d2e29385449c2f145c2978e1709393d260868f478a560472062c0e501893d162e486069e87199c33f4f138c9e1a52786c16305c93b2676486549c3b00f470e4ec989660f5a745c5a30cbd3a161ff84389ca317bc1a686829c63058c16e4e2d883e145257bc0030d691de60198037094d1db607687678092134a3afc0e7003d1d7671685b68eaf146c789475384ea3c320a8c57702a11d2629e8ec88e8f051c7284739827e3a1239bc2131d151c0e0be8af68a830614718415f827e057a0e4c14103910ea61ce83a887570e741d543ad873a0eb221dc5310875126624684988a5f14bc2a0467f8a6619fa094c53502511a0629986808cfb14cc33e443f8a6210fa21cc531087110f6298843c8deb1c0c37a47158e8e1c52001c75700051c1e3b387068d931d9c364471b8ea61c6a25cc75f09711cd63af875c8dcb1d7c37246ab8eda1aaa371c76d0dc513fe3bc84fe8ddf1de437746f78dee1d22385c6f70e1513fe39b84fe8d571ce427f44b98e6a12e2001c6ab00053d062c68161827e0582774c52f1dd13cfe0e8855f039e3cf600b82949e7718b406082c505251296272852909493ce60868f3781be04ba341c5330d053a7e29e8e9e9d3b123c74e406d828201b273dc1491cf5396e0a38e5a9c4714f47114e4582963912305c14b0c1518260a4860887770e7c1dd4633892618ca704c1491c11031624a80c482af05140ab416f828e05ba0b8c14702e1073e0a481ce8a9314dc2a445458a6e15120b6c14702d905ae0a3816a82d3051c0b444ab891e12aa253c48f094d0ede1cf83b687730e7c1dc444d8a7211321e6c3a10799075e0a481d683a305240e841d5829207520e9c14903a5113e29c844e889714e422544538a72114a34dc53b0d351a4e29d86928d2f14ec34b429582960a52149c14b05250a460a582909bf7052c6fd41338a7a04ca096c53d025904be29e812e8d2b14ec34a46998a761a6278dc4e91e353b563248ed49d13051c7444e418292390279ac01f1d66037407f45478a6e13a42a34f3386320482798c0c702393cbe08680eb06be04d629e81349bff14f46ff4f2d880210c2098c53d02613bde77b86589e5314ec79446eb86c61baa795c5590b613ca607583631bfd3c9e26881009e4b14e41e184d29e471bc435f4f1b8a6e3c6a790c7730e3b1d1c38e4f1f8e621dca78ec57f0b653c6e29284830a890fe626783f89e27137c7894f198a6e1a842a34f178a4a3c5623f842a9e271dac3394f118eb61952714ce2906f91c463af87108eef1de429987770cfd3b863338ee08937123424d4f0f8a6e151a786c5a51a8d3c2e1e083d89e13189c783c75d0ebe1d3a782c0fd01fe038c1824f03899e03fa780c65d0bda3ade75b87608e631d1c3984eff8a6e13ac2a34ef3809e026238fc7790e3d3bbe29986430bde18943418ee39d721d2a252c48f0949167e247859e9d7b16a42708057078211841ec4eb78c4a1d463a987508dc31dfc3a986e08ed7196416fc2df0ed5399675786fa91bb3aa432c48db899e133417048d988021452395c51f0e550b7e3b6875a85bb0b7426882de8e57198c321848d09b61caa46bc66511ab) (ReplayFast.packedGroup 6 0x178419485d11031431639f8eaf11ad206608d80c7073e064c09c882b1032199427e84db104d430e33284fd104543061cf83a30865421e03190be989341bc614829b18112fe63028452962706a40ab4b038bda020c5fc496192c21a4a381c519210d05fe0bf8b130e0631240c48b02a17f0e7c1d084ed07ed42f68218e18872b09f41ca4f85829a420c0fe908895ff2bfc10c4d578a7612441d084698c9e355a22ec45d08ae11a43f7445d8ffa11743f6419389ce064a6c2c10d0a29358e5be8b9d03c22db2589c17f162631ac0bc8cbc9aaf038c2694c9581d60b9263ccc79192a321c14f8d84992b0a6c14c8c9498f331e46ab82a51ac53d4640687fb074e208a2e3c4d70a5d13f628f8f8509390c4e2398f5086230c4c27e83108ad716442e3856a8cf309cc85e46718ce213c433c50bd8baa188a70bc4df1c2d408e0389022930b26642f689848a8304fc2a044bd899612f407f50bb829207542b0801e954f2a9c0f28a92a1732abc0fc8ab8a16f165c0b550b5831607c413550b38afe06c401a81568bc7155c2f150b186a60e4a857c343112942b62dd81c8a15721cc1a4853b0a7a0d1c44a50a9947604e444950a7809a05a2439c3310a7614f4199833510e542960198064a147011c0b650a18a7614f4433834b136542660209098a13f166c0b641618082058284ec5bd039108de02182372131426e023801e91cf239c1a5883aa133163c0af50978bb615aa84ac0710c11416e0228096896f166c72d42bd854e0aa464b42bb857a12dc15d4d53804e37e263ac5c5040e39ea400c02d1bf117ce2f986808fff20043ff801e984b13ac0804c05980a309464182a31aa525862b0905b12c2180a60ec2a9053a318a602cc05183a0aa463a4c0585360a746024d559aaa0aa414e8c769aab32141518d54a12716fc2ef509187d615f401b83baa11f1374846c51b0a5d3dce3338f729f5f13842d18fae9f23118c2f6908d0cfa12bc259852f1f2210e2846c77f0f021c943a28439095a14ba845cb7f18ce07fc6974aff84420742579c0370afa0fac1dc4af18b4a168c483419381a6129a0c2c7510e8505fe0c2818b02fe064c5784185830a06440bd8afe830b06145795083a116420c5b781e716a5420e0f69082a1172eac64981e519ed422684481e903f63172844cb7503c62d6a843c4df08de3fb25d1cba3210e33ec0f48bb4a10f07ac1008b709747369467881ed17451fce41385a30fe542165d781e519f1420e0ff8c56a103317c65781e118dd41fe5ae8caf03f231ba83ecc7116be07e46585079847e41e283dce090a2941e62e581d0a0ef017c02d801e830b061462250758352054a839c28b110141c61458a0698a7314c83881e703ca2e42838cc7703da2d3a629cce518a607fc5b5506f9ab231ec1548c20a0db41b45a781db16f541b60f281df18c541ae5b58cd303e2314a834c58502a9419e29184e31e1d419634b86990c9a3b5a7a1c6431e85418e28c852ea0c315542b38636a0bf154c2b28636a0bb00e401e84a6a0b7156c2b08606a0b305c4326859b0d35415e27c8438a0ab0e941ed5053826614442678452a0a31dec757866ea09f18b473b504d852218c43178694a09718dc2c384a68b3f13942cf41239dea1a6208dc11b0a0e048a824c6650ce5411e76b85f98d2a17e434b50458aa20a42821c4c3099e0fda820c3211b85357e18f8d5e9df3191477c9028a07f036c7ed4f238c8a1daa089cf230629039608980e5025d40f636783a8818b044c06246e982160c8433286e88ddb0d0c06d902902161bb43618128a077196416f8678a073043408f5037a052282281ac449090d40ce1ff843c9eaf143c34b40e981d23d5a374c28b06861ba481450318bca37d276dc69d1db53f563228fd49db73de478784c109863b6a7bcc5070a0a0d747bc835d0d2904c60498130a053036c81446778dea19da805c10f051d3f6e8058fdaa05f0a2c1a183211ab940b6087811ea057149c08e50298686380a813c51b0ed540965c581e519b9408e12881cea0431b2c35a501f8c8a190c5085019a032408480f8cd703f62da2810c1db03e207bc5b7501f83c607945bf5019a032319c5a681e918a1406680c8b4b03ea315a80ec1db03e607bc67b501b83c6079c697501983be07745a9501783b607c45bb50158072404e2c48e4ea0230d141a4834b10c9403e2d18eeea01b00ec1de465b8e661d6432d500b9dbe1df477045958a3a12722c9c5950b26134a804c60304bd401e28b849ca00b11f4216500383c607bc66f4fe999663fa46e150018a2e11ec3bb4fff8c8e1dde3bb852e9ffb14f429d836e91bb145c46e4ffb940622ec1a78a829ff32a241a788c49803353c0558c009fef136c7fac51d11b93fc626d851d1fe1126e1d3849a9e3f3c7c7504ff38a3e14845314ef78cc63bdc33f4ff18c8a23727f7c7450a5d3fb632c87630a5d3fae3b786769fd30a7c6bf4fe78a5a04827f2c38d1e1d3f8e26d851f11b93f8626d851f1fbf12747558fdd8ede235a7edc3451c053f6632284db1fa91dae3b588d69faf144c282811c9fab3bdc7704fd380c60c040718e189fa30ecc06b8e9c9f933f241f847778eee1cf21cac35307293d8626c8f609f9f09bc2f786249f9b11242444e618b8a39827e5c29d06293f2601b83bc9f8f0e8c28a4fc3874a10b27dcc4d10269))) (q (ReplayFast.packedGroup 6 0xbf4493441b8652179220bc41709de106a777c26f1ddd27361a3834b139945a61cd839306ae1a7a8b3c60b0a29459613f8392a2c7136c24e51618cca437a74dc57922b23a6a8afc30322bd110e2218514a16b2f2c85a8caea2bf37d42f2832905020e6a8aec329071e17945e580b51a91456e02a88cf89c2168c23588cea2b3155c2ef50b184fa42c28abc4c109860b82315c62b0cd93a4e2a78e92a2ab020c21d5153a27a39da8a8c62b0cda153c7df4ea99d523ec28a1c6632285453e322864311e1453610885e4a0630ca4818514b864236ea7f2c2731a91309e7f2811a983f35546138c070536307a8a4c2d705aa134a8a3c26f133d4516139894c9b3f193c34c49598cca214c4ac4d299a52367c3098d98a28741447aa51418c5a3c5289fc5810b0612aa89ec5510abe177a89dc38d023544e6270903aa26f235c2d19104a26b193c899cfd70d35214e29a8852a263136c2708a4ca25f1914177876aa25b17140e850c5a18a14ba895c5851c9d43fe87f8658a253148433751278bb20c9c33845898b123972892c66f1415448e1a5834713a53bde3218ef6a243160431a511f99f2337c0f78c60a23b0f2c229511b8a561452825c52b1c93412c7244f4d8b5214741d38f4ca233024400f4fbb8c8a137c7dd51178652046a337c66f11ad44561a48776886b130421a511386963d0a7c6c5d900f610621fac3f71f1a0fd2888c5832019443e3228fba8d57011c032440b9d5e385429084db0932102c3554f158b1218da227c44f08a60f0c245466f9e2a1da2205c40b0cdd4436069811a9df30bbc77c510b89ce4362884c0d31e9e441e3bc80fea20b0b7c2574e6586fa399433851038be240cc7ad8622a20311cc2f890331eb60c4a819c5f120653ac627484811d613c26784865c819f033c06b801ea1ff0b7c337500982923d626d2cc6d2036336a6b4c893145e279c04186ec9ac315740a4856320110c2e0888120860f0c1c67d8d6906163692183cd6119ee0c1c6724d61861a0c246b050fd83aa153c72750fb874212442694f4d89b63d327a7c7bd09ce3d3c86c4f8f89863e3a840d08121f607cc0ed8d0ca1f735240f38cdc9e4f130479350f98aaa157480685b1208543de2868e1b09a615741e650f58222101403c4b3f96862cfc0f98b40a1e7052c0a382e29ea31314249829505c53c0e0718f51020912fe25f8f0286f30de41bb837b1a690de669483791b1134ae1bb837306f634aa855c333215543c627680ff0202018c18250ef821e052c14985651c3543b609d813711812a6626d8658952f2a6454b84d2a1d713b43de80d307d203fa874d0cf0cce0c6c14590e78ef61bc418a46ab891a14743554f01a0663d6c31246578c863c02257c657095e197a872c46b0b463ab2871c6430bda1a0c7789032a1c3147426d90e084eb136c13a85a51d6f3adc7d849eb949e1ba44f550e18b460e9c7a6cf4d0cbd214e08588529feb136c77c89ee9d17147426d849d1fea3854322875b1d1627c286fc4db09f93c361b0864f01c60c0478647978f2e1e6400f50dd81c2017407f50db81a6047286cc0d31c91435e27484810a894356075835f1bfd126e28e849aa1570cbc19a88849d9b14847664ead89b23ab2850d0ab214139463238e50a037076c80d45c78a2e171a855c2232155434e2c88e9aa0eb00d483a4f8781d63e1a0a8c13d02a11d1e1038746a1a314cc39550cf8cce0cd486450cd85fe038c61250cb8bda415c34050c98c8619fa7f7c7510c4d39ae2478e6a87c301241f083cc92c30e7c2b285530a5625827c8c6671f213d4626082e28f671eac3d985d710153c5e6cd8caf054a36ea5ffc55b0aa616c25fac5610aa617843ff4a459fde1dca396c72d0939203618c811a8f57174c2ea87aa8fff14b486047fd8b5e1fcc6f447f18aca154c31e47bd8a56064a291c5650aa618dc3de87fb0a4e1fc43fe85230ba6151c00d8125002a025c5fe81270156373c1c48d488ffb006c09280150f7a025c2b0855b102a020c4aa869d0ffe20da3f8c5270036049400a87bd012e15842ad87f11e36151c3fe869d010620343ffc6030bda2ffa3f8c5270f7a1fec1cf83a30866006c0928015012e121452287fd01062fd23dec7fb0ab6154c3de85af1bb23c5c40587ff0fe13c5e2a9855b0f7a16bc1cf84e30a4620cc3fc881f0b460e9c6eb4dd9873e0e8c78b47ff873e138c006801d003600542938dd90ffe1fb426d85a31be2375c34e8f510c8619543ac8f159d720d2c7aa4dd9873e0e8c78a47f1873e0e8c78b88068a470e7c27187fb0ba6148c3fa881b074e37623dec4e909023d2a291c5530ab616bc2e9852108120e7c27187fb0a6a37d46f48dd90d3a168c2d28f510fe21e7c33180c7060619bc612876901c63ae446687bc89c7138c2918ecaa18f0e7c2b2855309c6148c4b050c38a4a3c3a581c39f0aca154c27389618c6e3b2a40cc66d0a291fee2a985610bc2177c2e8839f0746156c194852d02360484216851310323c6c23f87fb0d3a3c3c26089608ff7006c0928015012e154c2ad85af018e0e7c2b0860303261fec4198837102a1fe42d18b028ff7154c2ad85af0a6a1fc486490c3218e199c27e85a310351fc63f887fb0e561fd2864c4d909c2206a863c55b0ac2180c861801b024a005404b85351606204c395880e903315842a985df0a5a) (q (ReplayFast.packedGroup 6 0x3aca203c06300aa031c204918b0c7217944c28389035206dc203498580c603bc2d6805b01a206f477245ad8ab6159432990fa880f3c5c20385d70ba643944b741c387f6133452a8e8701a210248c5852709d6255434e8125020a03840e190d713d616b44c2830b0502025c1c9836f158a148c79a4ac5828e358240cc5650ac20e8c40c49858c72393c562827f020e2612562c639024a0e4c0dd836f04aa261620485e51e2e31e42eb85d3130927ae07080d11c2242fc77241c389d6041407080d10a4e070c0e28ee50b5715542ae85ae838b154c2ad85ae838713ac08280e1099e03444aa869d0a4e151470881c506160a0479a839303860e8c1b7848504a6095422941c59c2213ac08280e101a2149c2d581c51c9e154c77245ab9c2213ac08280e101a2255434e85270a8a09fc564848487f7295406880c70812462c31c84cd12aa1a7429384eb0a8a14dc1c783830836045c1fd80ef00c6016c1db8485037a101402a85ab13d614545488ac508262b2a202c3a3080a3aca4f5c50b1735164e2c985ae8b5714d42d590e522ea0bbc4f7872b13e116ae4f58a050b46372c6e284131765101e4f58a050b4637321fdca55022e10244aa841b07060e3c1948319099a3a1c06880cd018e462c31c852709d6151422a869d0a6e049408284c709a203847f490d71f32410c2d085ad0b56393c1fd81bb028e05c481884070cc218ce7fd9036880f006c28a8633080e3e0281bca052312174c6e74ffb89b614742ca872d1c2a407c7884a05824a0d2c7fd86e9140940c604b90bb04c13fa60688485037a3fa472781bb038a165c2d74fe981c2131c2a9917d1d66101428a4a5592aa13ac07e8fb300be018c08d838f037a29527e5c63920de0a748ba4a558a463d624dcc60d17f5133686680d1019a031c17f88cb0c72038c27581050a4e151422a89550d3a10244dc8a55099a0e24469804700ca435c1f78fcb0bca41d46c6cd8d1e2e174c2eb834b13313f2e0a3830b04fa3acc2ad816c899b255434e82ff119643340638a5509d6149c2a289b907260cb429b80e3020a0d4c0908d950ca21334088851101a218e422a8fcb21ae0fbc6c64fcb8c72049420491870b6e3f2c24284530c0a153c2df8e5d0442248a6cac1110a1a038c87990fb0eda3aca6c6cd8d09b6165470a875b1f62438c2e991449b1b24842d28bf985f2365a52ac4eb12aa149c2a2869d219a26e406880cd01c60bfc082812508123f4c02d848514aa0e4c0de835315932b240904b9b8b2645f42d74ac98222386c04a89cc94ab0e240ce88d2939b156c1d0856107462fe24dcc0d1019a031c17f88cb0c72038c082840906320ca41c783830836234c02389b902a642941f483ef1247248c4e682f904d6175c6f449cd9b2a2e6c2098d8c9247169413585d7216a3522490c9212252248a482c5a30b4a2414485872b121926e6071810500aa18e47e98163034a26e42d190e5139a37324dcca5509b616543948eab1d721dbc76689b91ee6296a52aca4f225229420dec5550aba051c0a285af037909c65648a5504e218e47f48a7d2062136c06385951c2a1d6c7d889270606459c1cd4fe98c7210242e9915f1bea44f481b82ff023603446fd8e5f1fd140de6fa8dc3073636848a682a51965099e17982671a4d2b261388ac914fa136c52a86392062031c2ca87291c2a1b9c3ad8fb1124e0c0c8b39169206d459e20482810bca26442eb912580f62f2a564c27115920bfc52a85d30236031c8b09124a297038c172440b8a6a042c332840aa1b3081c2f24ac98ba61a7c13886390a42295420490d9065a0d5c89286651592437a892c6e9140143661c986390236031c86c828104fa458448e912505f2362a8a2c66509f944961a389c6a1b317948a5503194aa046a7e5c04501292b26085866511ae0c843b48d870dde3f2a52ac2710c722b2452a82ff06fe40c450483431ba5295656482710c7210248188a7d1b420be4177892714123f4c52a83a71bba0edc068805f01f940c620485d320612b261388639065210241c78ac91322106c2eb8fe495930e0c1c6838f04e218e419483190812148420d869f0ba614ec56486711a922b2c3b487730ede214c38a87350dd20ff48a280e30c9e3a8c17290d9019a046408b9166a1b3366c17c80fd020230f402a84ed0552233c6578199120d234e17282dd0c960a52138d10d081246443de84e721b2161c31b8fbf0c52234c1c5837f0d2a449413848d38f7a139c86c85870a562c0c06980fd020200dc070852b11a5463e1c6910ca24b139c069918f22492a6e5518a9b05462ada892c5210812139c295910901c61ba4892519181a6139c8c6918f9fa243743de84e721b2161c069852b1606234e31b856711a5463606987bd1e9e443401b838d01f9462e06987bd060603f403180371e9d438e49790e312353e661f483e7038a00f601e8f98a3132a0c8718a76a30f0edc01d811aa30b153c2ab85b0a30709bc4e9518187de16da8bfc039225545f62a785510cd945ee05f8294a2d707c45d5427188120ca41c6837f083626442eb8dd11a960d0c138916a9ddf168c777517982d205ac028859ca2ef0e3c08d50e38106438a1dcc3e90ef20ee28bacd9b1a4e18646cb517380ee075a1e3c3c71cd545c6720851497f737340938bfaa2df17140ea516d828a052410b516b9412) (ReplayFast.packedGroup 6 0x5ba871c5830b023b2a870c5f11e2d196e322865aa17f0d1c4d950b586a226922abc5570bc13f0e3a287310a5e126422a8fc2a1033b2447c4f7b85f23dea82ac6e913b940de2e28e08a063147c39650298a220482806c6d508653fee2e88d6303da07e466a4fe9864e3fa2191c3230ce93fd634f83969f4b3e942164fed8aa6007a491c64f06c2248a7f4c5d50ce13f2e026809487670ecc3bc905d007d3f2676289ea9f33147c8b14f7b8b5212ba7b8c3af0f79381635089548cb319643ac86e71c0938a671484ae887310e43384f5b8a3e44da480c5a50b4624027a6c47f0a893cd62758544878f3f441e380ce9e67146c78cc4df1fd93c5e3128f5b087d3b4e1f08e259eb203847124eb78e9e1892741c4b11ee1281622284d28e43028c20c44158a4219d427c841489d312c427446ff8b46138450246af8d5e1bfa236c46b119d102e39080c71ef5070e23684eb0816034c20487bd0a4e15147418587077203fc07180fd05d20e9409b845503863adc08d83191da6168c7d784af0ede1d6476686e72052279a769ca1d0dd2276a75bc4eb01a610243de85270a8a3a0c2c383b9073e3f4427580ff01c23ada205c137081611b40e18ed29e0f168c6e24ed389d628dc29086e911ae27843b9876f01c61c5439a8ec911f23f4c1808a1722b60412764c2f918713ade31b8eb18ace3d626e5c3251cc935a63de8f4f01a600dc07e440b881611b44aa81c30d41197e2d285a311e5102e32f840b026e11b427585270a8a11540e188530ba6233c177851d091a276c4ac90d707fe277a467c51d1d91214e17789e68cbf102c09b846d0a3a136c24684eb0a4e15140e1865f21c2174c332895921fe0ffc32289df0902276a32fc40b026e11b429381c3024a438450e90d71ad1102e09b846d0a3a136c27585270a6e070c071864f08160ba40808105018e01546ca849d0e5e385475587130eb61dbc32f85d31e6619c232fc2f9119e23fc7e98a1c8817070c236813701c6147424684eb0a4e197c87085d3081619944ac875b21be0ffc25780c70b4a040418088528cbf193c07184db09d6151422a853721c228747e990d711fe28bc32f8fb101060ffc2f885eb0eb226c44f5871f0a163b4c21d485391e6435c47b446d826e11b2337cb8d1632027c5f6465f8b4a09dc75b446d838611b44f186e9147511b6071846d09da070c51d85210cde235c51e87690a76193c38f865f146618e4246885307fe28ac79286a915a1197e2478e6b1e4a0efc6e58a2a88db070c50c8a3b08da23ec75886e913c511b623684e105f2015c2d48f4d0cbe28cc3b087bd0e264152758c1c314762864236852108123ac45198ec9874e168c63c4eb18a56139c0698f4f0ef23a6a63cc4e118f13aa617b8d8a9d37038c18081029d2b0c947664c9f86d630d66b68c350546327a745c7351531372e1ff808307e53716321834b0cce43243be8d8d8e6a19526b0c163037d31e624c872f1c2a1c4c3ad8ec89873169425744e98e6a3dc222dc3250ce10fce22d843a878713a41e1848107e52ece239826f22052e6e27485271e312b2624083c309d23f247584ac584de2692502c7350cbd27ae32783610d3510e630884389373168c50a498583b6326232cc64505e219624a2c5790b5d248e35486949243168c2358624920b18248b981110a29187e2578f070c3d1cae199834b14791bd671a811c8c67153474a43c78ebe0f1a266cd8705563222203c66504e31bd446b41c384e225540e1918f0c720e1c18182e9099a149c275854508aa1a7420380c70c66435c2048905206e3a6c395490589b614747fb849d1d52453a395c921140a16946e646338c7216dc29a89050c6628146e646338a6a43847fa872b1d15101e4aa913b03850fee2b185df0431070e266852709d6151422a89550d3a14dc092840903860fec06380cd01a6034474386391246435c31980ef00ba0f8c1f483ef0b5a101c4a28389130a27ac185827d003e025c08381451e2e26e463c49eb8c72054c6c649458b5a04941c9836f0616007c04b8ac4880f18e420484068c6710244aa81c309d60fec491810501a643e4319838f01a22512319c9550d3a13340e183fb01a614dc29384eb0a8a1154068892321ae04140708633081243e44a2c4eb020a0384293852306163cd2319c4c70c72031c204831906520e0c20d811702a627ac2d090370c66136c28e8661093a145470a8eab1c821d6c3b79081128a3b344a849eb898e18e42049043201a15348be816f0a2a05fc720908104d5261656481210a1a134a491c53512aa1a741fd80d3018e070c26689eb01a2248c29384eb1d0e0c2c482853701de16dc0668984959344f43298a558a9a45624c2c5ad0c7226140a28e5d003e15342a880490ca62b1c26949eb92aa1a740e183fb01a6034449185b7099a3a1c063852709d60414070830b13d614d44828639130927ae0a28e5d0aa63cd24c2cd751b6a0a7c654492388120edc2db8639080f0ca41c7841b02a6248a1fdc1c3099a149c275854512aa040407e80dd051e0fec1f483ef00c21ef408d863908120ca41c7841b080e306461e86191871101e0a98fca87f7046c4aa81c30b6e10248c684eb0202038407e8329071e106c0328035006e18e449141c3899a149c27589550d3a14dc52a83fb038603bc031805b0b5a101c1858281037a)))) (q (q (ReplayFast.packedGroup 6 0x30866c48d35070a36a2375c4eb01d614dc32783631f0e1bac8d88e9f0a1a151426984471de52ece029816c924b191481342718cca0a2c1908270923f13ac7a54919a3761cf2489c0eb1bfd2426070805d1c31238e7dc869a825f03ac097445788ae418c7d5873c919b398c39c47a98afa0eea028ce6702de014426947a7870a0a1a36fc21305110a86007800700c90a7e15086df0f4e0a7c61042a19812325c1508c7a8f4f30bc36fc2ab0546359236bd083211208040f58b4a82bf1b5c36f800182be00040e445f386523aea098c359026117a677885f2882f105c49285e91cf91dde06390068e3347243b988d68bd3105c492892b0a361ea43d380df027623f47758f390bd2388c76c88ed065a247c496866509ae191c3bb846508ee11c448c89091226023c04484ed0a5a3acc81c441789d624ac2938eff0a8a238c22a8849026e23f42f4869d123e24b4246851f082e244c78d847f121224641e084d9010617b48dd8fc50e5223b47c590cc882f24ac2938eff11c6212409b88fd0d3a24b433185e9123e147c275854508aa174c5d9891921ae24241d384d90e32105c03d826b0652046c06384fc8e331c5c38c8eb91d56233424d88ed1e77031c8664bb38ba6020c1ff85ed23761c5c3a58419016a0c4a471c10d01be04bc77f88e3070e1a847c3830491c7037c096807f025e3bfc275892b020a040402290a51e36435c48989190ba62ecc471835906ca1a82797c0931e5d3016759811c8bd317a47b887bd076a034c2738c05184f04047de80fc980b3d24069852b09ce0c1481c88490272309c49245e9a2161ef42c380d30a56139c602892512aa47742f483b901fe038c06f8f3b11da21247828387071a40bc4954c059e92034c29584e7180a0c1481c8e7d82722122602c7bd0daa244c885858701a614ac273810101fa03741dc8e7d08e230128eed10b0f7a161c069852b09ce03f41dc85e89e93356c424916b026e23f23b6c53b0c9e1db26adc0d31e9130ae160828e9847308c15482a31ab5308e615829b1845476e0bc8189197d0fd61fa848a878b0f141fb40118022005c04c51d98c2618646f951d5800e475248bc9151226243c8688916a3af034488b51d580e2466a8e9c84b0ba6210a3e2c7c5104e20ac3748792a3a301c40eb51cf8c8a21b443882ef204d473672f821d02a5472e26f85a31dd21d8c32a51c98e8a171a7f6c1451fda39720acc03502b1441e03881ce81ab139c06a9106a38f18b414851c59de210fa8e1c10b01b60d0c0944b538ade15041d487070da507be0f78b52a0cf19ec833834f0d4147062e681d485330a6463d8d65054a356214cc299192e0a6c6c3429985320a7c6444d5f8516357a8cac0fd020a034426384cb01c246528dfc53d021a3f1a8dec0d1023546ee38f8eb9087945ae17f88caa0733ce481c837f1d4908e60ae8238a117062c40041efa376422c0f7916aa11746ec5c381fb211546ee0fe81ff03e62dfa5a9d1bb16a62d34100908a96a707dc5a951bb98da2d6c0fa8c9292af16744ab51b98b9a07427d5c5310a323eaa8dbcc431b420aa465951b5891e124c31e4f6d8c9e1a6a21ec43f087a12cc7b651b3889a133c09651b181be04ca8d7c57b0c6616d28d6c009000e08240ea855f052946ae1ea83a8a353082c89551a78096013c07c84d2a34b11ec23c8a188b9f173c0e9502789be409a46ec2ef11b9468e0828393008e06740b651a18d3a0e5a6c6c51b09be190c7aa877722861df430b8d8ca33f3abc7615173926e45cc498863f05e2174c18e832f04f239928b9c9370ba614842f2863f06560bdc19288d71b061dbc180873505f609aa7eacfd304d50d3e49f89410cc614cc2758643069e24ec2f484551faa3c6c23f89351272168c2f68f7507821df47c184f509713f5629f893703863bec427434f9282147c27590d109b6031c8668931069e213c06f810105d23f521a7c643069e23348a1877d0ba61cd449b86551e36168c49a513181da0b8288ec09122393f2676b8fc88033004c00c8094a1bb146c191503388b240ca803c4d7200d428626f91308937136424d4e6f89da4372439c87321410b4e2e79172852f0b4c1248e6f052e075a25cc4e109713e7e2338f9e9f4313847d0496389b2258a46ec4db11b93f162998fc49f133e2434c519b843a397c10b4b5383f22d4a865c57f0851128e251919a8d071a0c25990caa23b100488e516788ea459a8cec51b0a2e29fa8cdce990865466600a801b07420254226513b89be401a081c0630205410e2d1913a820713b48218102a32f146c46b45d98bb210627e3c4911f8d0bee17d8c38a32b386c28a5193886610bc2008488a323318465881ed16bd3a8628d8ea08ceb1db403244e59c2619d2191c6650baa0c8a1f8c4e507e1236629c88d8a233022c88c518f8baa09cc313458b8a5a1774110858b08653ede200847d1f6d463632783570d31297e2328a5ea3130a2c4f051698b4a23ba8a7d14f0ef5235646a849ca2cf118c50a51638a2204728afc3c909a519762d482f90cb9456e06980fc9f2b13047ca51598be226aa0ddc1630375453e37883169c2316ac70843bd8b060ef28a2c4e71f66129c1da801ea27701541ec513783862442894c03902a50ece27680d507653be626d8ef8830b061431251038072162287fcec90eb63abc76650f9809a) (q (ReplayFast.packedGroup 6 0xece1d287bc8017002c3e787e10fa63d3c23687d886e709e401242bf8cca0c9417b828b0c8a0afc2798ec10ed61da42588f5e857f191418a82bf09d21bca079c83f11fa070c47a405d86ca3ce2024ca2103862232012c04912aa1a7427585270a76009402e863901e603bc07a8373074212442b283a31aae43ec3938e351a4e1a3408b8d1b1a5634dc15987ba86e72554024802500c603cc07a81bd01de033406384eb00ba18e402f805b0d3a149c48f853b1c361bfc09083191562349c28a82490cc21a243058d371a360dcc15989e513c2279c125c4db2061092629d85150e4e1a2430588da81e713ac4aa8049004a017431c806300be016c34e8527123e14ec08e811b02220cac1248f591c5e40242aa81450ac606f410d80f30bbe11fc87b868d1a3633741868d36849318e42b28e351832346c14e8d27035a0a8c637405d80c6049a012c04912aa1a742758527004a01744b080d32216412c7d9811d02363a4c8a985670222386c195905d0766086c70381d7037e092412586f68d5f1abc1be46f79f5244ca319cb87015e2c520afc0970d7638aa039c51500e60262012c15f0092247c23f84eb0a4e3ecc08e86bb004917d6199832f06622192234ce4700f900960128447814e028456d404989d6255434e80491e0a057e069805d8c722e2c0578b168093149c02480c7023a13ac02480c7123e057c1f48e9d0c72018402e83e312aa1a742868111021e3fb41f08305051e031c8378c1d086f0a8c64443e18a7611a20afc049018e149c08e850d12aa1a74275815f00ca309c3b6830482bf057c01289550092031c293811d021a0f842dc869d09d614fc3bc8037088e10dc49d44478386028409b8b83146a0e9c50d443792aa149c02480c7023a04341f085b902be009434e891f08fe04dc04189b914590f860af8025123e46040508b8484a703843b3415f8092031c293811d021a0444286891f12aa460434e84eb0a7e14ec33d80450d7602540328437089211fc2238223006a0f84346824d04a6134c0798633127a2e146918cbd1a8633640bb858f0b7a07942fa86f702bd24f62dc893b0386105c0bd818f197524ee48084170b4e2922319cc6b18ca31142dc8183082e070c48043e1818e3f5c4f5869b060a3c9a024c93d0092049e293891f09d6034c885904b0ef23d3c319862908fe0f82024c639127a24ec012891f12aa4604275853b1562351460c80d101de388c2dc81271a6e1a34269804900c924f649d8025123e0fa43de863901422e2a49dc91f12aa13ac293804512760f8c1f484810f7a1aec31c811d01de24f404b807315621c9a49ec0ef0a7637fc3468ab109a524ee02290a500ca1de431c8c188d7701bc08680968d1707b462845578c1a2e2215cc0a1170d08d62a68556804b14ec4aa8235004a2fa42fe86010d1619d454a891f09d61a1c26980ef07c20ae2343c3e300920f321f0c52709d61ef44b0904b0ef20f842b38e24819703847ac4025846a088c4aa869d09d6149c48f85eb0d0e2fac319863920be125c3de80d32096161c314862d17c600943bc83b908fe3b4a012cbd3017a2b9c78280fd004a05cc06586bb0da242645ee819705462f5a343c1470292097a33acae7015e2cda11ac4eb0a4e247c29d82350c9e2a5415c80d581c643ac46580d301aa0c0433a80fe846b08d4343811a9273219c1a1899a846b255434e8937152a13ac293823517ba24e42898117127508d6293823512730474343c0d3057318e45f5423592aa1a7449b8be50a4e1a1c5f482352362144c087869b0c920a4c5f182b913360ccc432468797ca14ec3438939021e04443048bdf061a0a3c5f1493b8a7641647d9917892732a5408e85c91d0e24145f1830d17bd24de49a8e2306cd24d607180df06cd1bfe06680d101ea018c02d81bd003e10142018484888704ac221465785ee38a21a7c93d127e149c32b893109d63c3c1a7863f05e225048b98f1b126a1bfc13c86fd063a0cbc1be46578a4e24fc2758f0f069e18fc49c8f1b126e24d432b805704d524e62758f0f069e24fc8b98940869f0d3c34e8942926f13ac787854508aa24fc78d847f126a24e427085a307820f643868eb9128224fc7ba89430d3a1bac49b863e8caf195c4a186eb126f04dc42746579fa624d427080e309d60c0408080c7020a015413c906708f2168c49d90e5126e14942a2847f12720bdc32b4c6798ce407480d8cd698cf319c64981e118ad30a66c48c9902ee33324dac9b50702443431c4c21831a060462349b587020e147818c211f1626d4266c4cd185126d67c58f031842273c1c08389070a0bbc15e82f9133e23847e980fd136a06dc2d18c3a9f173c0c61089cf070a3e2c17c88e1035203f27c5c3851e0f0e246d04f03939e0e241c28f071b420bbc17c899f11c206540d48f029e0f0e041c28298984330848bd4e4b8356392a610cf8b127a3c1c6104f8b939e15642a88389070a0a0447085b10b4a3d3617c8d989e0f0c9c4e84c219842273c17782f9133e23841aa8fd306ae21b44da89d309c23c1a610c26507120e041968c209e970d5c3278ea30c161a527a4c20f20e90b468bc82cf05a13bfe2ba81ff10013bce2f691c51ee93a7e2f684670cc60c4c3a58e858e3e3ae474284b30cf939f632191ca9ccf149c75d4e638a4a3d32709ce1320c5325e14590e71dc1) (ReplayFast.packedGroup 6 0x4e450846d1175002e012891f12aa1a7427585270a7e002c78d8481002603cc0248a25147e28b451a8ff30ba60ffc24689591122043406f8f8721e103ce73784eb12c23f44758904a809314fc2758955123e149c34e802500163c6c24080130c72044c0e180f321e2037c43a804909b6224c290912e81e714ec071864f1fa603fc143918107c6017426980f30b4a2b1a089c4eb001614fc4aa891f0a4e1a740128f1b0902004c73787d5144e1f4c51084db0a3e44bc4ee80e301fe01847ac401384ca115406380d30026044c0938a271442169426d8f9911ea38547e9875b221e2772093c1c3024e224c51b810d1f0e279c4298ff0824f0ecc1ff8126876728a42e99160824f148413281270ee61dbc3b8871d0e621cd43a88f8d1f3218fc840831304f64562093c52111ad044e06980c7144a28fc5168a351fe6235c1ff87690ee61dc438f87310ea2127418984ad0be245544d7805d112101ce893807b1e421762009c0d30c72099422a80730026289451f8a2d112228d47f985d307fe12344ac40738a76043479c80df00ba388c3468689050e018c08281b5158e1d24039401381a6031c02484db0026070c2ca88930e5e174c7f7401389b6289c28f8f9911aa3854322875b13ba3ec47e988f4801713ac4aa869d123e1154293853f0026121400584e902260ecc09380c701a601244678fe1144d049e275852712aa1a7448f8455022614fc1d985a3004a049c31c8049091a136c4678a271112147c29a8c79077e0f3402a89631fb90f3659680fd01fe3c1474d83d105d2036432d89dc877f16dc0da81b701f90ece50981c3110d049e275852712aa1a7448f84550226009413287bd2212049c1d2811b01c63c14195827b06ce1bdc2f583b3143a0f344ed43b38b463ebc75b4113944a28fc50d88910ba614840898373146a442486d80e3021227941a1827086e7148426c83a709321cbc755811b0e361dbc18c84148227148406380d3146a13644ae401389d6255434e80250a4e247c23f801306e61f8c51f8a1b019618e451a851f09b2044c0638fde8227286c29d811301fe04040d982870b6e23f4182805d06c2169c3278891023a2fec56382530d75044e0718112819713ac065411393ca28b451f866506420a2c1d9889101060d0c8e1810b02250ece4f2828b145a043479c80df00ba388c34789af002217c4147811d01a618e46be437389d6255434e891f08fe004c012852706e6004c22a853b07e6038c3278d5707660a1c18081050202016c0ce80cd1b2a3acc7a8840304910ece327826508aa3c341b084ef05d2197c25783bf0eb61d845178a1511ee3abc38988d700ae147c1ed83b314510efe3278f0d06c213bc174805d08aa12bc3b087510c4a17ac4f5850b07c20efc3ad8eaf0eb21c7c21c83d7110e1db48aa44ef81c60b9408281010877011c85243d78eb21d8438f87130ea23af41eb8627107e0e942e88ecf22a910e650e88ff1f62389c75e43f384ca0fcc4f38a1d145e168c1e084ef0aba224c02e89b087e709941f989db13be168c1e0855d133619dc371843b0c8210e432a443b84ca0f042d18f170bd61a6c330843908763dec2578f0b07ae23a41748055074a09ec07e87bd0c7e031c4f085d521bd1b8e1e087bb0d1210e421d84af1e160ba402a8105232a03f407084031d6519de03f80831f2e21d22aec08521c110e63ad87611d5e1c4c46b83d70a3e0e943de89e087e7099432282ef225e443c28f87610e261b8c28885130222043408783cd0b463c242e8843321820e941ed83d700aa0f048ca8a29060a034c8a243cd8dd2221a1b9c4eb09b613843e88a1701971ef40698127076a032c07f40138026052c2aa855d028a159c3e787e10fca16ac31b83cd09c2168c563910b1aea32a41f087d905461ee428f864511a9009648f845512aa1a742758527004a0dcc1f986770872002a1f9c373004a247c22a89550d3a14fc78d84810e1a1bcc37f81c31116224c1ff826f04ee174c2908867107e3c3443a832111ae191417787690ee640ec38f871d095a1c841f9470d821a3ce406f8f8706ca43c487580c70ece1c34387864505de3f8c13789aa8cef0dcc012891f08aa255434e84eb0a4e19dc21cc47f0872043479c8f8706ca1ccc3b3c26f135d1cce386870f0dc61384562470f84de26c2386c26f13351b8e177910f0eb61b8c70a811d0242031c0698319055e3e648c444ef8a62191406d910f0eb21c7c39984f522a910e6379870d1116224c44383c104de09dc2708867107e3c3443a832105de1914887876b0eb21d6c277871f1d5e10e2386c6f30e1e038c137870d1e1a0c044d889a511960404332832109c226ac06390308e1b09dc47f88f30e1a23da387c76713ce276c4ef870d89c2168c04183c1087602ec1ec443b8e1a1c3c38f8eaf08761db627788d68ecf02ac37646f3912228fc516826f04ee020c4d788fd1e1a279433283210216470c1a1828b022519de1b9802512aa1a742758527123e121427486f3144a224451f826f04ee174c29089af11fa3c344f286650642042c1a1828b0ced1bce4aa8373004a1a7437986ff944e09dc444826f11ea269c78690548de714fc4aa869d06e600940e18893110e09bc13b846d0a421384433883f111a3c348ee887505d23c8a274c53b021a3ce406f812d01121a3404790fb1809))) (q (ReplayFast.packedGroup 6 0x1cdc102820f01e6028405780cb17fa2cc4657809b002206cc375828f1b36057e14d8d7881e72ddc0798b3b014e08b4571819d16cd03ce54882230a76026c79c80df0d1e1a345e784d3045e013c4ab8b66819705cc204853b014202bc06581a715f62a845ec805b01361aec04c8f3908061a2428a40cb80ce01ac5868be100b6026203cc527123e13ac3de80d32216161c08d83b9065609ec78240738026002c0398137118901ce009891f00e611fc53c805312aa149c0868f3900ba1bac08e868f13aa283474385f1051635f2039c4eb00262554005802504ca149c09b88c500ba1bac18d80df1c4601fc79c832d00ba29bc41889d5141a13a417583b314f1004e039801300a7247c24184eb0c72417c06980cb0ace412a009c4eb001603744aa891f0a4e1a740128073090611fc009810d0636043c289850d021214ec8858053022e0cac06c83bf041e0384071815f051e01e40798ca9054635d2079c5b90b4609ec450889b10ee17d428f827080f32d140508bd480a7442c08d80c701a2014c2db81c505f5014e6da85a31142226c332824a802713ac4aa891f0a4e1a74012800b01ba01cc241847f0026047406880cd01a618e4079850b0a1e1a14344860b1e7201e402940d59b7636fc3068db480f318e4090873706560814219827b0f5216e46848d75061a3732029cf39023a034c0688285050e026c0ec81730242083c39b8205218210cc03c83bb0f5203542aa82450e4e3acc02982e7079903ce2758955123e149c34e802500e611fc08e80d30c72002c06e8483002603cc08e80d10a763f1c14382fb050a04841028737041e05cc0ec824503820c040cd83371e72026c1e6c5f5199e373c5f98cfd0b1a16ec46643378a761a3c3468937066e14548d3840301310cde565860d159d070608e80d10a763f1c14382fb050a048410780cd0382041402d819d066e193c17282e31ea2452414a85590d0d0cde29d8337126e0264201851505ee2aea19bcf390bea3aa20e0c0e101c603bc49a905903810bee2d581b5036e04148ca84031f1d09166848bc5195237a403581a78aea00b46fc902100f903ce06986390446017407982890b6e16e40ec8121041e1cdc1028bc5195237a4684802d023f16ec035807d022739340e440f384f60cac09040d581a203c40778e111f1d01ce06a80dd0026002c01282650a7601cc08940d585ee002a039c527123e13ac24780d32216412c079811d0c52043406a80728227044c06e801300162554293891f09d6047c24281a71e72017437584e9065a0afc3df41a7914a3d6c44b411f81ba004c08f88a509b6147c46b876b0ede191439a88791d923f4c421411f80160c94009802504ca255434e8f3901be0174375832d21e20df415f80c70df627cc70a8f9882270374009800b004a09944aa84eb0a4e247c45588091e72037c02e86eb05ee13a418d832d13ee12141be864521d61bf47458a6481bb04dc00540d981fe040417d8287060a04747eb850d13d60f842fe868680e722ac43c8897065e0c7417885a31c51004e005802512aa1a7400980d309d610243de8527123e442c2c383b901fe038c06f91dd05d214fc0e1826501e63c1408d8319065609ec2fa8e2906fa1bec7578e950b462282009c9550a7e070c0058025123e1a74275852700e61204009863901b20a1c2db805d0c0216e406e82f71b2e03d459680af1789037613282f7064a195c6cb832d226a0c1206cc63904ca115406c824504920bec07180dd126a044c08f828f0bea0bc46c581a71ad60a8c64e42fb81fe06cc080424981be3a940d980fe848b18e4204826508aa14ec0638127023e3ce406f84e91c461a2422185550ac6177c2e98aca823f044c178811e824f033429d80e30c9e0c0487981051b2a016c0ce840505c609242498294823f19147f1832510d6174c19b8e6481b318e4290840908aa017478681130ba60bc432280d9018e3f8c44d83252271036613d85e50c02366c0d980d9097e114c288832b023d036630082450ded004e48f80730902255429f81c309d6149c06c84e9002503663fb846d103901ce4aa853f03861024005802504ca1a7448f848501b2049c15882f10c8a01cc87882fb117629dc79c805d1c460cb44e5807f06360ece357903285f7031c7fb40738016049c32282f10092247c012800b0a7e070c09384550a42174c178826505f601cc45742fb9e720cb46e54275818e1cb2093c02500160364204891f090a14fc0e18265024e09d417d887d1fa6211419290fe85f7043402e8e231f0e267403f910113f509d645d8f291405049e27589550d3a009400580d90812247c242853f0386136c28e812704ea043402e8e231f0e268c03f89ff21e2102c819427589b6115429d88830c9e3f4c143884b06c209d417d85eb0eb61a6c70a850b093a134c06383b2824f0094005891f04ca115409343b387c612fa093c5d305ee3a5419280490ee61dc473286410e621d441968f990c46031c2f5913281b3247c29f81c308aa037c07180d910f621f444183ff09b614742e982f71d2a0c943b4877320761c7c38e84b31266106206cc2f101be247c29f81c304ca115406c88bb115e174c290807387fe0c9403990ff1cca216c422833704f621aa06cc64501b2136c32c40498a3a136c024411390fa233c43b40498ba63f8c81d80c71019) (q (ReplayFast.packedGroup 6 0x4e3f180130d611aee3c481390fbe037435d46af873e1aba362c51b21891b063398eaf1e211aee06584670fc60e7c3f586670bda3da43c087450d621f7c357c5c70d5d1ac606587e30fd617b43338f690efa1c443bf87250ea217645cd87d08bb3119c27085a307821762357c7bd0fb51a3607581328b531fec3ff445d9f0a1b5a1f8c0df07e110ae08b8e5487e3006c00a868c86ef0cd415f433781d6006c00a90d505fb026471142bf8cce17b43404275873e0e8c296842a82df0cbc15f40cb82de1f5c06581370f1d032e13a80cb102213ac06f833684eb032c008881081972054409839f0f7a203c26b816f0fae04dc3c78f39065a09d440b8ef706ee032a13ac16f0fae04dc3c78f290f820c74332864505e21d5a0b7c16f101e15942a982750f8218dc409839f09c6204426f88150642465c28d87730ede1d1439a852f08aa0bf41f882f90f422c0c07180790a5211721f8c8131b4212bc6c3838f0c3a349a17ec813073e0e8417482fd095e1e842d085a907e21fba13ad05f10260bbc322839f09c62044813881482df00742b28295102600342ad8553002a125c3f882750f820bbc1458d5906061e840b78e5d198631ec0ae8175029e1edc68d827d0f5909d640984db003a159414a88150a3e199419082ff04ea125c3f8800d0aa610dc72783291b0e30bc14e8d64886f41bc624829d086d05660d881588d1b3ce4711835901311a0e5a88b6d03ce2e72198c33113a517c651885f1136519de1208e5a87f3386427683f88cbf157c89e8afe8caf146c38c45b586ba0d6432b83730cbe0d542da46578cae3bec1aa835906ba0cb433b465f9df60d7432b835506b20cb432f8677933e274c7ce83730ef6271c75786618a3e235a32fc6570cb7146c26f847b2189195e1b9835906ba27641aa8359065a195c4d189cb0cce191c26b90008cb3084472546579df60d644e8465589b6443a2f9c4d90b4619522eccf9f1e1516e65be8b5103b62db22dac9d7134246744ea8ee11d4e235a2d5c38712a9163e8228e5c8abb04347f343b988c617b41dc44ad8782117c2f690571ed1002e0058991095a135c2ae886101be163c4a885ab0c7e3b644cc8ee10efa1cd488789948b57002c09d89908b1f002c4c8858f0b2b04ec31f458f8aba3bac430455d801604e44c844ad801626442568d5b1315152e32288dc896b0bfc7da400b84f604a44ca85a309c20dc40058efb1332371443043e19d721c7c2f684670d050ce619c90e88253152c13d8f1b0a4e435c48f8455002215744bd897d12e625e477d885701060d2c08583e11de612d4094455d8a7e15742c78419132a3bec0e188608b1f004429f89971df6070c43144198cc610622aec53f13063bec0e18858883314842e9847307fe17b474f8e85016a1c5c20c454b92da14fc008891f12e2115429a863f1df625bc42a81c312ca11fc029896712d20f8404190d1018e43348e189468a6b0dc413d4531826e18fa27fc3631b3d13a611e9106899f038408244bf8ab2194414a82e0895b04e4430410980520422230cc211601110e0ae8341198110f62ac85b48873090c84f441589ce3b2a205c19f1dcd016638586b100b10fce01a8b1287cb45ec37a41b5871606d436f43b79e9e0eda1f1c2411f950f8636287830d821c9404185ed08790eae2bb83ab0d9e05421ebc0e909a50f4617f864f05c90f361e08461087d0efe3338680877324642e343b38cce3ffa1b9c52b01a6139c81c43379c4614f400a801b0b5a435404c42b5955a2aa415a8aa4861f3d5c7c442fb8a4a11fc21642f588c23d92157c03501f90a1628f84d90e5909ee4aa827180221a82029c0532215092e29685f2848b3e3c082422f8892041a0e0c52d205210ca0d3c347069221320cdc4d307ca041209ac8e102723ce441d41278296051c16e41098ade46aa000c58f0b7a08bc00040f38da21cec71c854b0e7103666e08cf9045e333206ac36501261a6c287851308a6133c09a40cb8a3e234203cc0631c3101ce0708f7e804b39042e2907a8023004c005802504ca255434e8527123e13ac0398325002201e479c805d0dd60cb4143824901a63fcc065837d233e1bea065c0df05d20bac08287c700c613a4242407992aa0094005801300e60374008832504ca247c22a869d1152174c76687710ea20c4c31385eb0b42032c06a81090a26043c06c886f00f209ec4f58639109241cc147830505ea356206cc3251d9a1dcc39885210ba6247c2f8833111663994138840709020ba4440829d113e232c24d88b881ab13ac4aa869d004a002c03983250022149c00980dd1152099476687710ea20c4c2f585d3123e115431385a101961dd4380876f0dca1da4332852101aa0a1c43785f1066222cc732848105d6436c44f88811172049c1b940d59152099448f852700f209ec45c88490b72123417a848106fa22cc29883ff09fe0c3c79882ae81970a142f2832b00f218e406a401189d6014c885891f08fe120c06e800b00e6004c01289550d3a149c00880cb0a3e22e402e89c881970c94065805d113e22e426c86650e5a031c06c811d01c604248398881065e101a065c28710de26dc4e482490cca136413a401180a6247c23f800b00e60c942938223002204845d6810d0142026c5f7401192aa009427580530d3a247c1118285050e076423f84830a4e) (ReplayFast.packedGroup 6 0x11cc28c84170c8e1192241c37301ca0d741aa8389065a1bb41408417097e23c438d88ea85c31d2c31141358a22141c80640ed82d605b4327913081cb1fdc1c786ed04fa0a04072821104061b5479c811b0382069c88180c70daa03b4241813505c212441a0828b1ad5124609c88ea890714fc34e84e3082e245c0e182e1a3a60c1a076c0391cba153416e876d02da03b47ca82e0834f00e48bd85511cb90396140827d0fee039420b8f39034e1a7409a83471096196c42342ab88f62912072c7f7071e1bb413e828101ca105c24184910ff60c8415544838dda0e3c14087fb04fa099420b867b0d3e14fc19088e51096070c48f891508aa120c807890a8ff7360464688090552369c72b8c2c8feb0c8449340e5882e0394497869d124e0aac248813910950aae47782ef051632046c08d5105563a1c8e38c3281cb1fec072869d11e20bbc1908d8081cb1fd4072828f064220266c08c8d053635723fac7f50e2e04e441e47fb8642369c8b586388fef1bb41948396897f18e46d082ef082d124607280eb0266124425f8e5a834f069c47346ed85fe0e1479c86ec86273b8c18946ed85d20a04376883d1c1619143fb884708f63ccc42547f787222552376c281082e0e141c8827d12aa04d404081390dd9152635085488feb23ac49386e9108d1bb647586ed108d1fce181907701f91fc606f80fe8fdf1d246368cdb03ca2e1a3f5c333065e22023ebc29b19651c8670491708beb17d43908341068e21d23e9c7d30fae31640f68b548faf07fc0f38b708fa72ed464d81e519f51f3e34181ed03fe31523e2cd271a360a6c637433d84a20114224833c867f15cc01783a8867b01c404c433b86760cf419f8868867726ec19d88a28f8315c40c88df88bc715342f147bf8a5223623ddc5291e591ede2bf81ab0b651ed62bf81ab0b611eb60098607208e180a335c585042a10a2091c6690cd63b1409147a9868221b23d0c2bd22f60a623cfcda91ace0c3467c479d99160a7463e479988de384c7664793a2a6370a1f8c35707e24632272c4e50a5d1e3e23d865687e30bfc1e883f11d460e6405f843901f91e3626f84d714fd1e2e14588ea8f13139c7244775849a441a3b6c19921451dae113909c8977131c25d8104877b00dc1de463b8b0e18ea38ec3d50e3912562bd91b4852b124c24a82948ecf07745d547618ec21d9c5b481eb16fd1d9e10081ed19ad1d865c38cdb03d234ba3accffb1ac6077c67647579ff634923a4c74903e207e40ef8c5c8e931d245ad81db16e91d260f081f316951ce62c091b48c0b15342a786048e6f123c88d4733802a006c04a472d8a5a3e92266c47308f6291a206c40d177637542088dda881b10346f1840f17991036206841317810af6266872d057a30ba119c6051d0208ca396c4cd057a0a946044439833a10e22dcc5b90e5a31940ef8c548e5b07c40f28cd48e4f16d479c472384f209bc3da47218bea24e238ec02916a51c6e3318d8c8d7700c435d4719841205521d5c03107550f4607183d08e2f0bbc492470f83e2422a1d6c5770759082e1058e608e1b0b0414846ff8c5239d237dc24f0c111b3e1d186ce8def273400946f5841a40da2e7c0770b9d1bce6ec80128dd7135c7e146e38b96241236fc4db11a91b5e22c8f008cbb138432e451d8a3a3d82367d19900250eb601883ac8cfb19f477883cc8d8b0bfc1c9416782ce0b9235dc577207a054221cc04708711abe1b485b506dd12de12b84b68187030c7224685854632ca2d6c485218612222d4cc8503f22d420aac15502a6153c00381d48a8f2f046f181ff1949128e1289094892303ac469448d8aa23caa06ac60101a9115e1b2860101260c3c06a868511c50cde29484a284e31c8c3be84ac81bb01ec5de40cb8b4e3c2a009c0dd0922209c419866501960e7c009880704e2042c3de881b091a135c22b427181ba09c43ca401381ba004c2d48795066e1ffa248c01301ba151c06e80130a4e15842b2866d237e12422a3cedb0923148c3ca446589be199c88a4419883210fe1ae8f3688333afc23243778b4616943cf40dd873e1ef41bb8013019615842b2855b0aa603743018523027220bc31a869f0bda37da06ec0dd0832049409c87c48833159400e82ff06ae0a5475143f185fe3d2a1bbc01309220ddc29b852707e23b6c21f43f180260ddc86380cb0ac215942ad85530c6a0fc43c581c50b4637c434e86030f3a17b46f643f18f32149c2a38f1b0d3a1e3420c879c86ef032c138879308c6137c3628798866f15842a985df04961782138c3f10027004c1bb86af026e09c43c9833709da16b2138c3770a4e09c42a346af8276004a2d6c01b002a14f406f8f391c4616b41b2809886ef0ddc06585d90d5e209c419881b08c6195a357c5650aa60ddc35485d90c6a071435786b18fe637c2357c5650aa60ddc35485d90c6a071435787f90b4637c2357c0cb00260ddc2ec84632142146c297919f0e7d17662958b0288cb037c2d643778a6e1244293801106ee10fe086881886ef004400980cb08ca1fd441a87950782117c1bb85ed0efe1c94041843e88cb004400980cb08ca1e2c3ce90cf0bda1df43bf87110e4a1d442ec4465826e004a17eccb1179a079468740138d761f8c06580130fbe119417e87eb0d5e1cf475c8f43065a3ce217ec6bb0036005406f805d05f9))))) (q (q (q (ReplayFast.packedGroup 6 0x17141698e9103ad0fc6719851484671e4c1198955118223dc46e8665117e445c06380d321be22da119c793046625541f886c303862a145038ecd06861da46d486bd06b6470c04089ce8d870fc447a8a6a84671e4c4aa88f70d86070c5438a8506963b342e987691b7a3ae41198f9d07360bfc50346c394da23a4534911306961e046d486c311ce0dbc17f8fd31b120be448848e786a609f44fa88e71a691e4e4878955118223743c98dbc921f255448281c31c01241609b8a2291fb169407248f78bca20bc6de48f593ea1ba453448f3890e29742338db091d3122c52384791b61229645288bc911322242e9889291b7236c53948e78156470a119ca550bca09f48a682e5046636a46e085ef136923961698dfc91c7362464c8c29031a10e459348e197e240d46e048dd8ba6229a417c8dd105e29aa46ec5d50ba625da46dc34b115523566868d79061a373a452c8a5118d21e62a88e8e8d831734336467d8c86198c3604651972e31fc0ff8d828c8f438c2e0417d82fa313a299c1f10c8d059e328816689eb228425c88b489c30a6c5bd44ad9cba0882254c4e710f212a21ecc5d306e10f062f785ed135108e6134823884e3168c27084790c8619f413883c1095a1c4405483d88973190c2f684b9078213d225cc6430a66168c13883c10971233e1ac81310126414a456c6030892096a452c8ad08da228a44fc3870712347a44bc5d3144917a62f4903290f707fc6a5426d84da26fa3a5c45f095b168c256462588f2258a256c5ed0c4a1d2c38f8eb90959106629e84188f83199c43d4027804e1f0219fc413067d1c3e2b8870e9073091c41c419b89da066a375c5170dd506960d2918090f70d1464b4331866a0cc243cc62d0f1121de0518aec86cb0d9409145f98a7219448af445387420e8c2294123824617e22e4ce330b9121b676a885290d7113400945c18b821782434c5a712590f861d389b6844f0c5c113868085c3119c2f683e105c10d7e269859d176504be1af812e90cb3c7c24e48638af2102a1edc5a707b521862ee909690b3074c003815689a3193c1b18c9481ab0d9406a809309a204ca421c5591085214e30080131d8917ee2fd809a909b0cbc44148438abe181a047c95b011e007a41dc0931c1d204e2e98812815b2e3459e80ad178120be2eb800a9047113c243467d8bda19f2410c4791ddd139628d86650642139240ec98905de252a40cc8231042007a38dc2a71f25114e229801289ef0c0c8b2437189ee28841b8813b14c113de38d84f711491c6e40c8a6706960dc45308a650e36298a40bc34b0216199c40b42a59bce36c46c982a5054e32948818c3690330dc453088190272229240cca6306e2298479c836313e61c5c53244f786e229845318a651dd61c5c4f9437186e22554531869d10310dc627b88a506e23bec510437186e2381240cca2109ee22945328f2902de27ca27bc955026e288427b8329026e2884531869d14ce299431c8819103a209e1908d32903b299c1c480e5072209f417c89bd06a2362a40cc66304ca09dc137890f137a0c0c1c9832d06a627cc08588178642325a27bc137144229944ba85e50baa09cc5328639064e35241c78dba89eb13dc27a4315862a24aa40ac815102e32441008b58902f07f40ff8ba8902b2f0c65381fb1b6513d627a8f829027198c8288eb4857f0d2c15f429f8296051414f47cf82f633120c8cb27193206446db46838f9e33b434181e5190906266a78cb303122cd20afc8130fae07cc0af4813853641fa3b3c7671afd1f5e5a78c6303f231da21ec55108791d9e3eb8da08ec341b483545b98b721f1414d878a83bb447c0ee89851a69077680181dd18e1112e1d083a30896004a3a4cc670e921d840ee81f718b91d8663681eb18a11d26633901d03fa3692172d12310da0d2446141638ec2058c17281df0ecd0b960b18cf703ea2dd20b1c1f703f207845b740bf81c638c40b188d305ca02fc793468b8e921a2a408c4df0a5d054e01a819902a5203e0fc8cd2901b33bc608829d19cd202666e8b7703f234323fbc7f703be07b460b47f7968207845a147f5885215448bd415b83a2073c2a7815a8eb3189c8d68e4e8eaf1d643ab47ef83b607c45bc47a598e2337c0f28b8c8d171fbc3d281ff0d151e965a681e716d11e2e5ae81df18bd1db63b6878b151d1e76611879d18151e8e0f98b9105362e723c5c78b03e62acc14d8ab88f172abc14d8aaa8edb42e43b68a9f03f22a723b6c29b03fe2aca376c6ed0eda30541518d128edb0aa414d8c128ddb319460e8c028d7f2d7c63881df18c116a62d48c648c8f07e464246278a9e154479e81d48c4700d40a9450785220a3c2af801703a9138e132907d03e607c45e644bf81ca0e4a1d5c5a3075511962cb90a308c90f461ab83d08907149479a446581c638642db40ed85ba166c07643558a163db208ac47b0c4d0266022809b0132045479b43158b46242a072c28101ca0e2413e86ed070225541aa813911c21e8c3d28081221a247418a835701c624a420b84db1b8a070c5788911121238647f380611c350c56140810b065a12443c591c30d7e1bc449387f50cca0c521aac28106aa03941c4838112aa211c23d8465221a2112232c28106aa211c32b884a86ab03941aa83811ccd0d56241824b01ca16d41ae835505022454477892f124e) (q (ReplayFast.packedGroup 6 0x36dc5d78023001e102455f8ac1048e20e411780f319f2390c35a86ad0e121504084822b1b5a36a420e842302561a4428a40438362009c5d7800f032a12dc018c09f17e1003e0018db7004e06c464c800f032205ec3c9400f800206c40138dbd175e00b40ff84091dfe1b3435b82db00fa33e4033823f0c11000e6de8027036200042c88baf0062000c3db80b90362009c0b9857f027a33e42c887b7079e000420480231c861ad4384833f02d1000e0188173000206c45d78dbd081232640ff800319f2087c03582db0d661cec85682230505000e0078ccd006232640bc8b27000206c40138baf005a36f40ff88e302e61644204823f1c4202545f88e0f008601a42d9807d0afa1ad40018dac812b08fc71084011d0201141198071050e02547bc8430806300040d88027175e16446de8031193215fc0d587b7027a33e408980b9964e02e41f5842e82270004204802302261ad4721413d840608fc2e5885882270f3c384833f016636b41f38db0806300040d88027175e16446de840903fe00b477f86cd0d6e0b6c03e8cf900d208fc7108bf108921eec6d8842f0166424459340038062000a007c0270b2206c4121819f02da003c2d8857f0c12087c14140278362000420482cf004e092459381131b6e04f46668baf013e2fc463a80d90e3a36b42128418827b06c4167802704922c9c1088195175e027c5f882410505044e0d882cf0cb2009e16781b11932009c0b88bf118ea4212064c09f164d009e64c8001081203246db8571022633e40138ccd02f62ebc01bc2db20422002013c2cf004e2c9c6e085bd077a06c40008409033a09ac0c78d89175e09b416d86b30e7601b40e48bf1044608c401b90a6804f00042048027027a1b32089cc99019236dc2b882cf1b8206c463a8bf1022633340bd82370da61b244008bae82271d1c0d840c999320b3c6e081b1000210240648cf90b7a0cf406c8baf04da044c16d433d8362370400084091d122fc403686dd027b1adc19e40c9859e32641de85c51da1000e384813d073a0eb400180c901ea30c21dec2cf1b8206c4000840903b2081c5d78cf904da16f416d86b50d661b2c39d81c900da03641188bf11b523a246db8571100205cc0c78e731b110b3e6e08dbd059e18346db433d975e0b6e0168e70859f06c46e08dbd0bf22c9c0db860f230236c20d8cbaf016a34d20b4c6d51b590196022806481730fbc0d840a584aa1eb2024c065008a104201bc2c91b5100062bc80011b5a02942c1864d07d22bcc6d88db7006e05a41674037800236b40528583175e326401b81d903ca38f467c4037800236b43268af31b6e15e41f48db1014a0ef42958037073e012405c82cf8c3a34d205cc571175e00b413680b90d6a1b2c6fc817b199a051c0238ee4817311c403e40a5800236b42bc8dbd0c9a0fa457984571b61028e0ec8e1c800315e43268001175e34d405283ef1b6e012429f80a2814b34d45d780b91b610006000864d014a36f4124c58502d308441f940a5800219342bc83cf175e102c0528db107de36dc0b481d920e905a62b980490a7e0ea4306806911c102960b481d903da0fcc67c854f1cf602945f841698ae60ea4307806b00d2370467c8bf101e7080c81140018c9a2ebc2bc80490a7e000469a80b91b620fbc6db80a38146184c4704001975e15e4326833d1b7a326400081e521b233e2000cbaf0af2193419e8dbd04da32642bb83cf009214fc1d4840f1b620fbc1f68db721b233e40798dc104922afc5608045000205cc0c7817b1b12333433b824102d20b3c2ce40018b7a2afc56081510d8e1b4439d8001039233341118231033a19dc8538da905b61672079d03508722fc4666817b01e61b1c0a843a9805e11a41d4433d993200bc1e7840b067e07fc38586b900fa01ac0348cf917e20cf405b8db0867b0fbc19e8db70c1a3702326cb270bf302bc5d745cd83b244aa0d8c59103623c72281c503205115e6024853f091611ec6d8446b83b21792136c06b00d209b467c44578c2e36da20cc0b31b6110460508bf0881710442098db106f30fa46d64331964e32640c881790af2102c66642f1856e3d02166c887216a287a144d129023509b663a8bf0846711247d6422983b20a22024c233021a3df402440738b9a4742024c6c30466012479780731b6209b40248419045209e469a8fd3050d09b6474846b099901260248419011209b2114c473144501ce039808981263e5a039c419009209b4075848b157e3ce47cb807309da022481a8fd31e4a17e41438e5b059a08a41bc89ac84db0da46d4833106820d244d6424997e205c60508bae80931064086845700e6037c4ad817100921e9a0b8ca231006201413688e91d6634d42768249050d012606f895b1e720d8c039810d1cfe3e5c22b8419157e122c81a84ed1e4a19043268171045201244df4229999a37047cb80d9045205248e88d350ac20a1c7598248809326b44e7899f13a2271c178804891e70d241a2899e8683282c1a089d288331064361c4871b6211cc47944199e720d6406f807312b6106440188050d863acc4748d3509da0e14080441988321e9e2398db08833037c4ad80731e720d64086843f1f2e1c9c245903509da370420c85ef105a460c7598d35020209243d348e794da070c54348dda26e105a3c9c43919991b0e13789be8d7b) (ReplayFast.packedGroup 6 0x102e00791a087e7003c08d415f84ca057a05fc301017d0fbe23290b687af0a542e44135842204d21e0d0170f150eb604980131f4508e63708238842f1af410b42f589f60bd21d0c4e320fa21ec5c643318f4a1fbc35f4323866a0f5a11bcb7903fe3182011c2370046004a16dc52d11b23d1215fc3630d190aae28d82ab21b9008e300802284db2e341368d4a84871484121428590ee2b92139cb2b15ca104c599426d882634ea121c3a709b23c7c24c400f801e255211bc361024508be28f8a9905be41220d2d0ab05b5014e28f8236808743cc84d8042801f004435083290d3a0e341c78383001e08bc121800b151214fc48f8f3900a62324541863903863be45398a111e3643340718a5b019a09cc2d188d3034a3512121c38d00a6247c22a83831e7209b411783290d3a0e3c0078055063218e412185d50ce20a140318f1b0c46106c6578d4903e22f2a142c7710ea20a1452885a3231d0a163b987310ede258c7cc88a3018e3be486689f0848704a44c68963048509b611783290d3a0e341c78383123e3ce422a88c704da014e02991dc84db265c13985d50c723fa469b8d490ee20d1c1a185e50ea2275c5078f1b231e02fc4348a58845f08bc1c683830a7e3ce41368285057e47741b881c311750afe48f845509d63c6c0298e63149e12e453b428584da247c22a83831e720ca4117800b071a0e3c007853f092e18e4142841b057e018c1f7917505f224540e1884a857f136c15f88ab05c311b445042bf838637142d18a4a850b13ac78d8e6304e634dc1a584f484db0e0c79c8329045e002c1c6838f06322314139834b02161f0450688cb0c7234da117c38d071e0e0c194853f06323ce413682850836477431c822f06e2174c0e18fe510b508be33184db0a3e08bc33e87690b463ae40948f6b0baa184c6a44285923e115479c84eb0cc63c6c7318053074218e414282731a6e0d2c45784b911350a16094827112fd09b679c832906320a1420d91dd057e09b44c442bf8baa18e47f242859e7213ac731828500a629d44c488b904e617541a582e0850b13ac7318f1b0a3e09b419187690ee23ae43a883311dc23dcc1a582bf1ea627144fe8641017e13ba136c663025209b479d82848743147c33184db045e19f43b485a31d723dbc889889886630b3c45942e38a42126c28e8eab09f23faa007c00f04f509b642f8233902e253a007c3290d3a0e3c1c18331001e106c17182e907da08cc174853f04da3ce48ad88a503860eb41a189f8846708cc136c3cf025209b479c83c1075a175c46d426d879e0fcc094423385d20fb4119915b05de09b2119c2e90632456c07e80c704660dc41d0881c85c70e0c1c7869d0652003c20d82e287e717541e043a18ba60f02171cf3905c629bc00585d707410b8e79c83ad07421754171400f86521a741c7838306620ba478d85270a6e13ac79c915b01fa3e540828e63022e034426383f30806003c05d43f38a2a45f41dd85c108650fb62758fb487430e841e082e28663004419843e7a20a08ba05dc0bb088e19d205dc0bb015602d456a43d786960d2443343d39c820754219854f1f4d0f061398632877b0f042f843ad875a02d405d8ade875b2e040578b1087432ca40578bb486f3199c8a742db85b642bc4f4433d891e191a198c3310d410b6e1a582da86630e3407e80d30c722c840578b9e85c7217c1a5899685b70d1443a42cf8bda119c33c40dd88e6175c06e426d93de27dc2368a0284871dbc332822e846f14841b8423389b6147c43242318a4e37fc2618544845f147c33940a58b36051c30080a4813318040098149013108b629d86910dc50306060828e83a32d8c5d48add0e3a2e920e4c3a1074621aa0d8c009051d06766488ba903ca33d205cc6d9067d02761d7809c814f02e459c80a715b903ce2e781071d02408c07941918a0a3dda0b8c27d04fe0a220b4cb2503da2b7209ecccb02ee360a095c3d30999044e6748d8303ce31fa079c599089903a623c84cc819303242308cc4819303240bc8c2118fd032657a8177163902e605080af15d102ce8dc8692813f36bc64781ff174d02661278122812f11f42d7409583b20742034c53d07ad019e0748e22809723ec09c883e80931cdc31c40438ebe0b8a007c097001e1d92013c4c50a161a4a011c3611b3d003e025809680073efc34940018362000c00082490c99000601381b10006000464c800f02e6008c5938439199a05ec8698db68063079416d4023993216fc02a817903220cc466685911d12383c4af400f9932000c01381b1000210240078b27004633e45d7802d03ca0b6c35a86cb1bf205442b88dad1b6e06dc1f58ec68047000c0138023036100be16d902102a1008e103823f2259003e0078db101662eba007c0551932000c0008409084a36b45d78577001e33e40f282db2042354a007c003175e06c463a80c917e1000e6de80031b6e00c401381b100462c9c21c8ccd001e00d404a8173000236f45d784090086019c5f88cf900d208b40f690ad0dba1adc721802f06f2012204ac00f0362009c6de80031b6e2ebc0118b27087233342c68031087233340d4804317e2019c67c807d8b7607b44664067840608fc1414043848e112441c822f050e0d7404c40239b7a000c6db80230063185c6d84023808633345d780310362009c0008dbd0006))) (q (ReplayFast.packedGroup 6 0x23c2938ebb003e0ca404785270616036c0328a0d0f9a1f2c8eb84eb008a3acc06986391212016c47784470b6e2fe2032c0db011e007c1948527061603843e488810f8e475c2758955008a02ac12280d31212016c032863913da23b42db85a704ee35141c48bfa81c3023c00f80db002214fc194813508c2475c8ee80e121a2031c02285230f0903861b881c310f9011661280e10495007e047852706523aec00f8329011e149c18580db008a20c441991d709d6247c09a824508aa4774537805514fe02ac48480e100b6295c612892b0b4e031c75640ab9d66092a022c01f011e036c02281351156477445d82e100220392022c08f0a7e070c81f801f011e04d40088a72803f023c09a80110652149c18580db0a6e475c27591dd123e11541178219090a099c06380cd0c7209a41478329230e014c8eb80db057a0514142801f048a038402d83cb008a011c72e84170a9a154411c82ed0ca609f454b825301560ad2142c80710261e52134ca71150229642e9832105c5099e61280e104961e5440b88348433149c86b890900260864125d02b053e386a11cc24b139208e445c424b85da16dc6648d971b1e05741f0893a845f04d404780db23ba0044177822e81cb036c8ee91d70652149c18590d71212004c12580e504330334759828f0c72051414c40e5a3ae0ca48158e1b201215540a2856320c2177c072827d0431092e12580cd1d66206477c879a849740ac70d90ef028a418421b41358652023c08d80d30c7204d2072c0db098a0dbc80882f301c904d62758e6300260ca47f3810f051e046c06991d70a223c6c06d813504fa162c8b683bb1c36070402d8e5f053104d606d84c5050204d415e421181b612fa0d8c0db01ca0e6a054c66f050a02a40588b3c82d704e445d40d981b63fd2047c32901b6023c140839b02d6036434f416b8652443206ccefd01b60ca4047828107260cb406c816b117e29ec54290710216147c1a6416b9dfa06c40b58a08836318e477e80db06520e4c1ad816b228e209a0b5c2ef0985036677e84911dfa196c06c81391105036617784b0811f475c19480db04ce09f4072816b0d3e0e5c1b786af04960dcc7cb80df0c72429c15e81450daa08441018e5d0236154c30280c7019a03640478487054a10341b881b1099a29b4535849b14d106c61908a5e82d7099c072827d0652036c1a282691dfa05ac26683470c723c1c6c5416b9dfa036c194834504d2099c072827d23ae0b7c31c82bd1cba06c42a6816b027213bc437888120e60e2422142df85f20b7a1a2c2670652036c7f3811b026a034c31c82bc85e70bcc6c542678652036c1c9839b04ce0d6c34f42678652036c1c991d7095a09a431c826706de3e5c8ea82bd1cba153c0eb91cc84cf18e41c9835d04ce11a426682771a4d09a68858d691cfe418482f826884cf099c1a283b3070e23bc23d82f908c90e1e1c9835d0272212c17982de84cf099c1a2c39306ba1242133c39306ba18e413383871a4e04e4267883c84cf0e4c1ae863902720d1413391ce895b14b47f3830b233614440eb85c50b1612b2277c6391b42133e17c82ed1101133617c82ed140d131e46488a110e22084462440791ca075a15ec2991d0e0af202dc05b099d0d361908406868323cc1a0423981020d342f7823886bf0be4813435587a22424276909f06aa0d7a15dc2ed05751316007839307361a741b7449991ce230a21fc62909a50ece28c851706e10e1e13b826f11bd0d1642488470e2e20f2134c0d31fa20d1206dc49904d2036c1258329021a3bac79c8373087e0cb41c38001064228345378a8515121464237878d076509a624c80db04d21314125810d1dd60ba4181843f124e245480f870284d3036c79c83730e4e0e1c1c2863904d2353a24cc49901b5131619480db1e720dcc1c384b98c72410224cc5ab1e71036e17f80da87cf23040e18a6a81b70ca488680da868b39bc70d40db86060ca417483e70a4e00444aa838707220d1431c80db093223b45068277104d1266145849912563fe413b8d14868b3a1c816828e81b7036c1a2832122d2220c5018a1109b637121a2cd331b4e0d1413b883c868b0d2c13b88f081b708bc06d88bb1fb2232206dc0db1df23f6c541422f8c8a0c843748345045e22f21f3c4b907cd12661458639064235921f3c3e7150a281c83888bf14f60c8408583430a3e101a1f3c2e9098612645048a010b4a199419083e68987130c4608ef914f9130e32283210dd208bc45b44b986060ba416f8491892204e4462449182721e3c45c42df89620b7c23d88ef1406145c23242df85be124441e44b18e2e191409c88bb08f6145c78c429fa0c20a7a0d8c1b10b1d0d1e258887f068e267a258c3430f51126618182ff11d511c689e8290868b0d147ed84b11ded0b7e8cb82df187105f624c847123b605f224dc6431fc512662388afd02ea2c1a238cb1923b631c2234c8dd108d119626f85a50a5e1d8c2574461910a070c4fc44578e661bda1afc0e30a76193c1af83d082cf059c7e4444d8c8a17ca0c2c27703090e56464869f1ee60e544384447a2d22832208c4111b11032e02b80ca88731a9c6f243db80ae0f6a11cc2391ca1108e6e483091a09061677484750b4e061220ec0351fd9106626086491c91104e24787be845b093c11644118706227a207c00f0d51) (q (ReplayFast.packedGroup 6 0x2c05580c71f3238543ad872f0e260574095863f0252049c23c844d0be6254c25984eb208612d2055c3f300a9020e02a812b0c7e049c0058997026a217c04190cd0465020e02a84eb026a217c00580ab00f2147c09389970cc6057409480c709fa12742e9872912f21c7c7318983010617b41e640ab815601520aec0550252136405f413581b20152095c53500a9049e008805481c3003c7be405580aa0384093812b00ba0d3c1378f29129a18fc18d82eb06fa1be437e86e70e6a263c7418e028257015431f832f129a0384794812681c30154070863e824f015431f80e1021a049c02a87af0f623e5c06f8f3700fe0da4043808d01263acc4c0898f1326049c4a68ee10efe1c9402a863f21e20ce417a896a824f015431f8993066a049c42e810d025e263c1a790cf05ee09bc3c1870106360df2093c53100ab015442e83731dd63bf403c894d132603b6770877b1d5e19840054055931e002c37486650642253417f916b01c601e426d866120621dbc06380fd02020154276862512d503961e8869e81c304dc42e40db86960de47a140bf80f202ae007910c80f302fc0558079130e0366293800f1d7502fe03c89870c7e02fc77d885a817f02fc4c68079130e2624094800b0cc6070c1b8827112fe11fc48f40bf80f200444c340ab826e216a03cc5950272216c79c832d01be3bac3938efd12962634770828b0efa1e0476f8745013625a403c826b02ba0aea03cc30300f1026e23b908f0015023e5538aa2810b0d4c05f408183da337a02dc52908260f5c3034057847e08f42294053996637d40ff8bd0808b1cd432a40438a52105200cc0190e6617ea01dc5a714ad007e01d80db003e011406c83292162149c7758043118a2324438864304de17bc02988ab00ae435c45084c712420cb43a782110e6a197202bc01f1dd6010c01d804501b60ca485880d900a622ac46488710bde09bc46288b50136041c04286d711fa2fa2029c87111923c6c1a484c68087010c06d8329008a007c85880d900763bac22b808f0a7e036c06c80530652149c18590b107260cb402d883113aa29bc0408f730cce11cc2f4877f14f21d4486b8fcf14ae433402b85a71255016e19480db07260cb429f80d900a642c40e189c31042038452540539512070c539403b811e00ec02180db008a007c19490b11dd6036422b8393065a45ac07088a500a621bc03288a880a73bac866916b018e014c05588a48087010c19480450236036c00f90b11dd6036422b805a81b30d5c205403b8076023e19480450a4e0c2c00f80db21623bac86680e312aa00441f680cd0712115c0938eb3008e234a021c329008a3f9c0878f1b0502007c06d80d88077007c19480db008a42c4775839306ae00ec07280db008a007c19490b11dd60e4c1ab84570a4e0c2c8668043037a015a021c01f22d6011448f8455219a033406380db07da038c8eb832921623bac1c9835708ae0cb429f80430c8203b433282690cfe1dfc3a8812b1382272404789b682573f3c032893a81db014c0e189010dbe0dc2072c0db0652007c775804521620e4c1ab803b08ae038619485270616036c8eb90cd1fa624240668eb31fda15540a483fa8077115c293830b007645b402b811a81b3475c071895507da1aac1c488d2811f0c84121405b8a4e0c2c01d916d00af13ac02d8eb28087007c19480db0542010c8bd81a70cbd011602b8045003e3bac45f847b1dd622fc194916b1172171c39f8e150eee046a02bc0570272011454240659ee617bc137831280af04e4022801f0652036c8b590b1139e020402b8a8701b20d44085866314f618e4190866120821da41c486ef1d72089c6994057803e0ca406d90b1008a193c1ab83d11d46046c3628211019a0a04305835508760fbc34d8a53096e015c2d38aea807714b47f3811b095a14342848513007600e410b81c0808b0ca4022801f1dd6019404783e709be036c8b583b308f614bc39e8eb902720e52022c01f1dd6019404783e70652036c1ab839304220a042d28045091611ec2db82f91b21023e032832901b6023c24580e10d3e0e6c0d882810b4a16dc0748de081c30194047801f0652036c1ab839304220a042d285b7003e122c8eb83b722d60f4431c86ab1bbe375c0958b2c811f019400f832901b6011434f80d9073606c419682651dd6038c276916b0202014c063808f093202ae86883d92285023e2d284df08f6423470b874306e21d442e9811480cb0ca406d80650156036c00f88cb0652036c00f8357072609947f385130c9e1a6c2f582110b4a046c14090b101da069c286852d0a121b8c10f85d10c421d543a28e5700ca16dc047851106163bac8eb83d10e5a0f8c22a80e10b8e05aa070cbfb1181023e032832901b6023c055c69f073606c414085a50b6e3d32047c3290236031c06d801f06ae0e4c1328fe70a26193c34d85eb0422169414090b101da069c286852d0a121b8c10f85d10c421d3470a8f990e9e1cd43aa87150e8a019428888cb2142475c3968455211a3e84526406586523f9c284852d0616007c06d90b11dd6011422b8065023612941d7906103820f1c3258e7680cb036c00f8329008a42c477584570d3e0e6c14083291fce043c296830b01b6475c07184ed1212041431c841d1c5e0a62022c329003e036c858835707260a041aa401f8652) (ReplayFast.packedGroup 6 0x2e7a042c66b055e44aa041c5b90ec101ee0ad827f02a90076233847308f6297200dc3c1204a31ba00cc21b00a9004600a80190fc2005400c80110ace155400d86371e720cb488587d90fca00743f48f290e2e1ee200ec0851ea9006e00a80190f0e04e400840198276004600c801b002220a409b8791003a1f0c0b78824803b193c0a3814b06c603ac173401b802a1f74008c0110033006400a8e04803300543ee882d066a20b400c8265002a1f7400e8829064a198c1be86f91d7243244124019802a006400d8149028a01ec02a821b0ba220b43ee833510520ba413c8dca80f7005400c8149028a1a8c19840578d0a310a00dc01b0033003c00c401d85ee209200dc0150ace05142aa814b0d461d9c3ce80d30c7900660a4814522da406402a40158ac6155400f85e1002a00641c7801a8033006400f800b0ace155431b8149028a353c68881db1965006e00f800b029205143454019a0c2051400a838b0296158c1c08555003e002c0a485e118a61f4c341829b061a317a00ac01f001605240a5801b063e158c0a28555003a005400c8c7303ce1784183401b803a007c0058389063e006a00ec01f0016158c0a481450aaa17843a4401b803e002c0a48145029632646b38cf903ba0a6c0ed83850821006600a801f00160c7c0a2830d0ff60e446d44015803e002c18f8149028a052c6708c57053633a41c8879e802707ec62d400d8bb200644aa800d0032154c2b0809b0bbd003600c80130ac21bcc00681c5090203b4367844b0e0a08c2006c05700321bcc00785650aa618d40098ac9002a00343fc85d3063a36ea006c0190de6005400680570032003c1cf831d0ba63bb46d583a7103500562a9801900262b2402b800f0aca18d440588070fda168c18e8db4801b006429f800d003a006c00a88331016070c06c879680af0064009839f0ac2154c02b87e7103e007c00580830bce202c3d9807b01ba2ee424083a70ff1020e00c85610aa6178437940578106006400785650aa618d40068561019604543ea85df003e002c02b80be822b006400985610aa61494379847f0bc2007c2a440cb8032026c04180190aca154c31a85610faa177c00f869d0f5637d2041c4090032003c2b285530c6a00342b085df019603b4041801f0016015e3d58dbb1796015c0fa815704fe3522076c5530ac2177c00c800f00260e8c2408e0d0896091c12880aa8197154c20485610bbe00642b2863500260e7c05f80830ba60f0c564872317fe06dc6a440bf8aa615842ef8019001e159431a801b003e002c3d581d31b7634340f48bca81071f8c3ed846d0fa1006600c80bf0fce032c04187d4817f04ec05f40cb8ac2154c3ff85e10ba2102405f8019074614b406580ed103620cc3f186eb0ee6116a076c5650aa618d42ad85af00321aa46f88bd106ee05cc1cf8ddd0ade07642d187d107521aec13c806b1966353c1018d10817f02fc3ff80190fbe09e42b285530c6a1aa46a780bf0ac2156c2f082070426032c3ae86b0817f20144158019010715942a986350ac2177c3548edc80330064041801f0aca154c31a80130ac2156c05f85e104ea11f43fe40bf8032020c00f800b0aca154c31a8561100a179c89240839056007c2ea800a8033007c2b085530bc203b400c869f17ea1eac08a4019803e15842a985e101da002c00c827508aa02fc041881a817f146c26f852f0e7e3abc86e4019803e15842a985e101da002c2b2801d0ad21eac08a81270392112c429801920461a3c05f8391071e0a0c02b8ba3032a1344149847b1ae20c346804127803e006c00685610aa6178400e8015024e42ec05f41278916007c2b085530bc2003407687ab022a156c1c7805702ae1ed484341158aca154c31a8df481db045441b881f0a2e20cc00f800b002615842a985e1024e03b413a847d1cfa1fe2093c5610aa6178403d87ff10150456006801d0036005409c8efd0f2d03b600f85610aa617842b286350f662f2a065c013073e0e8c29690048063408401840bf803e002c00685531c9e1a2a02bc0550ac2006c03c81ef00ae074a055c163043a015204dc013073e0e8c17d408389ae0aaa03cc21f08ba015602a8595001701e404180551dd6026c4a9800b132d026e77e807980aa04e403c400b8e2e002a03cc85f00f2214432282ef00aa409c005407980aa04ec31f916b00f21e3c0054083815618fc041807900aa0dcc8b5813910a23b843bd87811d5e1d1405f88571ee2026c42a40bf80aa146446b800a8107020c31f80ab82760152041c0ab0105021633184d70a2e1dec3be8e151d5e1cd489d871b0ce5020e04180851dd6215402a885f0c86002c1af8fd4810b015426b851701da11ec09c852f10a21cf40868eb91ee624c42da80848107015428b8ee90e7e3abc04183191d42002a041c0bf04d6020c02a85171dd21cf475c8ee100aa04e47b98851126216d427b40bf8106015428b8ee90e861d443a0871108ea135c2d380bf1f9e06140658139126217ac4a488cf10a102fe02a85171dd21cf475c8ee0810b46c4098807f07722522041ceeb00aa145c774873d010602ac42780bf010a09aa05fc0550a2e3ba43a187510e821c4423a83cf09ae14fc13b85a707b604541d283a70ba2215c2969192815704e402a40839d723dca02ac0550016020c05f80ab018e434402a8083017e)))) (q (q (ReplayFast.packedGroup 6 0x11ec16f41e7803e103c0f342e1801e211c09b88fa85bf007c79c82b4859b11ec2338a2a83cf180400781e7042200720f3c01f0c0200440f382bd88f60ad623382b48577003c0aa8137001e0aec15a845f11390aee23a846311310ad600788b1026e28aa159c00f120a229a157c2eb05ee2202131c2c904bd035e0698788819f0dac131406983920472033c21f0865013e06b848f019e019c02780688557458c21941d98126007202ac1d90eb1007e00f8054846b076411a42a583b20f4a079c1d901e502ce0ec80b285430764417429f83b221e20f0c1e100a90a4e0ec8626851b07642f1428983b2432a0adc1d902b50a160ec850685070764390402583b20092140c1d909d109f60ec877484f307648b7427783b244a213ac1d91cb109c60ec91c084df07648dc426b83b2441a134c1d90b9d099e0ec833684a30764809424b83b23a62123c1d922fd09160ec90fc84870764859423983b241e211bc1d9204508ce0ec9068845f076480a422783b23cfa110c1d90851087e0ec8e40843b176c02a4215842a015210dc1d91c9d084e1098054841f083c02a421983b23822106c20d00a908261048054840b081402a41cb839601520abc1d902ad073e0ec81ce83ab07640ea421784420152108c5dd00a9082e0ec832a840f0d8478942038a9a15446fd80e323460392085c27b0d51036e08580da801b003488c41ff801a4192034c00d00d1019e006806683cf00341b241e1801a21820efc00d0fe5048e006812283bb003412241db801a4652067c00d019d074e006856a839b00347c041c9801a3aca0e2c00d1de907060068ed6837b003470d400b803e002c345838f031b0bf48c881e7046d00ee18a85a5007506061008c851896060457c417983fa05e458f8177160905e60c68179198d06c60d881fd15c206345ce41b195ae2d240c08b50834f007c144409f813e063c3e7409f988e060c63f406380c6027a0c2c01f0bc9018e03181fd04022d5a047c38b011d05be6a08d2d04022e12065c0cb20fd05ae00786a482c707f41008b5082bf0c8c85f889482ab459c50c845f1455054e352879c826b160471b41038d4a1d9a042cabb15420a6c55a4083957a2a8c14d8ab68037007c43c80530106387433581030035020e00f800b011e04d443c80530a5a0f9473b80828037007c43c9121026a023c005801b003e021209ac01f0b8a17843138e990416023c3e280b516ba04c65cf829b1725045628a88d90a76180a047c01f010a007c43c808f22420e3c3b3917b236d023e00f887900a614a404781031c92007c70e838f093e46da047c0530a520e3c00f8879001619ac08b808f094245ec3b3408fa1c60cf42f085c5011d040e2948e77095503b614a83f081cf0cec1664063994207ec5de4053803e002c00780e7105e014c77580ec80a7057c09a80e7003e106c005816700c6007c029830302a9018e00f800b01ce028414580531c76018c007882f02be04d41cc810302b60d64076c13901d9040e00f81150015018e00f800b01ce057c09a805300c6040c3fa813101420a2c08ac163022904c600f805302061fd41c1838d05ba455c0a984b48207039c00f800b00c60e0c1c6800f02be04d402981031c7603f40a980e4820720340f08d37061a346a031c00d00a6004400f815502b6018c081854f039a04c4727410380a6007c0ea80071c9e15fc031800b01ce05541c687590706056c71880a102be04d470e800f020605aa031c01f0016039c0298155071a1d641c1815b1c6202840af81351c3a003c865816b00c642f20b5c0e9091634f40fc8bb117320acc5c741679012058e0f081ed1715057e029815f00f7007c03d40ed8baa03b20afc0e7003e002c09a838b00a6392c7a48e1d001e42f424580e91a0607b45df4135801a014c008801f1cb240548098007026300243f94115901e2daa073c01f00a6106c07381311b3a0e2c08a8d4a81cf007c029841b00160e3c1c6915d202a404c71f80071d2607543ab8135053a039a0aecd9b187a0a746bc414b9a922f2c0ef8d0c826b34645c881df19c904c66fa90151c7e04ae61f829d1af5045605a8bcc81cf1fdc60740bf8fae34640f88b908143175c2ea89f680a7007c00580bf00a6141c07380a11c82106c007812b071e13a483c81148257007c3138e53003e032c00540e7803e0d4c79f40dd8a02142408e40a1801a02fc00f80530c4e141c20d8011001e02841c7838d0d3e037400b80e7051a059c0e740dd803e002c722907e8143007c029841b00160e845af84e901422f6a029c0bf0836007c005868b071e464400f800b0d160e2c341838f0552014c06e80c302533d1c31c4053803e002c72b805281bb30440f28b44817f007c005841b017e1a2c1c78c5307161a0c14d9190817f02fc1c6838b003e106c1d0800a817f007c005841b017e037483c84e9071e39040078114817f02fc00f907909d20e3c720841b001e002c08ac44f104600742a340bf817e106c08a8e1f024f1ef431c4115803e002c37681151aaa07e45a7829d16a1045600f800b180e07e459f40dd81ba04540ff84e116f9045668c829b1a4903760f887a2817f007c20d800b017e026c06e841b003e002c1c6907c81db175c45540dd803e002c20d80bf0197032c0f881ff1a91032e5e581f3171502fe1c5838f0ecd026e3e2815f0a66) (q (ReplayFast.packedGroup 6 0x14142958695026a01366a78dd306ea057a006c00d22a5012600f840f0426034c31c8d4f016a2f42021c53d0a7621cc1b68ac2805f0a54042402781a2072412981dc8047000c10a8213001e007c354802f0a56008c013803f0ece18a473b403f8c5e45ea017c01f001e1aa41068215042618e48db87671a9e2b4c08b829522f618c489e84211b4234446598ddd17a210240c3802e8047003c354852b0046009c08b803f0ece353c569917b0c621cdc2ac913d00b6104c20f89451bce34a41bd8154807f003c354852b004e045c24780110b02454c7df8e771ca61284209808310861cdc02686930806012402782ba804f46dc3ce913f1ca5008e00786a901a646dc2cf9152801b1094204820d042a084c007800d0c72008c0138ddd1a2232cc5e8815100d61aec36383cf0e761dac6fb8fcd1801009e6388b8d19be00bc69d40238c72353c31c8173196606240c591811be1003621384250325000e01f800301ea022c03784250f7a000c01f80f9004e008c045806f083e109c212821d041a0044007801f00860334068806900be0784249800d09120fdc264842b0cd218ac06f400d81a2033488e800d21ea072202fc011001e0f1424483c9001a3e6a021c215042608340138003034a007c00786a9007e040407c805f0602022404840278046009c001803f01e203e400f808b04220874037804302d610940088305011a078430184930c96021a046c5ff078a16b2043c5391409010e20f80110a76214c2fe81c1092610aa013c02300de000c01f808b043a084410a82130022003c00f8d61037e09542cd825703c2124c07c80f10d5204cc05287ad0a721114269862904b1008e045801f0422087401f8003081e008c037820d0426021c0218027034a3a1a021c425024d009e10a801f0116000c2078211043a00fc011806f010e1094044820d042603d407c8043004e0c0408085b100be165c0be82b4810f164404b8602804f000c00f83050346022c2078211043a00fc01180f9041a084c12f825d00be0daa011c0110a76008c743830501a603e4078863910da3b5401381cd0b2501be0448213003e103c0434031803e103a001c03f01161024044820d042a084c00f808d000600c472b806e806303146418d21173233ac0188d90818b03145ab80b518d1031614d8d17171e338c6b7803180621c3a024c16b1bce32946c98e57053635ca001c08b007e08740448215003e107c001816b009201bc3b3404982d61ce472b80fe8007022c20f803f043a084410a801f081e045c008802302463a1c3b3853b00061a44024408d807e022c08b821d0422085400f808d0e72395c20780c5083e03fc29d8fbf009903fe04181e6818b007c046840f007e395c04482151ae6329414d8d92811b022c01f8089041a08541098011001e007c03787c502063b540f080c5011a328c05a8130811b003c081853b010a045c02686890ecd01be08b829522f63a1c318806f02d62b4c0268de680df003c491403f803e103c01f404d884e38b201fc08b043a08441068215042600440e28427083e00fc0268e53236e01bc2ac84930c6202348058114811b0b0c01182c1115901be04581c5084e1094108801f042608541068089007e013472991b700220784386859b0b2217fc12d806f002201a2037c29109560b1404680ff20b601bc08e408d81f60232026c427084a0132046c1bf011900fe04581c5084e109410a803f009b015c31c84e7094d00fe04581c5083e109c212820d042a084c00f81650ab2124c318862d0c5e1a4c8db81a504c60974130804d21f2068401f84bd21de1452131c36b0a7a36120b2c08b0422083410a82130022007c0f08637236e0694386816504b907160458211011208546528c370546379c7298d72834b0b0c160825c82cb0594182417f834a327a001c011038a000a080c26304c1024631c81890569022e00f80890116454c2078de6811b05fc15a408b859a39e42e18101011a0854007801f090e208c048808b081e00440e48e9300ad0b360468215001e007c3549153059a0b7c02b80f901ea44441fa42dfa2a6442a166d1530ecd0af68a98056856b0b8415a813711fe195c47c42b59096195c4224259803e037e0b580de80af015c6bf4101a12616040468215003e040412c840f00ad096684985810b7e295489e825902d6180c336853908822b442154101a12616040804259801e18042434101881e35fa06fc1a506d6374a062c5910b2e0972046c4710112083410a8213003e44f452a917b1c6a3d1c7eb808d026a103c10391b70586096c12e85bf0c061124043408d86c20b040b59153236d021e5e080b51a7d017e043808d0022037c86a81c9018a040407f805f0759079e3ce87670c5610aa056cca5186e0a8c6b9405f80be0c12044c00f003e11cc12c80ad003a022415940ad84b2079c09b80ad001e007c23c82bd056a3edc44e42bd802214b4034c10d00d1096609d81e680d33e5c046808700d1079e00f800f015a11cc8d2847b14463edc16640ad88f611cc00f81e704b205ac22a8213057a0acc04980b701590af600f845504b2003c0f383190bd6174416f8a3b147a1994171888f0e560af2171c83b23490b7e20082df012604348d942df826e17ac2e8800f063223044618665066a0af6340877b1d5e19c212cc01f05be09647cb82bc85bf) (ReplayFast.packedGroup 6 0x307c2d487d703f20a7459f407983e207cc5ce829b017d01d660c829d1a3501ce5c9829d173d01be00786a500ad01a604c869280c7021428a4061801e054a02cc0d30c71014643a813913c5013e076828280931fac448834313c9011e00f82390d320d6c059403d84a606f201dc13f0282050c65a4033801600a61c6801a8027004c1c780290722007c14f80490f41004e00f801300520e3c03c8269007600f404b803304d6208a01ec38f003e00a403c85cb0026025201dc01f00260e3c014807904d2018c01d823701e61a7401980e91ece007201dc029071e004c00f806300f2025c0198069002900a600f838f008e00ec0d48389009e00a401e8b0b1612080456c403d803e06a40b4801f03d60c245944029871e0e24023803b007a013c030819502e6007c02c806f03d607a45b2801f03d207ac204804100a200a4115871d177100a60148dc680df013c00f838f008e01641c4803b007a01840ca81a9035605cc0378ccb03da2d8a037c409003e010401480a3003e36ac6d181ed0456074202cc38f07220e24023803b007a10240278061032a007c02c8ce9196e33c402080890da6028c383810919e5016600f804f008e0e4402c8ced04022db202cc01f009e011c1c78389007600f4204806102e601cc0378ba280530f54084802900b101ce00f804f008e00ec0ca8cb904022d82037c01f0b1a0adc0b086d3054e1c1c0518109181a08bc67f40618356007c03080cd19e9018600f80611b6607b45d44061819a007a028c0a3003d00f601e804f871e023201ed177007606540d48389072200f421a84b4807b007c01e804707120e3c743804f0d3a0a84183404f8712011c00f8013007a0e3c0278ba301b20d02027c01f007600e401e804f0436004c1a381a9028a0e441c7917d0a4e140c27581da809f0e24023801f071e2e8a01ec03b2316007c1c7811b045e0e24023853f007606540d481ab00260e4401e804f1d0e088421a8202809f0b7429f90bd11aa03a42458d5f0141011e009815b003d00ce7f38111039d005622a801d08a203a2009c015071200cc009838f236215740ec4015802600cc22a83890461004e0198455123e00cc13f8391071e004c00a804f008e11e4028404f88f611cc488401380c201bc019801307120e441c7801f01ca01cc30785d50122053c176804f047e321a039c075190a326c6258073056e024623d8a0880eb04f40fd80c9018901ce1938c928093012400f4047a37a011a019c03300df007c1c8827f00de0e3c08d80d300e6004c14f80e5224237ec14c407387220e3c00f80e1053e448471a829880df092407880fc806700cc030c27f00770e3c0d3403380660e441c7801f007605242968fe7023601d406880d3008e01ba028c90702722102023c90900e500ee01d8033071e08f411f801f00c6140c411403b84fe00ec02880470a8609fc78d8e630b6e105c132827f0d3a018400f80910b4624344818f751dc60b3a048c01f071e2052030c90b123624ac3a5892e80a3120c023c0ad082d00ee1c7801f00c6007c0098391071e09fc0198047047e00ec40a4047a302024201dc09f014a060c0c78c4b0c1a3132019c38f00f1004e009838f047605c403c4013871e051c0098047003e11ac08d8fe7006606f2009c38f00260904053401380a2004c13f801f064e00ea028c0130b4209fc1c8801f09da01841fc90bd00a21094146406180c20e444848147071e007c23580738a5a01ca009c0eb047609fc1c8838f003e218c07380fd002603c62c2803902ad03ae74684ed04760e3c00f80e7003e09fc1c8823500a1039e124801280a312ec0828f95096a132c02840cd819a2dcc1008d06819b07ac0f48bc2818b02943284013833a004c0f480c4815b02b400f800f08d6017a064cb5b02ee2d92056c0ad04fe007c235800f0a4e032403c8121047e044406681d50bae17548c289150b4a2052064c527015a09fc00f846b001e01e4090811103aa153c2af91850c6e205430680c8812f149c0078537012e01e2066cbc91b7207ec65640c9995e2f2c0fd8dba812f04842868096812b025403c40ad803e02b40e7807501c102b600f846b015903160f18b58815b003c03c40a582c62e740fd8c84812f09a41378e91039d024604880c88027004c5b94091836205e40c0408d803e091c08d408b8666213201bc1e5006d02260c182f08017002c03c40878416000a042c6310d81015602a820881071a2c00c4073837a0482037c279054901a6140801e80bf07bc10b405b8156091c80c404f8226013c62a81fd19d9013e0f181eb190901365ca829d168d00261288009000e09d4117814503be082a024ce93049500c608b80eb21aa04b416980730855008e01186150c3637ca011cde30c223792006c4a10c71000e00f840f042a00c402482bd0a5a3d7400f8215000601240188023057a30d402b8581001e003473b8fbf0c7202b431486950b3e0b9423a80e680470854018804900ae1ce454d80230006004400f800d22a639dc31c80ad0a5a18a42cf804d0a22043421683670576127c1da82cb09a60f2c0de404d80920854018812900ad00c602480230006084c00f829500620134827804f05821c341b48ffd0ab218bc318913d05b61a4a027cdd31e7201342fa82c7009e0472026c513021e043480580c318560b1c34a804c809f))) (q (ReplayFast.packedGroup 6 0x81400f8094805f008c09b8017000e007c014802f0062022c441828b1ada41348e380de8063005c79c402f8062003c8768022804f13c42798007000608140e3802906320cd469c8dd1062e1844378877b077d008e00b8007003e003c013802313ce244c8544023808614ac247802f004e001c0018205003e00a418c804913ca013c0118053144a225c3cc8acd09aa137450d910b0f7a035c07183dd087d014e28d80070006007c0148053032202441fe82d30802081c5168f911481014e003801f0006013c332851b06320ebc50d908f0e7e3abc33940239a7e378c0118619112e378421785910139013e22a846f08c628943dd8a2c8093196c0174043800e000c10280290c7200ce6fa8d4f0c2237dc2518c008063005c489402f800e007c007802713c628ec00b81c700520c6479c8a39111e070c06d82b3147a14b432786950cd2035c0418a32804f005c003801f001e009c51d8f3914721ba444740278562009c00b80070412007c00880291e7200bc29580d3221612a43de807500ce161c091402f80ee28da013c2b1002e001c104801f0052125c79c86391ba6037c024904d0a96031c02b40178066001c1048205005218e456880170086045c08c803115a61d9c01782d70396093401380ba8063001c104801f006618e400b804300522b4410282c919a22b4c6a7803119660c040ba804a808700a48db82c100ad005e0198639000e007c1048205005202cc0218057051e1c3414b80170aa2157c318862f0df6075c034824d1f2e033a021c007003e0824059802915a2045c08c8ad3008624dc0388406808703d400382050052093405440338066093c02180d30a5600a420c86930cd21e22021c007003e00cc1028061049a14ac1048055017606e424680d6806714ac24780070412007c169804300660da41b6810d00621cdc017804e806714ac247822d0066001c00182050052011e0538def1bd618446a340438a7a14ec1b64033800e007c0148043000e082402a801f008e00ca027d15100dd011e003820900aa007c0dc8301014900ce012910a805f0b4c03184070a2a19a479e40258c721bfc8d783050f7a038c1ef8e6a800f001c012808f041500961058033004a00ba019c00704160e041408239043e004401480470d2e07fc18784c10a0a09c40298fc108620ec42d6402f800e0e2c03d802f005200cc56980530a5a02140274033800e0e2c03d80290ecd001e105803304f21bd40c2852d023a016401480072352353c03980b516bd01ce01481f117a100ce01280bf06fe02841a98285013601cc051803300a50286113815b0135009610f86391d26123c29582190182028439b8669004a014a060c05901b902fe014839901960c0c38c40b380521d9c74391b680eb00a403a40ad80522e545af82a3168d02ae0148099015e2c6c1518aee814b14ac01480d309ce1fc4254807480c3034c001824f049a08242958f9706d601841608029014a029c6bb82a3195501862548060814f47646a5860d0c323532052cc3f1882183461d40a183aa18ac10f8e90813f09ec009895481332d7c0578afc80f302bc583407586ce17d461a4067805205fa025c00f05c204ec025405f979a016e30c8bc6807315ec0e940258a1e06447eb82670c75004e01c8029002600940d3805e8073019c0148025002600e40d6805e807300a4009839300b601e4127824d00ce01d400f8243004a00e40b7809f0c1a0264698409f85722f9a04cc2010aad00e601c81f903ee18645d44039813207d401c40999792184c5e14079803e016c0ad80758052004c012805e80cf00a4012801300be019c00f82770052046a033c303002602ec00f805b0052004c13e839280b7004c0148025015500e66978db30c2636e2012c0130052061400f811b1fce14b428685090a26009402d4033803e0464033402980f2103c009801f023200a405180090cd600e403a82451f82014a014c02900a6103a014c40f003e00cc10f809900f204641c68013005210cc734809a805300a4207409980f2103c1c68013003e395c00d80ca80f3103c1c6801b00a6007c04c840f071a004c00f803300f2007c1498097019502660518098812f38dc0618f4680c70a5403140058b123c54002855902d9005622a842f002902560018137055e0c6402490731d861da43b786ef0dca0c4415681c7029a0062041c51f0006003c18c8a390386199482484db056640c43b980c70e623d8c04c4077946a1c5c4f0407582ce052a027c21f009d015603a808300aa01643b34075810645ec3188295007e395c7438119022e0154569851500ea08141698077004e06ec2464027802203dc01340758106395c02a8ad3052a45ec01f8003003201d40db80ef012d01d6041917b0006006472b805515a615642a8803f1d0e02548a58075052a066c2d740959d0e0b640cf8094810701548db8e6d0f3a01562078055003e0e340098029013e020c04d876d00f2087c2bd84951f7e10aa04fc029013e007a02ace6d081e007c00980290142015406540a1881e00a4009801f0106027e14480a300a6026629682aa812f066c21e40959c3203f421e917a80eb0b54060407382ba01cc0fc80751a4d01e603c86ec80e701cc5a240918a5a10ca046c4e3011a2f340fb8baf00122f42046c1f903ea36f40048df4811302bc599407980f2) (q (ReplayFast.packedGroup 6 0x27c01d8015000600ec00080050036007c003803508e6009c28c88110e821cd47dd40078006035423984ff06c60afc2fb84490019000604f803b004e000c239803b0a32004c000800700463e5c02e881100fe007439e871f2065001e01d801b003d0006001851908e6001c0008139003220440048741008a005a009c013027200b2009c00308e6146401988110e821cd4003802b1ab6195401840078042006c003802f1e5200b2003c0030076116400a8f2921aa001c01c801280430494007401b8012006c010809f0076009a010c00308e604e401085c709ae1cf475c8f73004a00a401b84e5002900a633d810d1f2e04bc049803e804b00ec00e401b8006027c01481390042005c0188f970126006c03280248043000c28c83ff1f21003e01d800e802300ec011400380060084001809f02760042001c09f001200f40028002807700ec190800a800f001c2434037800e00da01ec00706e100860038020801b00348e88422802329ac003c09f000e0044190803c807f00bc770802a8007125c001403da1da003a000c00100a100ee000810a807300041de40378002222201ac00113cd00ce0008a2c80630004514402f800228c2016c001111500ae00089de805300045194027800228ea012c001146d008e0008a3e80430004513401f8002290a00ec0011361006e00089aa8033000444840178002223200ac0011125004e00081070871004600086a90015003e00090a88007000c25c400d800636c2000c003003e0c7c00980008017000c000400980064432003c0030ab9001600986a88007001c00180090006007c002838b0015001600680050006007c0578010801b006c001400b802e0c0c1194005800a00a45e84005800a000c00380098016023c00a40058006002400f4003800600a4002805917a1001605780290006001c0438019031a00140078b0f151a2a2c59a8afd00d6395c734802d0aea2c6c5958273004e0ea414d803704460f3c5918173235e003459782d102f601e200cc087001e00a40578011004500160078029010e0222001c00f0052082c001801d041e009400280331665001601280050032082c00e802f041e000c01886d50b123c5401580210c5a02c4003803b0052337c60d826d1a7632fc68e806b1c860e7402080bd15ed00ae001800f000e00a45878aef16322c1c13982250056047a018c1af041e003c01480af163218645974025841600741078003003200a45c68025035e017a012c20b003a083c0148b8d00062f345498019005e009402d4005803200740038029032e0c1416182c9000a2de45db830d1729001600c801d032e082c01780050446162401086d50062009e001800f000e00a45878027166500c600c820b003a00bc0cb80050446162401086d5041e000c0038029006202c466f4031806200ce0588d4a8063047c058826c804f09cc08f401d801e00a400e8b35015e2f4200ec00f0c7214ac25480ab01590066105800f0052006457780af168d00660138019001e00a415480988033009c014820f0032013401880b1003900660138019005e15fc04b402f841e003c0148b351a9e02c45e84019841e000c01480191a9e37c430c8df4803345041078003003200bc30c8030803b003c014801d15dd00c60148c1b053a3472017c0290255006601480191875009e0148ba1001e02bc5914023841e02d458c401d801e00a4591829d163500660148d99053a35da008c00f000e00a458781ed1665003e007802900223d2401a8159171a009c001805e8023003c008802917422d7c154829b17a22d1c72b8b948023003c07a802900222f4200ac00700520cc4018400f802a03d400a800f0023004431c80fb091e412c29587791e8e0374314803c802b008c01480150f3a01640074015801e030c316917b0251003e003802f0006008c00c801f002a00a400e81b301ea0c146f8805705823ce4007804b0b4a380200ec023002200a456991b70ece03dc0778ad122f600fc2ac863104a6134c21584050d0e007200ac023000e00a400a8331031a06dc0da801b045100560148003000e008c00c81b7002a46042c88e97003b02dc6f34015802a001c0018023003206dc00f8029050e46042db8223079e0fac217840d003a00cc682401d801e0074049847b056500ce0358de31baa02e48564015800e000c0118019036e00a400791810b6e0f3c1f580151bc637946ea833f0e12341436d806d17ed00be011800700520cc4017818c8063000c00c402f811e021a011c023006a16247a48029016a353a011cf49006a009c0018159000e00a40118d0b1a1e186466f40239e9200d401180278b9a005a011c1991e9200a405a8cbf02b2351c2c6806b02e6003c0018d4b008e15b403e861717da34fc2249035091210241e783e9075234ea00bc007005202346a580811719001e00b8f39004604ec018802f0046005c0198137001e0c6445f800711860cd401388d0800f18e424b8137001e22fc17b80070412000c102801f002200a46cf864f0bd61a5433480391f7e1d4c2c38191056610342e984551962187c1d58dda8067001c0018205005200ca018c023026e005c014800f006221fc197828b1ada471c0148dd2806300bc28d8023026e0abc01888d709be001c001820500521dcc3b787450e6a12bc84686170c3a352a018c51b000e) (ReplayFast.packedGroup 0 0x9f000a002c18d8001024a027c00740018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24220 : (runProg 6 (evenMask 217) (s24220,get4 s24220 0) p24220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h64 h70 h76 h78 h90 h93 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24220 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4628,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,Z5693,Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R (R Z7172 u58 58) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2833⟩,⟨⟨(R u8 Z308 8),(R Z5255 u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1238,(R Z5861 u124 124),Z1238,Z1238⟩,⟨Z2080,Z7445,Z2080,Z2080⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5382,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u76 Z1447 76),Z6797,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2313 109),Z7619,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3619⟩,⟨⟨Z997,Z5489,Z997,Z997⟩,⟨Z1653,(R Z6974 u70 70),Z1653,Z1653⟩,⟨(R u113 Z2553 113),Z7733,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3885⟩⟩,⟨⟨⟨Z35,Z4690,Z35,Z35⟩,⟨(R Z1147 u70 70),Z5762,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1975,(R Z7246 u58 58),Z1975,Z1975⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z5283 u126 126),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u26 Z1313 26),(R Z6342 u58 58),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,Z7475,Z2197,Z2197⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z5406 u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1526 26) 29),(R Z6846 u58 58),(R u29 (R u26 Z1526 26) 29),(R u29 (R u26 Z1526 26) 29)⟩,⟨(R u45 Z2337 45),Z7646,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3682⟩,⟨⟨Z1023,(R Z5529 u124 124),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7000 u64 64) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R (R Z7768 u58 58) u64 64),Z2628,Z2628⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5199,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R Z5787 u124 124),Z1180,Z1180⟩,⟨Z2025,(R Z7291 u64 64),Z2025,Z2025⟩,Z2999⟩,⟨⟨(R u65 Z446 65),(R Z5305 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,(R Z6600 u64 64),Z1387,Z1387⟩,⟨(R u107 Z2229 107),Z7514,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5429 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1583 29),(R Z6905 u70 70),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R Z2456 u64 64),Z7678,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3760⟩,⟨⟨Z1039,(R Z5563 u124 124),Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R (R Z7026 u64 64) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R Z7795 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4488⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5220 u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1198,Z5823,Z1198,Z1198⟩,⟨(R u8 Z2056 8),(R Z7422 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3105⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5335,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1409,(R Z6727 u70 70),Z1409,Z1409⟩,⟨(R u43 Z2250 43),Z7579,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3540⟩,⟨⟨Z960,(R Z5471 u126 126),Z960,Z960⟩,⟨Z1616,(R Z6946 u70 70),Z1616,Z1616⟩,⟨(R u113 Z2516 113),Z7701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3862⟩,⟨⟨Z1099,Z5666,Z1099,Z1099⟩,⟨Z1867,(R Z7105 u58 58),Z1867,Z1867⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7836 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4578 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4642 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R Z5700 u126 126),Z1126,Z1126⟩,⟨Z1943,(R Z7200 u58 58),Z1943,Z1943⟩,(R Z2837 u120 120)⟩,⟨⟨Z341,Z5269,Z341,Z341⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5872 u124 124) u126 126),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z7451 u58 58),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,Z3241⟩,⟨⟨Z618,(R Z5387 u124 124),Z618,Z618⟩,⟨(R u29 Z1468 29),Z6809,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z7625 u58 58),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3635⟩,⟨⟨Z1001,(R Z5496 u124 124),Z1001,Z1001⟩,⟨Z1660,(R Z6979 u70 70),Z1660,Z1660⟩,⟨(R u113 Z2557 113),(R Z7740 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4702 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z5768,Z1155,Z1155⟩,⟨Z1986,(R Z7255 u58 58),Z1986,Z1986⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z359 8),(R Z5289 u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1321 26),Z6450,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2204,(R Z7481 u58 58),Z2204,Z2204⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z750,Z5411,Z750,Z750⟩,⟨(R u78 Z1559 78),Z6859,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2360 109),(R Z7651 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3707⟩,⟨⟨Z1027,Z5544,Z1027,Z1027⟩,⟨Z1754,(R Z7004 u70 70),Z1754,Z1754⟩,⟨Z2648,(R Z7775 u64 64),Z2648,Z2648⟩,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5205 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,(R Z5793 u124 124),Z1185,Z1185⟩,⟨Z2032,Z7406,Z2032,Z2032⟩,(R u107 Z3037 107)⟩,⟨⟨(R u26 Z469 26),(R Z5312 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1391,(R Z6693 u58 58),Z1391,Z1391⟩,⟨(R u107 Z2235 107),(R Z7529 u58 58),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1587 29),(R Z6932 u70 70),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R Z2485 u80 80),(R Z7683 u58 58),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3825⟩,⟨⟨Z1065,(R Z5574 u124 124),Z1065,Z1065⟩,⟨(R u107 Z1827 107),(R Z7031 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z7807 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5226,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1208 56),(R Z5829 u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2060,Z7428,Z2060,Z2060⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),Z5353,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z6739,Z1413,Z1413⟩,⟨(R u107 Z2273 107),Z7588,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3574⟩,⟨⟨Z983,Z5475,Z983,Z983⟩,⟨(R Z1620 u93 93),(R Z6959 u70 70),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2520 113),Z7708,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3873⟩,⟨⟨Z1103,Z5671,Z1103,Z1103⟩,⟨Z1876,Z7115,Z1876,Z1876⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7844 u58 58),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z5707 u126 126),Z1134,Z1134⟩,⟨Z1959,(R Z7225 u58 58),Z1959,Z1959⟩,(R u56 Z2844 56)⟩,⟨⟨Z345,(R Z5274 u124 124),Z345,Z345⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z6094 u58 58) u70 70),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7456,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3252⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5392,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1487 29),Z6821,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u109 Z2326 109),(R (R Z7632 u58 58) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3654⟩,⟨⟨Z1005,(R Z5501 u126 126),Z1005,Z1005⟩,⟨Z1669,(R Z6988 u70 70),Z1669,Z1669⟩,⟨(R u113 Z2602 113),Z7754,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4722 u124 124) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1163,Z5773,Z1163,Z1163⟩,⟨(R Z1993 u70 70),(R Z7264 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z365 8),Z5293,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1360,(R Z6486 u58 58),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z7485 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3359⟩,⟨⟨(R Z774 u80 80),Z5419,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1574 29),(R Z6879 u58 58),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7657,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3713⟩,⟨⟨Z1031,(R Z5549 u126 126),Z1031,Z1031⟩,⟨Z1769,(R Z7010 u70 70),Z1769,Z1769⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7786 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5210,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z5806,Z1190,Z1190⟩,⟨Z2047,Z7411,Z2047,Z2047⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5318,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1395,(R (R Z6710 u58 58) u64 64),Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R (R Z7566 u58 58) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3498⟩,⟨⟨Z906,(R Z5452 u126 126),Z906,Z906⟩,⟨Z1592,(R Z6936 u70 70),Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z7689,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3829⟩,⟨⟨(R Z1090 u93 93),(R Z5579 u126 126),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1841,(R (R (R Z7036 u58 58) u64 64) u70 70),Z1841,Z1841⟩,⟨Z2734,(R Z7814 u64 64),Z2734,Z2734⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5233 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1214 56),(R Z5836 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u8 Z2064 8),(R Z7433 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z594 76),Z5362,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1420,Z6779,Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z7597,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3591⟩,⟨⟨Z988,Z5480,Z988,Z988⟩,⟨Z1625,(R Z6963 u70 70),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z7719,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3877⟩,⟨⟨Z1107,Z5679,Z1107,Z1107⟩,⟨Z1884,(R Z7144 u64 64),Z1884,Z1884⟩,⟨(R u56 Z2797 56),(R (R Z7848 u58 58) u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,Z5756,Z1143,Z1143⟩,⟨Z1967,(R Z7236 u58 58),Z1967,Z1967⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z349 u72 72),Z5278,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1308 26),Z6132,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2176 u58 58),(R Z7460 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3262⟩,⟨⟨(R u78 Z716 78),(R Z5400 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1519,(R Z6828 u64 64),Z1519,Z1519⟩,⟨(R u45 Z2331 45),Z7639,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3674⟩,⟨⟨Z1018,(R Z5508 u126 126),Z1018,Z1018⟩,⟨(R Z1676 u80 80),(R Z6995 u70 70),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7762 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5193,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R Z5780 u124 124),Z1173,Z1173⟩,⟨Z2017,(R Z7285 u58 58),Z2017,Z2017⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u8 Z369 8),(R Z5300 u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1371,Z6556,Z1371,Z1371⟩,⟨(R u43 Z2225 43),Z7497,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3380⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5424,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1579,(R Z6892 u70 70),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7666 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3735⟩,⟨⟨Z1035,(R Z5557 u126 126),Z1035,Z1035⟩,⟨Z1780,(R Z7018 u70 70),Z1780,Z1780⟩,⟨(R (R Z2680 u120 120) u124 124),Z7791,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z4474⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5215,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1194,(R Z5815 u124 124),Z1194,Z1194⟩,⟨(R u56 Z2052 56),Z7415,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z512,(R Z5324 u124 124),Z512,Z512⟩,⟨Z1400,(R Z6718 u70 70),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z7573,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3517⟩,⟨⟨(R Z933 u90 90),Z5466,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1606,(R Z6941 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z7695 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3858⟩,⟨⟨Z1095,(R Z5586 u126 126),Z1095,Z1095⟩,⟨Z1862,(R Z7080 u58 58),Z1862,Z1862⟩,⟨Z2754,(R Z7828 u58 58),Z2754,Z2754⟩,Z4566⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5250,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5850 u124 124) u126 126),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z7441,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u76 Z607 76),Z5376,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u26 Z1428 26),Z6789,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2309 45),(R Z7604 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3614⟩,⟨⟨Z992,(R Z5485 u124 124),Z992,Z992⟩,⟨(R u16 Z1639 16),(R (R Z6970 u64 64) u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2549 113),(R Z7728 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩,⟨⟨Z1111,Z5686,Z1111,Z1111⟩,⟨Z1888,Z7164,Z1888,Z1888⟩,Z2828,(R Z4616 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4630,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,(R Z5696 u126 126),Z1122,Z1122⟩,⟨(R u109 Z1925 109),Z7190,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u8 Z309 8),(R Z5256 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5862 u126 126),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2086,Z7447,Z2086,Z2086⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z615 76),Z5383,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u76 Z1456 76),Z6801,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),(R Z7621 u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨Z998,(R Z5491 u124 124),Z998,Z998⟩,⟨Z1655,(R Z6975 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2554 113),Z7737,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5763,Z1148,Z1148⟩,⟨Z1980,(R Z7247 u64 64),Z1980,Z1980⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u8 Z356 8),Z5284,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1315 26),(R Z6348 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2201,(R Z7477 u58 58),Z2201,Z2201⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5407,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u29 Z1528 29),(R Z6847 u64 64),(R u29 Z1528 29),(R u29 Z1528 29)⟩,⟨(R u109 Z2356 109),Z7647,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3683⟩,⟨⟨Z1024,(R Z5530 u126 126),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7001 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2645 56),Z7769,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5200,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5788 u126 126),Z1181,Z1181⟩,⟨Z2026,(R (R Z7292 u58 58) u64 64),Z2026,Z2026⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z449 65),Z5306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z6628 u64 64),Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R Z7520 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5430,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1584 29),(R Z6913 u70 70),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2478,Z7679,Z2478,Z2478⟩,Z3761⟩,⟨⟨Z1040,(R Z5564 u126 126),Z1040,Z1040⟩,⟨(R u107 Z1815 107),(R Z7027 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),(R (R Z7796 u58 58) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4494⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5221,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1199,(R Z5825 u124 124),Z1199,Z1199⟩,⟨(R u56 Z2057 56),Z7423,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5337 u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1410,(R (R Z6729 u58 58) u70 70),Z1410,Z1410⟩,⟨(R u107 Z2269 107),Z7582,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3564⟩,⟨⟨Z967,Z5472,Z967,Z967⟩,⟨Z1617,(R Z6950 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2517 113),Z7702,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3863⟩,⟨⟨Z1100,Z5667,Z1100,Z1100⟩,⟨Z1870,Z7107,Z1870,Z1870⟩,⟨(R Z2783 u120 120),(R Z7839 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4580 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4644 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z5701,Z1128,Z1128⟩,⟨Z1949,(R Z7201 u64 64),Z1949,Z1949⟩,(R Z2838 u120 120)⟩,⟨⟨Z342,Z5270,Z342,Z342⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z6026 u64 64),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z7452 u64 64),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,Z3242⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5388 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),Z6814,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z7626 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3641⟩,⟨⟨Z1002,(R Z5497 u126 126),Z1002,Z1002⟩,⟨Z1662,(R (R Z6980 u58 58) u70 70),Z1662,Z1662⟩,⟨(R u113 Z2558 113),(R Z7746 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4704 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1159,Z5769,Z1159,Z1159⟩,⟨Z1990,(R Z7256 u64 64),Z1990,Z1990⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z5290 u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u26 Z1324 26),Z6452,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2206,(R Z7482 u64 64),Z2206,Z2206⟩,Z3321⟩,⟨⟨Z764,(R (R Z5415 u124 124) u126 126),Z764,Z764⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6868 u64 64),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7652,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3708⟩,⟨⟨Z1028,Z5545,Z1028,Z1028⟩,⟨Z1755,(R Z7005 u70 70),Z1755,Z1755⟩,⟨Z2664,Z7778,Z2664,Z2664⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5206 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,(R Z5794 u126 126),Z1187,Z1187⟩,⟨Z2043,Z7407,Z2043,Z2043⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z5313,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1392,(R Z6694 u58 58),Z1392,Z1392⟩,⟨(R u107 Z2237 107),Z7535,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5448,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1588 29),(R Z6933 u70 70),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2495 49),(R Z7684 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3826⟩,⟨⟨Z1071,(R Z5575 u126 126),Z1071,Z1071⟩,⟨(R u107 Z1828 107),(R (R Z7032 u58 58) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),Z7808,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5229,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1209 8),(R Z5830 u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u56 Z2061 56),Z7429,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),Z5358,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1414 26),Z6743,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7591,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3575⟩,⟨⟨Z984,Z5476,Z984,Z984⟩,⟨(R Z1621 u93 93),(R Z6960 u70 70),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2521 113),(R Z7710 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3874⟩,⟨⟨Z1104,Z5674,Z1104,Z1104⟩,⟨Z1879,(R Z7116 u58 58),Z1879,Z1879⟩,⟨Z2787,(R Z7845 u64 64),Z2787,Z2787⟩,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4664 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,Z5753,Z1136,Z1136⟩,⟨Z1962,Z7227,Z1962,Z1962⟩,(R u56 Z2847 56)⟩,⟨⟨Z346,(R Z5275 u126 126),Z346,Z346⟩,⟨(R Z1304 u90 90),(R (R Z6100 u64 64) u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7457,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3258⟩,⟨⟨(R u109 Z657 109),(R Z5394 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1488 29),Z6824,(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u109 Z2327 109),Z7633,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3656⟩,⟨⟨Z1008,Z5502,Z1008,Z1008⟩,⟨(R Z1672 u80 80),(R (R Z6990 u58 58) u70 70),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2603 113),(R Z7758 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4724 u124 124) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,Z5774,Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R Z7270 u58 58),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2942⟩,⟨⟨(R u8 Z366 8),(R Z5295 u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1361,Z6520,Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R (R Z7488 u58 58) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3372⟩,⟨⟨(R Z775 u80 80),Z5421,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u29 Z1575 29),(R Z6880 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7658 u58 58),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3716⟩,⟨⟨Z1032,Z5550,Z1032,Z1032⟩,⟨Z1772,(R Z7011 u70 70),Z1772,Z1772⟩,⟨(R Z2677 u120 120),Z7787,(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R Z5808 u124 124),Z1191,Z1191⟩,⟨Z2048,Z7412,Z2048,Z2048⟩,(R Z3047 u124 124)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z5319,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1397,(R (R Z6712 u58 58) u64 64),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z7567,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3500⟩,⟨⟨(R Z930 u90 90),Z5453,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1603,(R Z6937 u70 70),Z1603,Z1603⟩,⟨(R u113 Z2509 113),Z7691,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3830⟩,⟨⟨Z1091,Z5580,Z1091,Z1091⟩,⟨Z1850,Z7041,Z1850,Z1850⟩,⟨(R u56 Z2748 56),(R (R Z7817 u58 58) u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4558⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5234,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5837 u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 (R u8 Z2065 8) 56),Z7435,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z599 76),Z5373,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1422,Z6781,Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z7598,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3593⟩,⟨⟨Z989,Z5481,Z989,Z989⟩,⟨(R u16 Z1631 16),(R Z6966 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2528 49),(R Z7722 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3878⟩,⟨⟨Z1108,Z5681,Z1108,Z1108⟩,⟨Z1885,(R Z7150 u58 58),Z1885,Z1885⟩,⟨Z2807,(R Z7850 u64 64),Z2807,Z2807⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4684 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u70 70),(R Z5758 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1969,(R Z7237 u64 64),Z1969,Z1969⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z350 u72 72),Z5279,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1309 26),(R Z6232 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,Z7464,Z2177,Z2177⟩,Z3263⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z5401 u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1520 26) 29),(R Z6838 u64 64),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u45 Z2332 45),(R Z7641 u58 58),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3675⟩,⟨⟨Z1020,Z5522,Z1020,Z1020⟩,⟨(R Z1677 u80 80),(R Z6996 u70 70),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2614 113),(R Z7764 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5194,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,(R Z5781 u126 126),Z1175,Z1175⟩,⟨Z2018,(R Z7286 u64 64),Z2018,Z2018⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5301 u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1381,(R Z6562 u58 58),Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z7502,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3412⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5425,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1580,(R (R Z6899 u58 58) u70 70),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7672 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3756⟩,⟨⟨Z1036,Z5558,Z1036,Z1036⟩,⟨Z1781,(R (R Z7021 u64 64) u70 70),Z1781,Z1781⟩,⟨(R u49 Z2688 49),(R Z7792 u58 58),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4476⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5216,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1195,(R Z5816 u126 126),Z1195,Z1195⟩,⟨(R u8 Z2053 8),Z7418,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z3076 u58 58)⟩,⟨⟨(R u43 Z531 43),(R Z5325 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R Z6719 u70 70),Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z7574,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3521⟩,⟨⟨(R Z934 u90 90),Z5467,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1607,(R Z6942 u70 70),Z1607,Z1607⟩,⟨(R u113 Z2513 113),(R Z7696 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3859⟩,⟨⟨Z1096,Z5663,Z1096,Z1096⟩,⟨Z1863,(R Z7081 u64 64),Z1863,Z1863⟩,⟨Z2770,(R Z7829 u64 64),Z2770,Z2770⟩,Z4568⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5251,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1228,(R Z5854 u124 124),Z1228,Z1228⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z7442 u58 58),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,Z3211⟩,⟨⟨(R u76 Z611 76),Z5377,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1431,(R Z6791 u58 58),Z1431,Z1431⟩,⟨(R u45 Z2310 45),Z7608,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3615⟩,⟨⟨Z993,(R Z5486 u126 126),Z993,Z993⟩,⟨(R u16 Z1642 16),(R Z6971 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2550 113),(R Z7729 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3882⟩,⟨⟨Z1112,Z5687,Z1112,Z1112⟩,⟨Z1889,(R Z7165 u58 58),Z1889,Z1889⟩,Z2830,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,Z5697,Z1123,Z1123⟩,⟨(R u109 Z1931 109),Z7196,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u8 Z310 8),Z5257,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5866 u124 124) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2098 u72 72) u120 120),Z7449,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,Z3238⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5384,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6802,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),(R Z7622 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3632⟩,⟨⟨Z999,(R Z5492 u126 126),Z999,Z999⟩,⟨Z1656,(R Z6977 u70 70),Z1656,Z1656⟩,⟨(R u113 Z2555 113),Z7738,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4698 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R Z5765 u124 124),Z1149,Z1149⟩,⟨Z1981,Z7251,Z1981,Z1981⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u8 Z357 8),Z5286,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1318 26),Z6354,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2202,(R Z7478 u64 64),Z2202,Z2202⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z724,(R Z5409 u124 124),Z724,Z724⟩,⟨(R u26 Z1532 26),Z6852,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2357 109),Z7648,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3684⟩,⟨⟨Z1025,Z5542,Z1025,Z1025⟩,⟨Z1731,(R Z7002 u70 70),Z1731,Z1731⟩,⟨(R u56 Z2646 56),Z7772,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,Z5789,Z1182,Z1182⟩,⟨Z2028,Z7399,Z2028,Z2028⟩,(R u43 Z3009 43)⟩,⟨⟨Z455,(R (R Z5310 u124 124) u126 126),Z455,Z455⟩,⟨Z1389,(R Z6646 u58 58),Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z7522,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1585 29),(R (R Z6915 u58 58) u70 70),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2483 u80 80),(R Z7680 u58 58),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3762⟩,⟨⟨Z1041,(R Z5569 u124 124),Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R (R Z7029 u58 58) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z7798,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4496⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5223,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,(R Z5826 u126 126),Z1201,Z1201⟩,⟨(R u8 Z2058 8),Z7424,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u107 Z551 107),(R Z5338 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,(R (R Z6730 u64 64) u70 70),Z1411,Z1411⟩,⟨(R u107 Z2270 107),Z7584,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3566⟩,⟨⟨Z969,Z5473,Z969,Z969⟩,⟨Z1618,(R Z6955 u70 70),Z1618,Z1618⟩,⟨(R u113 Z2518 113),(R Z7703 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3866⟩,⟨⟨Z1101,(R Z5669 u124 124),Z1101,Z1101⟩,⟨Z1873,Z7110,Z1873,Z1873⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7841 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z4582 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4648,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R (R Z5705 u124 124) u126 126),Z1130,Z1130⟩,⟨Z1955,Z7220,Z1955,Z1955⟩,(R u56 Z2841 56)⟩,⟨⟨Z343,Z5271,Z343,Z343⟩,⟨Z1296,(R Z6028 u64 64),Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7453,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3244⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5389,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1477 29),(R Z6816 u58 58),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z7628 u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3652⟩,⟨⟨Z1003,Z5498,Z1003,Z1003⟩,⟨Z1664,(R (R Z6981 u64 64) u70 70),Z1664,Z1664⟩,⟨(R u49 Z2579 49),Z7749,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,(R Z5771 u124 124),Z1160,Z1160⟩,⟨(R Z1991 u70 70),Z7257,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z363 8),Z5291,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R u26 Z1329 26) u58 58),Z6454,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u43 Z2212 43),Z7483,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3322⟩,⟨⟨(R Z772 u80 80),(R Z5416 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,(R Z6876 u58 58),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7655,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3710⟩,⟨⟨Z1029,Z5546,Z1029,Z1029⟩,⟨Z1756,(R (R Z7007 u58 58) u70 70),Z1756,Z1756⟩,⟨Z2670,(R Z7781 u64 64),Z2670,Z2670⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5207,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z5802,Z1188,Z1188⟩,⟨Z2044,Z7408,Z2044,Z2044⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5315,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1393,(R Z6700 u64 64),Z1393,Z1393⟩,⟨(R u107 Z2238 107),(R Z7538 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨Z883,Z5449,Z883,Z883⟩,⟨Z1590,(R Z6934 u70 70),Z1590,Z1590⟩,⟨(R u113 Z2506 113),(R Z7686 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3827⟩,⟨⟨Z1084,Z5576,Z1084,Z1084⟩,⟨Z1833,(R (R Z7033 u64 64) u70 70),Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R Z7810 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5230,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1210 56),Z5831,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u8 Z2062 8),Z7430,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u107 Z558 107),(R Z5360 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1415 26),(R Z6747 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7593,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3578⟩,⟨⟨Z985,(R Z5478 u124 124),Z985,Z985⟩,⟨(R Z1622 u93 93),(R Z6961 u70 70),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2523 49),(R Z7711 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3875⟩,⟨⟨Z1105,(R Z5677 u124 124),Z1105,Z1105⟩,⟨Z1881,(R Z7117 u64 64),Z1881,Z1881⟩,⟨(R u56 Z2795 56),(R Z7846 u58 58),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4668 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5754,Z1139,Z1139⟩,⟨Z1964,Z7228,Z1964,Z1964⟩,(R u56 Z2850 56)⟩,⟨⟨(R Z347 u72 72),Z5276,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1305 u90 90) u93 93),Z6122,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7458,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3260⟩,⟨⟨(R u109 Z659 109),(R Z5395 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1489 29),Z6825,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2328 109),Z7635,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3658⟩,⟨⟨Z1016,(R (R Z5506 u124 124) u126 126),Z1016,Z1016⟩,⟨Z1673,(R (R Z6991 u64 64) u70 70),Z1673,Z1673⟩,⟨(R u113 Z2604 113),Z7759,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4728 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1166,(R Z5776 u124 124),Z1166,Z1166⟩,⟨(R Z1995 u70 70),(R Z7271 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5296 u126 126),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1362,(R Z6526 u58 58),Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z7490,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3375⟩,⟨⟨Z776,Z5422,Z776,Z776⟩,⟨(R u29 Z1576 29),(R (R Z6883 u58 58) u64 64),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7659 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3719⟩,⟨⟨Z1033,Z5554,Z1033,Z1033⟩,⟨Z1775,(R Z7012 u70 70),Z1775,Z1775⟩,⟨(R Z2678 u124 124),(R Z7789 u58 58),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4384⟩⟩,⟨⟨⟨Z141,Z5213,Z141,Z141⟩,⟨Z1192,(R Z5809 u126 126),Z1192,Z1192⟩,⟨Z2049,Z7413,Z2049,Z2049⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u76 Z500 76),Z5321,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1398,(R Z6713 u70 70),Z1398,Z1398⟩,⟨Z2242,Z7568,Z2242,Z2242⟩,Z3501⟩,⟨⟨(R Z931 u90 90),Z5464,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1604,(R Z6938 u70 70),Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z7693,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3831⟩,⟨⟨(R Z1093 u93 93),(R (R Z5584 u124 124) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1853,(R Z7051 u58 58),Z1853,Z1853⟩,⟨(R u56 Z2749 56),(R Z7822 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 Z1219 56),(R Z5840 u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2066 56),Z7438,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z605 76),Z5374,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1424 26),Z6784,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2306 45),Z7600,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3596⟩,⟨⟨Z990,Z5482,Z990,Z990⟩,⟨(R u16 Z1633 16),(R Z6967 u70 70),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2529 49),(R Z7725 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3879⟩,⟨⟨Z1109,Z5682,Z1109,Z1109⟩,⟨Z1886,(R Z7161 u58 58),Z1886,Z1886⟩,⟨Z2813,(R (R Z7851 u58 58) u64 64),Z2813,Z2813⟩,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4686 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u70 70),(R Z5759 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1970,Z7242,Z1970,Z1970⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z351 u72 72),Z5280,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1310 26),Z6304,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2178 u58 58),(R Z7466 u58 58),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3300⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5403,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 Z1523 29),Z6839,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 Z2334 45),(R Z7642 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3677⟩,⟨⟨Z1021,Z5526,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6997 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7765 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,Z5782,Z1177,Z1177⟩,⟨Z2020,(R Z7288 u58 58),Z2020,Z2020⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u1 Z414 1),Z5302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z6568 u64 64),Z1382,Z1382⟩,⟨(R u107 Z2227 107),Z7507,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1581,(R (R Z6900 u64 64) u70 70),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7676 u58 58),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3758⟩,⟨⟨Z1037,Z5560,Z1037,Z1037⟩,⟨Z1782,(R Z7023 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2694 49),(R Z7793 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4480⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5217,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1196,Z5818,Z1196,Z1196⟩,⟨Z2054,Z7419,Z2054,Z2054⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5326,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1407,(R Z6722 u70 70),Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R Z7576 u58 58),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3524⟩,⟨⟨Z941,Z5468,Z941,Z941⟩,⟨Z1608,(R (R Z6944 u58 58) u70 70),Z1608,Z1608⟩,⟨(R u113 Z2514 113),Z7697,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3860⟩,⟨⟨Z1097,Z5664,Z1097,Z1097⟩,⟨Z1864,Z7083,Z1864,Z1864⟩,⟨Z2779,(R (R Z7832 u58 58) u64 64),Z2779,Z2779⟩,Z4570⟩⟩,⟨⟨⟨(R Z272 u14 14),Z5252,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1229,(R Z5855 u126 126),Z1229,Z1229⟩,⟨Z2076,(R Z7443 u64 64),Z2076,Z2076⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5379 u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1444,(R Z6792 u64 64),Z1444,Z1444⟩,⟨(R u45 Z2311 45),(R Z7610 u58 58),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3616⟩,⟨⟨Z995,Z5487,Z995,Z995⟩,⟨(R Z1647 u64 64),(R Z6972 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7730 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3883⟩,⟨⟨Z1113,(R Z5690 u124 124),Z1113,Z1113⟩,⟨Z1890,(R Z7168 u58 58),Z1890,Z1890⟩,Z2831,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4640 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z5699 u124 124),Z1125,Z1125⟩,⟨(R u109 Z1936 109),Z7198,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2836 u120 120)⟩,⟨⟨Z340,Z5268,Z340,Z340⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5867 u124 124),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2099 u72 72) u120 120),Z7450,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,Z3239⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5385,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1467 29),(R Z6805 u64 64),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2317 109),Z7623,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3633⟩,⟨⟨Z1000,Z5494,Z1000,Z1000⟩,⟨Z1658,(R Z6978 u70 70),Z1658,Z1658⟩,⟨(R u113 Z2556 113),(R Z7739 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4700 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1152,(R Z5766 u126 126),Z1152,Z1152⟩,⟨Z1983,Z7253,Z1983,Z1983⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5287,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u26 Z1319 26),(R Z6448 u64 64),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2203,Z7479,Z2203,Z2203⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u16 Z732 16),(R Z5410 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1537 26),(R Z6855 u64 64),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7650 u58 58),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3686⟩,⟨⟨Z1026,Z5543,Z1026,Z1026⟩,⟨Z1742,(R Z7003 u70 70),Z1742,Z1742⟩,⟨(R u56 Z2647 56),(R Z7774 u58 58),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5203,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5791,Z1184,Z1184⟩,⟨Z2029,Z7402,Z2029,Z2029⟩,(R u43 Z3018 43)⟩,⟨⟨Z459,(R Z5311 u124 124),Z459,Z459⟩,⟨Z1390,(R Z6682 u58 58),Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z7527,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5445,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1586 29),(R (R Z6916 u64 64) u70 70),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R Z2484 u80 80),(R Z7681 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3763⟩,⟨⟨Z1042,Z5572,Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R (R Z7030 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),Z7799,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4502 u124 124)⟩⟩,⟨⟨⟨Z194,Z5225,Z194,Z194⟩,⟨(R u8 Z1207 8),Z5827,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u56 (R u8 Z2059 8) 56),Z7425,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u107 Z554 107),Z5339,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z6736,Z1412,Z1412⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7586 u58 58),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3572⟩,⟨⟨Z980,Z5474,Z980,Z980⟩,⟨(R Z1619 u93 93),(R (R Z6957 u58 58) u70 70),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2519 113),(R Z7704 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3868⟩,⟨⟨Z1102,(R Z5670 u126 126),Z1102,Z1102⟩,⟨Z1875,Z7114,Z1875,Z1875⟩,⟨(R Z2785 u126 126),(R (R Z7842 u58 58) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4584 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R Z5706 u124 124),Z1132,Z1132⟩,⟨Z1956,Z7223,Z1956,Z1956⟩,(R u56 Z2843 56)⟩,⟨⟨Z344,Z5272,Z344,Z344⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z6044 u70 70),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7455,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3246⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5391,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1478 29),(R Z6817 u64 64),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),(R Z7629 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3653⟩,⟨⟨Z1004,(R Z5500 u124 124),Z1004,Z1004⟩,⟨Z1666,(R Z6986 u70 70),Z1666,Z1666⟩,⟨(R u49 Z2588 49),(R Z7752 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R Z5772 u126 126),Z1161,Z1161⟩,⟨(R Z1992 u70 70),(R Z7263 u58 58),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5292,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R u26 Z1330 26) u58 58),Z6456,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R u43 Z2213 43),(R Z7484 u58 58),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3337⟩,⟨⟨(R Z773 u80 80),(R Z5417 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1573 29),(R Z6877 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7656,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3712⟩,⟨⟨Z1030,(R Z5548 u124 124),Z1030,Z1030⟩,⟨Z1768,(R (R Z7008 u64 64) u70 70),Z1768,Z1768⟩,⟨(R (R Z2675 u120 120) u124 124),Z7783,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,(R Z5805 u126 126),Z1189,Z1189⟩,⟨Z2046,(R Z7410 u64 64),Z2046,Z2046⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z492 78),Z5317,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(R Z6702 u58 58),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R Z7544 u58 58),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3496⟩,⟨⟨(R u26 Z894 26),(R Z5451 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1591,(R Z6935 u70 70),Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R (R Z7687 u58 58) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3828⟩,⟨⟨(R Z1089 u93 93),(R Z5578 u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1837,(R (R Z7034 u58 58) u70 70),Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z7813 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5232 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5835 u124 124) u126 126),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u56 Z2063 56),(R Z7432 u58 58),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z593 76),(R Z5361 u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1417 26),(R Z6763 u64 64),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2299 45),(R Z7595 u58 58),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨Z986,(R Z5479 u126 126),Z986,Z986⟩,⟨(R Z1624 u93 93),(R Z6962 u70 70),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2525 49),Z7718,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3876⟩,⟨⟨Z1106,(R Z5678 u126 126),Z1106,Z1106⟩,⟨Z1882,(R Z7143 u58 58),Z1882,Z1882⟩,⟨(R u56 Z2796 56),(R Z7847 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u70 70),Z5755,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1966,Z7234,Z1966,Z1966⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z348 u72 72),Z5277,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1306 u93 93),Z6130,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2155,(R Z7459 u58 58),Z2155,Z2155⟩,Z3261⟩,⟨⟨(R u78 Z703 78),Z5396,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u29 Z1490 29),(R Z6827 u58 58),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2330 45),Z7637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3671⟩,⟨⟨Z1017,(R Z5507 u124 124),Z1017,Z1017⟩,⟨(R Z1674 u80 80),(R Z6992 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7761 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4732 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R Z5777 u126 126),Z1167,Z1167⟩,⟨Z1996,(R Z7282 u64 64),Z1996,Z1996⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5298,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1365,(R Z6532 u64 64),Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z7492,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3378⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5423,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1577,(R Z6889 u70 70),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7665 u58 58),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3733⟩,⟨⟨Z1034,(R Z5556 u124 124),Z1034,Z1034⟩,⟨Z1779,(R (R Z7015 u64 64) u70 70),Z1779,Z1779⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7790 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z4396⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5214,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1193,(R (R Z5814 u124 124) u126 126),Z1193,Z1193⟩,⟨Z2051,Z7414,Z2051,Z2051⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u78 Z503 78),Z5322,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1399,(R Z6716 u70 70),Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z7569,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3506⟩,⟨⟨Z932,Z5465,Z932,Z932⟩,⟨Z1605,(R Z6940 u70 70),Z1605,Z1605⟩,⟨(R u113 Z2511 113),Z7694,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨(R Z1094 u93 93),(R Z5585 u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1858,Z7070,Z1858,Z1858⟩,⟨(R u56 Z2750 56),(R Z7825 u58 58),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5249,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5841 u126 126),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u8 Z2067 8),Z7440,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z3183 u58 58)⟩,⟨⟨(R u76 Z606 76),Z5375,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u26 Z1426 26),Z6788,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2307 45),Z7601,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3613⟩,⟨⟨Z991,Z5483,Z991,Z991⟩,⟨(R u16 Z1637 16),(R (R Z6969 u58 58) u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2532 49),(R Z7726 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3880⟩,⟨⟨Z1110,(R Z5685 u126 126),Z1110,Z1110⟩,⟨Z1887,(R Z7162 u64 64),Z1887,Z1887⟩,⟨Z2827,(R (R Z7852 u58 58) u64 64),Z2827,Z2827⟩,(R Z4614 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4688 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1146 u70 70),Z5760,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1972,Z7244,Z1972,Z1972⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u8 Z354 8),(R Z5282 u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1312 26),Z6336,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2195,(R Z7467 u64 64),Z2195,Z2195⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5405 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z6844,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u45 Z2335 45),Z7643,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3680⟩,⟨⟨Z1022,Z5527,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6999 u58 58) u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7767 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4280⟩⟩,⟨⟨⟨(R Z87 u70 70),Z5198,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1178,(R (R Z5786 u124 124) u126 126),Z1178,Z1178⟩,⟨Z2021,(R Z7289 u64 64),Z2021,Z2021⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z5304 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z6598 u64 64),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z7511 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5428 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,(R Z6902 u70 70),Z1582,Z1582⟩,⟨Z2435,(R Z7677 u64 64),Z2435,Z2435⟩,Z3759⟩,⟨⟨Z1038,Z5561,Z1038,Z1038⟩,⟨Z1784,(R (R Z7025 u58 58) u70 70),Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z7794 u58 58),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4482⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5219 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1197,(R Z5821 u126 126),Z1197,Z1197⟩,⟨(R u56 Z2055 56),(R Z7421 u58 58),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5328,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1408,(R Z6723 u70 70),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R Z7577 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3525⟩,⟨⟨Z959,(R Z5470 u124 124),Z959,Z959⟩,⟨Z1615,(R (R Z6945 u64 64) u70 70),Z1615,Z1615⟩,⟨(R u113 Z2515 113),Z7699,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3861⟩,⟨⟨Z1098,Z5665,Z1098,Z1098⟩,⟨Z1866,Z7095,Z1866,Z1866⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7835 u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4572⟩⟩,⟨⟨⟨Z300,Z5253,Z300,Z300⟩,⟨Z1232,(R (R Z5860 u124 124) u126 126),Z1232,Z1232⟩,⟨Z2077,Z7444,Z2077,Z2077⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5380 u126 126),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u76 Z1445 76),Z6794,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2312 45),(R Z7616 u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3618⟩,⟨⟨Z996,Z5488,Z996,Z996⟩,⟨Z1652,(R Z6973 u70 70),Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R (R Z7732 u58 58) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3884⟩,⟨⟨Z1114,(R Z5691 u126 126),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z7170 u58 58),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2832,Z4626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24220 ok24220)
